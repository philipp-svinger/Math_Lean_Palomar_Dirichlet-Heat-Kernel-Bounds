/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfSmallScaleTailBudget
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfSmallScaleRegionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfSmallScaleEnergyBudget
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenReplacementEstimate
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedCenteredModifiedTail

/-! Sharp small-radius freezing for an actual variable-coefficient barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal

private theorem hopf_freezing_tail_budgets {d : ℕ} {s σ ε r A Ctail t₀ : ℝ} {z : Space d}
    (hε : 0 < ε) (hr : 0 < r) (hA : 0 ≤ A) (hCtail : 0 < Ctail) (φ : SpaceTime d → ℝ)
    (hTail : ∀ {ε R : ℝ}, 0 < ε → 0 < R →
      ∀ (B : Set (Space d)), MeasurableSet B →
      ∀ (x : Space d) (A : ℝ), 0 ≤ A →
      ∀ (u : SpaceTime d → ℝ) (t : ℝ),
        AEStronglyMeasurable (fun y => u (t, y)) volume →
        (∀ᵐ y ∂volume, |u (t, y)| ≤ 1) →
        (∀ᵐ y ∂volume.restrict (ball x (ε / 16)),
          |u (t, y)| ≤ A * ε ^ (-s) * ‖y - x‖ ^ s) →
      let m := ⨍ y in ball x R, u (t, y) ∂volume
      let H := ENNReal.ofReal (Ctail * (1 + A) * ε ^ (-s) * R ^ s)
      tail s R x u t ≤ H ∧ modifiedTail s σ B R x (fun z => u z - m) t ≤ H) :
    let I4 := backwardInterval s t₀ (4 * r)
    let Ir := backwardInterval s t₀ r
    let G := 1 + A
    let C₁ := Ctail ^ 2 * G ^ 2
    let Tfun (t : ℝ) :=
      (modifiedTail s σ (ball (0 : Space d) 1) r z
        (fun q => φ q - (⨍ x in ball z r, φ (t, x) ∂volume)) t).toReal
    let Tint := ∫ t in Ir, Tfun t ^ 2
    Ir ⊆ I4 →
    AEStronglyMeasurable φ (volume.restrict (I4 ×ˢ univ)) →
    (∀ᵐ q ∂volume.restrict (I4 ×ˢ univ), |φ q| ≤ 1) →
    (∀ᵐ q ∂volume.restrict (I4 ×ˢ ball z (ε / 16)),
      |φ q| ≤ A * ε ^ (-s) * ‖q.2 - z‖ ^ s) →
    MemLp Tfun 2 (volume.restrict Ir) →
    (∀ᵐ t ∂volume.restrict I4,
      tail s (2 * r) z φ t ≤ ENNReal.ofReal (Ctail * G * ε ^ (-s) * (2 * r) ^ s)) ∧
    Tint ≤ C₁ * ε ^ (-(2 * s)) * r ^ (4 * s) := by
  intro I4 Ir G C₁ Tfun Tint hIrI4 hφMeas4 hφbound4 hGrowthSmall hCenteredLp
  let φm : SpaceTime d → ℝ := hφMeas4.mk φ
  have hφmMeas : Measurable φm := hφMeas4.measurable_mk
  have hφSlicesEq : ∀ᵐ t ∂volume.restrict I4,
      (fun x => φ (t, x)) =ᵐ[volume] (fun x => φm (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict
        (I := I4) (D := (Set.univ : Set (Space d))) hφMeas4.ae_eq_mk)
  have hφSliceMeas : ∀ᵐ t ∂volume.restrict I4,
      AEStronglyMeasurable (fun x => φ (t, x)) volume := by
    filter_upwards [hφSlicesEq] with t ht
    have hm : AEStronglyMeasurable (fun x => φm (t, x)) volume :=
      (hφmMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact hm.congr ht.symm
  have hGlobalSlices : ∀ᵐ t ∂volume.restrict I4,
      ∀ᵐ x ∂volume, |φ (t, x)| ≤ 1 := by
    simpa only [Measure.restrict_univ] using
      (ae_slices_of_ae_spacetime_restrict
        (I := I4) (D := (Set.univ : Set (Space d))) hφbound4)
  have hGrowthSlices : ∀ᵐ t ∂volume.restrict I4,
      ∀ᵐ x ∂volume.restrict (ball z (ε / 16)),
        |φ (t, x)| ≤ A * ε ^ (-s) * ‖x - z‖ ^ s := by
    exact ae_slices_of_ae_spacetime_restrict
      (I := I4) (D := ball z (ε / 16)) hGrowthSmall
  have hTail2 : ∀ᵐ t ∂volume.restrict I4,
      tail s (2 * r) z φ t ≤
        ENNReal.ofReal (Ctail * G * ε ^ (-s) * (2 * r) ^ s) := by
    filter_upwards [hGlobalSlices, hGrowthSlices, hφSliceMeas]
      with t hBound hLocal hSliceMeas
    have hTailPoint := hTail (ε := ε) (R := 2 * r)
      hε (by positivity) univ MeasurableSet.univ z A hA φ t
      hSliceMeas hBound hLocal
    exact hTailPoint.1
  have hTailR : ∀ᵐ t ∂volume.restrict Ir,
      modifiedTail s σ (ball (0 : Space d) 1) r z
        (fun q => φ q - (⨍ x in ball z r, φ (t, x) ∂volume)) t ≤
        ENNReal.ofReal (Ctail * G * ε ^ (-s) * r ^ s) := by
    have hTailR4 : ∀ᵐ t ∂volume.restrict I4,
        modifiedTail s σ (ball (0 : Space d) 1) r z
          (fun q => φ q - (⨍ x in ball z r, φ (t, x) ∂volume)) t ≤
          ENNReal.ofReal (Ctail * (1 + A) * ε ^ (-s) * r ^ s) := by
      filter_upwards [hGlobalSlices, hGrowthSlices, hφSliceMeas]
        with t hBound hLocal hSliceMeas
      have hTailPoint := hTail (ε := ε) (R := r)
        hε hr (ball (0 : Space d) 1) measurableSet_ball z A hA φ t
        hSliceMeas hBound hLocal
      simpa [G, mul_assoc, mul_left_comm, mul_comm] using hTailPoint.2
    exact ae_restrict_of_ae_restrict_of_subset hIrI4 hTailR4
  have hTpoint : ∀ᵐ t ∂volume.restrict Ir,
      0 ≤ Tfun t ∧ Tfun t ≤ Ctail * G * ε ^ (-s) * r ^ s := by
    filter_upwards [hTailR] with t ht
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rw [ENNReal.toReal_ofReal (by positivity)] at hreal
    exact ⟨ENNReal.toReal_nonneg, by simpa only [Tfun] using hreal⟩
  have hTsq := hopf_integral_sq_le_of_scaled_time_bound
    (s := s) hε hr (by positivity : 0 ≤ Ctail * G) t₀ Tfun
    hCenteredLp hTpoint
  have hT : Tint ≤ C₁ * ε ^ (-(2 * s)) * r ^ (4 * s) := by
    dsimp [Tint, Tfun, C₁] at hTsq ⊢
    calc
      _ ≤ (Ctail * G) ^ 2 * ε ^ (-(2 * s)) * r ^ (4 * s) := hTsq
      _ = _ := by ring
  exact ⟨hTail2, hT⟩

private theorem hopf_freezing_regional_inputs {d : ℕ} {s ε r A Ctail t₀ : ℝ}
    {z : Space d} (hs : 0 < s) (hε : 0 < ε) (hr : 0 < r)
    (hA : 0 ≤ A) (hCtail : 0 < Ctail) (φ : SpaceTime d → ℝ) :
    let I4 := backwardInterval s t₀ (4 * r)
    let G := 1 + A
    let L := (Ctail + 1) * G * ε ^ (-s)
    AEStronglyMeasurable φ (volume.restrict (I4 ×ˢ univ)) →
    (∀ᵐ q ∂volume.restrict (I4 ×ˢ ball z (4 * r)),
      |φ q| ≤ A * ε ^ (-s) * ‖q.2 - z‖ ^ s) →
    (∀ᵐ t ∂volume.restrict I4,
      tail s (2 * r) z φ t ≤ ENNReal.ofReal (Ctail * G * ε ^ (-s) * (2 * r) ^ s)) →
    (∀ᵐ q ∂volume.restrict (I4 ×ˢ ball z (4 * r)), |φ q| ≤ L * (4 * r) ^ s) ∧
    tailTimeNorm ∞ I4 s ((4 * r) / 2) z φ ≤ ENNReal.ofReal (L * (4 * r) ^ s) := by
  intro I4 G L hφMeas4 hGrowth4 hTail2
  have hG₀ : 0 ≤ G := by dsimp [G]; positivity
  have hI4halfRad : (4 * r) / 2 = 2 * r := by ring
  have hRegionalHeight : ∀ᵐ q ∂volume.restrict (I4 ×ˢ ball z (4 * r)),
      |φ q| ≤ L * (4 * r) ^ s := by
    have hAcoef : A * ε ^ (-s) ≤ (Ctail + 1) * G * ε ^ (-s) := by
      have hAG : A ≤ G := by dsimp [G]; linarith
      have hCG : 1 ≤ Ctail + 1 := by linarith
      have hGCG : G ≤ (Ctail + 1) * G := by
        calc
          G = 1 * G := by ring
          _ ≤ (Ctail + 1) * G := mul_le_mul_of_nonneg_right hCG hG₀
      calc
        A * ε ^ (-s) ≤ G * ε ^ (-s) :=
          mul_le_mul_of_nonneg_right hAG (Real.rpow_nonneg hε.le _)
        _ ≤ (Ctail + 1) * G * ε ^ (-s) := by
          dsimp only [G] at hGCG ⊢
          exact mul_le_mul_of_nonneg_right hGCG (Real.rpow_nonneg hε.le _)
    filter_upwards [hGrowth4,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with q hq hmem
    have hnorm : ‖q.2 - z‖ ≤ 4 * r := by
      rw [← dist_eq_norm]
      exact (mem_ball.mp hmem.2).le
    calc
      |φ q| ≤ A * ε ^ (-s) * ‖q.2 - z‖ ^ s := hq
      _ ≤ A * ε ^ (-s) * (4 * r) ^ s :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hnorm hs.le) (by positivity)
      _ ≤ L * (4 * r) ^ s := by
        dsimp [L]
        exact mul_le_mul_of_nonneg_right hAcoef
          (Real.rpow_nonneg (by positivity : 0 ≤ 4 * r) _)
  have hTailRegional : ∀ᵐ t ∂volume.restrict I4,
      tail s (2 * r) z φ t ≤ ENNReal.ofReal (L * (4 * r) ^ s) := by
    have hcoef : Ctail * G * ε ^ (-s) ≤ (Ctail + 1) * G * ε ^ (-s) := by
      calc
        Ctail * G * ε ^ (-s) = (Ctail * G) * ε ^ (-s) := by ring
        _ ≤ ((Ctail + 1) * G) * ε ^ (-s) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hε.le _)
          have hct : Ctail ≤ Ctail + 1 := by linarith
          exact mul_le_mul_of_nonneg_right hct hG₀
        _ = (Ctail + 1) * G * ε ^ (-s) := by ring
    have hrad : (2 * r) ^ s ≤ (4 * r) ^ s := by
      apply Real.rpow_le_rpow (by positivity) _ hs.le
      linarith
    have hscale : Ctail * G * ε ^ (-s) * (2 * r) ^ s ≤
        L * (4 * r) ^ s := by
      dsimp [L]
      exact mul_le_mul hcoef hrad (Real.rpow_nonneg (by positivity : 0 ≤ 2 * r) _)
        (by positivity)
    filter_upwards [hTail2] with t ht
    exact ht.trans (ENNReal.ofReal_le_ofReal hscale)
  have hTailNorm := ordinaryTailTimeNorm_top_le_of_ae_bound
    I4 s (2 * r) z φ hφMeas4 (L * (4 * r) ^ s) (by positivity)
    hTailRegional
  have hTailNorm' : tailTimeNorm ∞ I4 s ((4 * r) / 2) z φ ≤
      ENNReal.ofReal (L * (4 * r) ^ s) := by
    simpa only [hI4halfRad] using hTailNorm
  exact ⟨hRegionalHeight, hTailNorm'⟩

private theorem hopf_freezing_scalar_budget
    (d : ℕ) {s σ ε r A Creg Ctail Tint : ℝ} {E : ℝ≥0∞}
    (hs : 0 < s) (hσle : σ ≤ s) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hr : 0 < r) (hrε : r ≤ ε / 8) (hA : 0 ≤ A) (hCreg : 0 < Creg) (hCtail : 0 < Ctail) :
    let G := 1 + A
    let L := (Ctail + 1) * G * ε ^ (-s)
    let C₁ := Ctail ^ 2 * G ^ 2
    let Cbase := Creg * (Ctail + 1) ^ 2 * 4 ^ ((d : ℝ) + 2 * s) + Ctail ^ 2 + 1
    let Ereg := E.toReal
    E ≤ ENNReal.ofReal (Creg * L ^ 2 * (4 * r) ^ ((d : ℝ) + 2 * s)) →
    Tint ≤ C₁ * ε ^ (-(2 * s)) * r ^ (4 * s) →
    r ^ (2 * σ) * Ereg + r ^ ((d : ℝ) - 2 * s + 2 * σ) * Tint +
        r ^ ((d : ℝ) + 4 * s) ≤
      Cbase * G ^ 2 * ε ^ (-(2 * s)) * r ^ ((d : ℝ) + 2 * s + 2 * σ) := by
  intro G L C₁ Cbase Ereg hRegIrBound hT
  let C₀ := Creg * (Ctail + 1) ^ 2 * 4 ^ ((d : ℝ) + 2 * s) * G ^ 2
  have hGsq : 1 ≤ G ^ 2 := by dsimp [G]; nlinarith only [hA, sq_nonneg A]
  have hRegReal : Ereg ≤ Creg * L ^ 2 * (4 * r) ^ ((d : ℝ) + 2 * s) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hRegIrBound
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    exact h
  have hLsq : L ^ 2 =
      (Ctail + 1) ^ 2 * G ^ 2 * ε ^ (-(2 * s)) := by
    have hεpow : (ε ^ (-s)) ^ 2 = ε ^ (-(2 * s)) := by
      rw [pow_two, ← Real.rpow_add hε]
      congr 1
      ring
    calc
      L ^ 2 = ((Ctail + 1) * G) ^ 2 * (ε ^ (-s)) ^ 2 := by
        dsimp [L]
        ring
      _ = (Ctail + 1) ^ 2 * G ^ 2 * ε ^ (-(2 * s)) := by
        rw [mul_pow, hεpow]
  have h4pow : (4 * r) ^ ((d : ℝ) + 2 * s) =
      4 ^ ((d : ℝ) + 2 * s) * r ^ ((d : ℝ) + 2 * s) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le]
  have hE : Ereg ≤ C₀ * ε ^ (-(2 * s)) * r ^ ((d : ℝ) + 2 * s) := by
    calc
      _ ≤ Creg * ((Ctail + 1) ^ 2 * G ^ 2 * ε ^ (-(2 * s))) *
            (4 ^ ((d : ℝ) + 2 * s) * r ^ ((d : ℝ) + 2 * s)) := by
          rw [← hLsq, ← h4pow]
          exact hRegReal
      _ = _ := by dsimp [C₀]; ring
  have hBudget := hopf_small_scale_freezing_budget_le
    (d := d) (s := s) (σ := σ) (ε := ε) (R := r)
    (C₀ := C₀) (C₁ := C₁) (C₂ := 1) (E := Ereg) (T := Tint)
    hs hσle hε hε₁ hr (by linarith : r ≤ ε)
    (by norm_num : 0 ≤ (1 : ℝ)) hE hT
  have hcoef : C₀ + C₁ + 1 ≤ Cbase * G ^ 2 := by
    have h := add_le_add (le_refl (C₀ + C₁)) hGsq
    exact h.trans_eq (by dsimp only [C₀, C₁, Cbase]; ring)
  have hBudget' :
      r ^ (2 * σ) * Ereg + r ^ ((d : ℝ) - 2 * s + 2 * σ) * Tint +
        r ^ ((d : ℝ) + 4 * s) ≤
          (C₀ + C₁ + 1) * ε ^ (-(2 * s)) *
            r ^ ((d : ℝ) + 2 * s + 2 * σ) := by
    simpa only [one_mul] using hBudget
  have hBudgetCoeff :
      r ^ (2 * σ) * Ereg + r ^ ((d : ℝ) - 2 * s + 2 * σ) * Tint +
        r ^ ((d : ℝ) + 4 * s) ≤
          Cbase * G ^ 2 * ε ^ (-(2 * s)) *
            r ^ ((d : ℝ) + 2 * s + 2 * σ) := by
    calc
      _ ≤ (C₀ + C₁ + 1) *
          (ε ^ (-(2 * s)) * r ^ ((d : ℝ) + 2 * s + 2 * σ)) := by
        simpa only [mul_assoc] using hBudget'
      _ ≤ (Cbase * G ^ 2) *
          (ε ^ (-(2 * s)) * r ^ ((d : ℝ) + 2 * s + 2 * σ)) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = Cbase * G ^ 2 * ε ^ (-(2 * s)) *
            r ^ ((d : ℝ) + 2 * s + 2 * σ) := by ring
  exact hBudgetCoeff

private theorem hopf_freezing_restrict_growth {d : ℕ} {s t₀ ε r A R : ℝ}
    {z : Space d} (φ : SpaceTime d → ℝ) (hR : R ≤ ε / 2)
    (hI : backwardInterval s t₀ (4 * r) ⊆ backwardInterval s t₀ (ε / 2))
    (hgrowth : ∀ᵐ q ∂volume.restrict (centeredCylinder s univ t₀ z (ε / 2)),
      |φ q| ≤ A * ε ^ (-s) * ‖q.2 - z‖ ^ s) :
    ∀ᵐ q ∂volume.restrict (backwardInterval s t₀ (4 * r) ×ˢ ball z R),
      |φ q| ≤ A * ε ^ (-s) * ‖q.2 - z‖ ^ s := by
  apply ae_restrict_of_ae_restrict_of_subset _ hgrowth
  intro q hq
  exact ⟨hI hq.1, mem_univ _, ball_subset_ball hR hq.2⟩

/-- A barrier with its actual order-`s` boundary growth has the sharp
small-radius frozen correction. The regional energy is estimated at `4*r`,
the ordinary tail at `2*r`, and the centered modified tail on the literal
unit ball at `r`. -/
theorem hopf_small_scale_freezing_correction_exists
    {d : ℕ} (hd : 0 < d) {s σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (z : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        z ∈ ball (0 : Space d) (1 / 2) →
      ∀ (ε r A : ℝ), 0 < ε → ε ≤ 1 → 0 < r → r ≤ ε / 8 → 0 ≤ A →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (φ : SpaceTime d → ℝ),
        IsWeakSolution s K (backwardInterval s t₀ ε)
          (Ω ∩ ball z ε) φ 0 →
        φ =ᵐ[volume.restrict
          (backwardInterval s t₀ ε ×ˢ (ball z ε \ Ω))] 0 →
        (∀ᵐ q ∂volume.restrict
          (backwardInterval s t₀ ε ×ˢ (Set.univ : Set (Space d))), |φ q| ≤ 1) →
        (∀ᵐ q ∂volume.restrict
          (centeredCylinder s univ t₀ z (ε / 2)),
            |φ q| ≤ A * ε ^ (-s) * ‖q.2 - z‖ ^ s) →
      ∃ w : SpaceTime d → ℝ,
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω ∩ ball z r)),
        IsWeakSolution s (frozenKernel K t₀ z) (backwardInterval s t₀ r)
          (Ω ∩ ball z r) (fun q => φ q - w q) 0 ∧
        (∀ t x, x ∉ Ω ∩ ball z r → w (t, x) = 0) ∧
        ContinuousOn h (Icc (t₀ - r ^ (2 * s)) t₀) ∧
        h (t₀ - r ^ (2 * s)) = 0 ∧
        (∀ t, t ∈ Icc (t₀ - r ^ (2 * s)) t₀ →
          ∃ hm : MemLp (fun x => w (t, x)) 2
            (volume.restrict (Ω ∩ ball z r)),
              hm.toLp (fun x => w (t, x)) = h t) ∧
        (∫⁻ t in backwardInterval s t₀ r,
          fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        2 * traceWeightedSup (t₀ - r ^ (2 * s)) t₀ (fun _ => 1) h +
          (∫⁻ t in backwardInterval s t₀ r,
            fractionalEnergy s univ univ (fun x => w (t, x))).toReal ≤
          C * (1 + A) ^ 2 * ε ^ (-(2 * s)) *
            r ^ ((d : ℝ) + 2 * s + 2 * σ) := by
  have hds0 : 0 < d := dimension_pos_of_two_mul_s_lt hs hds
  have hσ2s : σ < 2 * s := by linarith only [hs, hσs]
  have hσle : σ ≤ s := hσs.le
  have hgap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using
      (show 0 < 2 * s by positivity)
  obtain ⟨Ctail, hCtail, hTail⟩ :=
    hopf_small_scale_tail_and_centered_modified_tail_le
      hd hs hσs
  obtain ⟨Creg, hCreg, hRegional⟩ :=
    hopf_homogeneous_regional_energy_le_of_height
      hd hs hs₁ hds hlower hupper
  obtain ⟨_, _, hCentered⟩ :=
    bounded_centeredModifiedTail_time_memLp_two
      hds0 hs hσ.le hσ2s
  obtain ⟨Cfreeze, hCfreeze, hReplacement⟩ :=
    frozenReplacement_estimate_exists
      hd hs hs₁ hds hσ.le hσ2s hlower hupper
      ∞ ∞ le_top le_top hgap
  let Cbase : ℝ := Creg * (Ctail + 1) ^ 2 *
      4 ^ ((d : ℝ) + 2 * s) + Ctail ^ 2 + 1
  let C : ℝ := Cfreeze * Cbase
  have hCbase : 0 < Cbase := by dsimp [Cbase]; positivity
  have hC : 0 < C := by dsimp [C]; exact mul_pos hCfreeze hCbase
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ t₀ z ht₀ hz ε r A hε hε₁ hr hrε hA K hK hHolder φ hφ hφzero
    hφbound hφgrowth
  let G : ℝ := 1 + A
  let L : ℝ := (Ctail + 1) * G * ε ^ (-s)
  let C₀ : ℝ := Creg * (Ctail + 1) ^ 2 * 4 ^ ((d : ℝ) + 2 * s) * G ^ 2
  let C₁ : ℝ := Ctail ^ 2 * G ^ 2
  have hG : 1 ≤ G := by dsimp [G]; linarith
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hL : 0 ≤ L := by dsimp [L, G]; positivity
  let Iε := backwardInterval s t₀ ε
  let Ihalf := backwardInterval s t₀ (ε / 2)
  let I4 := backwardInterval s t₀ (4 * r)
  let I2 := backwardInterval s t₀ (2 * r)
  let Ir := backwardInterval s t₀ r
  let Dε := Ω ∩ ball z ε
  let D4 := Ω ∩ ball z (4 * r)
  let Dr := Ω ∩ ball z r
  have h4ε : 4 * r ≤ ε := by linarith
  have h4half : 4 * r ≤ ε / 2 := by linarith
  have hI {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
      backwardInterval s t₀ a ⊆ backwardInterval s t₀ b :=
    backwardInterval_subset (sub_le_sub_left (radius_two_mul_s_mono hs ha hab) _) le_rfl
  have hI4ε : I4 ⊆ Iε := hI (by positivity) h4ε
  have hIrI4 : Ir ⊆ I4 := hI hr (by linarith only [hr])
  have hIrI2 : Ir ⊆ I2 := hI hr (by linarith only [hr])
  have hIrε : Ir ⊆ Iε := hIrI4.trans hI4ε
  have hB4ε : ball z (4 * r) ⊆ ball z ε := ball_subset_ball h4ε
  have hD4ε : D4 ⊆ Dε := inter_subset_inter_right _ hB4ε
  have hB4Open : IsOpen D4 := hΩ.inter isOpen_ball
  have hI4half : I4 ⊆ Ihalf := hI (by positivity) h4half
  have hGrowth4 := hopf_freezing_restrict_growth φ h4half hI4half hφgrowth
  have hGrowthSmall := hopf_freezing_restrict_growth φ
    (show ε / 16 ≤ ε / 2 by linarith) hI4half hφgrowth
  have hφMeas : AEStronglyMeasurable φ (volume.restrict (Iε ×ˢ univ)) :=
    hφ.2.2.2.1
  have hφMeas4 : AEStronglyMeasurable φ (volume.restrict (I4 ×ˢ univ)) :=
    hφMeas.mono_measure
      (Measure.restrict_mono_set _ (prod_mono_left hI4ε))
  have hφMeasR : AEStronglyMeasurable φ (volume.restrict (Ir ×ˢ univ)) :=
    hφMeas.mono_measure
      (Measure.restrict_mono_set _ (prod_mono_left hIrε))
  have hφbound4 : ∀ᵐ q ∂volume.restrict (I4 ×ˢ univ), |φ q| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_left hI4ε) hφbound
  have hφboundR : ∀ᵐ q ∂volume.restrict (Ir ×ˢ univ), |φ q| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_left hIrε) hφbound
  have hCenteredInput := hCentered
    (t₀ - r ^ (2 * s)) t₀
    (sub_lt_self _ (Real.rpow_pos_of_pos hr _))
    (ball (0 : Space d) 1) z r 1 hr (by norm_num)
    φ hφMeasR hφboundR
  have hCenteredLp : MemLp
      (fun t => (modifiedTail s σ (ball (0 : Space d) 1) r z
        (fun q => φ q - (⨍ x in ball z r, φ (t, x) ∂volume)) t).toReal)
      (2 : ℝ≥0∞) (volume.restrict Ir) := by
    simpa only [Ir, backwardInterval] using hCenteredInput.2.2
  let Tfun : ℝ → ℝ := fun t =>
    (modifiedTail s σ (ball (0 : Space d) 1) r z
      (fun q => φ q - (⨍ x in ball z r, φ (t, x) ∂volume)) t).toReal
  let Tint : ℝ := ∫ t in Ir, Tfun t ^ 2
  obtain ⟨hTail2, hT⟩ :=
    hopf_freezing_tail_budgets hε hr hA hCtail φ hTail hIrI4 hφMeas4
      hφbound4 hGrowthSmall hCenteredLp
  have hI4halfRad : (4 * r) / 2 = 2 * r := by ring
  have hZero4 : φ =ᵐ[volume.restrict (I4 ×ˢ (ball z (4 * r) \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (prod_mono hI4ε (sdiff_subset_sdiff_left hB4ε)) hφzero
  have hWeak4 : IsWeakSolution s K I4 D4 φ 0 :=
    IsWeakSolution.restrict s K Iε I4 Dε D4 φ 0 hφ
      isOpen_Ioo hI4ε hB4Open hD4ε
  obtain ⟨hRegionalHeight, hTailNorm'⟩ :=
    hopf_freezing_regional_inputs hs hε hr hA hCtail φ hφMeas4 hGrowth4 hTail2
  have hReg := hRegional Ω hΩ t₀ z (R := 4 * r) (L := L)
    (by positivity) hL K hK φ hWeak4 hZero4 hRegionalHeight hTailNorm'
  have hRegBound :
      (∫⁻ t in I2, fractionalEnergy s (ball z (2 * r)) (ball z (2 * r))
        (fun x => φ (t, x))) ≤
        ENNReal.ofReal (Creg * L ^ 2 * (4 * r) ^ ((d : ℝ) + 2 * s)) := by
    simpa only [I2, hI4halfRad] using hReg
  have hRegIrBound :
      (∫⁻ t in Ir, fractionalEnergy s (ball z (2 * r)) (ball z (2 * r))
        (fun x => φ (t, x))) ≤
        ENNReal.ofReal (Creg * L ^ 2 * (4 * r) ^ ((d : ℝ) + 2 * s)) := by
    exact (lintegral_mono_set (μ := (volume : Measure ℝ)) hIrI2).trans hRegBound
  let Ereg : ℝ := (∫⁻ t in Ir,
    fractionalEnergy s (ball z (2 * r)) (ball z (2 * r))
      (fun x => φ (t, x))).toReal
  have hBudgetCoeff :=
    hopf_freezing_scalar_budget d hs hσle hε hε₁ hr hrε hA hCreg hCtail hRegIrBound hT
  have hsource : mixedLpNorm ∞ ∞ Ir D4 (fun _ => (0 : ℝ)) < ∞ := by
    have hz : mixedLpNorm ∞ ∞ Ir D4 (fun _ => (0 : ℝ)) = 0 := by
      unfold mixedLpNorm
      simp
    rw [hz]
    exact ENNReal.zero_lt_top
  have hZeroR : φ =ᵐ[volume.restrict (Ir ×ˢ (ball z (4 * r) \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (prod_mono hIrε (sdiff_subset_sdiff_left hB4ε)) hφzero
  have hWeakR : IsWeakSolution s K Ir D4 φ 0 := by
    exact IsWeakSolution.restrict s K Iε Ir Dε D4 φ 0 hφ
      isOpen_Ioo hIrε hB4Open hD4ε
  have hBoundR : ∀ᵐ q ∂volume.restrict (Ir ×ˢ univ), |φ q| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_left hIrε) hφbound
  obtain ⟨w, vGood, uGood, h, hWeakFrozen, _hVGood, _hUGood, _hvAE,
      _huAE, hWzero, _hAdd, hContinuous, hInitial, hSections,
      _hTraceLimit, hEnergyFinite, hReplacementBound⟩ :=
    hReplacement K hK hHolder t₀ z r 1 ht₀ hz hr
      (by linarith [hrε, hε₁] : r ≤ 1 / 8) (by norm_num)
      Ω hΩ φ (fun _ => (0 : ℝ)) hWeakR hZeroR hsource hBoundR
  let E := ∫⁻ t in Ir, fractionalEnergy s univ univ (fun x => w (t, x))
  have hReplacementBound' :
      2 * traceWeightedSup (t₀ - r ^ (2 * s)) t₀ (fun _ => 1) h + E.toReal ≤
        Cfreeze * (r ^ (2 * σ) * Ereg +
          r ^ ((d : ℝ) - 2 * s + 2 * σ) * Tint + r ^ ((d : ℝ) + 4 * s)) := by
    have hFzero : mixedLpNorm ∞ ∞ (Ioo (t₀ - r ^ (2 * s)) t₀) (Ω ∩ ball z r)
        (fun _ => (0 : ℝ)) = 0 := by
      unfold mixedLpNorm
      simp
    rw [hFzero, ENNReal.toReal_zero] at hReplacementBound
    simpa only [E, Ereg, Tint, Tfun, Ir, backwardInterval, one_pow, mul_one,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero] using hReplacementBound
  refine ⟨w, h, hWeakFrozen, hWzero, hContinuous, hInitial, hSections,
    hEnergyFinite, ?_⟩
  calc
    _ ≤ Cfreeze * (r ^ (2 * σ) * Ereg +
        r ^ ((d : ℝ) - 2 * s + 2 * σ) * Tint + r ^ ((d : ℝ) + 4 * s)) :=
      hReplacementBound'
    _ ≤ Cfreeze * (Cbase * G ^ 2 * ε ^ (-(2 * s)) *
          r ^ ((d : ℝ) + 2 * s + 2 * σ)) :=
      mul_le_mul_of_nonneg_left hBudgetCoeff hCfreeze.le
    _ = C * (1 + A) ^ 2 * ε ^ (-(2 * s)) *
          r ^ ((d : ℝ) + 2 * s + 2 * σ) := by
      dsimp [C, G]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
