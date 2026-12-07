/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyScalarBudget
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyComparisonMass

/-! The original weighted mass and the unweighted masses needed on the annuli. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The same frozen replacement controls the original weighted mass and
all the unweighted sections needed for the modified-tail annuli. Here
`R` is the correction radius and the original equation is on `8R`. -/
theorem frozen_morrey_small_cylinder_masses_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 ≤ σ) (hσs : σ < 2 * s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
        let J := backwardInterval s t₀ (8 * R)
        let P := ball x₀ (8 * R)
        let E := Ω ∩ P
        let S := tailTimeNorm ∞ J s 1 (0 : Space d) u
        let F := (mixedLpNorm q r J E f).toReal
        let p := (d : ℝ) + 2 * s
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let γ := (d : ℝ) + 3 * s - k
        let L := max R (boundaryDistance Ω x₀)
        let L₈ := max (8 * R) (boundaryDistance Ω x₀)
        let Φ := (∫ z in J ×ˢ E, |u z| / boundaryDistance Ω z.2 ^ s) +
          (8 * R) ^ p * L₈ ^ (-s) * T
        let G := (8 * R) ^ γ * (M + S.toReal + F)
        IsWeakSolution s K J E u f →
        u =ᵐ[volume.restrict (J ×ˢ (P \ Ω))] 0 →
        mixedLpNorm q r J E f < ∞ →
        (∀ᵐ z ∂volume.restrict (J ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        (∀ᵐ t ∂volume.restrict J,
          modifiedTail s σ (ball 0 1) (R / 16) x₀ u t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
          let I := backwardInterval s t₀ ρ
          let B := ball x₀ ρ
          let D := Ω ∩ B
          let Lρ := max ρ (boundaryDistance Ω x₀)
          let e := (ρ / (8 * R)) ^ (p - ε) * (Φ + G)
          let g := (8 * R) ^ σ * Φ + G
          (∫ z in I ×ˢ D, |u z| / boundaryDistance Ω z.2 ^ s) ≤ C * (e + g) ∧
          ∀ᵐ t ∂volume.restrict I, (∫⁻ x in B, ENNReal.ofReal |u (t, x)|) ≤
            ENNReal.ofReal (C * (Lρ ^ s * ρ ^ (-2 * s) * e + L ^ s * R ^ (-2 * s) * g)) := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hLocal⟩ := frozen_morrey_local_bounds_exists
    hd hs hs₁ hds hα hσ hσs hε hεs hlambda hLambda hq hr hgap hΩ hΩc
  let p := (d : ℝ) + 2 * s
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hk : 0 ≤ k := by
    dsimp only [k, invExponent]
    positivity
  have hγ : 0 < (d : ℝ) + 3 * s - k := by
    dsimp only [k]
    linarith only [hgap, hs, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d]
  obtain ⟨C₁, hC₁, hBudget⟩ := frozen_morrey_scalar_budgets_exists d hs hσ hk hC₀ hV
  let Cₛ := C₀ * (8 : ℝ) ^ (p - ε) * C₁
  have hCₛ : 0 < Cₛ := mul_pos (mul_pos hC₀ (Real.rpow_pos_of_pos (by norm_num) _)) hC₁
  let C := max (max Cₛ C₁) (max ((2 : ℝ) ^ s * Cₛ) (V ^ (1 / 2 : ℝ) * C₁))
  have hC₀' : Cₛ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁' : C₁ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₂' : (2 : ℝ) ^ s * Cₛ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₃' : V ^ (1 / 2 : ℝ) * C₁ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, min R₀ 1, hCₛ.trans_le hC₀', lt_min hR₀ one_pos, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ R hR hRsmall u f M T hM hT
    J P E S F p' k' γ L L₈ Φ G hWeak hZero hSource hHeight hS hTail
  let I₀ := backwardInterval s t₀ R
  let B₀ := ball x₀ R
  let D₀ := Ω ∩ B₀
  let Q₀ := Ioc (t₀ - (R / 16) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball x₀ (R / 16))
  obtain ⟨w, v, hv, _, hwM, hN, hUInt, hWInt, hCorrection, hSections⟩ :=
    hLocal K hK hHolder t₀ x₀ ht₀ hx₀ R hR (hRsmall.trans (min_le_left _ _))
      u f M T hM hT hWeak hZero hSource hHeight hS hTail
  let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc (t₀ - R ^ (2 * s)) t₀),
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict B₀)
  let W := ∫ z in I₀ ×ˢ D₀, |w z| / boundaryDistance Ω z.2 ^ s
  let A := ∫ z in J ×ˢ E, |u z| / boundaryDistance Ω z.2 ^ s
  let Z := L ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * N.toReal
  let T₁ := (8 : ℝ) ^ (2 * s - σ) * T +
    ((R / 2) ^ (2 * s) * (2 : ℝ) ^ p) * S.toReal +
    (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * N.toReal
  have hA : 0 ≤ A := integral_nonneg fun z => div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hW : 0 ≤ W := integral_nonneg fun z => div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hΦ : 0 ≤ Φ := by change 0 ≤ A + (8 * R) ^ p * L₈ ^ (-s) * T; positivity
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  obtain ⟨hCorr, hSec⟩ := hBudget R (boundaryDistance Ω x₀) A W N.toReal M T S.toReal F hR
    (hRsmall.trans (min_le_right _ _)) (boundaryDistance_nonneg _ _) hA hW
    ENNReal.toReal_nonneg hM hT ENNReal.toReal_nonneg ENNReal.toReal_nonneg hCorrection
  have hRP : R ≤ 8 * R := by linarith
  have hEP : R ^ γ * (M + S.toReal + F) ≤ G :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hRP hγ.le) (by positivity)
  have hCorr' : W + Z ≤ C₁ * ((8 * R) ^ σ * Φ + G) := hCorr.trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR.le hRP hσ) hΦ) hEP) hC₁.le)
  have hSec' : A + W + L ^ (-s) * R ^ p * T₁ ≤ C₁ * (Φ + G) := hSec.trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hEP) hC₁.le)
  intro ρ hρ hρ₁ I B D Lρ e g
  have hρR : ρ ≤ R := by linarith
  have hI (b : ℝ) (hb : ρ ≤ b) : I ⊆ backwardInterval s t₀ b := by
    apply backwardInterval_subset _ le_rfl
    exact sub_le_sub_left (Real.rpow_le_rpow hρ.le hb (by positivity)) _
  have hJ := hI (8 * R) (hρR.trans hRP)
  have hI₀ := hI R hρR
  have hB₀ : B ⊆ B₀ := ball_subset_ball hρR
  have hP : B ⊆ P := ball_subset_ball (hρR.trans hRP)
  have hSmall₀ : I ×ˢ D ⊆ I₀ ×ˢ D₀ := prod_mono hI₀ (inter_subset_inter_right _ hB₀)
  have hSmall : I ×ˢ D ⊆ J ×ˢ E := prod_mono hJ (inter_subset_inter_right _ hP)
  have hQ : I ×ˢ D ⊆ Q₀ := by
    apply Set.prod_mono (β := Space d) ?_
      (inter_subset_inter_right _ (ball_subset_ball hρ₁))
    exact (hI (R / 16) hρ₁).trans Ioo_subset_Ioc_self
  have hEq : (fun z => u z - w z) =ᵐ[volume.restrict (I ×ˢ D)] v :=
    ae_restrict_of_ae_restrict_of_subset hQ hv.2
  have huM := hWeak.2.2.2.1.mono_measure
    (Measure.restrict_mono_set _ (prod_mono hJ (subset_univ D)))
  have hwM' := hwM.mono_measure
    (Measure.restrict_mono_set _ (prod_mono hI₀ (subset_univ D)))
  have hRatio : ρ / R = 8 * (ρ / (8 * R)) := by field_simp [hR.ne']
  let H := Cₛ * ρ ^ (-2 * s) * e
  have hE : 0 ≤ e := by dsimp only [e]; positivity
  have hg : 0 ≤ g := by dsimp only [g]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hSection : ∀ t ∈ I, IntegrableOn
      (fun x => |v (t, x)| / boundaryDistance Ω x ^ s) D volume ∧
      (∫ x in D, |v (t, x)| / boundaryDistance Ω x ^ s) ≤ H := by
    intro t ht
    obtain ⟨hi, he⟩ := hSections ρ hρ hρ₁ t (Ioo_subset_Ioc_self ht)
    refine ⟨hi, he.trans ?_⟩
    change C₀ * ρ ^ (-2 * s) * (ρ / R) ^ (p - ε) * (A + W + L ^ (-s) * R ^ p * T₁) ≤ H
    refine (mul_le_mul_of_nonneg_left hSec' (by positivity)).trans_eq ?_
    rw [hRatio, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (by positivity)]
    dsimp only [H, Cₛ, e]
    ring
  constructor
  · have h := depthWeighted_mass_le_comparison_sections (s := s) hρ Ω x₀ u v w
      (hUInt.mono_set hSmall) (hWInt.mono_set hSmall₀) huM hwM' hEq
      (fun t ht => (hSection t ht).2)
    have hMass : (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) ≤ W := by
      apply setIntegral_mono_set hWInt _ (Eventually.of_forall fun _ hz => hSmall₀ hz)
      exact Eventually.of_forall fun z => div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
    refine h.trans ((add_le_add le_rfl (hMass.trans ((le_add_of_nonneg_right hZ).trans
      hCorr'))).trans ?_)
    change ρ ^ (2 * s) * H + C₁ * g ≤ C * (e + g)
    have heq : ρ ^ (2 * s) * H = Cₛ * e := by
      dsimp only [H]
      rw [show ρ ^ (2 * s) * (Cₛ * ρ ^ (-2 * s) * e) =
        Cₛ * (ρ ^ (2 * s) * ρ ^ (-2 * s)) * e by ring, ← Real.rpow_add hρ,
        show 2 * s + -2 * s = 0 by ring, Real.rpow_zero, mul_one]
    rw [heq, show C * (e + g) = C * e + C * g from mul_add ..]
    exact add_le_add (mul_le_mul_of_nonneg_right hC₀' hE) (mul_le_mul_of_nonneg_right hC₁' hg)
  · have hn : ∀ᵐ t ∂volume.restrict I,
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict B₀) ≤ ENNReal.ofReal N.toReal := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)] with t ht
      rw [ENNReal.ofReal_toReal hN.ne]
      exact le_iSup_of_le t (le_iSup_of_le (Ioo_subset_Ioc_self (hI₀ ht)) le_rfl)
    have he := original_ball_abs_mass_le_comparison_section hd hs hρ hR hρR ENNReal.toReal_nonneg
      hH I measurableSet_Ioo Ω hΩ.1 hΩc x₀ u v w
      (ae_restrict_of_ae_restrict_of_subset (prod_mono hJ (sdiff_subset_sdiff_left hP)) hZero)
      hEq hSection hn
    filter_upwards [he] with t ht
    refine ht.trans (ENNReal.ofReal_le_ofReal ?_)
    change (2 : ℝ) ^ s * Lρ ^ s * H + V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * N.toReal ≤ _
    have hL : 0 < L := hR.trans_le (le_max_left _ _)
    have hZscale : L ^ s * R ^ (-2 * s) * Z = R ^ ((d : ℝ) / 2) * N.toReal := by
      dsimp only [Z]
      rw [show L ^ s * R ^ (-2 * s) * (L ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * N.toReal) =
        (L ^ s * L ^ (-s)) * (R ^ (-2 * s) * R ^ (2 * s + (d : ℝ) / 2)) * N.toReal by ring,
        ← Real.rpow_add hL, ← Real.rpow_add hR, add_neg_cancel, Real.rpow_zero, one_mul,
        show -2 * s + (2 * s + (d : ℝ) / 2) = (d : ℝ) / 2 by ring]
    have hZ' : Z ≤ C₁ * g := (le_add_of_nonneg_left hW).trans hCorr'
    have hV' : V ^ (1 / 2 : ℝ) * Z ≤ C * g :=
      (mul_le_mul_of_nonneg_left hZ' (by positivity)).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hC₃' hg)
    rw [mul_assoc (V ^ (1 / 2 : ℝ)) (R ^ ((d : ℝ) / 2)) N.toReal, ← hZscale,
      show C * (Lρ ^ s * ρ ^ (-2 * s) * e + L ^ s * R ^ (-2 * s) * g) =
        C * (Lρ ^ s * ρ ^ (-2 * s) * e) + C * (L ^ s * R ^ (-2 * s) * g) from mul_add ..]
    refine add_le_add ?_ ?_
    · rw [show (2 : ℝ) ^ s * Lρ ^ s * H =
        ((2 : ℝ) ^ s * Cₛ) * (Lρ ^ s * ρ ^ (-2 * s) * e) by dsimp only [H]; ring]
      exact mul_le_mul_of_nonneg_right hC₂' (by positivity)
    · rw [show V ^ (1 / 2 : ℝ) * (L ^ s * R ^ (-2 * s) * Z) =
        (L ^ s * R ^ (-2 * s)) * (V ^ (1 / 2 : ℝ) * Z) by ring,
      show C * (L ^ s * R ^ (-2 * s) * g) = (L ^ s * R ^ (-2 * s)) * (C * g) by ring]
      exact mul_le_mul_of_nonneg_left hV' (by positivity)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
