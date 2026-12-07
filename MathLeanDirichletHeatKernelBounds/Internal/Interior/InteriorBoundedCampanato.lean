/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorCenteredContraction
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.ModifiedTailTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! Interior Campanato decay for the buffered bounded-data problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private theorem tail_at_center_le_fixed_height_and_tail
    {d : ℕ} (hd : 0 < d) {s b M T : ℝ} (hs : 0 < s) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hHeight : ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M)
    (hTail : ∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal T) :
    let j := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
    let p := (d : ℝ) + 2 * s
    ∀ᵐ t ∂volume.restrict I, tail s b x₀ u t ≤ ENNReal.ofReal (M * j + (2 : ℝ) ^ p * T) := by
  intro j p
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  have hp : 0 ≤ (2 : ℝ) ^ p := by positivity
  have hMtail := modifiedTailTimeNorm_top_le_of_local_height hd (show (0 : ℝ) < 2 * s by positivity)
    hb hM I (ball 0 1) measurableSet_ball x₀ u hu hHeight
  have hMod := (modifiedTailTimeNorm_top_le_iff_ae s 0 b I (ball 0 1) x₀ u hu _).1 hMtail
  filter_upwards [hMod, hTail] with t hM' hT'
  have h := tail_le_modifiedTail_add_origin_tail hs (by norm_num : (0 : ℝ) ≤ 0) x₀ hx₀ hb u t
  have hCoeff : ENNReal.ofReal (b ^ (2 * s) * (2 : ℝ) ^ p) ≤ ENNReal.ofReal ((2 : ℝ) ^ p) :=
    ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hp (Real.rpow_le_one hb.le hb₁ (by positivity)))
  have hM'' : modifiedTail s 0 (ball 0 1) b x₀ u t ≤ ENNReal.ofReal (M * j) := by
    simpa only [sub_zero] using hM'
  refine h.trans ((add_le_add hM'' (mul_le_mul' hCoeff hT')).trans_eq ?_)
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_add (mul_nonneg hM hj) (mul_nonneg hp hT)]

private theorem interiorCampanato_fit {d : ℕ} {s R₀ ρ t₀ : ℝ} {x₀ : Space d}
    (hs : 0 ≤ 2 * s) (hR₀s : R₀ ^ (2 * s) ≤ 1 / 2) (hR₀₁ : R₀ ≤ 1 / 2)
    (ht₀ : t₀ ∈ Ioo (-1 / 4 : ℝ) 0) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
    backwardInterval s t₀ ρ ⊆ Ioo (-1 : ℝ) 0 ∧ ball x₀ ρ ⊆ ball 0 1 := by
  have hpow := (Real.rpow_le_rpow hρ.le hρR hs).trans hR₀s
  refine ⟨Ioo_subset_Ioo (by linarith only [ht₀.1, hpow]) ht₀.2.le, ?_⟩
  have hx : ‖x₀‖ < (1 / 2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx₀
  apply ball_subset_of_center_distance
  simp only [sub_zero]
  linarith only [hx, hρR, hR₀₁]

private theorem interiorCampanato_mass {d : ℕ} (hd : 0 < d) (s t : ℝ)
    (x : Space d) {R M : ℝ} (hR : 0 < R) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (backwardInterval s t R ×ˢ ball x R)))
    (hM : ∀ᵐ z ∂volume.restrict (backwardInterval s t R ×ˢ ball x R), |u z| ≤ M) :
    eLpNorm u 1 (volume.restrict (backwardInterval s t R ×ˢ ball x R)) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) *
        ((volume : Measure (Space d)).real (ball 0 1) * M)) := by
  have h := eLpNorm_le_of_ae_bound (p := (1 : ℝ≥0∞)) (C := M) hu
    (by simpa only [Real.norm_eq_abs] using hM)
  rw [ENNReal.toReal_one, inv_one, ENNReal.rpow_one, Measure.restrict_apply_univ,
    interior_cylinder_volume_eq hd s t x hR, ← ENNReal.ofReal_mul (by positivity), mul_assoc] at h
  exact h

/-- This buffered form of the interior estimate uses bounded original data
on the unit cylinder and its true tail. The decay exponent includes the
forcing endpoint, and the oscillation uses the actual cylinder average. -/
theorem publicWeak_bounded_interior_campanato_exists
    {d : ℕ} {s σ lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ R₀ ^ (2 * s) ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
        let I := Ioo (-1 : ℝ) 0
        let B := ball (0 : Space d) 1
        let F := mixedLpNorm q r I B f
        IsWeakSolution s K I B u f →
        F < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ B), |u z| ≤ M) →
        (∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal T) →
        ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 / 4 : ℝ) 0 →
          x₀ ∈ ball (0 : Space d) (1 / 2) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
          cylinderMeanOscillation s univ t₀ x₀ ρ u ≤ C * (M + T + F.toReal) * ρ ^ γ := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  have hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hγ, hγF]
  obtain ⟨κ, R₀, C₀, hκ, hκ₁, hR₀, hR₀₁, hR₀s, hC₀, hStep⟩ :=
    publicWeak_interior_centered_contraction_exists (d := d) hs hs₁ hds hσ hσs hlower hupper
      hγ hγmax hq hr hgap
  let p : ℝ := (d : ℝ) + 2 * s
  let β := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let j := (d : ℝ) * V / (2 * s)
  let L := 1 + V + j + (2 : ℝ) ^ p
  let D := L * R₀ ^ (-γ) + 2 * C₀ / κ ^ γ
  let C := 4 * D / (V * κ ^ (p + γ))
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hj : 0 ≤ j := by dsimp only [j]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hD₀ : L ≤ D * R₀ ^ γ := by
    have hI : R₀ ^ (-γ) * R₀ ^ γ = 1 := by
      rw [← Real.rpow_add hR₀, neg_add_cancel, Real.rpow_zero]
    dsimp only [D]
    rw [add_mul, mul_assoc L, hI, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have hDC : C₀ ≤ D * κ ^ γ / 2 := by
    have hκp : 0 < κ ^ γ := by positivity
    dsimp only [D]
    rw [add_mul, div_mul_cancel₀ _ hκp.ne', add_div]
    have h0 : 0 ≤ L * R₀ ^ (-γ) * κ ^ γ / 2 := by positivity
    linarith only [h0]
  refine ⟨R₀, C, hR₀, hR₀₁, hR₀s, hC, ?_⟩
  intro K hK hKH u f M T hM hT I B F hu hF hHeight hTail t₀ x₀ ht₀ hx₀
  let G := M + T + F.toReal
  let R (n : ℕ) := κ ^ n * R₀
  let J (ρ : ℝ) := backwardInterval s t₀ ρ
  let Q (ρ : ℝ) := J ρ ×ˢ ball x₀ ρ
  let E (ρ : ℝ) := D * ρ ^ γ * G
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have ht₀' : t₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [ht₀.1], ht₀.2⟩
  have hFit {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R₀) : J ρ ⊆ I ∧ ball x₀ ρ ⊆ B :=
    interiorCampanato_fit hTwoS.le hR₀s hR₀₁ ht₀ hx₀ hρ hρR
  have hRpos (n : ℕ) : 0 < R n := mul_pos (pow_pos hκ _) hR₀
  have hRle (n : ℕ) : R n ≤ R₀ := mul_le_of_le_one_left hR₀.le (pow_le_one₀ hκ.le hκ₁.le)
  have hJ0 : J R₀ ⊆ I := (hFit hR₀ le_rfl).1
  have hB0 : ball x₀ R₀ ⊆ B := (hFit hR₀ le_rfl).2
  have hU0 := hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hJ0))
  have hUQ0 := hU0.mono_measure (Measure.restrict_mono_set _
    (prod_mono_right (subset_univ (ball x₀ R₀))))
  have hM0 : eLpNorm u 1 (volume.restrict (Q R₀)) ≤ ENNReal.ofReal (R₀ ^ p * (V * M)) :=
    interiorCampanato_mass hd s t₀ x₀ hR₀ hUQ0
      (ae_restrict_of_ae_restrict_of_subset (prod_mono hJ0 hB0) hHeight)
  have hI0 : IntegrableOn u (Q R₀) volume :=
    memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num)).2
      (hM0.trans_lt ENNReal.ofReal_lt_top))
  have hTail0 := tail_at_center_le_fixed_height_and_tail hd hs
    (show 0 < R₀ / 128 by positivity) (show R₀ / 128 ≤ 1 by linarith only [hR₀₁])
    hM hT x₀ hx₀ (J R₀) u hU0
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_left hJ0) hHeight)
    (ae_restrict_of_ae_restrict_of_subset hJ0 hTail)
  have hE0 : L * G ≤ E R₀ := mul_le_mul_of_nonneg_right hD₀ hG
  have hMeg (n : ℕ) : ∃ a : ℝ,
      eLpNorm (fun z => u z - a) 1 (volume.restrict (Q (R n))) ≤
        ENNReal.ofReal (R n ^ p * E (R n)) ∧
      ∀ᵐ t ∂volume.restrict (J (R n)),
        tail s (R n / 128) x₀ (fun z => u z - a) t ≤ ENNReal.ofReal (E (R n)) := by
    induction n with
    | zero =>
      have hRzero : R 0 = R₀ := by simp [R]
      rw [hRzero]
      refine ⟨0, ?_, ?_⟩
      · simp only [sub_zero]
        have hCost : V * M ≤ L * G := by
          have hVG : V * M ≤ V * G := by
            apply mul_le_mul_of_nonneg_left _ hV.le
            dsimp only [G]
            linarith only [hT, (ENNReal.toReal_nonneg (a := F))]
          have hVL : V ≤ L := by
            dsimp only [L]
            linarith only [hj, (show 0 ≤ (2 : ℝ) ^ p by positivity)]
          exact hVG.trans (mul_le_mul_of_nonneg_right hVL hG)
        exact hM0.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (hCost.trans hE0) (by positivity)))
      · simp only [sub_zero]
        have hCost : M * j + (2 : ℝ) ^ p * T ≤ L * G := by
          have hMG : M ≤ G := by
            dsimp only [G]; linarith only [hT, (ENNReal.toReal_nonneg (a := F))]
          have hTG : T ≤ G := by
            dsimp only [G]; linarith only [hM, (ENNReal.toReal_nonneg (a := F))]
          dsimp only [L]
          linarith only [mul_le_mul_of_nonneg_right hMG hj,
            mul_le_mul_of_nonneg_right hTG (show 0 ≤ (2 : ℝ) ^ p by positivity),
            hG, mul_nonneg hV.le hG]
        exact hTail0.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal (hCost.trans hE0))
    | succ n ih =>
      obtain ⟨a, hMass, hSmall⟩ := ih
      let ρ := R n
      have hρ := hRpos n
      have hρR := hRle n
      obtain ⟨hJρ, hBρ⟩ := hFit hρ hρR
      have hWeak := IsWeakSolution.restrict s K I (J ρ) B (ball x₀ ρ) u f hu
        isOpen_Ioo hJρ isOpen_ball hBρ
      let Fρ := mixedLpNorm q r (J ρ) (ball x₀ ρ) f
      have hFρ : Fρ ≤ F := frozen_mixed_source_norm_mono q r hJρ hBρ hu.2.2.2.2.1
      obtain ⟨a', hM', hT'⟩ := hStep K hK hKH t₀ x₀ ht₀' hx₀ ρ hρ hρR
        u f a M T (E ρ) hM hT (by dsimp only [E]; positivity)
        hWeak (hFρ.trans_lt hF)
        (ae_restrict_of_ae_restrict_of_subset (prod_mono_left hJρ) hHeight)
        (ae_restrict_of_ae_restrict_of_subset hJρ hTail) hMass hSmall
      have hRnext : R (n + 1) = κ * ρ := by dsimp only [ρ, R]; rw [pow_succ]; ring
      have hβρ : ρ ^ β ≤ ρ ^ γ := Real.rpow_le_rpow_of_exponent_ge hρ
        (hρR.trans (hR₀₁.trans (by norm_num))) hγF
      have hCost : κ ^ γ / 2 * E ρ + C₀ * ρ ^ β * (M + T + Fρ.toReal) ≤ E (κ * ρ) := by
        have hData : M + T + Fρ.toReal ≤ G :=
          add_le_add le_rfl (ENNReal.toReal_mono hF.ne hFρ)
        have hForce := mul_le_mul hβρ hData (by positivity : 0 ≤ M + T + Fρ.toReal) (by positivity)
        have hCC := mul_le_mul_of_nonneg_right hDC (show 0 ≤ ρ ^ γ * G by positivity)
        have hFF := mul_le_mul_of_nonneg_left hForce hC₀.le
        dsimp only [E]
        rw [Real.mul_rpow hκ.le hρ.le]
        linarith only [hCC, hFF]
      rw [hRnext]
      exact ⟨a', hM'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hCost
        (by positivity))),
        hT'.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hCost)⟩
  have hCenter (ρ : ℝ) : centeredCylinder s (univ : Set (Space d)) t₀ x₀ ρ = Q ρ := by
    simp only [centeredCylinder, univ_inter, Q, J]
  have hLower (ρ : ℝ) (hρ : 0 < ρ) (_hρR : ρ ≤ R₀) :
      V * ρ ^ p ≤ (volume : Measure (SpaceTime d)).real (centeredCylinder s univ t₀ x₀ ρ) := by
    rw [hCenter, measureReal_def, interior_cylinder_volume_eq hd s t₀ x₀ hρ,
      ENNReal.toReal_ofReal (by positivity)]
    change V * ρ ^ p ≤ ρ ^ p * V
    rw [mul_comm V]
  have hOsc (n : ℕ) :
      (∫ z in centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R n),
          |u z - cylinderAverage s univ t₀ x₀ (R n) u|) ≤ (2 * D * G) * R n ^ (p + γ) := by
    obtain ⟨a, hMass, _⟩ := hMeg n
    let μ := (volume : Measure (SpaceTime d)).restrict (Q (R n))
    have hVol : volume (Q (R n)) ≠ ∞ := by
      rw [show Q (R n) = backwardInterval s t₀ (R n) ×ˢ ball x₀ (R n) from rfl,
        interior_cylinder_volume_eq hd s t₀ x₀ (hRpos n)]
      exact ENNReal.ofReal_ne_top
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hVol
    have huρ : Integrable u μ := by
      have hSub := centeredCylinder_mono (D := (univ : Set (Space d))) (t₀ := t₀) (x₀ := x₀)
        hs (hRpos n) (hRle n)
      rw [hCenter, hCenter] at hSub
      exact hI0.mono_set hSub
    have hUM : AEStronglyMeasurable (fun z => u z - a) μ :=
      huρ.aestronglyMeasurable.sub aestronglyMeasurable_const
    have hInt : (∫ z, |u z - a| ∂μ) ≤ R n ^ p * E (R n) := by
      have hEq : (∫ z, |u z - a| ∂μ) = (eLpNorm (fun z => u z - a) 1 μ).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hUM]
        simp only [Real.eNorm_eq_ofReal_abs]
        exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
          (by simpa only [Real.norm_eq_abs] using hUM.norm)
      rw [hEq]
      have hNE : 0 ≤ R n ^ p * E (R n) := by dsimp only [E]; positivity
      simpa only [ENNReal.toReal_ofReal hNE] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hMass
    unfold cylinderAverage
    rw [hCenter]
    refine (integral_abs_sub_average_le_twice_abs_sub_const μ u huρ a).trans ?_
    refine (mul_le_mul_of_nonneg_left hInt (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
    rw [Real.rpow_add (hRpos n) p γ]
    dsimp only [E]
    ring
  have hBound := cylinderMeanOscillation_geometric_bound hd hs hκ hκ₁ hR₀ hV
    (show 0 ≤ 2 * D * G by positivity) hγ.le univ t₀ x₀ u (by rwa [hCenter]) hLower hOsc
  intro ρ hρ hρR
  refine (hBound ρ hρ hρR).trans_eq ?_
  dsimp only [C]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
