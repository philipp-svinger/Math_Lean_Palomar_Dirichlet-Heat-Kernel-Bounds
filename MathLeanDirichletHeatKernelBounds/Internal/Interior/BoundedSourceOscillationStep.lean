/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BoundedSourceUnitApproximation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderErrorCenteredTail
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! One bounded-forcing Hölder step retaining the local and tail budgets. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem exists_pos_le_and_rpow_le (a b R : ℝ) (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ r ^ a ≤ b := by
  let r : ℝ := min R (b ^ a⁻¹)
  have hRoot : 0 < b ^ a⁻¹ := Real.rpow_pos_of_pos hb _
  have hr : 0 < r := lt_min hR hRoot
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  calc
    r ^ a ≤ (b ^ a⁻¹) ^ a := Real.rpow_le_rpow hr.le (min_le_right _ _) ha.le
    _ = b := by rw [← Real.rpow_mul hb.le, inv_mul_cancel₀ ha.ne', Real.rpow_one]

private theorem unit_tail_fixed_radius_bound
    {d : ℕ} {s R : ℝ} (hs : 0 < s) (hR : 0 < R) (hR₁ : R ≤ 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ (u : SpaceTime d → ℝ) (t : ℝ),
      (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 1), |u (t, y)| ≤ 1) →
      tail s 1 0 u t ≤ 1 → tail s R 0 u t ≤ ENNReal.ofReal T := by
  let V := (volume : Measure (Space d)) (ball 0 1)
  let T := 1 + R ^ (-(d : ℝ)) * V.toReal
  have hV : V < ⊤ := measure_ball_lt_top
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨T, hT, ?_⟩
  intro u t hLocal hTail
  have hNear : (∫⁻ y in ball (0 : Space d) 1, ENNReal.ofReal |u (t, y)|) ≤ V := by
    calc
      _ ≤ ∫⁻ _ in ball (0 : Space d) 1, (1 : ℝ≥0∞) :=
        lintegral_mono_ae (hLocal.mono fun y hy => by simpa using ENNReal.ofReal_le_ofReal hy)
      _ = V := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
  have hRpow : ENNReal.ofReal ((R / 1) ^ (2 * s)) ≤ 1 := by
    simpa only [div_one, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (Real.rpow_le_one hR.le hR₁ (by positivity : 0 ≤ 2 * s))
  calc
    _ ≤ _ := tail_le_radius_split_add_ball_mass s R 1 hs hR zero_lt_one hR₁ 0 u t
    _ ≤ 1 * 1 + ENNReal.ofReal (R ^ (-(d : ℝ))) * V :=
      add_le_add (mul_le_mul' hRpow hTail) (mul_le_mul' le_rfl hNear)
    _ = ENNReal.ofReal T := by
      rw [mul_one, ← ENNReal.ofReal_toReal hV.ne, ← ENNReal.ofReal_mul
        (Real.rpow_nonneg hR.le _), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one
        (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)]

/-- The normalized bounded-source problem admits a new constant on the next
cylinder, with both its height and its actual exterior tail at most `r ^ α`.
The smallness threshold, contraction radius and coefficient bound depend
only on the structural parameters and the two Hölder exponents. -/
theorem exists_bounded_source_oscillation_step
    {d : ℕ} {s lower upper α γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hαγ : α < γ) (hγmax : γ < min (2 * s) 1) :
    ∃ r E C : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ 0 < E ∧ E ≤ 1 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s (fun _ => K₀) (Ioo (-1) 0) (ball 0 2) u f →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo (-1) 0 ×ˢ ball 0 2),
          |u z| ≤ 1) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1) 0), tail s 1 0 u t ≤ 1) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo (-1) 0 ×ˢ ball 0 2),
          |f z| ≤ E) →
        ∃ c : ℝ, |c| ≤ C ∧
          (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
            (Ioo (-(r ^ (2 * s))) 0 ×ˢ ball 0 (2 * r)), |u z - c| ≤ r ^ α) ∧
          ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-(r ^ (2 * s))) 0),
            tail s r 0 (fun z => u z - c) t ≤ ENNReal.ofReal (r ^ α) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hγ : 0 < γ := hα.trans hαγ
  have hγs : γ < 2 * s := hγmax.trans_le (min_le_left _ _)
  obtain ⟨τ, R, H, C, hτ, hτ₁, hR, hR₁, hH, hC, hApprox⟩ :=
    exists_bounded_source_unit_approximation (d := d) hs hs₁ hds hlower hupper hγ hγmax
  obtain ⟨T, hT, hFixedTail⟩ := unit_tail_fixed_radius_bound (d := d) hs hR
    (hR₁.trans (by norm_num))
  obtain ⟨A, hA, hCenteredTail⟩ :=
    tail_sub_const_le_holder_error_centered_radius hd hs hγ hγs R hR
  let W : ℝ := 1 + H * ((2 : ℝ) ^ γ + 1) + A * (1 + 2 * H + T + C)
  have hW : 0 < W := by dsimp only [W]; positivity
  have hLocalCoeff : 1 + H * ((2 : ℝ) ^ γ + 1) ≤ W :=
    le_add_of_nonneg_right (by positivity)
  have hW₁ : 1 ≤ W := (le_add_of_nonneg_right (by positivity)).trans hLocalCoeff
  have hTailCoeff : A * (1 + 2 * H + T + C) ≤ W :=
    le_add_of_nonneg_left (by positivity)
  let b : ℝ := (4 * W)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have hb₁ : b ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hW₁])
  obtain ⟨r, hr, hrSmall, hrPower⟩ :=
    exists_pos_le_and_rpow_le (γ - α) (min τ b) (min (R / 2) (1 / 4))
      (sub_pos.mpr hαγ) (lt_min hτ hb) (lt_min (half_pos hR) (by norm_num))
  have hr₄ : r ≤ 1 / 4 := hrSmall.trans (min_le_right _ _)
  have hr₁ : r ≤ 1 := hr₄.trans (by norm_num)
  have h2r : 2 * r ≤ R := by linarith only [hrSmall.trans (min_le_left (R / 2) (1 / 4))]
  have hrR : r ≤ R := by linarith only [h2r, hr]
  have hTimeFit : r ^ (2 * s) ≤ τ :=
    (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by linarith only [hα, hγs])).trans
      (hrPower.trans (min_le_left _ _))
  let E : ℝ := b * r ^ α
  have hE : 0 < E := mul_pos hb (Real.rpow_pos_of_pos hr _)
  have hE₁ : E ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right hb₁ (Real.rpow_nonneg hr.le _)).trans
      (by rw [one_mul]; exact Real.rpow_le_one hr.le hr₁ hα.le)
  have hγBound : r ^ γ ≤ E := by
    calc
      _ = r ^ (γ - α) * r ^ α := by rw [← Real.rpow_add hr, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrPower.trans (min_le_right _ _))
        (Real.rpow_nonneg hr.le _)
  have h2sBound : r ^ (2 * s) ≤ E :=
    (Real.rpow_le_rpow_of_exponent_ge hr hr₁ hγs.le).trans hγBound
  have hEBudget : W * E ≤ r ^ α := by
    have hWB : W * b = 1 / 4 := by dsimp only [b]; field_simp [hW.ne']
    change W * (b * r ^ α) ≤ r ^ α
    rw [← mul_assoc, hWB]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hr.le _) (by norm_num)
  refine ⟨r, E, C, hr, hr₄, hE, hE₁, hC, ?_⟩
  intro K₀ hK hTrans u f hu huLocal huTail hf
  obtain ⟨c, hc, hNear⟩ := hApprox K₀ hK hTrans u f E hE.le hE₁ hu huLocal huTail hf
  let I := Ioo (-1 : ℝ) 0
  let J := Ioo (-(r ^ (2 * s))) 0
  let P := Ioo (-τ) 0
  have hJP : J ⊆ P := Ioo_subset_Ioo (neg_le_neg hTimeFit) le_rfl
  have hJI : J ⊆ I := hJP.trans (Ioo_subset_Ioo (by linarith only [hτ₁]) le_rfl)
  have hTime (t : ℝ) (ht : t ∈ J) : |t| ^ (γ / (2 * s)) ≤ r ^ γ := by
    have htg : |t| ≤ r ^ (2 * s) := by rw [abs_of_neg ht.2]; exact neg_le.mp ht.1.le
    calc
      _ ≤ (r ^ (2 * s)) ^ (γ / (2 * s)) :=
        Real.rpow_le_rpow (abs_nonneg _) htg (by positivity)
      _ = _ := by
        rw [← Real.rpow_mul hr.le]
        congr 1
        field_simp [hs.ne']
  refine ⟨c, hc, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hJP (ball_subset_ball h2r)) hNear,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z hz hzMem
    have hSpace : ‖z.2‖ ^ γ ≤ 2 ^ γ * r ^ γ := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      exact Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hzMem.2).le hγ.le
    calc
      |u z - c| ≤ E + H * (‖z.2‖ ^ γ + |z.1| ^ (γ / (2 * s))) := hz
      _ ≤ E + H * (2 ^ γ * E + E) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (add_le_add (hSpace.trans (mul_le_mul_of_nonneg_left hγBound (by positivity)))
            ((hTime z.1 hzMem.1).trans hγBound)) hH.le)
      _ = (1 + H * (2 ^ γ + 1)) * E := by ring
      _ ≤ W * E := mul_le_mul_of_nonneg_right hLocalCoeff hE.le
      _ ≤ r ^ α := hEBudget
  · have hMeas : ∀ᵐ t ∂volume.restrict I,
        AEStronglyMeasurable (fun y : Space d => u (t, y)) volume := by
      have h := hu.2.2.2.1
      rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at h
      exact h.prodMk_left
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hJP (ae_slices_of_ae_spacetime_restrict hNear),
      ae_restrict_of_ae_restrict_of_subset hJI (ae_slices_of_ae_spacetime_restrict huLocal),
      ae_restrict_of_ae_restrict_of_subset hJI huTail,
      ae_restrict_of_ae_restrict_of_subset hJI hMeas] with t ht hNearSlice hLoc hTail hSlice
    have hBound := hFixedTail u t
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num)) hLoc) hTail
    have hFinite : tail s R 0 u t < ⊤ := hBound.trans_lt ENNReal.ofReal_lt_top
    have hTailReal : (tail s R 0 u t).toReal ≤ T := by
      simpa only [ENNReal.toReal_ofReal hT.le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
    have hSpace : ∀ᵐ y ∂volume.restrict (ball (0 : Space d) R),
        |u (t, y) - c| ≤ (E + H * r ^ γ) + H * ‖y‖ ^ γ := by
      filter_upwards [hNearSlice] with y hy
      have hTimeTerm := mul_le_mul_of_nonneg_left (hTime t ht) hH.le
      calc
        _ ≤ E + H * (‖y‖ ^ γ + |t| ^ (γ / (2 * s))) := hy
        _ ≤ _ := by linarith only [hTimeTerm]
    have hCentered := hCenteredTail 0 (fun y => u (t, y)) c (E + H * r ^ γ) H r hSlice
      (by positivity) hH.le hr hrR (by simpa only [sub_zero] using hSpace) hFinite
    refine hCentered.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ A * (E + H * E + H * E + T * E + C * E) := by
        apply mul_le_mul_of_nonneg_left _ hA.le
        exact add_le_add (add_le_add (add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hγBound hH.le))
          (mul_le_mul_of_nonneg_left hγBound hH.le))
          (mul_le_mul hTailReal h2sBound (Real.rpow_nonneg hr.le _) hT.le))
          (mul_le_mul hc h2sBound (Real.rpow_nonneg hr.le _) hC.le)
      _ = (A * (1 + 2 * H + T + C)) * E := by ring
      _ ≤ W * E := mul_le_mul_of_nonneg_right hTailCoeff hE.le
      _ ≤ r ^ α := hEBudget

end MathLeanDirichletHeatKernelBounds.Internal.Interior
