/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.LongJumpForm

/-! A separated gain bound for the bilinear form difference in Meyer's
comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Variational

/-- The long-jump real kernel is uniformly bounded at the cutoff scale. -/
theorem longJumpRealKernel_le_distance_cutoff
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d} (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (x y : Space d) :
    longJumpRealKernel K ρ t x y ≤ upper / ρ ^ ((d : ℝ) + 2 * s) := by
  have hUpper : 0 ≤ upper := hlower.le.trans hupper
  unfold longJumpRealKernel
  split_ifs with h
  · have hxy : x ≠ y := by
      intro hEq
      subst y
      simp only [sub_self, norm_zero, not_lt.mpr hρ.le] at h
    have hKUpper : (K t x y).toReal ≤ upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
      rw [← realKernel_eq_offDiagonal t hxy]
      exact (realKernel_bounds hK hlower hupper t hxy).2
    exact hKUpper.trans (div_le_div_of_nonneg_left hUpper
      (Real.rpow_pos_of_pos hρ _)
      (Real.rpow_le_rpow hρ.le h.le (by positivity)))
  · exact div_nonneg hUpper (Real.rpow_nonneg hρ.le _)

/-- On nonnegative integrable energy sections the gain contributes at most
the product of their two masses times the cutoff-size kernel upper bound. -/
theorem jumpTruncated_sub_energyForm_le_mass_product
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1)
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) (u v : Hs d s)
    (hu : Integrable (Hs.toL2 s u : Space d → ℝ) volume)
    (hv : Integrable (Hs.toL2 s v : Space d → ℝ) volume)
    (hu0 : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ Hs.toL2 s u x)
    (hv0 : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ Hs.toL2 s v x) :
    energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s u) (Hs.toL2 s v) -
        energyForm K t (Hs.toL2 s u) (Hs.toL2 s v) ≤
      (upper / ρ ^ ((d : ℝ) + 2 * s)) *
        (∫ x : Space d, Hs.toL2 s u x) * (∫ x : Space d, Hs.toL2 s v x) := by
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  let κ : ℝ := upper / ρ ^ ((d : ℝ) + 2 * s)
  let D : Space d × Space d → ℝ := fun z =>
    g z.1 * ((f z.1 - f z.2) * longJumpRealKernel K ρ t z.1 z.2)
  let μ : Measure (Space d × Space d) := (volume : Measure (Space d)).prod volume
  have hD : Integrable D μ := by
    dsimp only [μ]
    rw [← space_pair_volume_eq_prod]
    exact longJumpMixedIntegrand_integrable hd hs hs₁ hK hlower hupper hρ t
      (Lp.memLp (Hs.toL2 s u)) (Lp.memLp (Hs.toL2 s v))
  have hLong :
      energyForm K t f g - energyForm (jumpTruncatedKernel K ρ) t f g =
        ∫ z, D z ∂μ := by
    rw [hsEnergyForm_sub_jumpTruncated_eq_longJumpPairing hd hs hs₁ hK hlower hupper hρ t u v]
    rw [integral_prod D hD]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [D]
    rw [integral_const_mul]
  have huX : ∀ᵐ z ∂μ, 0 ≤ f z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space d))) (ν :=
      (volume : Measure (Space d)))).ae hu0
  have huY : ∀ᵐ z ∂μ, 0 ≤ f z.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Space d))) (ν :=
      (volume : Measure (Space d)))).ae hu0
  have hvX : ∀ᵐ z ∂μ, 0 ≤ g z.1 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure (Space d))) (ν :=
      (volume : Measure (Space d)))).ae hv0
  have hGainInt : Integrable (fun z : Space d × Space d => κ * (g z.1 * f z.2)) μ :=
    (hv.mul_prod hu).const_mul κ
  have hInt : (∫ z, -(D z) ∂μ) ≤ ∫ z, κ * (g z.1 * f z.2) ∂μ := by
    apply integral_mono_ae hD.neg hGainInt
    filter_upwards [huX, huY, hvX] with z hu1 hu2 hv1
    let L := longJumpRealKernel K ρ t z.1 z.2
    have hL0 : 0 ≤ L := by
      dsimp only [L, longJumpRealKernel]
      split_ifs <;> positivity
    have hL := longJumpRealKernel_le_distance_cutoff hs hK hlower hupper hρ t z.1 z.2
    have hP0 : 0 ≤ g z.1 * f z.2 := mul_nonneg hv1 hu2
    have hSub : f z.2 - f z.1 ≤ f z.2 := sub_le_self _ hu1
    calc
      -(D z) = g z.1 * (f z.2 - f z.1) * L := by dsimp only [D, L]; ring
      _ ≤ g z.1 * f z.2 * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSub hv1) hL0
      _ ≤ g z.1 * f z.2 * κ := mul_le_mul_of_nonneg_left hL hP0
      _ = _ := mul_comm _ _
  rw [integral_neg, integral_const_mul, integral_prod_mul, ← hLong] at hInt
  simpa only [f, g, κ, neg_sub, mul_comm (∫ x, g x) (∫ x, f x), ← mul_assoc] using hInt

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
