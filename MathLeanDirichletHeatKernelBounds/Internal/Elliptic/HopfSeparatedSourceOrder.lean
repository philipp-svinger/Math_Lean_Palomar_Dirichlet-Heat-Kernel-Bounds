/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallOperator

/-! Order of the forcing supplied by separated exterior values. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter Variational

/-- On nonnegative zero-exterior tests, the source from a smooth datum is
bounded above by the source from a separated indicator dominating it. -/
theorem separated_exterior_energyForm_ge_indicator {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s ∧ s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D B : Set (Space d)) (hD : MeasurableSet D) (hB : MeasurableSet B)
    (hDb : Bornology.IsBounded D) (hBb : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (t : ℝ) (g : Space d → ℝ) (hg : MemHs s g)
    (hgLe : ∀ x, g x ≤ B.indicator (fun _ => (1 : ℝ)) x)
    (hgZero : ∀ x ∈ D, g x = 0) (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (v : Hs d s) : Space d → ℝ)) :
    energyForm K t (B.indicator (fun _ => (1 : ℝ))) (Hs.toL2 s (v : Hs d s)) ≤
      energyForm K t g (Hs.toL2 s (v : Hs d s)) := by
  let j := B.indicator (fun _ => (1 : ℝ))
  let w : Space d → ℝ := Hs.toL2 s (v : Hs d s)
  have hj0 (x : Space d) (hx : x ∈ D) : j x = 0 := by
    apply indicator_of_notMem
    intro h
    exact hδ.not_ge (by simpa only [sub_self, norm_zero] using hsep x hx x h)
  have hwMem := Hs.memHs_rep s (v : Hs d s)
  obtain ⟨hj, _, _⟩ := exteriorIndicator_energyForm_identity hd hs D B hD hB hDb hBb
    δ hδ hsep hK hlower hupper t v
  have hgw := energyIntegrand_integrable hd hK hlower hupper t g w hg hwMem
  have hw0 : ∀ᵐ x ∂volume, x ∉ D → w x = 0 := by
    apply (ae_restrict_iff' hD.compl).mp
    exact HsZero.exterior_ae_zero s D v
  have hwData : ∀ᵐ x ∂volume, 0 ≤ w x ∧ (x ∉ D → w x = 0) := hv.and hw0
  let μ : Measure (Space d) := volume
  have hPair : ∀ᵐ z ∂(μ.prod μ),
      (0 ≤ w z.1 ∧ (z.1 ∉ D → w z.1 = 0)) ∧
      (0 ≤ w z.2 ∧ (z.2 ∉ D → w z.2 = 0)) :=
    ((Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hwData).and
      ((Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hwData)
  change ∀ᵐ z ∂(volume : Measure (Space d)).prod volume, _ at hPair
  rw [← space_pair_volume_eq_prod] at hPair
  have hInt : energyIntegrand K t j w ≤ᵐ[volume] energyIntegrand K t g w := by
    filter_upwards [hPair] with z hz
    rcases z with ⟨x, y⟩
    simp only [energyIntegrand]
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · rw [hj0 x hx, hj0 y hy, hgZero x hx, hgZero y hy]
    · rw [hj0 x hx, hgZero x hx, hz.2.2 hy, sub_zero, zero_sub, zero_sub]
      exact mul_le_mul_of_nonneg_right (neg_le_neg (hgLe y)) hz.1.1
    · rw [hj0 y hy, hgZero y hy, hz.1.2 hx, sub_zero, sub_zero, zero_sub]
      exact mul_le_mul_of_nonpos_right (hgLe x) (neg_nonpos.mpr hz.2.1)
    · rw [hz.1.2 hx, hz.2.2 hy, sub_self, mul_zero, mul_zero]
  have hjw : energyForm K t j w = (1 / 2 : ℝ) * ∫ z, energyIntegrand K t j w z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hj]
    rfl
  change energyForm K t j w ≤ energyForm K t g w
  rw [hjw, energyForm_eq_productIntegral hd hK hlower hupper t g w hg hwMem]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hj hgw hInt) (by norm_num)

/-- The upper mass budget over a separated bounded set follows directly
from the pointwise kernel bound. -/
theorem separated_bounded_set_kernel_mass_le {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {D B : Set (Space d)} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (t : ℝ) {x : Space d} (hx : x ∈ D) :
    (∫ y in B, (K t x y).toReal) ≤
      upper / δ ^ ((d : ℝ) + 2 * s) * (volume B).toReal := by
  have hInt := exteriorIndicator_kernel_integrable hd hs hB hBb hδ hsep hK hlower hupper t hx
  have hdS : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have h := integral_mono_ae hInt (integrableOn_const hBb.measure_lt_top.ne
    (C := upper / δ ^ ((d : ℝ) + 2 * s))) (by
    filter_upwards [ae_restrict_mem hB] with y hy
    have hxy : x ≠ y := by
      intro h
      subst y
      exact hδ.not_ge (by simpa only [sub_self, norm_zero] using hsep x hx x hy)
    exact (kernel_toReal_bounds hK hlower hupper t hxy).2.trans
      (div_le_div_of_nonneg_left (hlower.le.trans hupper) (Real.rpow_pos_of_pos hδ _)
        (Real.rpow_le_rpow hδ.le (hsep x hx y hy) hdS)))
  simpa only [setIntegral_const, Measure.real, smul_eq_mul, mul_comm] using h

/-- Pointwise order of the scaled donor masses gives order of the physical
energy actions on any nonnegative zero-exterior test. -/
theorem scaled_exterior_indicator_energyForm_order {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s ∧ s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D A B : Set (Space d)) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hA : MeasurableSet A) (hAb : Bornology.IsBounded A)
    (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ)
    (hSepA : ∀ x ∈ D, ∀ y ∈ A, δ ≤ ‖x - y‖)
    (hSepB : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (t : ℝ) (c : ℝ)
    (hOrder : ∀ x ∈ D, c * (∫ y in A, (K t x y).toReal) ≤ ∫ y in B, (K t x y).toReal)
    (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (v : Hs d s) : Space d → ℝ)) :
    energyForm K t (B.indicator (fun _ => (1 : ℝ))) (Hs.toL2 s (v : Hs d s)) ≤
      c * energyForm K t (A.indicator (fun _ => (1 : ℝ))) (Hs.toL2 s (v : Hs d s)) := by
  obtain ⟨_, hIntA, hFormA⟩ := exteriorIndicator_energyForm_identity hd hs D A hD hA
    hDb hAb δ hδ hSepA hK hlower hupper t v
  obtain ⟨_, hIntB, hFormB⟩ := exteriorIndicator_energyForm_identity hd hs D B hD hB
    hDb hBb δ hδ hSepB hK hlower hupper t v
  rw [hFormA, hFormB, mul_neg, ← integral_const_mul]
  apply neg_le_neg
  apply integral_mono_ae (hIntA.const_mul c) hIntB
  filter_upwards [ae_restrict_of_ae (s := D) hv, ae_restrict_mem hD] with x hx hxD
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hOrder x hxD) hx

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
