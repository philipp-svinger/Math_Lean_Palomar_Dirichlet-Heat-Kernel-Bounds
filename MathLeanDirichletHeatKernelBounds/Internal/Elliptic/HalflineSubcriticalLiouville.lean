/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedHalflineIntervalEstimate
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSubcriticalBudget
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DilatedSubcriticalTail
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Separation.Hausdorff

/-! The large-radius argument for the scalar subcritical half-line classification. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Filter
open scoped ENNReal Topology

private theorem scalar_growth_tail_finite {s β M : ℝ} (hs : 0 < s)
    (hβ₀ : 0 ≤ β) (hβ : β < s) (hM : 0 ≤ M) (v : ℝ → ℝ)
    (hgrowth : ∀ t, |v t| ≤ M * (1 + |t| ^ β)) :
    (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ := by
  let u (x : Space 1) := v (x 0)
  have hbound (x : Space 1) : |u x| ≤ M * (1 + ‖x‖ ^ β) := by
    have hx : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    exact (hgrowth (x 0)).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (Real.rpow_le_rpow (abs_nonneg _) hx hβ₀) 1) hM)
  obtain ⟨T, _, hT⟩ := weightedTailNorm_dilation_le_of_subcritical_growth_exists
    (d := 1) (by decide) hs hβ₀ (show β < 2 * s by linarith only [hs, hβ])
  have h₁ := hT u M hM hbound 1 le_rfl
  simp only [one_smul] at h₁
  have hfinite : weightedTailNorm s u < ⊤ := h₁.trans_lt ENNReal.ofReal_lt_top
  rw [one_dimensional_weightedTailNorm_eq_scalar] at hfinite
  simpa only [u, PiLp.single_eq_same] using hfinite

private theorem eq_zero_of_interval_budget {s β lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : β < s) (K₀ : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (ht : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hlocal : ∀ r : ℝ, 0 < r → MemLp v 2 (volume.restrict (Ioo (-r) r)) ∧
      (∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r,
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (htail : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hz : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hform : ∀ r : ℝ, 0 < r → ∀ p : HsZero 1 s ({z : Space 1 | 0 < z 0} ∩ ball 0 r),
      energyForm (fun _ : ℝ => K₀) 0 (fun z => v (z 0)) (Hs.toL2 s (p : Hs 1 s)) = 0)
    (D : ℝ) (hbudget : ∀ R : ℝ, 1 ≤ R →
      R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
        R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) ≤ D * R ^ β) :
    v = 0 := by
  obtain ⟨C, hC, hHolder⟩ := forced_halfline_interval_holder_exists hs hs₁ hlower hupper
  have heq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : v x = v y := by
    let Q := C * D * |x - y| ^ s
    have hEvent : ∀ᶠ R : ℝ in atTop, |v x - v y| ≤ Q * R ^ (β - s) := by
      filter_upwards [eventually_gt_atTop (max 1 (max x y))] with R hR
      have hR₁ := (le_max_left _ _).trans hR.le
      have hR₀ : 0 < R := zero_lt_one.trans_le hR₁
      have hxy := (le_max_right _ _).trans_lt hR
      have hp := hHolder K₀ hK ht R hR₀ v 0 hv hlocal htail hz MemLp.zero
        (fun p => by simp [hform (2 * R) (by positivity) p])
        x ⟨hx, (le_max_left _ _).trans_lt hxy⟩ y ⟨hy, (le_max_right _ _).trans_lt hxy⟩
      simp only [eLpNorm_zero, ENNReal.toReal_zero, mul_zero, add_zero] at hp
      apply hp.trans
      calc
        _ ≤ C * R ^ (-s) * (D * R ^ β) * |x - y| ^ s := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbudget R hR₁) (by positivity))
            (Real.rpow_nonneg (abs_nonneg _) _)
        _ = Q * R ^ (β - s) := by
          rw [sub_eq_add_neg β s, Real.rpow_add hR₀]; dsimp only [Q]; ring
    have hdec : Tendsto (fun R : ℝ => R ^ (β - s)) atTop (𝓝 0) := by
      rw [show β - s = -(s - β) by ring]
      exact tendsto_rpow_neg_atTop (sub_pos.mpr hβ)
    have hlim : Tendsto (fun R : ℝ => Q * R ^ (β - s)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := Q)).mul hdec
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (ge_of_tendsto hlim hEvent) (abs_nonneg _)))
  have hpos : EqOn v (fun _ => v 1) (Ioi (0 : ℝ)) := fun x hx => heq x 1 hx zero_lt_one
  have hclosed := hpos.closure hv continuous_const
  rw [closure_Ioi] at hclosed
  have hneg : EqOn v 0 (Iic (0 : ℝ)) := Measure.eqOn_of_ae_eq hz hv.continuousOn
    continuousOn_const (by rw [interior_Iic, closure_Iio])
  have hv₁ : v 1 = 0 := (hclosed (show (0 : ℝ) ∈ Ici 0 from le_rfl)).symm.trans
    (hneg (show (0 : ℝ) ∈ Iic 0 from le_rfl))
  funext x
  rcases le_total x 0 with hx | hx
  · exact hneg hx
  · exact (hclosed hx).trans hv₁

private theorem nonnegative_subcritical_growth {β s M : ℝ} (hs : 0 < s) (hβ : β < s)
    (v : ℝ → ℝ) (hv : Continuous v) (hM : 0 ≤ M) (hg : ∀ t, |v t| ≤ M * (1 + |t| ^ β)) :
    ∃ γ N : ℝ, 0 ≤ γ ∧ γ < s ∧ 0 ≤ N ∧ ∀ t, |v t| ≤ N * (1 + |t| ^ γ) := by
  by_cases hβ₀ : 0 ≤ β
  · exact ⟨β, M, hβ₀, hβ, hM, hg⟩
  obtain ⟨a, _, ha⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hv.abs.continuousOn
  let N := max |v a| (2 * M)
  have hN : 0 ≤ N := (abs_nonneg _).trans (le_max_left _ _)
  refine ⟨0, N, le_rfl, hs, hN, ?_⟩
  intro t
  have hb : |v t| ≤ N := by
    by_cases ht : |t| ≤ 1
    · exact (ha (abs_le.mp ht)).trans (le_max_left _ _)
    · have hp := Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge ht) (le_of_not_ge hβ₀)
      exact (hg t).trans ((mul_le_mul_of_nonneg_left (by linarith only [hp] : 1 + |t| ^ β ≤
        2) hM).trans
        ((mul_comm M 2).le.trans (le_max_right _ _)))
  rw [Real.rpow_zero]
  linarith only [hb, hN]

/-- A continuous scalar natural-energy profile solving the homogeneous half-line equation
at every radius and growing at any order strictly below `s` vanishes everywhere.
The proof sends the radius of the actual half-line interval estimate to infinity. -/
theorem halfline_subcritical_liouville {s β lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ : β < s) (K₀ : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (ht : ∀ x y a, K₀ (x + a) (y + a) = K₀ x y)
    (v : ℝ → ℝ) (hv : Continuous v)
    (hlocal : ∀ r : ℝ, 0 < r → MemLp v 2 (volume.restrict (Ioo (-r) r)) ∧
      (∫⁻ z in Ioo (-r) r ×ˢ Ioo (-r) r,
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hz : v =ᵐ[volume.restrict (Iic 0)] 0)
    (hform : ∀ r : ℝ, 0 < r → ∀ p : HsZero 1 s ({z : Space 1 | 0 < z 0} ∩ ball 0 r),
      energyForm (fun _ : ℝ => K₀) 0 (fun z => v (z 0)) (Hs.toL2 s (p : Hs 1 s)) = 0)
    (M : ℝ) (hM : 0 ≤ M) (hgrowth : ∀ t, |v t| ≤ M * (1 + |t| ^ β)) : v = 0 := by
  obtain ⟨γ, N, hγ₀, hγ, hN, hbound⟩ := nonnegative_subcritical_growth hs hβ v hv hM hgrowth
  apply eq_zero_of_interval_budget hs hs₁ hlower hupper hγ K₀ hK ht v hv hlocal
    (scalar_growth_tail_finite hs hγ₀ hγ hN v hbound) hz hform ((2 + 2 / (2 * s - γ)) * N)
  intro R hR
  rw [integral_Ici_eq_integral_Ioi]
  exact halfline_subcritical_budget_bound hs hγ₀ hγ v hv.measurable N hN hbound R hR

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
