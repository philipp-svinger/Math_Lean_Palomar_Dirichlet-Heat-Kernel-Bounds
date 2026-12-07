/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Finite ordinary time-tail norms for actual zero-exterior trace representatives. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Every ordinary tail of an actual zero-exterior continuous domain-L² trace
representative belongs to every time `Lp` class on its finite interval. No
pointwise exterior regularity or global `Hs` hypothesis is required. -/
theorem zeroExterior_trace_tail_memLp
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    {a b : ℝ} (u : SpaceTime d → ℝ)
    (hum : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hh : ContinuousOn h (Icc a b))
    (hu0 : ∀ t x, x ∉ D → u (t, x) = 0)
    (hsec : ∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2
      (volume.restrict D), hm.toLp (fun x => u (t, x)) = h t)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (p : ℝ≥0∞) :
    MemLp (fun t => (tail s R x₀ u t).toReal) p
      (volume.restrict (Ioo a b)) := by
  let I : Set ℝ := Ioo a b
  have hsep : ∀ x ∈ ({x₀} : Set (Space d)),
      ∀ y ∈ (Metric.ball x₀ R)ᶜ, R ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : x = x₀ := Set.mem_singleton_iff.mp hx
    subst x
    have hy' : R ≤ dist y x₀ := le_of_not_gt hy
    simpa only [dist_eq_norm, norm_sub_rev] using hy'
  have hdata := separated_exterior_tail_le hd s hs {x₀} (Metric.ball x₀ R)
    Bornology.isBounded_singleton Metric.isOpen_ball.measurableSet R hR hsep
  let C : ℝ := Classical.choose hdata
  have hbound := (Classical.choose_spec hdata).2
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hh).isBounded.exists_norm_le
  let A : ℝ≥0∞ := ENNReal.ofReal (R ^ (2 * s)) *
    (ENNReal.ofReal C * (ENNReal.ofReal M * (volume D) ^ (1 / 2 : ℝ)))
  have hAfin : A < ∞ := by
    dsimp [A]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hbD.measure_lt_top.ne)))
  have htailBound : ∀ t ∈ I, tail s R x₀ u t ≤ A := by
    intro t ht
    obtain ⟨hv, hvh⟩ := hsec t (Ioo_subset_Icc_self ht)
    have hnorm : eLpNorm (fun x => u (t, x)) 2 (volume.restrict D) =
        ENNReal.ofReal ‖h t‖ := by
      rw [← hvh, Lp.norm_toLp]
      exact (ENNReal.ofReal_toReal hv.eLpNorm_lt_top.ne).symm
    have hnormBound : ENNReal.ofReal ‖h t‖ ≤ ENNReal.ofReal M :=
      ENNReal.ofReal_le_ofReal (hM (h t) (mem_image_of_mem h (Ioo_subset_Icc_self ht)))
    have hweighted := energyRepresentative_weightedTail_bound
      (by positivity : 0 ≤ (d : ℝ) + 2 * s) D hD (fun x => u (t, x)) hv (hu0 t)
    rw [hnorm] at hweighted
    have hrad := hbound (fun x => u (t, x)) x₀ (by simp)
    have hnormRev : (fun y => ENNReal.ofReal (|u (t, y)| /
          ‖x₀ - y‖ ^ ((d : ℝ) + 2 * s))) =
        (fun y => ENNReal.ofReal (|u (t, y)| /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
      funext y
      rw [norm_sub_rev]
    rw [hnormRev] at hrad
    calc
      tail s R x₀ u t ≤ ENNReal.ofReal (R ^ (2 * s)) *
          (ENNReal.ofReal C * weightedTailNorm s (fun x => u (t, x))) :=
        mul_le_mul_of_nonneg_left hrad zero_le
      _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
          (ENNReal.ofReal C * (ENNReal.ofReal M * (volume D) ^ (1 / 2 : ℝ))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (hweighted.trans (mul_le_mul_of_nonneg_right hnormBound zero_le)) zero_le) zero_le
      _ = A := rfl
  let v : SpaceTime d → ℝ := hum.mk u
  have hvm : Measurable v := hum.measurable_mk
  have hslices := ae_slices_of_ae_spacetime_restrict hum.ae_eq_mk
  have htailMeas : AEStronglyMeasurable (fun t => (tail s R x₀ u t).toReal)
      (volume.restrict I) := by
    apply ((measurable_tail_time s R x₀ hvm).ennreal_toReal.aestronglyMeasurable.restrict).congr
    filter_upwards [hslices] with t ht
    have ht' : (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
      simpa only [v, Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact congrArg ENNReal.toReal (tail_congr_ae s R x₀ t ht').symm
  apply MemLp.of_bound htailMeas A.toReal
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hAfin.ne (htailBound t ht)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
