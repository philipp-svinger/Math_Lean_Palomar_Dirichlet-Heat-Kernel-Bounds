/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Interval
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Closed-time comparison of an original continuous trace and its cutoff
shift. Spatial multiplication is constructed locally as a contraction on
`L²`; continuity then upgrades the actual interior AE identity to every
closed time. The result concerns genuine continuous traces, not endpoint
values of an arbitrary space-time representative. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology

/-- A continuous cutoff-deficit trace agrees with the cutoff of the original
continuous trace at every closed time. Its positive potential is controlled
by the original deficit integral, and the high-level region contributes no
positive cutoff deficit. Only the interior AE identity is assumed. -/
theorem continuousOn_cutoff_deficit_trace_comparison
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a b M : ℝ} (hab : a < b)
    (eta : α → ℝ) (heta : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (H h : ℝ → Lp ℝ 2 μ)
    (hH : ContinuousOn H (Icc a b)) (hh : ContinuousOn h (Icc a b))
    (hidentity : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (h t : α → ℝ) =ᵐ[μ] (fun x => eta x * (M - (H t : α → ℝ) x))) :
    ∀ t ∈ Icc a b,
      ((h t : α → ℝ) =ᵐ[μ] (fun x => eta x * (M - (H t : α → ℝ) x))) ∧
      positivePartPotential (h t) ≤
        (1 / 2 : ℝ) * (∫ x, (max (M - (H t : α → ℝ) x) 0) ^ 2 ∂μ) ∧
      (∀ᵐ x ∂μ, M ≤ (H t : α → ℝ) x → (h t : α → ℝ) x ≤ 0) := by
  have hetaNorm (x : α) : ‖eta x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hrange x).1]
    exact (hrange x).2
  have hmulMem (v : Lp ℝ 2 μ) : MemLp (fun x => eta x * v x) 2 μ := by
    apply (Lp.memLp v).of_le (heta.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v))
    filter_upwards [] with x
    change ‖eta x * v x‖ ≤ ‖v x‖
    rw [norm_mul]
    calc
      ‖eta x‖ * ‖v x‖ ≤ 1 * ‖v x‖ :=
        mul_le_mul_of_nonneg_right (hetaNorm x) (norm_nonneg _)
      _ = ‖v x‖ := one_mul _
  let mulLp : Lp ℝ 2 μ → Lp ℝ 2 μ := fun v =>
    (hmulMem v).toLp (fun x => eta x * v x)
  have hmulAE (v : Lp ℝ 2 μ) :
      (mulLp v : α → ℝ) =ᵐ[μ] (fun x => eta x * v x) :=
    (hmulMem v).coeFn_toLp
  let ell : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := mulLp
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hmulAE (v + w), hmulAE v, hmulAE w,
          Lp.coeFn_add v w, Lp.coeFn_add (mulLp v) (mulLp w)]
          with x hvw hv hw hadd hsum
        simp only [Pi.add_apply] at hadd hsum
        rw [hvw, hadd, hsum, hv, hw]
        ring
      map_smul' := by
        intro c v
        change mulLp (c • v) = c • mulLp v
        apply Lp.ext
        filter_upwards [hmulAE (c • v), hmulAE v,
          Lp.coeFn_smul c v, Lp.coeFn_smul c (mulLp v)] with x hcv hv hsmul hsum
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul hsum
        rw [hcv, hsmul, hsum, hv]
        ring }
  have hnorm (v : Lp ℝ 2 μ) : ‖mulLp v‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hmulAE v] with x hx
    rw [hx, norm_mul]
    calc
      ‖eta x‖ * ‖v x‖ ≤ 1 * ‖v x‖ :=
        mul_le_mul_of_nonneg_right (hetaNorm x) (norm_nonneg _)
      _ = ‖v x‖ := one_mul _
  let L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ell.mkContinuous 1 (by
    intro v
    change ‖mulLp v‖ ≤ 1 * ‖v‖
    simpa only [one_mul] using hnorm v)
  have hLrep (v : Lp ℝ 2 μ) :
      (L v : α → ℝ) =ᵐ[μ] (fun x => eta x * v x) := hmulAE v
  have hM : MemLp (fun _ : α => M) 2 μ := memLp_const M
  let c : Lp ℝ 2 μ := hM.toLp (fun _ => M)
  have hc : (c : α → ℝ) =ᵐ[μ] (fun _ => M) := hM.coeFn_toLp
  let F : ℝ → Lp ℝ 2 μ := fun t => L (c - H t)
  have hFcont : ContinuousOn F (Icc a b) :=
    L.continuous.comp_continuousOn (continuousOn_const.sub hH)
  have hFrep (t : ℝ) :
      (F t : α → ℝ) =ᵐ[μ] (fun x => eta x * (M - (H t : α → ℝ) x)) := by
    filter_upwards [hLrep (c - H t), Lp.coeFn_sub c (H t), hc]
      with x hx hsub hcx
    simp only [Pi.sub_apply] at hsub
    rw [hx, hsub, hcx]
  have hEqAE : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F := by
    filter_upwards [hidentity] with t ht
    exact Lp.ext (ht.trans (hFrep t).symm)
  have hEqOn : EqOn h F (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hEqAE
    · exact hh
    · exact hFcont
  have hmaxMul (x : α) (v : ℝ) : max (eta x * v) 0 ≤ max v 0 := by
    by_cases hv : 0 ≤ v
    · rw [max_eq_left (mul_nonneg (hrange x).1 hv), max_eq_left hv]
      calc
        eta x * v ≤ 1 * v := mul_le_mul_of_nonneg_right (hrange x).2 hv
        _ = v := one_mul _
    · have hv' : v ≤ 0 := (lt_of_not_ge hv).le
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (hrange x).1 hv'),
        max_eq_right hv']
  intro t ht
  have hrep : (h t : α → ℝ) =ᵐ[μ]
      (fun x => eta x * (M - (H t : α → ℝ) x)) := by
    rw [hEqOn ht]
    exact hFrep t
  have hleftMem : MemLp (fun x => max ((h t : α → ℝ) x) 0) 2 μ :=
    (memLp_congr_ae (positivePartL2_ae (h t))).1 (Lp.memLp (positivePartL2 (h t)))
  have hrightAE : (positivePartL2 (c - H t) : α → ℝ) =ᵐ[μ]
      (fun x => max (M - (H t : α → ℝ) x) 0) := by
    filter_upwards [positivePartL2_ae (c - H t), Lp.coeFn_sub c (H t), hc]
      with x hx hsub hcx
    simp only [Pi.sub_apply] at hsub
    rw [hx, hsub, hcx]
  have hrightMem : MemLp (fun x => max (M - (H t : α → ℝ) x) 0) 2 μ :=
    (memLp_congr_ae hrightAE).1 (Lp.memLp (positivePartL2 (c - H t)))
  have hpotential : positivePartPotential (h t) ≤
      (1 / 2 : ℝ) * (∫ x, (max (M - (H t : α → ℝ) x) 0) ^ 2 ∂μ) := by
    rw [positivePartPotential_eq_integral, ← integral_const_mul]
    apply integral_mono_ae (hleftMem.integrable_sq.const_mul _)
      (hrightMem.integrable_sq.const_mul _)
    filter_upwards [hrep] with x hx
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    apply (sq_le_sq₀ (le_max_right _ _) (le_max_right _ _)).2
    rw [hx]
    exact hmaxMul x (M - (H t : α → ℝ) x)
  refine ⟨hrep, hpotential, ?_⟩
  filter_upwards [hrep] with x hx
  intro hMx
  rw [hx]
  exact mul_nonpos_of_nonneg_of_nonpos (hrange x).1 (sub_nonpos.mpr hMx)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
