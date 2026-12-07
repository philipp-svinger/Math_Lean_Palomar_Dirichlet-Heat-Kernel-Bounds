/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2
public import Mathlib.MeasureTheory.Integral.Prod

/-! Actual L² paths of spatial L² sections, with their product-space norm.
These results apply to both interior values and interaction difference fields. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace Topology

private theorem l2Path_norm_sq_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  calc
    ‖u‖ ^ 2 = ⟪u, u⟫_ℝ := (real_inner_self_eq_norm_sq u).symm
    _ = ∫ x, ⟪u x, u x⟫_ℝ ∂μ := L2.inner_def u u
    _ = ∫ x, ‖u x‖ ^ 2 ∂μ := by simp only [real_inner_self_eq_norm_sq]

variable {X : Type*} [MeasurableSpace X]
  (μ : Measure ℝ) (ν : Measure X) [SFinite μ] [SFinite ν]

/-- Product L² membership gives actual L² sections almost everywhere. -/
theorem memLp_l2_sections_of_measurable (v : ℝ × X → ℝ)
    (hv : Measurable v) (hL : MemLp v 2 (μ.prod ν)) :
    ∀ᵐ t ∂μ, MemLp (fun x => v (t, x)) 2 ν := by
  filter_upwards [hL.integrable_sq.prod_right_ae] with t ht
  exact (memLp_two_iff_integrable_sq
    (hv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ht

/-- The canonical spatial sections form a genuine Bochner L² path. -/
theorem memLp_l2Slice [SecondCountableTopology (Lp ℝ 2 ν)]
    (v : ℝ × X → ℝ) (hv : Measurable v) (hL : MemLp v 2 (μ.prod ν)) :
    MemLp (l2Slice ν v) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (stronglyMeasurable_l2Slice ν v hv).aestronglyMeasurable).mpr
  apply hL.integrable_sq.integral_prod_left.congr
  filter_upwards [memLp_l2_sections_of_measurable μ ν v hv hL] with t ht
  symm
  calc
    ‖l2Slice ν v t‖ ^ 2 = ∫ x, ‖l2Slice ν v t x‖ ^ 2 ∂ν :=
      l2Path_norm_sq_integral _
    _ = ∫ x, v (t, x) ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [l2Slice_ae ν v t ht.eLpNorm_lt_top] with x hx
      simp only [hx, Real.norm_eq_abs, sq_abs]

/-- Construct the actual time path and retain its literal spatial sections. -/
theorem exists_l2SlicePath [SecondCountableTopology (Lp ℝ 2 ν)]
    (v : ℝ × X → ℝ) (hv : Measurable v) (hL : MemLp v 2 (μ.prod ν)) :
    ∃ U : Lp (Lp ℝ 2 ν) 2 μ,
      ∀ᵐ t ∂μ, (U t : X → ℝ) =ᵐ[ν] (fun x => v (t, x)) := by
  let hmem := memLp_l2Slice μ ν v hv hL
  refine ⟨hmem.toLp (l2Slice ν v), ?_⟩
  filter_upwards [hmem.coeFn_toLp,
    memLp_l2_sections_of_measurable μ ν v hv hL] with t ht hsec
  have heq : (hmem.toLp (l2Slice ν v) t : X → ℝ) =ᵐ[ν]
      (l2Slice ν v t : X → ℝ) :=
    Filter.Eventually.of_forall (fun x => congrArg (fun w : Lp ℝ 2 ν => w x) ht)
  exact heq.trans (l2Slice_ae ν v t hsec.eLpNorm_lt_top)

/-- Construct sections of an arbitrary product L² representative, retaining
its original almost-everywhere values rather than imposing measurability on it. -/
theorem exists_l2SlicePath_of_memLp [SecondCountableTopology (Lp ℝ 2 ν)]
    (v : ℝ × X → ℝ) (hv : MemLp v 2 (μ.prod ν)) :
    ∃ U : Lp (Lp ℝ 2 ν) 2 μ,
      ∀ᵐ t ∂μ, (U t : X → ℝ) =ᵐ[ν] (fun x => v (t, x)) := by
  let hm := hv.aestronglyMeasurable
  obtain ⟨U, hU⟩ := exists_l2SlicePath μ ν (hm.mk v) hm.measurable_mk
    (hv.ae_eq hm.ae_eq_mk)
  refine ⟨U, ?_⟩
  filter_upwards [hU, Measure.ae_ae_of_ae_prod hm.ae_eq_mk] with t ht heq
  have heq' : (fun x => v (t, x)) =ᵐ[ν] (fun x => hm.mk v (t, x)) := heq
  exact ht.trans heq'.symm

/-- Any actual path representing a product L² function has its exact norm.
The characterization is independent of the construction of the path. -/
theorem l2SlicePath_norm_eq
    (U : Lp (Lp ℝ 2 ν) 2 μ) (v : ℝ × X → ℝ)
    (hv : MemLp v 2 (μ.prod ν))
    (hU : ∀ᵐ t ∂μ, (U t : X → ℝ) =ᵐ[ν] (fun x => v (t, x))) :
    ‖U‖ = ‖hv.toLp v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    ‖U‖ ^ 2 = ∫ t, ‖U t‖ ^ 2 ∂μ := l2Path_norm_sq_integral _
    _ = ∫ t, ∫ x, v (t, x) ^ 2 ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hU] with t ht
      calc
        ‖U t‖ ^ 2 = ∫ x, ‖U t x‖ ^ 2 ∂ν := l2Path_norm_sq_integral _
        _ = ∫ x, v (t, x) ^ 2 ∂ν := by
          apply integral_congr_ae
          filter_upwards [ht] with x hx
          simp only [hx, Real.norm_eq_abs, sq_abs]
    _ = ∫ z, v z ^ 2 ∂μ.prod ν := (integral_prod _ hv.integrable_sq).symm
    _ = ∫ z, ‖hv.toLp v z‖ ^ 2 ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp] with z hz
      simp only [hz, Real.norm_eq_abs, sq_abs]
    _ = ‖hv.toLp v‖ ^ 2 := (l2Path_norm_sq_integral _).symm

/-- Differences of represented paths have exactly the product-space norm.
This supplies strong time-path convergence from linear spacetime convergence. -/
theorem l2SlicePath_sub_norm_eq
    (U W : Lp (Lp ℝ 2 ν) 2 μ) (v w : ℝ × X → ℝ)
    (hv : MemLp v 2 (μ.prod ν)) (hw : MemLp w 2 (μ.prod ν))
    (hU : ∀ᵐ t ∂μ, (U t : X → ℝ) =ᵐ[ν] (fun x => v (t, x)))
    (hW : ∀ᵐ t ∂μ, (W t : X → ℝ) =ᵐ[ν] (fun x => w (t, x))) :
    ‖U - W‖ = ‖hv.toLp v - hw.toLp w‖ := by
  have hrep : ∀ᵐ t ∂μ, ((U - W) t : X → ℝ) =ᵐ[ν]
      (fun x => (v - w) (t, x)) := by
    filter_upwards [hU, hW, Lp.coeFn_sub U W] with t ht hu hsub
    filter_upwards [ht, hu, Lp.coeFn_sub (U t) (W t)] with x hx hy hxy
    have hs : (U - W) t = U t - W t := hsub
    calc
      (U - W) t x = (U t - W t) x := congrArg (fun Z : Lp ℝ 2 ν => Z x) hs
      _ = U t x - W t x := hxy
      _ = (v - w) (t, x) := congrArg₂ (fun a b : ℝ => a - b) hx hy
  exact (l2SlicePath_norm_eq μ ν (U - W) (v - w) (hv.sub hw) hrep).trans
    (congrArg norm (MemLp.toLp_sub hv hw))

/-- Strong product L² convergence passes to any actual represented L² paths. -/
theorem l2SlicePath_tendsto
    (U : ℕ → Lp (Lp ℝ 2 ν) 2 μ) (U₀ : Lp (Lp ℝ 2 ν) 2 μ)
    (v : ℕ → ℝ × X → ℝ) (v₀ : ℝ × X → ℝ)
    (hv : ∀ n, MemLp (v n) 2 (μ.prod ν)) (hv₀ : MemLp v₀ 2 (μ.prod ν))
    (hU : ∀ n, ∀ᵐ t ∂μ, (U n t : X → ℝ) =ᵐ[ν] (fun x => v n (t, x)))
    (hU₀ : ∀ᵐ t ∂μ, (U₀ t : X → ℝ) =ᵐ[ν] (fun x => v₀ (t, x)))
    (hconv : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hv₀.toLp v₀))) :
    Tendsto U atTop (𝓝 U₀) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hdist : (fun n => dist (U n) U₀) =
      (fun n => dist ((hv n).toLp (v n)) (hv₀.toLp v₀)) := by
    funext n
    simp only [dist_eq_norm]
    exact l2SlicePath_sub_norm_eq μ ν (U n) U₀ (v n) v₀ (hv n) hv₀ (hU n) hU₀
  exact hdist.symm ▸ (tendsto_iff_dist_tendsto_zero.mp hconv)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
