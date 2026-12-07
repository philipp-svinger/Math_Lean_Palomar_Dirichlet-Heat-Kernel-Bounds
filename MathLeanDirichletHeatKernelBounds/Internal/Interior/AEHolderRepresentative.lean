/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.UniformSpace.UniformEmbedding

/-! A conditional measure/topology representative lemma. This does not establish
any PDE estimate: the double-almost-everywhere Hölder estimate is an explicit input.
No measurability of the original function is required. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

private theorem holderWith_of_dist_bound
    {A B : Type*} [PseudoMetricSpace A] [PseudoMetricSpace B]
    {C r : ℝ≥0} {f : A → B}
    (h : ∀ x y, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    HolderWith C r f := by
  intro x y
  rw [eDist_nnDist, eDist_nnDist,
    ← ENNReal.coe_rpow_of_nonneg _ r.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nnDist] using h x y

/-- A double-AE Hölder bound for an arbitrary real-valued function on a
full-support metric measure space gives an AE equal Hölder representative,
with exactly the same constant and exponent. -/
theorem exists_holderWith_ae_eq_of_ae_pair_bound
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure]
    (u : X → ℝ) (C r : ℝ≥0) (hr : 0 < r)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      dist (u x) (u y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)) :
    ∃ v : X → ℝ, HolderWith C r v ∧ u =ᵐ[μ] v := by
  classical
  let G : Set X := {x | ∀ᵐ y ∂μ,
    dist (u x) (u y) ≤ (C : ℝ) * dist x y ^ (r : ℝ)}
  have hGae : ∀ᵐ x ∂μ, x ∈ G := h
  have hG : Dense G := μ.dense_of_ae hGae
  have hrR : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hpair (x y : G) :
      dist (u x) (u y) ≤ (C : ℝ) * dist (x : X) (y : X) ^ (r : ℝ) := by
    have hxy : ∀ᵐ z ∂μ,
        dist (u x) (u y) ≤
          (C : ℝ) * dist (x : X) z ^ (r : ℝ) +
          (C : ℝ) * dist (y : X) z ^ (r : ℝ) := by
      filter_upwards [x.property, y.property] with z hx hy
      calc
        dist (u x) (u y) ≤ dist (u x) (u z) + dist (u z) (u y) :=
          dist_triangle _ _ _
        _ = dist (u x) (u z) + dist (u y) (u z) := by rw [dist_comm (u z)]
        _ ≤ _ := add_le_add hx hy
    have hclosed : IsClosed {z : X |
        dist (u x) (u y) ≤
          (C : ℝ) * dist (x : X) z ^ (r : ℝ) +
          (C : ℝ) * dist (y : X) z ^ (r : ℝ)} :=
      isClosed_le continuous_const
        ((continuous_const.mul
          ((Real.continuous_rpow_const r.coe_nonneg).comp
            (continuous_const.dist continuous_id))).add
         (continuous_const.mul
          ((Real.continuous_rpow_const r.coe_nonneg).comp
            (continuous_const.dist continuous_id))))
    have hAll := (μ.dense_of_ae hxy).closure_eq
    rw [hclosed.closure_eq] at hAll
    have hy : dist (u x) (u y) ≤
        (C : ℝ) * dist (x : X) (y : X) ^ (r : ℝ) +
          (C : ℝ) * dist (y : X) (y : X) ^ (r : ℝ) := by
      change (y : X) ∈ {z : X | dist (u x) (u y) ≤
        (C : ℝ) * dist (x : X) z ^ (r : ℝ) +
          (C : ℝ) * dist (y : X) z ^ (r : ℝ)}
      rw [hAll]
      exact Set.mem_univ _
    simpa only [dist_self, Real.zero_rpow hrR.ne', mul_zero, add_zero] using hy
  let f : G → ℝ := fun x => u x
  have hf : HolderWith C r f := holderWith_of_dist_bound hpair
  have hfu : UniformContinuous f := hf.uniformContinuous hr
  let v : X → ℝ := hG.extend f
  have hvu : UniformContinuous v := hG.uniformContinuous_extend hfu
  have hvg (x : G) : v x = u x := hG.extend_of_ind hfu x
  have hvpair : ∀ x y : X,
      dist (v x) (v y) ≤ (C : ℝ) * dist x y ^ (r : ℝ) := by
    intro x y
    refine hG.denseRange_subtypeVal.induction_on₂ ?_ ?_ x y
    · exact isClosed_le
        ((hvu.continuous.comp continuous_fst).dist
          (hvu.continuous.comp continuous_snd))
        (continuous_const.mul
          ((Real.continuous_rpow_const r.coe_nonneg).comp
            (continuous_fst.dist continuous_snd)))
    · intro x y
      rw [hvg x, hvg y]
      exact hpair x y
  refine ⟨v, holderWith_of_dist_bound hvpair, ?_⟩
  filter_upwards [hGae] with x hx
  exact (hvg ⟨x, hx⟩).symm

/-- Continuous AE representatives are unique for a full-support measure. -/
theorem continuous_representative_unique
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.IsOpenPosMeasure] {u v w : X → ℝ}
    (hv : Continuous v) (hw : Continuous w)
    (huv : u =ᵐ[μ] v) (huw : u =ᵐ[μ] w) : v = w :=
  Measure.eq_of_ae_eq (huv.symm.trans huw) hv hw

end MathLeanDirichletHeatKernelBounds.Internal.Interior
