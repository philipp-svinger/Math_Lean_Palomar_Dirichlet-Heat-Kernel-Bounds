/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.NormNum

/-! Extension of a Hölder function from the open quarter-cylinder to its
closed top. This is a topology lemma, with no assertion about raw PDE values. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set Metric
open scoped NNReal ENNReal Topology

private theorem closedTop_holderWith_of_dist_bound
    {X : Type*} [PseudoMetricSpace X] {C alpha : ℝ≥0} {f : X → ℝ}
    (h : ∀ z w, dist (f z) (f w) ≤ (C : ℝ) * dist z w ^ (alpha : ℝ)) :
    HolderWith C alpha f := by
  intro z w
  rw [eDist_nnDist, eDist_nnDist,
    ← ENNReal.coe_rpow_of_nonneg _ alpha.coe_nonneg, ← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nnDist] using h z w

/-- A Hölder function on the proper open quarter-cylinder extends continuously
to the proper cylinder including time zero. Both the metric Hölder constant
and exponent and the all-point parabolic bound are preserved exactly.
The agreement is with the given open-cylinder function, not with any raw
ambient function at the new endpoint. No positive-dimension premise is needed. -/
theorem exists_holderWith_extension_to_closedTop_quarterCylinder
    {d : ℕ} {s beta K M : ℝ}
    (hs : 0 < s) (hbeta : 0 < beta) (_hK : 0 ≤ K) (_hM : 0 ≤ M)
    (Cnorm alpha : ℝ≥0) (halpha : 0 < alpha)
    (vD : {z : SpaceTime d // z ∈
      Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → ℝ)
    (hvD : HolderWith Cnorm alpha vD)
    (hpair : ∀ z w : {z : SpaceTime d // z ∈
        Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)},
      |vD z - vD w| ≤ K *
        (‖z.val.2 - w.val.2‖ ^ beta +
          |z.val.1 - w.val.1| ^ (beta / (2 * s))) * M) :
    ∃ vE : {z : SpaceTime d // z ∈
        Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → ℝ,
      Continuous vE ∧ HolderWith Cnorm alpha vE ∧
      (∀ z w : {z : SpaceTime d // z ∈
          Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)},
        |vE z - vE w| ≤ K *
          (‖z.val.2 - w.val.2‖ ^ beta +
            |z.val.1 - w.val.1| ^ (beta / (2 * s))) * M) ∧
      ∀ z : {z : SpaceTime d // z ∈
          Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)},
        vE ⟨z.val, ⟨⟨z.property.1.1, z.property.1.2.le⟩,
          z.property.2⟩⟩ = vD z := by
  classical
  let D : Set (SpaceTime d) :=
    Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  let E : Set (SpaceTime d) :=
    Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  let j : D → E := fun z =>
    ⟨z.val, ⟨⟨z.property.1.1, z.property.1.2.le⟩, z.property.2⟩⟩
  let G : Set E := {z | z.val ∈ D}
  have hImage : (Subtype.val : E → SpaceTime d) '' G = D := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨j ⟨z, hz⟩, hz, rfl⟩
  have hG : Dense G := by
    intro z
    apply closure_subtype.mpr
    rw [hImage]
    change z.val ∈ closure
      (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4))
    rw [closure_prod_eq, closure_Ioo (by norm_num : -(1 / 4 : ℝ) ≠ 0)]
    exact ⟨⟨z.property.1.1.le, z.property.1.2⟩,
      subset_closure z.property.2⟩
  let f : G → ℝ := fun z => vD ⟨z.val.val, z.property⟩
  have hf : HolderWith Cnorm alpha f := by
    intro z w
    exact hvD ⟨z.val.val, z.property⟩ ⟨w.val.val, w.property⟩
  have hfu : UniformContinuous f := hf.uniformContinuous halpha
  let vE : E → ℝ := hG.extend f
  have hvu : UniformContinuous vE := hG.uniformContinuous_extend hfu
  have hvg (z : G) : vE z.val = vD ⟨z.val.val, z.property⟩ :=
    hG.extend_of_ind hfu z
  have hHolderPair : ∀ z w : E,
      dist (vE z) (vE w) ≤ (Cnorm : ℝ) * dist z w ^ (alpha : ℝ) := by
    intro z w
    refine hG.denseRange_subtypeVal.induction_on₂ ?_ ?_ z w
    · exact isClosed_le
        ((hvu.continuous.comp continuous_fst).dist
          (hvu.continuous.comp continuous_snd))
        (continuous_const.mul
          ((Real.continuous_rpow_const alpha.coe_nonneg).comp
            (continuous_fst.dist continuous_snd)))
    · intro z w
      rw [hvg z, hvg w]
      exact hvD.dist_le ⟨z.val.val, z.property⟩ ⟨w.val.val, w.property⟩
  have hx : Continuous (fun p : E × E => ‖p.1.val.2 - p.2.val.2‖) :=
    (((continuous_subtypeVal.comp continuous_fst).snd).sub
      ((continuous_subtypeVal.comp continuous_snd).snd)).norm
  have ht : Continuous (fun p : E × E => |p.1.val.1 - p.2.val.1|) :=
    (((continuous_subtypeVal.comp continuous_fst).fst).sub
      ((continuous_subtypeVal.comp continuous_snd).fst)).abs
  have hgamma : 0 ≤ beta / (2 * s) :=
    (div_pos hbeta (mul_pos (by norm_num) hs)).le
  have hR : Continuous (fun p : E × E => K *
      (‖p.1.val.2 - p.2.val.2‖ ^ beta +
        |p.1.val.1 - p.2.val.1| ^ (beta / (2 * s))) * M) :=
    (continuous_const.mul
      (((Real.continuous_rpow_const hbeta.le).comp hx).add
        ((Real.continuous_rpow_const hgamma).comp ht))).mul continuous_const
  have hParabolic : ∀ z w : E, |vE z - vE w| ≤ K *
      (‖z.val.2 - w.val.2‖ ^ beta +
        |z.val.1 - w.val.1| ^ (beta / (2 * s))) * M := by
    intro z w
    refine hG.denseRange_subtypeVal.induction_on₂ ?_ ?_ z w
    · exact isClosed_le
        (((hvu.continuous.comp continuous_fst).sub
          (hvu.continuous.comp continuous_snd)).abs) hR
    · intro z w
      rw [hvg z, hvg w]
      exact hpair ⟨z.val.val, z.property⟩ ⟨w.val.val, w.property⟩
  refine ⟨vE, hvu.continuous,
    closedTop_holderWith_of_dist_bound hHolderPair, hParabolic, ?_⟩
  intro z
  exact hvg ⟨j z, z.property⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
