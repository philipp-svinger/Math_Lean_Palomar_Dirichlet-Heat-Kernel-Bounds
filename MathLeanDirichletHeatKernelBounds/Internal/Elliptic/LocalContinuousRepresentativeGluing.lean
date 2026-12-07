/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Basic

/-! Continuous representatives on balls glue to a continuous almost-everywhere representative on
the open domain. See the proof of `thm:aor` in Ros-Oton–Weidner. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open scoped Topology

-- Keeping the membership proof universally quantified avoids any extension of
-- a subtype function to points outside its domain.
private theorem ae_forall_mem_of_ae_subtype {d : ℕ} {A : Set (Space d)}
    (hA : MeasurableSet A) (f : Space d → ℝ) (g : A → ℝ)
    (hfg : ∀ᵐ y ∂volume.comap (Subtype.val : A → Space d), f y.val = g y) :
    ∀ᵐ y ∂volume.restrict A, ∀ hy : y ∈ A, f y = g ⟨y, hy⟩ := by
  apply (ae_restrict_iff_subtype hA).mpr
  filter_upwards [hfg] with y hy
  intro hyA
  exact hy

-- Full support is used on the OPEN intersection, where both representatives
-- are genuinely continuous; no compatibility premise is supplied by callers.
private theorem continuous_representatives_eq_on_overlap {d : ℕ}
    {A B : Set (Space d)} (hA : IsOpen A) (hB : IsOpen B)
    (f : Space d → ℝ) (g : A → ℝ) (h : B → ℝ)
    (hg : Continuous g) (hh : Continuous h)
    (hfg : ∀ᵐ y ∂volume.comap (Subtype.val : A → Space d), f y.val = g y)
    (hfh : ∀ᵐ y ∂volume.comap (Subtype.val : B → Space d), f y.val = h y)
    (z : Space d) (hzA : z ∈ A) (hzB : z ∈ B) :
    g ⟨z, hzA⟩ = h ⟨z, hzB⟩ := by
  let : (volume.comap (Subtype.val : ↥(A ∩ B : Set (Space d)) → Space d)).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume (hA.inter hB).isOpenEmbedding_subtypeVal
  have hgA := ae_forall_mem_of_ae_subtype hA.measurableSet f g hfg
  have hhB := ae_forall_mem_of_ae_subtype hB.measurableSet f h hfh
  have hgI := (ae_restrict_iff_subtype (hA.inter hB).measurableSet).mp
    (ae_restrict_of_ae_restrict_of_subset inter_subset_left hgA)
  have hhI := (ae_restrict_iff_subtype (hA.inter hB).measurableSet).mp
    (ae_restrict_of_ae_restrict_of_subset inter_subset_right hhB)
  have hae :
      (fun y : ↥(A ∩ B : Set (Space d)) => g ⟨y.val, y.property.1⟩) =ᵐ[
        volume.comap (Subtype.val : ↥(A ∩ B : Set (Space d)) → Space d)]
      (fun y : ↥(A ∩ B : Set (Space d)) => h ⟨y.val, y.property.2⟩) := by
    filter_upwards [hgI, hhI] with y hyG hyH
    exact (hyG y.property.1).symm.trans (hyH y.property.2)
  have hgcont : Continuous (fun y : ↥(A ∩ B : Set (Space d)) => g ⟨y.val, y.property.1⟩) :=
    hg.comp (continuous_subtypeVal.subtype_mk (fun y => y.property.1))
  have hhcont : Continuous (fun y : ↥(A ∩ B : Set (Space d)) => h ⟨y.val, y.property.2⟩) :=
    hh.comp (continuous_subtypeVal.subtype_mk (fun y => y.property.2))
  have heq := Measure.eq_of_ae_eq
    (μ := volume.comap (Subtype.val : ↥(A ∩ B : Set (Space d)) → Space d)) hae hgcont hhcont
  exact congrFun heq ⟨z, hzA, hzB⟩

/-- Local continuous AE representatives on balls inside an open domain glue to
a continuous AE representative on the domain. No measurability of the original
function is required. Compatibility is proved on open overlaps using full
support of volume; the global AE assertion uses a countable subcover. -/
theorem exists_continuous_ae_representative_of_ball_representatives
    {d : ℕ} (D : Set (Space d)) (hD : IsOpen D) (f : Space d → ℝ)
    (hlocal : ∀ x ∈ D, ∃ r > 0, ball x r ⊆ D ∧
      ∃ g : ball x r → ℝ, Continuous g ∧
        ∀ᵐ y ∂volume.comap (Subtype.val : ball x r → Space d), f y.val = g y) :
    ∃ w : D → ℝ, Continuous w ∧
      ∀ᵐ y ∂volume.comap (Subtype.val : D → Space d), f y.val = w y := by
  classical
  choose r hr hsub g hg hae using (fun x : D => hlocal x.val x.property)
  let S : D → Set D := fun x => Subtype.val ⁻¹' ball x.val (r x)
  let φ : ∀ x : D, ContinuousMap (S x) ℝ := fun x =>
    ⟨fun y => g x ⟨y.val.val, y.property⟩,
      (hg x).comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
        (fun y => y.property))⟩
  have hcompat : ∀ (i j : D) (x : D) (hxi : x ∈ S i) (hxj : x ∈ S j),
      φ i ⟨x, hxi⟩ = φ j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    exact continuous_representatives_eq_on_overlap isOpen_ball isOpen_ball
      f (g i) (g j) (hg i) (hg j) (hae i) (hae j) x.val hxi hxj
  have hcoverNhds : ∀ x : D, ∃ i : D, S i ∈ 𝓝 x := by
    intro x
    refine ⟨x, ?_⟩
    exact (isOpen_ball.preimage continuous_subtypeVal).mem_nhds (mem_ball_self (hr x))
  let w : ContinuousMap D ℝ := ContinuousMap.liftCover S φ hcompat hcoverNhds
  have hwball : ∀ (i : D) (y : Space d) (hy : y ∈ ball i.val (r i)),
      w ⟨y, hsub i hy⟩ = g i ⟨y, hy⟩ := by
    intro i y hy
    exact ContinuousMap.liftCover_coe
      (S := S) (φ := φ) (hφ := hcompat) (hS := hcoverNhds)
      (i := i) (⟨⟨y, hsub i hy⟩, hy⟩ : S i)
  refine ⟨w, w.continuous, ?_⟩
  have hlocalAE : ∀ i : D, ∀ᵐ y ∂volume.restrict (ball i.val (r i)),
      ∀ hyD : y ∈ D, f y = w ⟨y, hyD⟩ := by
    intro i
    have hi := ae_forall_mem_of_ae_subtype measurableSet_ball f (g i) (hae i)
    filter_upwards [hi, ae_restrict_mem measurableSet_ball] with y hy hymem
    intro hyD
    exact (hy hymem).trans (hwball i y hymem).symm
  have hcover : D ⊆ ⋃ i : D, ball i.val (r i) := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
  obtain ⟨c, hc, hcov⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
    (fun i : D => ball i.val (r i)) (fun _ => isOpen_ball) hcover
  have hcountableAE : ∀ᵐ y ∂volume.restrict (⋃ i ∈ c, ball i.val (r i)),
      ∀ hyD : y ∈ D, f y = w ⟨y, hyD⟩ :=
    (ae_restrict_biUnion_iff (fun i : D => ball i.val (r i)) hc
      (fun y => ∀ hyD : y ∈ D, f y = w ⟨y, hyD⟩)).mpr
        (fun i _ => hlocalAE i)
  have hdomainAE := ae_restrict_of_ae_restrict_of_subset hcov hcountableAE
  have hsubtypeAE := (ae_restrict_iff_subtype hD.measurableSet).mp hdomainAE
  filter_upwards [hsubtypeAE] with y hy
  exact hy y.property

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
