/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.RelativeRepresentativeGluing
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.DenselyOrdered

/-! Patching the interior representatives at positive depth, through the terminal time. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set

/-- A terminal-half-open interval times an open spatial set has dense interior. -/
theorem closedTop_prod_subset_closure_interior
    {d : ℕ} (a b : ℝ) (D : Set (Space d)) (hD : IsOpen D) :
    Ioc a b ×ˢ D ⊆ closure (interior (Ioc a b ×ˢ D)) := by
  rw [interior_prod_eq, closure_prod_eq, hD.interior_eq]
  exact Set.prod_mono (Ioc_subset_closure_interior a b) subset_closure

/-- Intersections of terminal-half-open cylinders with open spatial bases
also have dense interior. -/
theorem closedTop_prod_inter_subset_closure_interior
    {d : ℕ} (a b c e : ℝ) (D U : Set (Space d)) (hD : IsOpen D) (hU : IsOpen U) :
    (Ioc a b ×ˢ D) ∩ (Ioc c e ×ˢ U) ⊆ closure
      (interior ((Ioc a b ×ˢ D) ∩ (Ioc c e ×ˢ U))) := by
  have hEq : (Ioc a b ×ˢ D) ∩ (Ioc c e ×ˢ U) =
      Ioc (max a c) (min b e) ×ˢ (D ∩ U) := by
    ext x
    simp only [mem_inter_iff, mem_prod, mem_Ioc, max_lt_iff, le_min_iff, and_assoc,
      and_left_comm, and_comm]
  rw [hEq]
  exact closedTop_prod_subset_closure_interior _ _ _ (hD.inter hU)

/-- Local representatives at each positive spatial radius agree with a
single representative throughout the terminal-half-open cylinder. The
local pair modulus then holds for that representative on each patch. -/
theorem parabolic_depth_representative_exists
    {d : ℕ} {s κ a b C : ℝ} (D : Set (Space d)) (hD : IsOpen D)
    (R : Space d → ℝ) (hR : ∀ x ∈ D, 0 < R x)
    (u : SpaceTime d → ℝ)
    (hLocal : ∀ x ∈ D, ∀ t ∈ Ioc a b,
      let Q := Ioc (t - (1 / 2) * (R x) ^ (2 * s)) t ×ˢ ball x (R x / 2)
      ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn Q u v ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v z - v w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s)))) :
    let S := Ioc a b ×ˢ D
    ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn S u v ∧
      ∀ x ∈ D, ∀ t ∈ Ioc a b,
        let Q := Ioc (t - (1 / 2) * (R x) ^ (2 * s)) t ×ˢ ball x (R x / 2)
        ∀ z ∈ Q ∩ S, ∀ w ∈ Q ∩ S,
          |v z - v w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  intro S
  classical
  let L (x : Space d) := (1 / 2 : ℝ) * (R x) ^ (2 * s)
  have hL (x : Space d) (hx : x ∈ D) : 0 < L x :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos (hR x hx) _)
  let Q (z : S) : Set (SpaceTime d) := Ioc (z.val.1 - L z.val.2) z.val.1 ×ˢ
    ball z.val.2 (R z.val.2 / 2)
  let U (z : S) : Set (SpaceTime d) :=
    Ioo (z.val.1 - L z.val.2) (if z.val.1 = b then b + 1 else z.val.1) ×ˢ
      ball z.val.2 (R z.val.2 / 2)
  have hU (z : S) : IsOpen (U z) := isOpen_Ioo.prod isOpen_ball
  have hCover : S ⊆ ⋃ z : S, U z := by
    intro p hp
    by_cases hTop : p.1 = b
    · refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
      change p ∈ Ioo (p.1 - L p.2) (if p.1 = b then b + 1 else p.1) ×ˢ
        ball p.2 (R p.2 / 2)
      rw [ite_eq_left hTop]
      exact ⟨⟨sub_lt_self _ (hL _ hp.2), by linarith only [hTop]⟩,
        mem_ball_self (half_pos (hR _ hp.2))⟩
    · have hpb : p.1 < b := lt_of_le_of_ne hp.1.2 hTop
      let t := p.1 + min (b - p.1) (L p.2) / 2
      have hmin : 0 < min (b - p.1) (L p.2) := lt_min (sub_pos.mpr hpb) (hL _ hp.2)
      have hpt : p.1 < t := by dsimp only [t]; linarith only [hmin]
      have htb : t < b := by dsimp only [t]; linarith only [hpb, min_le_left (b - p.1) (L p.2)]
      have hFit : t - L p.2 < p.1 := by
        dsimp only [t]
        linarith only [min_le_right (b - p.1) (L p.2), hL _ hp.2]
      let z : S := ⟨(t, p.2), ⟨⟨hp.1.1.trans hpt, htb.le⟩, hp.2⟩⟩
      refine mem_iUnion.mpr ⟨z, ?_⟩
      change p ∈ Ioo (t - L p.2) (if t = b then b + 1 else t) ×ˢ ball p.2 (R p.2 / 2)
      rw [ite_eq_right htb.ne]
      exact ⟨⟨hFit, hpt⟩, mem_ball_self (half_pos (hR _ hp.2))⟩
  have hUQ (z : S) : U z ∩ S ⊆ Q z := by
    intro p hp
    refine ⟨⟨hp.1.1.1, ?_⟩, hp.1.2⟩
    by_cases hTop : z.val.1 = b
    · exact hp.2.1.2.trans_eq hTop.symm
    · have h := hp.1.1.2
      change p.1 < (if z.val.1 = b then b + 1 else z.val.1) at h
      rw [ite_eq_right hTop] at h
      exact h.le
  have hLocal' (z : S) : ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn (Q z) u v ∧
      ∀ p ∈ Q z, ∀ q ∈ Q z,
        |v p - v q| ≤ C * (‖p.2 - q.2‖ ^ κ + |p.1 - q.1| ^ (κ / (2 * s))) :=
    hLocal z.val.2 z.property.2 z.val.1 z.property.1
  let w (z : S) := Classical.choose (hLocal' z)
  have hw (z : S) : IsContinuousRepresentativeOn (Q z) u (w z) :=
    (Classical.choose_spec (hLocal' z)).1
  obtain ⟨v, hv, _⟩ := continuousRepresentative_glue_relative_openCover
    (measurableSet_Ioc.prod hD.measurableSet) (closedTop_prod_subset_closure_interior a b D hD)
    U hU hCover u w (fun z => continuousRepresentative_restrict (hUQ z) (hw z))
  have hAgree (z : S) : EqOn v (w z) (Q z ∩ S) := by
    have h₁ := continuousRepresentative_restrict (show Q z ∩ S ⊆ S from inter_subset_right) hv
    have h₂ := continuousRepresentative_restrict (show Q z ∩ S ⊆ Q z from inter_subset_left) (hw z)
    exact Measure.eqOn_of_ae_eq (h₁.2.symm.trans h₂.2) h₁.1 h₂.1
      (closedTop_prod_inter_subset_closure_interior _ _ _ _ _ _ isOpen_ball hD)
  refine ⟨v, hv, ?_⟩
  intro x hx t ht Qxt z hz w' hw'
  let center : S := ⟨(t, x), ⟨ht, hx⟩⟩
  rw [hAgree center hz, hAgree center hw']
  exact (Classical.choose_spec (hLocal' center)).2 z hz.1 w' hw'.1

end MathLeanDirichletHeatKernelBounds.Internal
