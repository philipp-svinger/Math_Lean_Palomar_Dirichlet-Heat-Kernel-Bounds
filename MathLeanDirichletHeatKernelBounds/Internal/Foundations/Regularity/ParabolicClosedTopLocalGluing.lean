/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthRepresentative
import Mathlib.Topology.Order.Lattice

/-! Patch local representatives even when the interior radii vary with depth. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set

/-- Local closed-top representatives with positive time length and radius
give one representative on the original closed-top strip. -/
theorem parabolic_closed_top_rep_of_local
    {d : ℕ} {a b : ℝ} (D : Set (Space d)) (hD : IsOpen D)
    (L r : Space d → ℝ) (hL : ∀ x ∈ D, 0 < L x) (hr : ∀ x ∈ D, 0 < r x)
    (u : SpaceTime d → ℝ)
    (hLocal : ∀ x ∈ D, ∀ t ∈ Ioc a b, ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn (Ioc (t - L x) t ×ˢ ball x (r x)) u v) :
    ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn (Ioc a b ×ˢ D) u v := by
  classical
  let S := Ioc a b ×ˢ D
  let Q (z : S) := Ioc (z.val.1 - L z.val.2) z.val.1 ×ˢ ball z.val.2 (r z.val.2)
  let U (z : S) :=
    Ioo (z.val.1 - L z.val.2) (if z.val.1 = b then b + 1 else z.val.1) ×ˢ
      ball z.val.2 (r z.val.2)
  have hU (z : S) : IsOpen (U z) := isOpen_Ioo.prod isOpen_ball
  have hCover : S ⊆ ⋃ z : S, U z := by
    intro p hp
    by_cases hTop : p.1 = b
    · refine mem_iUnion.mpr ⟨⟨p, hp⟩, ?_⟩
      change p ∈ Ioo (p.1 - L p.2) (if p.1 = b then b + 1 else p.1) ×ˢ ball p.2 (r p.2)
      rw [ite_eq_left hTop]
      exact ⟨⟨sub_lt_self _ (hL _ hp.2), by linarith only [hTop]⟩, mem_ball_self (hr _ hp.2)⟩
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
      change p ∈ Ioo (t - L p.2) (if t = b then b + 1 else t) ×ˢ ball p.2 (r p.2)
      rw [ite_eq_right htb.ne]
      exact ⟨⟨hFit, hpt⟩, mem_ball_self (hr _ hp.2)⟩
  have hSub (z : S) : U z ∩ S ⊆ Q z := by
    intro p hp
    refine ⟨⟨hp.1.1.1, ?_⟩, hp.1.2⟩
    by_cases ht : z.val.1 = b
    · exact hp.2.1.2.trans_eq ht.symm
    · have h := hp.1.1.2
      change p.1 < (if z.val.1 = b then b + 1 else z.val.1) at h
      rw [ite_eq_right ht] at h
      exact h.le
  have hRep (z : S) : ∃ v, IsContinuousRepresentativeOn (Q z) u v :=
    hLocal z.val.2 z.property.2 z.val.1 z.property.1
  choose v hv using hRep
  obtain ⟨w, hw, _⟩ := continuousRepresentative_glue_relative_openCover
    (measurableSet_Ioc.prod hD.measurableSet)
    (closedTop_prod_subset_closure_interior a b D hD)
    U hU hCover u v (fun z => continuousRepresentative_restrict (hSub z) (hv z))
  exact ⟨w, hw⟩

/-- A continuous representative inherits an almost-everywhere continuous
upper bound on a set with dense interior, including its terminal face. -/
theorem abs_le_on_of_ae_of_continuousOn
    {d : ℕ} {Q : Set (SpaceTime d)} (hQ : Q ⊆ closure (interior Q))
    {u b : SpaceTime d → ℝ} (hu : ContinuousOn u Q) (hb : ContinuousOn b Q)
    (h : ∀ᵐ z ∂volume.restrict Q, |u z| ≤ b z) :
    ∀ z ∈ Q, |u z| ≤ b z := by
  have hEq : (fun z => min |u z| (b z)) =ᵐ[volume.restrict Q] fun z => |u z| :=
    h.mono fun _ hz => min_eq_left hz
  have he := Measure.eqOn_of_ae_eq hEq (hu.abs.inf hb) hu.abs hQ
  exact fun z hz => min_eq_left_iff.mp (he hz)

end MathLeanDirichletHeatKernelBounds.Internal
