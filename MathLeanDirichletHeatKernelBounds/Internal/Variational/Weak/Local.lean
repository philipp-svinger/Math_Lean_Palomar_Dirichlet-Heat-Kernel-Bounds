/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! A local weak solution satisfies `IsWeakSolution` on each compactly contained time window and
bounded open spatial piece. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Set

variable {d : ℕ}

/-- A local weak solution is public on every finite time window compactly
contained in the open time set and every bounded open spatial piece of the
open spatial set. Each piece carries all clauses of `IsWeakSolution`,
including its buffer, energy and tail data, integrability, and equation for
every public test. This local predicate does not assert aggregate finiteness
over the full time or spatial set. -/
def IsLocalWeakSolution (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (Ω : Set (Space d))
    (u f : SpaceTime d → ℝ) : Prop :=
  IsOpen I ∧ IsOpen Ω ∧
    ∀ a b, a < b → Icc a b ⊆ I →
      ∀ D, IsOpen D → Bornology.IsBounded D → D ⊆ Ω →
        IsWeakSolution s K (Ioo a b) D u f

/-- Restrict a local weak solution to smaller open time and space sets. -/
theorem localWeak_restrict (s : ℝ) (K : Kernel d)
    (I J : Set ℝ) (Ω E : Set (Space d))
    (u f : SpaceTime d → ℝ)
    (h : IsLocalWeakSolution s K I Ω u f)
    (hJ : IsOpen J) (hJI : J ⊆ I)
    (hE : IsOpen E) (hEΩ : E ⊆ Ω) :
    IsLocalWeakSolution s K J E u f := by
  rcases h with ⟨_, _, hpieces⟩
  refine ⟨hJ, hE, ?_⟩
  intro a b hab hIcc D hD hDb hDE
  exact hpieces a b hab (hIcc.trans hJI) D hD hDb (hDE.trans hEΩ)

/-- An original public weak solution gives the local predicate by restricting
the original solution to each admissible window and spatial piece. -/
theorem localWeak_public_adapter (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f) :
    IsLocalWeakSolution s K I D u f := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro a b hab hIcc E hE hEb hED
  have hJI : Ioo a b ⊆ I := by
    intro t ht
    exact hIcc ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  exact IsWeakSolution.restrict s K I (Ioo a b) D E u f h
    isOpen_Ioo hJI hE hED

/-- Extract the full public weak-solution predicate on any admissible local
piece. No whole-domain bounds or converse to the local definition are
asserted. -/
theorem localWeak_public_piece (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (Ω : Set (Space d))
    (u f : SpaceTime d → ℝ)
    (h : IsLocalWeakSolution s K I Ω u f)
    {a b : ℝ} (hab : a < b) (hIcc : Icc a b ⊆ I)
    (D : Set (Space d)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hDΩ : D ⊆ Ω) :
    IsWeakSolution s K (Ioo a b) D u f :=
  h.2.2 a b hab hIcc D hD hDb hDΩ

/-- The local solution is public on the intersection of its spatial domain
with any ball, including pieces that meet the boundary of the domain. -/
theorem localWeak_ball_piece (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (Ω : Set (Space d))
    (u f : SpaceTime d → ℝ)
    (h : IsLocalWeakSolution s K I Ω u f)
    {a b : ℝ} (hab : a < b) (hIcc : Icc a b ⊆ I)
    (x₀ : Space d) (R : ℝ) :
    IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f := by
  exact localWeak_public_piece s K I Ω u f h hab hIcc
    (Ω ∩ Metric.ball x₀ R)
    (h.2.1.inter Metric.isOpen_ball)
    (Metric.isBounded_ball.subset inter_subset_right)
    inter_subset_left

/-- On the unbounded past interval `(-∞, τ)`, every window with `b < τ`
gives a public weak solution on the corresponding bounded spatial ball
piece of an arbitrary open spatial domain. This is a weak-equation
restriction, not an ancient-solution existence result. -/
theorem localWeak_past_ball_piece (s : ℝ) (K : Kernel d)
    (τ : ℝ) (Ω : Set (Space d))
    (u f : SpaceTime d → ℝ)
    (h : IsLocalWeakSolution s K (Iio τ) Ω u f)
    {a b : ℝ} (hab : a < b) (hbτ : b < τ)
    (x₀ : Space d) (R : ℝ) :
    IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f := by
  apply localWeak_ball_piece s K (Iio τ) Ω u f h hab _ x₀ R
  intro t ht
  exact lt_of_le_of_lt ht.2 hbτ

/-- A local whole-space solution is public on every finite time-window ball.
-/
theorem localWeak_wholeSpace_ball (s : ℝ) (K : Kernel d)
    (I : Set ℝ)
    (u f : SpaceTime d → ℝ)
    (h : IsLocalWeakSolution s K I (Set.univ : Set (Space d)) u f)
    {a b : ℝ} (hab : a < b) (hIcc : Icc a b ⊆ I)
    (x₀ : Space d) (R : ℝ) :
    IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u f := by
  exact localWeak_public_piece s K I Set.univ u f h hab hIcc
    (Metric.ball x₀ R) Metric.isOpen_ball Metric.isBounded_ball
    (Set.subset_univ _)

/-- A local solution on an arbitrary-normal open half-space is public on each
finite time-window ball piece. No normalization or nonzero condition on the
normal is needed for this restriction statement. -/
theorem localWeak_halfSpace_ball (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (ν : Space d)
    (u f : SpaceTime d → ℝ)
    (h : IsLocalWeakSolution s K I
      {x : Space d | 0 < inner ℝ x ν} u f)
    {a b : ℝ} (hab : a < b) (hIcc : Icc a b ⊆ I)
    (x₀ : Space d) (R : ℝ) :
    IsWeakSolution s K (Ioo a b)
      ({x : Space d | 0 < inner ℝ x ν} ∩ Metric.ball x₀ R) u f :=
  localWeak_ball_piece s K I {x : Space d | 0 < inner ℝ x ν} u f
    h hab hIcc x₀ R

end MathLeanDirichletHeatKernelBounds.Internal.Variational
