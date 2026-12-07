/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfExteriorBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! A single variable barrier for the backward comparison and weak Harnack. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- The actual backward barrier and its genuine closed trace can be
restricted from a solution on a longer interval. The extension just uses
global ellipticity. The same solution supplies the data on the backward
interval for both exterior comparison and the freezing estimate. -/
theorem hopf_extended_variable_barrier_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (t₀ : ℝ) (x₀ y₀ : Space d)
    {R : ℝ} (hR : 0 < R) (hSep : 4 * R ≤ dist y₀ x₀)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let a := t₀ - R ^ (2 * s)
    let b := t₀ + R ^ (2 * s)
    let I := backwardInterval s t₀ R
    let D := Ω ∩ ball x₀ R
    let B := ball y₀ R
    let g := B.indicator (fun _ => (1 : ℝ))
    ∃ (φ : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K (Ioo a b) D φ 0 ∧ IsWeakSolution s K I D φ 0 ∧
      (∀ t x, x ∉ D → φ (t, x) = g x) ∧ (∀ x, φ (a, x) = g x) ∧
      (∀ z : SpaceTime d, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ t x, x ∈ ball x₀ (2 * R) \ D → φ (t, x) = 0) ∧
      ContinuousOn H (Icc a t₀) ∧ H a = 0 ∧
      (∀ t ∈ Icc a t₀, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x)) ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x))) < ∞ := by
  intro a b I D B g
  have ht : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hb : t₀ < b := lt_add_of_pos_right t₀ ht
  have ha : a < t₀ := sub_lt_self t₀ ht
  obtain ⟨φ, H, hφ, hExt, hInit, hRange, hZero, hH, hH₀, hSections, hEnergy, _, _⟩ :=
    hopf_exterior_ball_barrier_on_interval_exists hd hs hs₁ hlower hupper Ω hΩ
      a b (ha.trans hb) x₀ y₀ hR hSep K hK
  have hI : I ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hb.le
  have hClosed : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc le_rfl hb.le
  have hφI := IsWeakSolution.restrict s K (Ioo a b) I D D φ 0 hφ isOpen_Ioo hI
    (hΩ.inter isOpen_ball) Subset.rfl
  exact ⟨φ, H, hφ, hφI, hExt, hInit, hRange, hZero, hH.mono hClosed, hH₀,
    fun t ht => hSections t (hClosed ht), (lintegral_mono_set hI).trans_lt hEnergy⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
