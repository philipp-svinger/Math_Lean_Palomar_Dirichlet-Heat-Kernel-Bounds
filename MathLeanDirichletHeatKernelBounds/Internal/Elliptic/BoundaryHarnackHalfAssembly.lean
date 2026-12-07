/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackInteriorQuotient
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffHalfPatch
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderRepresentativeCover

/-! Combine the interior estimate and the physical boundary chart estimates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The normalized original data and the quantitative lower bound used by
both branches of the covering argument. -/
structure BoundaryHarnackUnitProblem
    {d : ℕ} (s σ lower upper : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d)) (L : ℝ) where
  K : Kernel d
  elliptic : IsEllipticKernel s lower upper K
  holder : IsHolderKernelOn s σ upper (cylinder s univ 1) K
  u₁ : SpaceTime d → ℝ
  u₂ : SpaceTime d → ℝ
  f₁ : SpaceTime d → ℝ
  f₂ : SpaceTime d → ℝ
  U₂ : SpaceTime d → ℝ
  weak₁ : IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₁ f₁
  weak₂ : IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₂ f₂
  zero₁ : u₁ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0
  zero₂ : u₂ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0
  norm₁ : eLpNorm u₁ 2 (volume.restrict (cylinder s Ω 1)) +
    tailTimeNorm p (Ioo (-1) 0) s (1 / 2) 0 u₁ +
    mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₁ ≤ 1
  norm₂ : eLpNorm u₂ 2 (volume.restrict (cylinder s Ω 1)) +
    tailTimeNorm p (Ioo (-1) 0) s (1 / 2) 0 u₂ +
    mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₂ ≤ 1
  representative : IsContinuousRepresentativeOn (cylinder s univ 1) u₂ U₂
  lower : ∀ z ∈ cylinder s Ω (5 / 8), L * boundaryDistance Ω z.2 ^ s ≤ U₂ z

/-- Local boundary chart bounds suffice to close the half-cylinder
estimate. Interior points use the exact order-`s` estimates and the same
quantitative denominator. A finite cover fixes the constant before data. -/
theorem boundary_harnack_half_holder_of_boundary_charts_exists
    {d : ℕ} {s α σ β lower upper L : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hβ : 0 < β) (hβs : β ≤ s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hL : 0 < L)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    let Q := cylinder s Ω (1 / 2)
    let Data := BoundaryHarnackUnitProblem s σ lower upper p q r Ω L
    (∀ z ∈ closure Q, z.2 ∈ frontier Ω →
      ∃ (W P : Set (SpaceTime d)) (C : ℝ),
        IsOpen W ∧ z ∈ W ∧ Q ∩ W ⊆ P ∧ 0 < C ∧
        ∀ a : Data, ∃ V : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn P (fun w => a.u₁ w / a.u₂ w) V ∧
          parabolicHolderNorm s β (closure P) V ≤ ENNReal.ofReal C) →
    ∃ C : ℝ, 0 < C ∧ ∀ a : Data, ∃ V : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn Q (fun w => a.u₁ w / a.u₂ w) V ∧
      ContinuousOn V (closure Q) ∧ parabolicHolderNorm s β (closure Q) V ≤ ENNReal.ofReal C := by
  intro Q Data hBoundary
  have hQopen : IsOpen Q := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hGeometry : closure Q ⊆ Icc (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ
      (closure Ω ∩ closedBall (0 : Space d) (1 / 2)) :=
    closure_minimal (Set.prod_mono Ioo_subset_Icc_self
      (inter_subset_inter subset_closure ball_subset_closedBall))
      (isClosed_Icc.prod (isClosed_closure.inter isClosed_closedBall))
  have hCompact : IsCompact (closure Q) := by
    have h := hGeometry.trans (Set.prod_mono Subset.rfl inter_subset_right)
    exact (isCompact_Icc.prod (isCompact_closedBall (0 : Space d) (1 / 2))).of_isClosed_subset
      isClosed_closure h
  have hQsub : Q ⊆ cylinder s (univ : Set (Space d)) 1 := by
    have hRad : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num)
      (by positivity)
    refine Set.prod_mono (Ioo_subset_Ioo_left ?_) ?_
    · simpa only [Real.one_rpow] using neg_le_neg hRad
    · exact inter_subset_inter (subset_univ Ω) (ball_subset_ball (by norm_num))
  have hQenlarged : Q ⊆ cylinder s Ω (5 / 8) := by
    change cylinder s Ω (1 / 2) ⊆ cylinder s Ω (5 / 8)
    rw [← centeredCylinder_zero_eq s Ω (1 / 2), ← centeredCylinder_zero_eq s Ω (5 / 8)]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  obtain ⟨Creg, hCreg, hReg⟩ := sharp_boundary_holder_on_closed_half_of_local_kernel_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hp hq hr hGap Ω hΩ
  apply parabolicHolder_representative_of_local_data_bounds_exists hs hβ Q hQopen hCompact
    (fun a : Data => fun w => a.u₁ w / a.u₂ w)
  intro z hz
  by_cases hx : z.2 ∈ Ω
  · let depth := boundaryDistance Ω z.2 / 2
    have hDepth : 0 < depth := half_pos (boundaryDistance_pos hΩ.1 hΩc hx)
    let W := {w : SpaceTime d | depth < boundaryDistance Ω w.2}
    let P := Q ∩ W
    have hW : IsOpen W := isOpen_lt continuous_const ((continuous_infDist_pt Ωᶜ).comp
      continuous_snd)
    have hzW : z ∈ W := half_lt_self (boundaryDistance_pos hΩ.1 hΩc hx)
    obtain ⟨C, hC, hInside⟩ := boundary_harnack_inside_holder_exists hs hβ hβs hDepth hCreg hL Ω
      hΩ.1
    refine ⟨W, P, C, hW, hzW, Subset.rfl, hC, ?_⟩
    intro a
    have hFin₁ := ENNReal.add_lt_top.mp (a.norm₁.trans_lt ENNReal.one_lt_top)
    have hFin₂ := ENNReal.add_lt_top.mp (a.norm₂.trans_lt ENNReal.one_lt_top)
    have hT₁ := (ENNReal.add_lt_top.mp hFin₁.1).2
    have hT₂ := (ENNReal.add_lt_top.mp hFin₂.1).2
    obtain ⟨U₁, hU₁, _, hN₁⟩ := hReg a.K a.elliptic a.holder a.u₁ a.f₁ a.weak₁ a.zero₁ hT₁ hFin₁.2
    obtain ⟨U₂, hU₂, _, hN₂⟩ := hReg a.K a.elliptic a.holder a.u₂ a.f₂ a.weak₂ a.zero₂ hT₂ hFin₂.2
    have hAgree := continuousRepresentative_unique hQopen hU₂
      (continuousRepresentative_restrict hQsub a.representative)
    have hLower : ∀ w ∈ Q, L * boundaryDistance Ω w.2 ^ s ≤ U₂ w := by
      intro w hw
      rw [hAgree hw]
      exact a.lower w (hQenlarged hw)
    obtain ⟨V, hV, _, hNorm⟩ := hInside a.u₁ a.u₂ U₁ U₂ hU₁ hU₂
      (hN₁.trans (by simpa only [mul_one] using mul_le_mul' le_rfl a.norm₁))
      (hN₂.trans (by simpa only [mul_one] using mul_le_mul' le_rfl a.norm₂)) hLower
    exact ⟨V, hV, hNorm⟩
  · have hFront : z.2 ∈ frontier Ω := by
      rw [hΩ.1.frontier_eq]
      exact ⟨(hGeometry hz).2.1, hx⟩
    exact hBoundary z hz hFront

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
