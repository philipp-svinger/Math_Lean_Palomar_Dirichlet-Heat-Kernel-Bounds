/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfCompactPositivity
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfVariableComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! One donor amplitude works for all translated Hopf barriers at a fixed radius. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- One positive amplitude controls the original solution on the entire
interior donor slab at the chosen physical radius. -/
theorem hopf_uniform_donor_slab_lower_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U : SpaceTime d → ℝ) {R : ℝ}
    (hR : 0 < R)
    (hTimeGap : R ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s)) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let a := -((3 / 4 : ℝ) ^ (2 * s))
    let b := -((1 / 2 : ℝ) ^ (2 * s)) - R ^ (2 * s)
    let E := closedBall (0 : Space d) (7 / 8) ∩ {x | R ≤ boundaryDistance Ω x}
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
    mixedLpNorm q r J D f < ∞ → tailTimeNorm p J s (1 / 2) 0 u < ∞ →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
    IsContinuousRepresentativeOn (cylinder s univ 1) u U →
    (∃ y ∈ Ω ∩ ball (0 : Space d) (1 / 2), 0 < U (a, y)) →
    ∃ c : ℝ, 0 < c ∧ ∀ᵐ z ∂volume.restrict (Ico b 0 ×ˢ E), c ≤ u z := by
  intro J B D a b E hu huZero hfNorm huTail hf₀ hu₀ hU hEarlier
  have hab : a < b := by dsimp only [a, b]; linarith only [hTimeGap]
  have hb : b < 0 :=
    (sub_lt_self _ (Real.rpow_pos_of_pos hR _)).trans
      (neg_neg_of_pos (Real.rpow_pos_of_pos (by norm_num) _))
  have haJ : -1 < a := by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
      (show 0 < 2 * s by positivity)
    dsimp only [a]
    linarith only [h]
  have hE : IsCompact E := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_infDist_pt Ωᶜ))
  have hED : E ⊆ D := by
    intro x hx
    refine ⟨?_, closedBall_subset_ball (by norm_num) hx.1⟩
    by_contra hΩ'
    exact (not_le_of_gt hR) ((boundaryDistance_zero_of_compl hΩ') ▸ hx.2)
  obtain ⟨c, hc, hC⟩ := hopf_positive_infimum_on_compact_interior_exists
    hs hs₁ hds hlower hupper hp hq hr hGap Ω hΩ K hK u f U hu huZero hfNorm huTail hf₀ hu₀ hU
    hEarlier E hE hED b hab hb
  have hSub : Ico b 0 ×ˢ E ⊆ cylinder s (univ : Set (Space d)) 1 := by
    simpa only [cylinder, univ_inter, Real.one_rpow] using
      (prod_mono (show Ico b 0 ⊆ J from fun _ ht => ⟨haJ.trans (hab.trans_le ht.1), ht.2⟩)
        (hED.trans inter_subset_right) : Ico b 0 ×ˢ E ⊆ J ×ˢ B)
  refine ⟨c, hc, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hU.2,
    ae_restrict_mem (measurableSet_Ico.prod hE.isClosed.measurableSet)] with z hEq hz
  exact (hC z hz).trans_eq hEq.symm

/-- The actual original solution dominates every variable-kernel indicator
barrier at a fixed small radius, with one positive amplitude. Its donor
balls all lie in a common compact interior region. The given barrier can
also be the one used in the freezing comparison. -/
theorem hopf_uniform_variable_barrier_comparison_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U : SpaceTime d → ℝ) {R : ℝ}
    (hR : 0 < R) (hR₀ : R ≤ 1 / 64)
    (hTimeGap : R ^ (2 * s) < (3 / 4 : ℝ) ^ (2 * s) - (1 / 2 : ℝ) ^ (2 * s)) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let a := -((3 / 4 : ℝ) ^ (2 * s))
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
    mixedLpNorm q r J D f < ∞ → tailTimeNorm p J s (1 / 2) 0 u < ∞ →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
    IsContinuousRepresentativeOn (cylinder s univ 1) u U →
    (∃ y ∈ Ω ∩ ball (0 : Space d) (1 / 2), 0 < U (a, y)) →
    ∃ c : ℝ, 0 < c ∧
      ∀ t₀ ∈ Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0,
      ∀ z₀ ∈ closedBall (0 : Space d) (3 / 4),
      ∀ y₀ : Space d, dist y₀ z₀ = 4 * R →
        (∀ x ∈ closedBall y₀ R, R ≤ boundaryDistance Ω x) →
      let a₀ := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let A := Ω ∩ ball z₀ R
      let B₀ := ball y₀ R
      ∀ (φ : SpaceTime d → ℝ) (Hφ : ℝ → Lp ℝ 2 (volume.restrict A)),
        IsWeakSolution s K I A φ 0 →
        (∀ t x, x ∉ A → φ (t, x) = B₀.indicator (fun _ => (1 : ℝ)) x) →
        ContinuousOn Hφ (Icc a₀ t₀) → Hφ a₀ = 0 →
        (∀ t ∈ Icc a₀ t₀, (Hφ t : Space d → ℝ) =ᵐ[volume.restrict A] fun x => φ (t, x)) →
        (fun z => c * φ z) ≤ᵐ[volume.restrict (I ×ˢ univ)] u := by
  intro J B D a hu huZero hfNorm huTail hf₀ hu₀ hU hEarlier
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  let b := -((1 / 2 : ℝ) ^ (2 * s)) - R ^ (2 * s)
  have hab : a < b := by dsimp only [a, b]; linarith only [hTimeGap]
  have haJ : -1 < a := by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
      (show 0 < 2 * s by positivity)
    dsimp only [a]
    linarith only [h]
  let E := closedBall (0 : Space d) (7 / 8) ∩ {x | R ≤ boundaryDistance Ω x}
  obtain ⟨c, hc, hC⟩ := hopf_uniform_donor_slab_lower_exists
    hs hs₁ hds hlower hupper hp hq hr hGap Ω hΩ K hK u f U hR hTimeGap
    hu huZero hfNorm huTail hf₀ hu₀ hU hEarlier
  refine ⟨c, hc, ?_⟩
  intro t₀ ht₀ z₀ hz₀ y₀ hSep hDepth a₀ I A B₀ φ Hφ hφ hExt hHφ hHφa hHφRep
  have hLeft : b ≤ a₀ := sub_le_sub_right ht₀.1.le _
  have hStrip : Icc a₀ t₀ ⊆ J := fun _ ht =>
    ⟨haJ.trans_le (hab.le.trans (hLeft.trans ht.1)), ht.2.trans_lt ht₀.2⟩
  have hIJ : I ⊆ J := fun _ ht => hStrip (Ioo_subset_Icc_self ht)
  have hClosedB : closedBall z₀ R ⊆ B := by
    intro x hx
    exact mem_ball.mpr ((dist_triangle x z₀ 0).trans_lt (by
      linarith only [mem_closedBall.mp hx, mem_closedBall.mp hz₀, hR₀]))
  have hA : A ⊆ D := fun _ hx => ⟨hx.1, hClosedB (ball_subset_closedBall hx.2)⟩
  have hDonor : B₀ ⊆ E := by
    intro x hx
    have hxc := ball_subset_closedBall hx
    refine ⟨mem_closedBall.mpr ((dist_triangle x y₀ 0).trans ?_), hDepth x hxc⟩
    have hTC := dist_triangle y₀ z₀ (0 : Space d)
    linarith only [hTC, hSep, mem_closedBall.mp hz₀, mem_closedBall.mp hxc, hR₀]
  have hU' : IsContinuousRepresentativeOn (J ×ˢ B) u U := by
    simpa only [J, B, cylinder, univ_inter, Real.one_rpow] using hU
  have hIco : I ⊆ Ico b 0 := fun _ ht => ⟨hLeft.trans ht.1.le, ht.2.trans ht₀.2⟩
  have hDonorLower : ∀ᵐ w ∂volume.restrict (I ×ˢ B₀), c ≤ u w :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hIco hDonor) hC
  have ha₀ : a₀ < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have huA := IsWeakSolution.restrict s K J I D A u f hu isOpen_Ioo hIJ (hΩ.inter isOpen_ball) hA
  have hRep : ∀ᵐ t ∂volume.restrict I, (Hφ t : Space d → ℝ) =ᵐ[volume.restrict A]
      fun x => φ (t, x) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with t ht
    exact hHφRep t (Ioo_subset_Icc_self ht)
  exact hopf_variable_barrier_le_original hd hs hs₁ ha₀ hlower hupper measurableSet_ball
    (isCompact_closedBall z₀ R) (inter_subset_right.trans ball_subset_closedBall) K hK u f U φ
    hc.le huA (ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ Subset.rfl) hu₀)
    (ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ hA) hf₀) hDonorLower
    (hU'.1.mono (prod_mono hStrip hClosedB))
    (ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ (hA.trans inter_subset_right)) hU'.2)
    hφ hExt Hφ hHφ hHφa hRep

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
