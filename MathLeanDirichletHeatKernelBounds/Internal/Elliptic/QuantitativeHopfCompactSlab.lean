/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfCompactRelay
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfTerminalPhysicalPositivity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! Quantitative lower bounds on the interior donor slab through time zero. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A positive seed rectangle bounds the solution on the whole later
fixed-depth slab, including arbitrary times approaching zero. The geometry
and the earlier-time margins determine the positive factor. -/
theorem nonnegative_solution_quantitative_lower_on_interior_slab_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) {j a b w₀ r₀ rTarget : ℝ}
    (hja : j < a) (hab : a < b) (hb : b < 0)
    (hw₀ : 0 < w₀) (hr₀ : 0 < r₀) (hrTarget : 0 < rTarget) :
    ∃ L : ℝ, 0 < L ∧
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let J' := Ioo j 0
    J' ⊆ J →
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
    ∀ (u f U : SpaceTime d → ℝ),
      IsWeakSolution s K J D u f → mixedLpNorm q r J D f < ∞ →
      (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
      (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
      IsContinuousRepresentativeOn (J ×ˢ B) u U →
      eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p (volume.restrict J') < ∞ →
      ∀ (y₀ : Space d) (c₀ : ℝ), 0 < c₀ → ball y₀ r₀ ⊆ D →
        (∀ z ∈ Ioo (a - w₀) (a + w₀) ×ˢ ball y₀ r₀, c₀ ≤ U z) →
      ∀ t ∈ Ico b 0, ∀ x : Space d, ball x rTarget ⊆ D → L * c₀ ≤ U (t, x) := by
  have hExp : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast (hExp.trans hds)
  obtain ⟨δ, C, hδ, hδ₁, hC, hTerminal⟩ :=
    nonnegative_solution_lower_to_physical_terminal_time_exists
      hs hs₁ hds hlower hupper hp hq hr hGap
  let R := min (rTarget / 8) (min (1 / 4 : ℝ) ((-b / 2) ^ (2 * s)⁻¹))
  have hBhalf : 0 < -b / 2 := half_pos (neg_pos.mpr hb)
  have hR : 0 < R := lt_min (by positivity) (lt_min (by norm_num) (Real.rpow_pos_of_pos hBhalf _))
  have hRtarget : R ≤ rTarget / 8 := min_le_left _ _
  have hR₁ : R ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  let k := R ^ (2 * s)
  have hk : 0 < k := Real.rpow_pos_of_pos hR _
  have hkb : k ≤ -b / 2 := (Real.rpow_le_rpow hR.le
    ((min_le_right _ _).trans (min_le_right _ _)) hExp.le).trans_eq
      (Real.rpow_inv_rpow hBhalf.le hExp.ne')
  let a₁ := -δ * k
  let c := a₁ / 2
  have ha₁ : a₁ ∈ Icc b c := by
    have hProduct : 0 < δ * k := mul_pos hδ hk
    have hProductK := mul_le_of_le_one_left hk.le hδ₁.le
    constructor <;> dsimp only [a₁, c] <;> linarith only [hProduct, hProductK, hkb, hb]
  have hc : c < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hδ) hk)
    (by norm_num)
  obtain ⟨L, hL, hRelay⟩ := nonnegative_solution_quantitative_lower_on_buffered_interior_slab_exists
    hs hs₁ hds hlower hupper hp hq hr hGap Ω hja hab hc hw₀ hr₀ (half_pos hrTarget)
  have hCL : 0 < C * L := mul_pos hC hL
  refine ⟨min L (C * L), lt_min hL hCL, ?_⟩
  intro J B D J' hJ' K hK u f U hu hF hf₀ hu₀ hU hTail y₀ c₀ hc₀ hSeedFit hSeed t ht x hx
  have hLower := hRelay hJ' K hK u f U hu hF hf₀ hu₀ hU hTail y₀ c₀ hc₀ hSeedFit hSeed
  by_cases ht' : t ≤ c
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hc₀.le).trans
      (hLower t ⟨ht.1, ht'⟩ x ((ball_subset_ball (by linarith only [hrTarget])).trans hx))
  · let I := backwardInterval s 0 R
    let E := ball x (4 * R)
    have hIJ' : I ⊆ J' := Ioo_subset_Ioo
      (show j ≤ 0 - k by linarith only [hja, hab, hb, hkb]) le_rfl
    have hIJ := hIJ'.trans hJ'
    have hED : E ⊆ D := (ball_subset_ball (by linarith only [hRtarget, hrTarget])).trans hx
    have hxB : x ∈ B := (hx (mem_ball_self hrTarget)).2
    have hxNorm : ‖x‖ ≤ 1 := (by simpa only [B, mem_ball, dist_zero_right] using hxB : ‖x‖ < 1).le
    have huJ' : AEStronglyMeasurable u (volume.restrict (J' ×ˢ (univ : Set (Space d)))) :=
      hu.2.2.2.1.mono_measure (Measure.restrict_mono (Set.prod_mono hJ' le_rfl) le_rfl)
    have hTailAt (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) : tailTimeNorm p I s ρ x u < ∞ := by
      have h := Interior.tailTimeNorm_le_uniform_weightedTailTimeNorm hd hs hρ hρ₁ x hxNorm p J' u
        huJ'
      exact ((eLpNorm_mono_measure _ (Measure.restrict_mono hIJ' le_rfl)).trans h).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTail)
    have hStart (y : Space d) (hy : y ∈ closedBall x R) : L * c₀ ≤ U (0 - δ * R ^ (2 * s), y) := by
      have hSmall : ball y (rTarget / 2) ⊆ D := by
        intro z hz
        apply hx
        exact mem_ball.mpr ((dist_triangle z y x).trans_lt
          (by linarith only [mem_ball.mp hz, mem_closedBall.mp hy, hRtarget, hrTarget]))
      have h := hLower a₁ ha₁ y hSmall
      simpa only [a₁, k, zero_sub, neg_mul] using h
    have hUterm := continuousRepresentative_restrict (Set.prod_mono hIJ (hED.trans
      inter_subset_right)) hU
    have hLowerT := hTerminal K hK 0 x hR u f U
      (IsWeakSolution.restrict s K J I D E u f hu isOpen_Ioo hIJ isOpen_ball hED)
      ((Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hED hu.2.2.2.2.1).trans_lt
        hF)
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ hED) hf₀)
      (ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ le_rfl) hu₀)
      (hTailAt R hR (hR₁.trans (by norm_num))) (hTailAt (2 * R) (by positivity) (by linarith only
        [hR₁]))
      hUterm (L * c₀) (mul_pos hL hc₀) hStart
    have hFinal : C * (L * c₀) ≤ U (t, x) := by
      apply hLowerT
      refine ⟨⟨?_, ht.2⟩, mem_ball_self (half_pos hR)⟩
      have htc : c < t := lt_of_not_ge ht'
      simpa only [c, a₁, k, zero_sub, neg_mul, neg_div] using htc
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hc₀.le).trans
      (by simpa only [mul_assoc] using hFinal)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
