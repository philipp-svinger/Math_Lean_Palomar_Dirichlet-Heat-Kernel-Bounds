/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfTerminalPhysicalPositivity
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfStrictPositivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.WeightedTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedOriginalDataWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import Mathlib.Data.Finset.Max

/-! Uniform interior positivity through the terminal time on compact sets. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Interior Variational.Applications
open scoped ENNReal

private theorem compact_time_terminal_lower_bound {d : ℕ}
    {E D : Set (Space d)} (hE : IsCompact E) (hED : E ⊆ D)
    {a b : ℝ} (hab : a < b) (hb : b < 0) (U : SpaceTime d → ℝ)
    (hU : ContinuousOn U (Ioo a 0 ×ˢ D))
    (hPos : ∀ z ∈ Ioo a 0 ×ˢ D, 0 < U z)
    (hLocal : ∀ x ∈ E, ∃ r η L : ℝ, 0 < r ∧ 0 < η ∧ 0 < L ∧
      ∀ z ∈ Ioo (-η) 0 ×ˢ ball x r, L ≤ U z) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Ico b 0 ×ˢ E, c ≤ U z := by
  classical
  by_cases hEn : E.Nonempty
  · have hL (x : E) := hLocal x x.property
    choose r η L hr hη hL₀ hLower using hL
    have hCover : E ⊆ ⋃ x : E, ball (x : Space d) (r x) := by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr ⟨x, hx⟩)⟩
    obtain ⟨T, hT⟩ := hE.elim_finite_subcover (fun x : E => ball (x : Space d) (r x))
      (fun _ => isOpen_ball) hCover
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hEn
      obtain ⟨y, hy⟩ := mem_iUnion.mp (hT hx)
      exact ⟨y, (mem_iUnion.mp hy).1⟩
    obtain ⟨xmin, _, hMin⟩ := T.exists_min_image (fun y => min (η y) (L y)) hTne
    let m := min (η xmin) (L xmin)
    have hm : 0 < m := lt_min (hη xmin) (hL₀ xmin)
    have hCommon (y : E) (hy : y ∈ T) : m ≤ η y ∧ m ≤ L y :=
      ⟨(hMin y hy).trans (min_le_left _ _), (hMin y hy).trans (min_le_right _ _)⟩
    let b' := max b (-m / 2)
    have hbb' : b ≤ b' := le_max_left _ _
    have hb' : b' < 0 := max_lt hb (by linarith only [hm])
    have hSub : Icc b b' ×ˢ E ⊆ Ioo a 0 ×ˢ D := by
      intro z hz
      exact ⟨⟨hab.trans_le hz.1.1, hz.1.2.trans_lt hb'⟩, hED hz.2⟩
    have hNonempty : (Icc b b' ×ˢ E).Nonempty :=
      (nonempty_Icc.mpr hbb').prod hEn
    obtain ⟨z₀, hz₀, hM⟩ := (isCompact_Icc.prod hE).exists_isMinOn hNonempty (hU.mono hSub)
    let c := min m (U z₀)
    have hc : 0 < c := lt_min hm (hPos z₀ (hSub hz₀))
    refine ⟨c, hc, fun z hz => ?_⟩
    by_cases ht : z.1 ≤ b'
    · exact (min_le_right _ _).trans (hM ⟨⟨hz.1.1, ht⟩, hz.2⟩)
    · obtain ⟨y, hy⟩ := mem_iUnion.mp (hT hz.2)
      obtain ⟨hyT, hyB⟩ := mem_iUnion.mp hy
      have hyTime : -η y < z.1 := by
        have hmη := (hCommon y hyT).1
        have hbt : -m / 2 < z.1 := (le_max_right b (-m / 2)).trans_lt (lt_of_not_ge ht)
        linarith only [hmη, hm, hbt]
      exact (min_le_left _ _).trans
        ((hCommon y hyT).2.trans (hLower y z ⟨⟨hyTime, hz.1.2⟩, hyB⟩))
  · exact ⟨1, one_pos, fun z hz => (hEn ⟨z.2, hz.2⟩).elim⟩

/-- The original nonnegative solution has a positive infimum on every compact
interior donor slab lying after the earlier positive value. The time interval
can end at the original terminal time. -/
theorem hopf_positive_infimum_on_compact_interior_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U : SpaceTime d → ℝ) :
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
    ∀ (E : Set (Space d)), IsCompact E → E ⊆ D →
      ∀ b : ℝ, a < b → b < 0 → ∃ c : ℝ, 0 < c ∧ ∀ z ∈ Ico b 0 ×ˢ E, c ≤ U z := by
  intro J B D a hu huZero hF hT hf₀ hu₀ hU hEarlier E hE hED b hab hb
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  have hPos := hopf_strict_positivity_of_positive_earlier hs hs₁ hds hlower hupper hp hq hr hGap
    Ω hΩ K hK u f U hu huZero hF hT hf₀ hu₀ hU hEarlier
  have haJ : -1 < a := by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) hs₂
    dsimp only [a]
    linarith only [h]
  have hU' : IsContinuousRepresentativeOn (J ×ˢ B) u U := by
    simpa only [J, B, cylinder, univ_inter, Real.one_rpow] using hU
  have hD : IsOpen D := hΩ.inter isOpen_ball
  let τ : ℝ := 7 / 8
  let Jτ := backwardInterval s 0 τ
  have hτHalf : 1 / 2 ≤ τ := by norm_num [τ]
  have hτ₁ : τ < 1 := by norm_num [τ]
  obtain ⟨_, _, hWeight⟩ := publicWeak_buffered_weightedTail_original_L2_bound
    hd hs hs₁ hds q r hq hr hGap' lower upper hlower hupper
  obtain ⟨hMass, hMassFin⟩ := unit_weak_l2_norm_eq_and_finite Ω hΩ K u f hu huZero
  have hData : eLpNorm u 2 (volume.restrict (J ×ˢ B)) +
      tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hMass.trans_lt hMassFin, hT⟩, hF⟩
  have hWeighted : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict Jτ) < ∞ :=
    (hWeight τ hτHalf hτ₁ p hp Ω hΩ K hK u f hu huZero hF hT).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hData)
  apply compact_time_terminal_lower_bound hE hED hab hb U
    (hU'.1.mono (prod_mono (Ioo_subset_Ioo_left haJ.le) inter_subset_right)) hPos
  intro x hxE
  have hxD := hED hxE
  obtain ⟨r₀, hr₀, hBall⟩ := Metric.isOpen_iff.mp hD x hxD
  let R := min (1 / 8 : ℝ) (r₀ / 8)
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hR₈ : R ≤ 1 / 8 := min_le_left _ _
  have hR₀ : R ≤ r₀ / 8 := min_le_right _ _
  let I := backwardInterval s 0 R
  let D₄ := ball x (4 * R)
  have hD₄ : D₄ ⊆ D := (ball_subset_ball (by linarith only [hR₀, hr₀])).trans hBall
  have hIτ : I ⊆ Jτ := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow hR.le (by dsimp only [τ]; linarith only [hR₈]) hs₂.le) _)
    le_rfl
  have hIa : I ⊆ Ioo a 0 := by
    have hR' : R ≤ (3 / 4 : ℝ) := by linarith only [hR₈]
    change Ioo (0 - R ^ (2 * s)) 0 ⊆ Ioo a 0
    apply Ioo_subset_Ioo _ le_rfl
    dsimp only [a]
    linarith only [Real.rpow_le_rpow hR.le hR' hs₂.le]
  have hIJ : I ⊆ J := hIa.trans (Ioo_subset_Ioo_left haJ.le)
  have hu₄ := IsWeakSolution.restrict s K J I D D₄ u f hu isOpen_Ioo hIJ isOpen_ball hD₄
  have hf₄ := (frozen_mixed_source_norm_mono q r hIJ hD₄ hu.2.2.2.2.1).trans_lt hF
  have hW : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict I) < ∞ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono hIτ le_rfl)).trans_lt hWeighted
  have hTail (ρ : ℝ) (hρ : 0 < ρ) : tailTimeNorm p I s ρ x u < ∞ :=
    tailTimeNorm_lt_top_of_weightedTailTimeLp hd hs hρ x p I u hu₄.2.2.2.1 hW
  have hDU : I ×ˢ D₄ ⊆ J ×ˢ B := prod_mono hIJ (hD₄.trans inter_subset_right)
  obtain ⟨η, L, hη, hL, _, hLower⟩ :=
    nonnegative_solution_positive_to_physical_terminal_time_exists hs hs₁ hds hlower hupper
      hp hq hr hGap K hK 0 x hR u f U hu₄ hf₄
      (ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ hD₄) hf₀)
      (ae_restrict_of_ae_restrict_of_subset (prod_mono hIJ Subset.rfl) hu₀)
      (hTail R hR) (hTail (2 * R) (by positivity))
      ⟨hU'.1.mono hDU, ae_restrict_of_ae_restrict_of_subset hDU hU'.2⟩
      (fun z hz => hPos z ((prod_mono hIa hD₄) hz))
  exact ⟨R / 2, η, L, half_pos hR, hη, hL, by simpa only [zero_sub] using hLower⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
