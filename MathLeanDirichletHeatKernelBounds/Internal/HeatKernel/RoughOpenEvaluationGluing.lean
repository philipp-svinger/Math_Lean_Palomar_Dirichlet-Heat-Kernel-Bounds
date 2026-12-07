/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEvolutionSections
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.RelativeRepresentativeGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthRepresentative
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Geometry and operator-evaluation gluing for rough interior charts on
arbitrary bounded-open Dirichlet domains. The analytic input is local: each
closed-top chart supplies its own continuous representative, pointwise bound,
and physical space-time Hölder modulus. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped Topology

private theorem exists_small_backward_chart_radius
    {s ε δ : ℝ} (hs : 0 < s) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ 2 * r < ε ∧ (2 * r) ^ (2 * s) < δ := by
  let q := δ ^ (2 * s)⁻¹
  let r := min ε q / 4
  have he : 0 < 2 * s := by positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hδ _
  have hr : 0 < r := div_pos (lt_min hε hq) (by norm_num)
  have hsmall : 2 * r < min ε q := by dsimp only [r] at hr ⊢; linarith
  refine ⟨r, hr, hsmall.trans_le (min_le_left _ _), ?_⟩
  calc
    (2 * r) ^ (2 * s) < q ^ (2 * s) :=
      Real.rpow_lt_rpow (by positivity) (hsmall.trans_le (min_le_right _ _)) he
    _ = δ := Real.rpow_inv_rpow hδ.le he.ne'

/-- Every point of `(a,b] × Ω` has an ambient open neighborhood whose part
in the relative cylinder lies in a physical interior backward chart. At the
terminal face the chart top is exactly `b`; below it the chart top is shifted
strictly forward but remains at most `b`. The closed spatial ball is strictly
inside the open domain. -/
theorem rough_open_backward_chart_cover_exists
    {d : ℕ} {s a b : ℝ} (hs : 0 < s) (_hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let J := Ioc a b
    let S := J ×ˢ Ω
    ∃ (r : S → ℝ) (t₀ : S → ℝ) (W : S → Set (SpaceTime d)),
      (∀ i, 0 < r i) ∧
      (∀ i, a < t₀ i - (2 * r i) ^ (2 * s)) ∧
      (∀ i, t₀ i ≤ b) ∧
      (∀ i, closedBall i.val.2 (2 * r i) ⊆ Ω) ∧
      (∀ i, IsOpen (W i)) ∧
      (∀ i, i.val ∈ W i) ∧
      (∀ i, W i ∩ S ⊆
        Ioc (t₀ i - (1 / 4 : ℝ) * (r i) ^ (2 * s)) (t₀ i) ×ˢ
          ball i.val.2 (r i / 4)) := by
  intro J S
  classical
  have hSpatial (i : S) : ∃ ε : ℝ, 0 < ε ∧ ball i.val.2 ε ⊆ Ω :=
    Metric.isOpen_iff.mp hΩ i.val.2 i.property.2
  choose ε hε hBall using hSpatial
  choose r hr hSmall hTime using fun i : S =>
    exists_small_backward_chart_radius hs (hε i) (sub_pos.mpr i.property.1.1)
  let top (i : S) := min b (i.val.1 + (r i) ^ (2 * s) / 8)
  let upper (i : S) := if top i = b then b + 1 else top i
  let W (i : S) : Set (SpaceTime d) :=
    Ioo (top i - (1 / 4 : ℝ) * (r i) ^ (2 * s)) (upper i) ×ˢ
      ball i.val.2 (r i / 4)
  have hp (i : S) : 0 < (r i) ^ (2 * s) := Real.rpow_pos_of_pos (hr i) _
  have hBefore (i : S) : i.val.1 ≤ top i :=
    le_min i.property.1.2 (by linarith only [hp i])
  refine ⟨r, top, W, hr, ?_, fun i => min_le_left _ _, ?_,
    fun i => isOpen_Ioo.prod isOpen_ball, ?_, ?_⟩
  · intro i
    linarith only [hTime i, hBefore i]
  · intro i y hy
    exact hBall i (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (hSmall i)))
  · intro i
    refine ⟨⟨?_, ?_⟩, mem_ball_self (div_pos (hr i) (by norm_num))⟩
    · have h := min_le_right b (i.val.1 + (r i) ^ (2 * s) / 8)
      change top i - _ < i.val.1
      change top i ≤ _ at h
      linarith only [h, hp i]
    · by_cases hi : top i = b
      · simp only [upper, ite_eq_left hi]
        linarith only [i.property.1.2]
      · simp only [upper, ite_eq_right hi]
        have htb : i.val.1 < b := lt_of_le_of_ne i.property.1.2 (by
          intro h
          apply hi
          exact le_antisymm (min_le_left _ _) (h ▸ hBefore i))
        exact lt_min htb (by linarith only [hp i])
  · intro i p hpW
    refine ⟨⟨hpW.1.1.1, ?_⟩, hpW.1.2⟩
    by_cases hi : top i = b
    · exact hi ▸ hpW.2.1.2
    · have h := hpW.1.1.2
      change p.1 < upper i at h
      simpa only [upper, ite_eq_right hi] using h.le

/-- Glue the continuous representatives from arbitrary interior charts and
turn their common pointwise linear values into bounded linear evaluations.
The chart hypotheses below are precisely local outputs: continuous
representatives on closed-top chart sets, their `Cᵢ ‖g‖` height bounds, and
their physical mixed Hölder estimates. A continuous L² trace identifies the
glued representative with the canonical section at every time, including
`t=b`. -/
theorem rough_open_closed_top_evaluation_glue
    {d : ℕ} {s β a b : ℝ} (hs : 0 < s) (hβ : 0 < β) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    let J := Ioc a b
    let S := J ×ˢ Ω
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∀ (E : (t : ℝ) → t ∈ J → H →L[ℝ] H)
      (u : H → SpaceTime d → ℝ) (h : H → ℝ → H)
      (W D : S → Set (SpaceTime d)) (C : S → ℝ)
      (v : S → H → SpaceTime d → ℝ),
      (∀ g, ContinuousOn (h g) J) →
      (∀ (t : ℝ) (ht : t ∈ J) (g : H), h g t = E t ht g) →
      (∀ (t : ℝ) (_ht : t ∈ J) (g : H),
        (h g t : Space d → ℝ) =ᵐ[μ] fun x => u g (t, x)) →
      (∀ i, IsOpen (W i)) →
      S ⊆ ⋃ i, W i →
      (∀ i, W i ∩ S ⊆ D i) →
      (∀ i, 0 ≤ C i) →
      (∀ i g, IsContinuousRepresentativeOn (D i) (u g) (v i g)) →
      (∀ i g z, z ∈ D i → |v i g z| ≤ C i * ‖g‖) →
      (∀ i g z, z ∈ D i → ∀ w, w ∈ D i →
        |v i g z - v i g w| ≤ C i * ‖g‖ *
          (‖z.2 - w.2‖ ^ β + |z.1 - w.1| ^ (β / (2 * s)))) →
      ∃ ev : S → (H →L[ℝ] ℝ), Continuous ev ∧
        ∀ (t : ℝ) (ht : t ∈ J) (g : H), ∀ᵐ x ∂μ,
          ∀ hx : x ∈ Ω,
            ev ⟨(t, x), ⟨ht, hx⟩⟩ g = (E t ht g) x := by
  intro J S μ H E u h W D C v hPathCont hPathEq hTrace hW hCover hWD hC
    hRepChart hBoundChart hHolderChart
  classical
  let Gap (z w : SpaceTime d) :=
    ‖z.2 - w.2‖ ^ β + |z.1 - w.1| ^ (β / (2 * s))
  have hLocalRep (i : S) (g : H) :
      IsContinuousRepresentativeOn (W i ∩ S) (u g) (v i g) :=
    continuousRepresentative_restrict (hWD i) (hRepChart i g)
  have hGlue (g : H) :
      ∃ U : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn S (u g) U ∧
        ∀ i, EqOn U (v i g) (W i ∩ S) := by
    exact continuousRepresentative_glue_relative_openCover
      (measurableSet_Ioc.prod hΩ.measurableSet)
      (MathLeanDirichletHeatKernelBounds.Internal.closedTop_prod_subset_closure_interior
        a b Ω hΩ)
      W hW hCover (u g) (fun i => v i g) (fun i => hLocalRep i g)
  choose U hU hAgree using hGlue
  have hUrep (g : H) :
      U g =ᵐ[volume.restrict (Ioo a b ×ˢ Ω)] u g := by
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl) (hU g).2.symm
  have hSection (t : ℝ) (ht : t ∈ J) (g : H) :
      (fun x => U g (t, x)) =ᵐ[μ] (E t ht g : Space d → ℝ) := by
    have hAligned := continuous_evolution_sections_eq_on hab Ω hΩ J
      Ioo_subset_Ioc_self Ioc_subset_Icc_self (h g) (hPathCont g) (u g) (U g)
      (hU g).1 (hUrep g) (fun t ht => hTrace t ht g)
    have hPathAE : (h g t : Space d → ℝ) =ᵐ[μ] (E t ht g : Space d → ℝ) := by
      rw [hPathEq t ht g]
    exact (hAligned t ht).1.trans ((hTrace t ht g).symm.trans hPathAE)
  have hPoint : ∀ z : S, ∃ M : ℝ, 0 ≤ M ∧ ∀ g : H, ‖U g z.val‖ ≤ M * ‖g‖ := by
    intro z
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover z.property)
    refine ⟨C i, hC i, fun g => ?_⟩
    rw [Real.norm_eq_abs, hAgree g i ⟨hi, z.property⟩]
    exact hBoundChart i g z.val (hWD i ⟨hi, z.property⟩)
  obtain ⟨ev, hEval⟩ := continuous_sections_point_evaluation_exists Ω hΩ J
    (fun t ht => (E t ht).toLinearMap) U (fun g => (hU g).1) hSection (fun z hz => hPoint ⟨z, hz⟩)
  refine ⟨ev, ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover z.property)
    have hzS : z.val ∈ W i ∩ S := ⟨hi, z.property⟩
    have hNearby : ∀ᶠ w : S in 𝓝 z, w.val ∈ W i :=
      ((continuous_subtypeVal : Continuous (fun w : S => w.val)).tendsto z).eventually
        ((hW i).mem_nhds hi)
    have hGapCont : Continuous fun w : S => Gap w.val z.val := by
      have htime : Continuous fun w : S => w.val.1 - z.val.1 :=
        (continuous_fst.comp continuous_subtypeVal).sub continuous_const
      have hspace : Continuous fun w : S => w.val.2 - z.val.2 :=
        (continuous_snd.comp continuous_subtypeVal).sub continuous_const
      exact ((Real.continuous_rpow_const hβ.le).comp hspace.norm).add
        ((Real.continuous_rpow_const (div_nonneg hβ.le (by positivity))).comp
          (continuous_abs.comp htime))
    have hβt : 0 < β / (2 * s) := div_pos hβ (mul_pos (by norm_num) hs)
    have hGapZero : Gap z.val z.val = 0 := by
      simp [Gap, hβt.ne', hβ.ne']
    have hLe : ∀ᶠ w : S in 𝓝 z,
        ‖ev w - ev z‖ ≤ C i * Gap w.val z.val := by
      filter_upwards [hNearby] with w hw
      have hwS : w.val ∈ W i ∩ S := ⟨hw, w.property⟩
      have hGapNonneg : 0 ≤ Gap w.val z.val := by
        dsimp [Gap]
        positivity
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (hC i) hGapNonneg)
      intro g
      calc
        ‖(ev w - ev z) g‖ = |v i g w.val - v i g z.val| := by
          rw [_root_.sub_apply, hEval w g, hEval z g,
            hAgree g i hwS, hAgree g i hzS, Real.norm_eq_abs]
        _ ≤ C i * ‖g‖ * Gap w.val z.val :=
          hHolderChart i g w.val (hWD i hwS) z.val (hWD i hzS)
        _ = (C i * Gap w.val z.val) * ‖g‖ := by ring
    have hLimit : Tendsto (fun w : S => C i * Gap w.val z.val) (𝓝 z) (𝓝 0) := by
      have h : Continuous fun w : S => C i * Gap w.val z.val := continuous_const.mul hGapCont
      simpa only [hGapZero, mul_zero] using h.tendsto z
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hLe hLimit)
  · intro t ht g
    filter_upwards [hSection t ht g] with x hx hxΩ
    exact (hEval ⟨(t, x), ⟨ht, hxΩ⟩⟩ g).trans hx

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
