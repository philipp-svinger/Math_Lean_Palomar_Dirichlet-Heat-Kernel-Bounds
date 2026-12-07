/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! A radial smooth rounding of the upper half-ball. The first coordinate is the
normal coordinate; `d = 0` is the one-dimensional case. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric
open scoped RealInnerProductSpace

/-- A smooth positive-part surrogate, exact outside the transition interval. -/
def roundedPositivePart (t : ℝ) : ℝ := t * Real.smoothTransition (4 * t)

theorem roundedPositivePart_contDiff :
    ContDiff ℝ (⊤ : ℕ∞) roundedPositivePart :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))

theorem roundedPositivePart_zero {t : ℝ} (ht : t ≤ 0) :
    roundedPositivePart t = 0 := by
  simp [roundedPositivePart, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * t ≤ 0)]

theorem roundedPositivePart_eq {t : ℝ} (ht : 1 / 4 ≤ t) :
    roundedPositivePart t = t := by
  simp [roundedPositivePart, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 4 * t)]

theorem roundedPositivePart_nonneg (t : ℝ) : 0 ≤ roundedPositivePart t := by
  rcases le_total t 0 with ht | ht
  · rw [roundedPositivePart_zero ht]
  · exact mul_nonneg ht (Real.smoothTransition.nonneg _)

theorem roundedPositivePart_le (t : ℝ) : roundedPositivePart t ≤ max t 0 := by
  rcases le_total t 0 with ht | ht
  · rw [roundedPositivePart_zero ht, max_eq_right ht]
  · rw [max_eq_left ht]
    exact mul_le_of_le_one_right ht (Real.smoothTransition.le_one _)

/-- The signed defining function for the rounded half-ball. -/
def roundedHalfBallDefining (d : ℕ) (x : Space (d + 1)) : ℝ :=
  roundedPositivePart (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2) - x ⟨0, by omega⟩

/-- The rounded half-ball in any positive dimension, including dimension one. -/
def roundedHalfBall (d : ℕ) : Set (Space (d + 1)) :=
  {x | roundedHalfBallDefining d x < 0}

/-- The upper half-space using the first coordinate as its inward normal. -/
def roundedHalfSpace (d : ℕ) : Set (Space (d + 1)) :=
  {x | 0 < x ⟨0, by omega⟩}

theorem roundedHalfBallDefining_contDiff (d : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (roundedHalfBallDefining d) := by
  unfold roundedHalfBallDefining
  apply ContDiff.sub
  · exact roundedPositivePart_contDiff.comp
      ((contDiff_norm_sq ℝ).sub contDiff_const)
  · exact contDiff_piLp_apply (E := fun _ : Fin (d + 1) => ℝ) 2

theorem roundedHalfBall_isOpen (d : ℕ) : IsOpen (roundedHalfBall d) := by
  exact isOpen_lt (roundedHalfBallDefining_contDiff d).continuous continuous_const

theorem roundedHalfBall_flat (d : ℕ) :
    roundedHalfBall d ∩ ball (0 : Space (d + 1)) (5 / 4) =
      roundedHalfSpace d ∩ ball 0 (5 / 4) := by
  ext x
  simp only [mem_inter_iff, Set.mem_ofPred_eq, roundedHalfBall, roundedHalfSpace]
  constructor
  · rintro ⟨hx, hb⟩
    have hn : ‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2 ≤ 0 := by
      have hnorm : ‖x‖ < (5 / 4 : ℝ) := by simpa using hb
      nlinarith [norm_nonneg x]
    rw [roundedHalfBallDefining, roundedPositivePart_zero hn] at hx
    exact ⟨by linarith, hb⟩
  · rintro ⟨hx, hb⟩
    have hn : ‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2 ≤ 0 := by
      have hnorm : ‖x‖ < (5 / 4 : ℝ) := by simpa using hb
      nlinarith [norm_nonneg x]
    refine ⟨?_, hb⟩
    rw [roundedHalfBallDefining, roundedPositivePart_zero hn]
    linarith

theorem roundedHalfBall_subset_halfSpace (d : ℕ) :
    roundedHalfBall d ⊆ roundedHalfSpace d := by
  intro x hx
  have hp := roundedPositivePart_nonneg (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2)
  change roundedPositivePart (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2) - x ⟨0, by omega⟩ < 0 at hx
  change 0 < x ⟨0, by omega⟩
  linarith

/-- The cap has a uniform outer radius strictly below two. -/
theorem roundedHalfBall_subset_ball (d : ℕ) :
    roundedHalfBall d ⊆ ball (0 : Space (d + 1)) (15 / 8) := by
  intro x hx
  change roundedHalfBallDefining d x < 0 at hx
  rw [mem_ball, dist_zero_right]
  by_contra! hr
  have ht : (1 / 4 : ℝ) ≤ ‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - 15 / 8)]
  rw [roundedHalfBallDefining, roundedPositivePart_eq ht] at hx
  have hc : x ⟨0, by omega⟩ ≤ ‖x‖ := by
    exact (le_abs_self _).trans (PiLp.norm_apply_le x ⟨0, by omega⟩)
  nlinarith [mul_nonneg (by linarith : 0 ≤ ‖x‖ - 15 / 8)
    (by linarith : 0 ≤ ‖x‖ + 7 / 8)]

/-- The inner comparison radius has a fixed positive margin to the flat-patch radius. -/
theorem roundedHalfBall_inner_buffer (d : ℕ) :
    roundedHalfSpace d ∩ closedBall (0 : Space (d + 1)) (6 / 5) ⊆
      roundedHalfBall d := by
  intro x hx
  have hr : x ∈ ball (0 : Space (d + 1)) (5 / 4) := by
    rw [mem_ball, dist_zero_right]
    have h := hx.2
    rw [mem_closedBall, dist_zero_right] at h
    linarith
  have hf := Set.ext_iff.mp (roundedHalfBall_flat d) x
  exact (hf.mpr ⟨hx.1, hr⟩).1

/-- The closure of the cap has a fixed positive margin to a radius below two. -/
theorem roundedHalfBall_outer_buffer (d : ℕ) :
    closure (roundedHalfBall d) ⊆ ball (0 : Space (d + 1)) (31 / 16) := by
  have hclosed : closure (roundedHalfBall d) ⊆
      closedBall (0 : Space (d + 1)) (15 / 8) :=
    closure_minimal (roundedHalfBall_subset_ball d |>.trans ball_subset_closedBall)
      isClosed_closedBall
  intro x hx
  have hr := hclosed hx
  rw [mem_closedBall, dist_zero_right] at hr
  rw [mem_ball, dist_zero_right]
  linarith

private theorem roundedHalfBallDefining_hasFDerivAt (d : ℕ)
    (x : Space (d + 1)) :
    HasFDerivAt (roundedHalfBallDefining d)
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (deriv roundedPositivePart (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2))).comp
        (2 • innerSL ℝ x) - PiLp.proj 2 (fun _ : Fin (d + 1) => ℝ) ⟨0, by omega⟩) x := by
  have hq : HasFDerivAt
      (fun y : Space (d + 1) => ‖y‖ ^ 2 - (5 / 4 : ℝ) ^ 2)
      (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const _
  have hp : HasDerivAt roundedPositivePart
      (deriv roundedPositivePart (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2))
      (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2) :=
    ((roundedPositivePart_contDiff.differentiable (by simp)) _).hasDerivAt
  convert (hp.hasFDerivAt.comp x hq).sub
    (PiLp.proj 2 (fun _ : Fin (d + 1) => ℝ) ⟨0, by omega⟩).hasFDerivAt using 1
  · ext y
    rfl

private theorem roundedHalfBallDefining_fderiv_apply (d : ℕ)
    (x v : Space (d + 1)) :
    (fderiv ℝ (roundedHalfBallDefining d) x) v =
      deriv roundedPositivePart (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2) *
        (2 * ⟪x, v⟫) - v ⟨0, by omega⟩ := by
  rw [(roundedHalfBallDefining_hasFDerivAt d x).fderiv]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    PiLp.proj_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.toSpanSingleton_apply]
  ring

theorem roundedHalfBallDefining_eq_zero_of_frontier (d : ℕ)
    {x : Space (d + 1)} (hx : x ∈ frontier (roundedHalfBall d)) :
    roundedHalfBallDefining d x = 0 := by
  exact (frontier_lt_subset_eq (roundedHalfBallDefining_contDiff d).continuous
    continuous_const hx)

private theorem roundedPositivePart_deriv_eq {t : ℝ} (ht : 1 / 4 < t) :
    deriv roundedPositivePart t = 1 := by
  have heq : roundedPositivePart =ᶠ[nhds t] id := by
    filter_upwards [lt_mem_nhds ht] with y hy
    exact roundedPositivePart_eq (le_of_lt hy)
  rw [heq.deriv_eq]
  exact deriv_id t

/-- The smooth defining function has a nonzero differential at every boundary point. -/
theorem roundedHalfBallDefining_fderiv_ne_zero (d : ℕ)
    {x : Space (d + 1)} (hx : x ∈ frontier (roundedHalfBall d)) :
    fderiv ℝ (roundedHalfBallDefining d) x ≠ 0 := by
  intro hz
  let i : Fin (d + 1) := ⟨0, by omega⟩
  let c : ℝ := x i
  let t : ℝ := ‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2
  let a : ℝ := deriv roundedPositivePart t
  have hboundary : roundedPositivePart t = c := by
    have h := roundedHalfBallDefining_eq_zero_of_frontier d hx
    exact sub_eq_zero.mp h
  have hc0 : 0 ≤ c := hboundary ▸ roundedPositivePart_nonneg t
  have he : a * (2 * c) - 1 = 0 := by
    have h := congrArg (fun f : Space (d + 1) →L[ℝ] ℝ =>
      f (EuclideanSpace.single i (1 : ℝ))) hz
    rw [roundedHalfBallDefining_fderiv_apply] at h
    simpa [i, c, a, t, EuclideanSpace.inner_single_right] using h
  have hx' : a * (2 * ‖x‖ ^ 2) - c = 0 := by
    have h := congrArg (fun f : Space (d + 1) →L[ℝ] ℝ => f x) hz
    rw [roundedHalfBallDefining_fderiv_apply] at h
    simp only [zero_apply, real_inner_self_eq_norm_sq] at h
    exact h
  have hnorm : ‖x‖ ^ 2 = c ^ 2 := by
    calc
      ‖x‖ ^ 2 = (a * (2 * c)) * ‖x‖ ^ 2 := by nlinarith [he]
      _ = c * (a * (2 * ‖x‖ ^ 2)) := by ring
      _ = c ^ 2 := by nlinarith [hx']
  rcases le_or_gt t (1 / 4) with ht | ht
  · have hcle : c ≤ 1 / 4 := by
      rw [← hboundary]
      have hle := roundedPositivePart_le t
      rcases le_total t 0 with h0 | h0
      · rw [max_eq_right h0] at hle
        linarith
      · rw [max_eq_left h0] at hle
        linarith
    have ht0 : t ≤ 0 := by
      dsimp [t] at *
      nlinarith
    rw [roundedPositivePart_zero ht0] at hboundary
    have : c = 0 := by linarith
    simp [this] at he
  · have ha : a = 1 := roundedPositivePart_deriv_eq ht
    have hct : c = t := by rw [← hboundary, roundedPositivePart_eq (le_of_lt ht)]
    have hc' : c = 1 / 2 := by nlinarith [he]
    dsimp [t] at hct
    nlinarith [hnorm]

theorem roundedHalfBall_frontier_isCompact (d : ℕ) :
    IsCompact (frontier (roundedHalfBall d)) := by
  apply (isCompact_closedBall (0 : Space (d + 1)) (31 / 16)).of_isClosed_subset
    isClosed_frontier
  intro x hx
  have h := roundedHalfBall_outer_buffer d (frontier_subset_closure hx)
  exact ball_subset_closedBall h

/-- A uniform positive lower bound for the boundary gradient. -/
theorem roundedHalfBall_gradient_buffer (d : ℕ) :
    ∃ m : ℝ, 0 < m ∧
      ∀ x ∈ frontier (roundedHalfBall d),
        m ≤ ‖fderiv ℝ (roundedHalfBallDefining d) x‖ := by
  classical
  by_cases hne : (frontier (roundedHalfBall d)).Nonempty
  · have hcont : Continuous (fun x : Space (d + 1) =>
        ‖fderiv ℝ (roundedHalfBallDefining d) x‖) :=
      ((roundedHalfBallDefining_contDiff d).continuous_fderiv (by simp)).norm
    obtain ⟨x, hx, hmin⟩ :=
      (roundedHalfBall_frontier_isCompact d).exists_isMinOn hne hcont.continuousOn
    refine ⟨‖fderiv ℝ (roundedHalfBallDefining d) x‖,
      norm_pos_iff.mpr (roundedHalfBallDefining_fderiv_ne_zero d hx), ?_⟩
    intro y hy
    exact hmin hy
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

/-- All defining-function derivatives have dimension-dependent bounds on the fixed cap. -/
theorem roundedHalfBall_derivative_bounds (d : ℕ) :
    ∀ k : ℕ, ∃ M : ℝ, 0 < M ∧
      ∀ x ∈ closure (roundedHalfBall d),
        ‖iteratedFDeriv ℝ k (roundedHalfBallDefining d) x‖ ≤ M := by
  intro k
  have hcont : Continuous (fun x : Space (d + 1) =>
      ‖iteratedFDeriv ℝ k (roundedHalfBallDefining d) x‖) :=
    ((roundedHalfBallDefining_contDiff d).continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨x, hx, hmax⟩ :=
    (isCompact_closedBall (0 : Space (d + 1)) (31 / 16)).exists_isMaxOn
      (by exact ⟨0, by norm_num⟩) hcont.continuousOn
  refine ⟨max 1 (‖iteratedFDeriv ℝ k (roundedHalfBallDefining d) x‖),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro y hy
  exact (hmax (ball_subset_closedBall (roundedHalfBall_outer_buffer d hy))).trans
    (le_max_right _ _)

/-- In dimension one, membership is the interval inequality between the flat endpoint
and the positive root of the cap quadratic. -/
theorem roundedHalfBall_one_dimensional (x : Space 1) :
    x ∈ roundedHalfBall 0 ↔
      0 < x ⟨0, by omega⟩ ∧
        (x ⟨0, by omega⟩) ^ 2 - x ⟨0, by omega⟩ - (25 / 16 : ℝ) < 0 := by
  let c : ℝ := x ⟨0, by omega⟩
  have hn : ‖x‖ ^ 2 = c ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [c]
  have ht : ‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2 = c ^ 2 - 25 / 16 := by
    rw [hn]
    ring
  constructor
  · intro hx
    have hc : 0 < c := roundedHalfBall_subset_halfSpace 0 hx
    have hh : roundedPositivePart (c ^ 2 - 25 / 16) < c := by
      change roundedHalfBallDefining 0 x < 0 at hx
      dsimp [roundedHalfBallDefining] at hx
      rw [ht] at hx
      exact sub_neg.mp hx
    refine ⟨hc, ?_⟩
    rcases le_or_gt (c ^ 2 - 25 / 16) (1 / 4) with hsmall | hlarge
    · nlinarith
    · rw [roundedPositivePart_eq (le_of_lt hlarge)] at hh
      linarith
  · rintro ⟨hc, hquad⟩
    change 0 < c at hc
    change c ^ 2 - c - (25 / 16 : ℝ) < 0 at hquad
    have hle : roundedPositivePart (c ^ 2 - 25 / 16) < c := by
      rcases le_or_gt (c ^ 2 - 25 / 16) 0 with hnonpos | hpos
      · rw [roundedPositivePart_zero hnonpos]
        exact hc
      · have hbound := roundedPositivePart_le (c ^ 2 - 25 / 16)
        rw [max_eq_left (le_of_lt hpos)] at hbound
        linarith
    change roundedHalfBallDefining 0 x < 0
    change roundedPositivePart (‖x‖ ^ 2 - (5 / 4 : ℝ) ^ 2) - c < 0
    rw [ht]
    exact sub_neg.mpr hle

/-- In dimension one the rounded set is exactly an open interval. -/
theorem roundedHalfBall_one_dimensional_interval (x : Space 1) :
    x ∈ roundedHalfBall 0 ↔
      x ⟨0, by omega⟩ ∈ Set.Ioo (0 : ℝ) ((2 + Real.sqrt 29) / 4) := by
  let c : ℝ := x ⟨0, by omega⟩
  have hs : (Real.sqrt 29) ^ 2 = (29 : ℝ) := Real.sq_sqrt (by norm_num)
  have hspos : 2 < Real.sqrt 29 := by
    have hnonneg := Real.sqrt_nonneg 29
    nlinarith
  have hfactor : c ^ 2 - c - (25 / 16 : ℝ) =
      (c - (2 + Real.sqrt 29) / 4) * (c - (2 - Real.sqrt 29) / 4) := by
    nlinarith [hs]
  rw [roundedHalfBall_one_dimensional]
  change (0 < c ∧ c ^ 2 - c - (25 / 16 : ℝ) < 0) ↔
    (0 < c ∧ c < (2 + Real.sqrt 29) / 4)
  constructor
  · rintro ⟨hc, hquad⟩
    refine ⟨hc, ?_⟩
    rw [hfactor] at hquad
    by_contra hn
    have hnonneg : 0 ≤ c - (2 + Real.sqrt 29) / 4 := by linarith
    have := mul_nonneg hnonneg (by linarith : 0 ≤ c - (2 - Real.sqrt 29) / 4)
    linarith
  · rintro ⟨hc, hupper⟩
    refine ⟨hc, ?_⟩
    rw [hfactor]
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)

/-- The origin lies on the actual flat boundary, in every positive dimension. -/
theorem roundedHalfBall_origin_frontier (d : ℕ) :
    (0 : Space (d + 1)) ∈ frontier (roundedHalfBall d) := by
  rw [(roundedHalfBall_isOpen d).frontier_eq]
  refine ⟨?_, ?_⟩
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    have hδsmall : δ ≤ 1 / 2 := min_le_right _ _
    have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    let i : Fin (d + 1) := ⟨0, by omega⟩
    let y : Space (d + 1) := EuclideanSpace.single i δ
    have hnorm : ‖y‖ = δ := by simp [y, abs_of_pos hδ]
    have hy : y ∈ roundedHalfBall d := by
      have hflat := Set.ext_iff.mp (roundedHalfBall_flat d) y
      apply (hflat.mpr ?_).1
      constructor
      · change 0 < y i
        simp [y, i, hδ]
      · rw [mem_ball, dist_zero_right, hnorm]
        linarith
    refine ⟨y, hy, ?_⟩
    rw [dist_zero_left, hnorm]
    exact hδε
  · change ¬ roundedHalfBallDefining d 0 < 0
    have hz : roundedHalfBallDefining d 0 = 0 := by
      simp only [roundedHalfBallDefining, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_sub, PiLp.zero_apply, sub_zero]
      exact roundedPositivePart_zero (by norm_num)
    simp [hz]

end MathLeanDirichletHeatKernelBounds.Internal
