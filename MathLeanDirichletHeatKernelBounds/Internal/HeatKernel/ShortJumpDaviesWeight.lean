/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TruncatedWeightedEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The clipped-distance Davies weight for the actual short-jump evolution. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Metric Variational
open scoped ENNReal NNReal InnerProductSpace

/-- The time-to-space ratio used in the fixed short-jump Davies choice. -/
def shortJumpDaviesRatio (ρ s δ : ℝ) : ℝ := ρ ^ (2 * s) / δ

/-- The clipped-distance exponential slope at time length `δ`. -/
def shortJumpDaviesKappa (ρ s δ : ℝ) : ℝ :=
  Real.log (shortJumpDaviesRatio ρ s δ) / (4 * ρ)

theorem shortJumpDaviesRatio_ge_one {ρ s δ : ℝ} (hδ : 0 < δ)
    (hδρ : δ ≤ ρ ^ (2 * s)) :
    1 ≤ shortJumpDaviesRatio ρ s δ := by
  unfold shortJumpDaviesRatio
  exact (one_le_div hδ).2 hδρ

theorem shortJumpDaviesRatio_pos {ρ s δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    0 < shortJumpDaviesRatio ρ s δ := by
  unfold shortJumpDaviesRatio
  exact div_pos (Real.rpow_pos_of_pos hρ _) hδ

theorem shortJumpDaviesKappa_nonneg {ρ s δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ (2 * s)) :
    0 ≤ shortJumpDaviesKappa ρ s δ := by
  unfold shortJumpDaviesKappa
  exact div_nonneg (Real.log_nonneg (shortJumpDaviesRatio_ge_one hδ hδρ))
    (by positivity)

/-- The fixed slope spends at most unit short-jump energy over time `δ`.
The logarithmic estimate is applied to the exact fourth real power of the
Davies ratio. -/
theorem shortJumpDaviesKappa_cost {ρ s δ : ℝ} (hρ : 0 < ρ)
    (hδ : 0 < δ) (hδρ : δ ≤ ρ ^ (2 * s)) :
    shortJumpDaviesKappa ρ s δ ^ 2 *
      Real.exp (2 * shortJumpDaviesKappa ρ s δ * ρ) *
      ρ ^ (2 - 2 * s) * δ ≤ 1 := by
  let X := shortJumpDaviesRatio ρ s δ
  let κ := Real.log X / (4 * ρ)
  let q := X ^ (1 / 2 : ℝ)
  have hXpos : 0 < X := by
    dsimp [X]
    exact shortJumpDaviesRatio_pos hρ hδ
  have hXge : 1 ≤ X := by
    dsimp [X]
    exact shortJumpDaviesRatio_ge_one hδ hδρ
  have hqpos : 0 < q := Real.rpow_pos_of_pos hXpos _
  have hqSq : q ^ 2 = X := by
    dsimp only [q]
    rw [← Real.rpow_two (X ^ (1 / 2 : ℝ)), ← Real.rpow_mul hXpos.le,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
  have hExp : Real.exp (2 * κ * ρ) = q := by
    dsimp only [q]
    rw [Real.rpow_def_of_pos hXpos]
    congr 1
    dsimp only [κ]
    field_simp [ne_of_gt hρ]
    ring
  have hδX : δ = ρ ^ (2 * s) / X := by
    dsimp [X, shortJumpDaviesRatio]
    field_simp [ne_of_gt hδ, hXpos.ne']
  have hquarter : (X ^ (1 / 4 : ℝ)) ^ 2 = X ^ (1 / 2 : ℝ) := by
    calc
      (X ^ (1 / 4 : ℝ)) ^ 2 = X ^ ((1 / 4 : ℝ) * 2) := by
        rw [← Real.rpow_two (X ^ (1 / 4 : ℝ)), ← Real.rpow_mul hXpos.le]
      _ = X ^ (1 / 2 : ℝ) := by congr 1; ring
  have hlogQuarter : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
    have hrootPos : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hXpos _
    have hrootLog := Real.log_le_sub_one_of_pos hrootPos
    have hrootLog' : Real.log (X ^ (1 / 4 : ℝ)) ≤ X ^ (1 / 4 : ℝ) :=
      hrootLog.trans (by linarith)
    rw [Real.log_rpow hXpos] at hrootLog'
    nlinarith only [hrootLog']
  have hlogSq : (Real.log X) ^ 2 ≤ 16 * q := by
    have hsq := (sq_le_sq₀ (Real.log_nonneg hXge)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (Real.rpow_nonneg hXpos.le _))).2 hlogQuarter
    calc
      (Real.log X) ^ 2 ≤ (4 * X ^ (1 / 4 : ℝ)) ^ 2 := hsq
      _ = 16 * q := by
        calc
          _ = 16 * (X ^ (1 / 4 : ℝ)) ^ 2 := by ring
          _ = 16 * q := by rw [hquarter]
  have hρpow : ρ ^ (2 - 2 * s) * ρ ^ (2 * s) = ρ ^ 2 := by
    rw [← Real.rpow_add hρ (2 - 2 * s) (2 * s),
      show (2 - 2 * s) + 2 * s = 2 by ring, Real.rpow_two]
  have hExact :
      κ ^ 2 * Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s) * δ =
        (Real.log X) ^ 2 / (16 * q) := by
    rw [hExp, hδX]
    calc
      _ = (Real.log X) ^ 2 / (16 * ρ ^ 2) * q *
          (ρ ^ (2 - 2 * s) * ρ ^ (2 * s)) / X := by
            dsimp only [κ]
            ring
      _ = (Real.log X) ^ 2 / (16 * ρ ^ 2) * q * ρ ^ 2 / X := by
            rw [hρpow]
      _ = (Real.log X) ^ 2 / 16 * (q / X) := by
            field_simp [ne_of_gt hρ, hXpos.ne']
      _ = (Real.log X) ^ 2 / (16 * q) := by
            rw [← hqSq]
            field_simp [hqpos.ne']
  change κ ^ 2 * Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s) * δ ≤ 1
  rw [hExact]
  apply (div_le_iff₀ (by positivity : 0 < 16 * q)).2
  simpa using hlogSq

/-- The clipped distance is nonpositive, hence bounded above by zero. -/
def clippedDistancePotential {d : ℕ} (y : Space d) (σ : ℝ) : Space d → ℝ :=
  fun z => -min (dist z y) σ

theorem clippedDistancePotential_lipschitz {d : ℕ} (y : Space d) (σ : ℝ) :
    LipschitzWith 1 (clippedDistancePotential y σ) := by
  have hmin : LipschitzWith 1 (fun z : Space d => min (dist z y) σ) :=
    (LipschitzWith.dist_left y).min_const σ
  apply LipschitzWith.of_dist_le_mul
  intro z w
  change dist (-min (dist z y) σ) (-min (dist w y) σ) ≤ (1 : ℝ) * dist z w
  rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, ← Real.dist_eq]
  simpa only [NNReal.coe_one] using hmin.dist_le_mul z w

theorem clippedDistancePotential_le_zero {d : ℕ} (y : Space d) {σ : ℝ}
    (hσ : 0 ≤ σ) (z : Space d) : clippedDistancePotential y σ z ≤ 0 := by
  have hmin : 0 ≤ min (dist z y) σ := le_min dist_nonneg hσ
  exact neg_nonpos.mpr hmin

/-- Outside the truncation ball, the clipped-distance weight is exactly
constant. -/
theorem clippedDistanceWeight_eq_of_not_mem_ball {d : ℕ} (y z : Space d)
    {σ κ : ℝ} (hz : z ∉ Metric.ball y σ) :
    truncatedExponentialWeight κ (clippedDistancePotential y σ) z =
      Real.exp (-(κ * σ)) := by
  have hdist : σ ≤ dist z y := by
    by_contra h
    exact hz (Metric.mem_ball.mpr (lt_of_not_ge h))
  have hmin : min (dist z y) σ = σ := min_eq_right hdist
  simp only [truncatedExponentialWeight, clippedDistancePotential, hmin]
  congr 1
  ring

/-- On the doubled localization ball, the clipped-distance weight has the
lower bound needed to recover unweighted local mass. -/
theorem clippedDistanceWeight_lower_on_double_ball {d : ℕ} (y z : Space d)
    {ρ σ κ : ℝ} (hκ : 0 ≤ κ)
    (hz : z ∈ Metric.ball y (2 * ρ)) :
    Real.exp (-(2 * κ * ρ)) ≤
      truncatedExponentialWeight κ (clippedDistancePotential y σ) z := by
  have hdist : dist z y < 2 * ρ := Metric.mem_ball.mp hz
  have hmin : min (dist z y) σ ≤ 2 * ρ := (min_le_left _ _).trans hdist.le
  have hφ : -(2 * ρ) ≤ clippedDistancePotential y σ z := by
    dsimp [clippedDistancePotential]
    exact neg_le_neg hmin
  have hmul : κ * (-(2 * ρ)) ≤ κ * clippedDistancePotential y σ z :=
    mul_le_mul_of_nonneg_left hφ hκ
  calc
    Real.exp (-(2 * κ * ρ)) = Real.exp (κ * (-(2 * ρ))) := by
      congr 1
      ring
    _ ≤ Real.exp (κ * clippedDistancePotential y σ z) := Real.exp_le_exp.mpr hmul
    _ = _ := rfl

theorem clippedDistanceWeight_sq_lower_on_double_ball {d : ℕ}
    (y z : Space d) {ρ σ κ : ℝ} (hκ : 0 ≤ κ)
    (hz : z ∈ Metric.ball y (2 * ρ)) :
    Real.exp (-(4 * κ * ρ)) ≤
      truncatedExponentialWeight κ (clippedDistancePotential y σ) z ^ 2 := by
  have hweight : Real.exp (-(2 * κ * ρ)) ≤
      truncatedExponentialWeight κ (clippedDistancePotential y σ) z :=
    clippedDistanceWeight_lower_on_double_ball (σ := σ) y z hκ hz
  have hnonneg : 0 ≤ truncatedExponentialWeight κ (clippedDistancePotential y σ) z := by
    unfold truncatedExponentialWeight
    exact (Real.exp_pos _).le
  have hexp : Real.exp (-(4 * κ * ρ)) =
      Real.exp (-(2 * κ * ρ)) ^ 2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  exact (sq_le_sq₀ (Real.exp_pos _).le hnonneg).2 hweight

/-- Localized short-jump mass estimate for data that vanishes almost
everywhere on the clipped ball. The evolution term is the actual whole-space
short-jump evolution from `TruncatedWeightedEvolution`. -/
theorem wholeSpace_jumpTruncated_clipped_distance_local_L2_le_of_span_le
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ δ σ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hδρ : δ ≤ ρ ^ (2 * s)) (hσ : 0 ≤ σ)
    (y : Space d) {a b : ℝ} (hab : a < b) (hspan : b - a ≤ δ)
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hSupport : ∀ᵐ z ∂(volume : Measure (Space d)),
      z ∈ Metric.ball y σ → f z = 0) :
    let T := wholeSpaceEnergyTriple hd s hs hs₁
    let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
    let κ := shortJumpDaviesKappa ρ s δ
    (∫ z in Metric.ball y (2 * ρ),
      (evolution T A a b hab.le f z) ^ 2) ≤
        Real.exp (truncatedExponentialWeightConstant d s upper +
          4 * κ * ρ - 2 * κ * σ) * ∫ z, (f z) ^ 2 := by
  intro T A κ
  let φ := clippedDistancePotential y σ
  let W := truncatedExponentialWeight κ φ
  let c := truncatedExponentialWeightConstant d s upper * κ ^ 2 *
    Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)
  let u := evolution T A a b hab.le f
  have hκ : 0 ≤ κ := shortJumpDaviesKappa_nonneg hρ hδ hδρ
  have hφ : LipschitzWith 1 φ := by
    simpa only [φ] using clippedDistancePotential_lipschitz y σ
  have hφUpper : ∀ z, φ z ≤ 0 := by
    intro z
    exact clippedDistancePotential_le_zero y hσ z
  have hWMeas : Measurable W := by
    dsimp [W, truncatedExponentialWeight]
    exact (Real.continuous_exp.comp (continuous_const.mul hφ.continuous)).measurable
  have hWpos (z : Space d) : 0 < W z := by
    dsimp [W, truncatedExponentialWeight]
    exact Real.exp_pos _
  have hWle (z : Space d) : W z ≤ 1 := by
    have harg : κ * φ z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ (hφUpper z)
    dsimp [W, truncatedExponentialWeight]
    exact Real.exp_le_one_iff.mpr harg
  have hWsqle (z : Space d) : W z ^ 2 ≤ 1 := by
    simpa only [one_pow] using
      (sq_le_sq₀ (hWpos z).le (zero_le_one : (0 : ℝ) ≤ 1)).2 (hWle z)
  have hWhole :
      (∫ z, u z ^ 2 * W z ^ 2) ≤
        Real.exp (c * (b - a)) * ∫ z, f z ^ 2 * W z ^ 2 :=
    wholeSpace_jumpTruncated_exponential_weighted_L2_le
      hd hs hs₁ hK hlower hupper hρ hκ φ hφ hφUpper hab f
  have huLp : MemLp (u : Space d → ℝ) 2 (volume : Measure (Space d)) := Lp.memLp u
  have hfLp : MemLp (f : Space d → ℝ) 2 (volume : Measure (Space d)) := Lp.memLp f
  have huSq : Integrable (fun z : Space d => u z ^ 2) (volume : Measure (Space d)) := by
    have h := huLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hfSq : Integrable (fun z : Space d => f z ^ 2) (volume : Measure (Space d)) := by
    have h := hfLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hWSqMeas : AEStronglyMeasurable
      (fun z : Space d => W z ^ 2) (volume : Measure (Space d)) :=
    hWMeas.aestronglyMeasurable.pow 2
  have hWeighted (v : Space d → ℝ) (hvSq : Integrable (fun z => v z ^ 2) volume) :
      Integrable (fun z => v z ^ 2 * W z ^ 2) volume := by
    apply Integrable.mono' hvSq (hvSq.aestronglyMeasurable.mul hWSqMeas)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_right (sq_nonneg _) (hWsqle z)
  have huWeighted := hWeighted u huSq
  have hfWeighted := hWeighted f hfSq
  have hWoutside (z : Space d) (hz : z ∉ Metric.ball y σ) :
      W z ^ 2 = Real.exp (-(2 * κ * σ)) := by
    have hW : truncatedExponentialWeight κ (clippedDistancePotential y σ) z =
        Real.exp (-(κ * σ)) :=
      clippedDistanceWeight_eq_of_not_mem_ball y z hz
    dsimp only [W, φ] at hW ⊢
    rw [hW, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hInitialPoint : ∀ᵐ z ∂(volume : Measure (Space d)),
      f z ^ 2 * W z ^ 2 ≤ Real.exp (-(2 * κ * σ)) * f z ^ 2 := by
    filter_upwards [hSupport] with z hz
    by_cases hball : z ∈ Metric.ball y σ
    · simp [hz hball]
    · rw [hWoutside z hball]
      exact le_of_eq (mul_comm (f z ^ 2) (Real.exp (-(2 * κ * σ))))
  have hInitial :
      (∫ z, f z ^ 2 * W z ^ 2) ≤
        Real.exp (-(2 * κ * σ)) * ∫ z, f z ^ 2 := by
    calc
      _ ≤ ∫ z, Real.exp (-(2 * κ * σ)) * f z ^ 2 :=
        integral_mono_ae hfWeighted (hfSq.const_mul (Real.exp (-(2 * κ * σ))))
          hInitialPoint
      _ = _ := integral_const_mul _ _
  have hBallW z (hz : z ∈ Metric.ball y (2 * ρ)) :
      Real.exp (-(4 * κ * ρ)) ≤ W z ^ 2 :=
    clippedDistanceWeight_sq_lower_on_double_ball (σ := σ) y z hκ hz
  have hcancel : 1 = Real.exp (4 * κ * ρ) * Real.exp (-(4 * κ * ρ)) := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hBallFactor z (hz : z ∈ Metric.ball y (2 * ρ)) :
      u z ^ 2 ≤ Real.exp (4 * κ * ρ) * (u z ^ 2 * W z ^ 2) := by
    have hweight : 1 ≤ Real.exp (4 * κ * ρ) * W z ^ 2 := by
      calc
        1 = Real.exp (4 * κ * ρ) * Real.exp (-(4 * κ * ρ)) := hcancel
        _ ≤ Real.exp (4 * κ * ρ) * W z ^ 2 :=
          mul_le_mul_of_nonneg_left (hBallW z hz) (Real.exp_pos _).le
    calc
      u z ^ 2 = 1 * u z ^ 2 := by ring
      _ ≤ (Real.exp (4 * κ * ρ) * W z ^ 2) * u z ^ 2 :=
        mul_le_mul_of_nonneg_right hweight (sq_nonneg (u z))
      _ = Real.exp (4 * κ * ρ) * (u z ^ 2 * W z ^ 2) := by ring
  let S := Metric.ball y (2 * ρ)
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hLocal :
      (∫ z in S, u z ^ 2) ≤ Real.exp (4 * κ * ρ) * ∫ z, u z ^ 2 * W z ^ 2 := by
    calc
      _ ≤ ∫ z in S, Real.exp (4 * κ * ρ) * (u z ^ 2 * W z ^ 2) :=
        integral_mono_ae huSq.integrableOn
          (huWeighted.const_mul (Real.exp (4 * κ * ρ))).integrableOn
          (ae_restrict_of_forall_mem hS hBallFactor)
      _ = Real.exp (4 * κ * ρ) * ∫ z in S, u z ^ 2 * W z ^ 2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (setIntegral_le_integral huWeighted
          (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg (u z)) (sq_nonneg (W z))))
        (Real.exp_pos _).le
  have hC0 : 0 ≤ truncatedExponentialWeightConstant d s upper := by
    unfold truncatedExponentialWeightConstant
    apply mul_nonneg (le_trans hlower.le hupper)
    apply mul_nonneg
    · exact mul_nonneg (Nat.cast_nonneg d) measureReal_nonneg
    · apply div_nonneg
      · exact Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
      · linarith
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact mul_nonneg (mul_nonneg (mul_nonneg hC0 (sq_nonneg _)) (Real.exp_pos _).le)
      (Real.rpow_nonneg hρ.le _)
  have hWhole' :
      (∫ z, u z ^ 2 * W z ^ 2) ≤
        Real.exp (c * δ) * ∫ z, f z ^ 2 * W z ^ 2 := by
    refine hWhole.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hspan hc)
    · exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCost : c * δ ≤ truncatedExponentialWeightConstant d s upper := by
    dsimp only [c]
    calc
      truncatedExponentialWeightConstant d s upper * κ ^ 2 *
          Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s) * δ =
        truncatedExponentialWeightConstant d s upper *
          (κ ^ 2 * Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s) * δ) := by ring
      _ ≤ truncatedExponentialWeightConstant d s upper * 1 :=
        mul_le_mul_of_nonneg_left
        (by simpa only [κ] using shortJumpDaviesKappa_cost hρ hδ hδρ) hC0
      _ = truncatedExponentialWeightConstant d s upper := by ring
  have hExpCombine :
      Real.exp (4 * κ * ρ) *
        (Real.exp (c * δ) * Real.exp (-(2 * κ * σ))) =
      Real.exp (4 * κ * ρ + c * δ - 2 * κ * σ) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hMassNonneg : 0 ≤ ∫ z, f z ^ 2 := integral_nonneg fun z => sq_nonneg (f z)
  calc
    _ ≤ Real.exp (4 * κ * ρ) * ∫ z, u z ^ 2 * W z ^ 2 := hLocal
    _ ≤ Real.exp (4 * κ * ρ) *
        (Real.exp (c * δ) * ∫ z, f z ^ 2 * W z ^ 2) :=
      mul_le_mul_of_nonneg_left hWhole' (Real.exp_pos _).le
    _ ≤ Real.exp (4 * κ * ρ) *
        (Real.exp (c * δ) * (Real.exp (-(2 * κ * σ)) * ∫ z, f z ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hInitial (Real.exp_pos _).le)
        (Real.exp_pos _).le
    _ = Real.exp (4 * κ * ρ + c * δ - 2 * κ * σ) * ∫ z, f z ^ 2 := by
      calc
        _ = (Real.exp (4 * κ * ρ) *
            (Real.exp (c * δ) * Real.exp (-(2 * κ * σ)))) * ∫ z, f z ^ 2 := by ring
        _ = _ := by rw [hExpCombine]
    _ ≤ Real.exp (truncatedExponentialWeightConstant d s upper +
          4 * κ * ρ - 2 * κ * σ) * ∫ z, f z ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ hMassNonneg
      apply Real.exp_le_exp.mpr
      linarith [hCost]

/-- The clipped-distance estimate at the full duration. -/
theorem wholeSpace_jumpTruncated_clipped_distance_local_L2_le
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ δ σ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hδρ : δ ≤ ρ ^ (2 * s)) (hσ : 0 ≤ σ)
    (y : Space d) {a b : ℝ} (hab : a < b) (hspan : b - a = δ)
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hSupport : ∀ᵐ z ∂(volume : Measure (Space d)),
      z ∈ Metric.ball y σ → f z = 0) :
    let T := wholeSpaceEnergyTriple hd s hs hs₁
    let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
    let κ := shortJumpDaviesKappa ρ s δ
    (∫ z in Metric.ball y (2 * ρ),
      (evolution T A a b hab.le f z) ^ 2) ≤
        Real.exp (truncatedExponentialWeightConstant d s upper +
          4 * κ * ρ - 2 * κ * σ) * ∫ z, (f z) ^ 2 :=
  wholeSpace_jumpTruncated_clipped_distance_local_L2_le_of_span_le
    hd hs hs₁ hK hlower hupper hρ hδ hδρ hσ y hab hspan.le f hSupport

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
