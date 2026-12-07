/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpDaviesWeight
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLocalSmoothing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Terminal local smoothing after Davies localization for the actual
whole-space short-jump evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Metric Variational

/-- A clipped-distance Davies estimate gives terminal local smoothing for
signed data supported outside a ball. The time interval has exactly the
parabolic length of the output radius. -/
theorem wholeSpace_jumpTruncated_terminal_davies_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (ρ : ℝ) (hρ : 0 < ρ) (a b : ℝ) (hab : a < b),
      ∀ (f : Lp ℝ 2 (volume : Measure (Space d))) (x : Space d) (σ : ℝ),
        0 ≤ σ →
        (∀ᵐ z ∂(volume : Measure (Space d)),
          z ∈ Metric.ball x σ → f z = 0) →
        (b - a) ^ (1 / (2 * s)) ≤ ρ / 2 →
        ∀ᵐ z ∂volume.restrict
          (Metric.ball x (((b - a) ^ (1 / (2 * s))) / 2)),
          evolution (wholeSpaceEnergyTriple hd s hs hs₁)
              (jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ)
              a b hab.le f z ≤
            C * (ρ ^ ((d : ℝ) / 2) *
              ((b - a) ^ (1 / (2 * s))) ^ (-(d : ℝ)) *
              Real.exp (2 * shortJumpDaviesKappa ρ s (b - a) * ρ -
                shortJumpDaviesKappa ρ s (b - a) * σ) * ‖f‖) := by
  obtain ⟨C₀, hC₀, hLocal⟩ :=
    wholeSpace_jumpTruncated_local_terminal_le_exists hd hs hs₁ hlower hupper
  let C : ℝ := C₀ * Real.exp (truncatedExponentialWeightConstant d s upper / 2)
  have hC : 0 < C := by
    dsimp only [C]
    exact mul_pos hC₀ (Real.exp_pos _)
  refine ⟨C, hC, ?_⟩
  intro K hK ρ hρ a b hab f x σ hσ hSupport hScale
  let δ : ℝ := b - a
  let L : ℝ := δ ^ (1 / (2 * s))
  let κ : ℝ := shortJumpDaviesKappa ρ s δ
  let T := wholeSpaceEnergyTriple hd s hs hs₁
  let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
  let E : ℝ := truncatedExponentialWeightConstant d s upper / 2 +
    2 * κ * ρ - κ * σ
  let M : ℝ := Real.exp E * ‖f‖
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact sub_pos.mpr hab
  have hTwoS : 0 < 2 * s := mul_pos (by positivity) hs
  have hL : 0 < L := by
    dsimp only [L]
    exact Real.rpow_pos_of_pos hδ _
  have hLpow : L ^ (2 * s) = δ := by
    dsimp only [L]
    rw [← Real.rpow_mul hδ.le]
    have hExponent : (1 / (2 * s)) * (2 * s) = 1 := by
      field_simp [ne_of_gt hTwoS]
    rw [hExponent, Real.rpow_one]
  have hLrho : L ≤ ρ / 2 := by
    simpa only [L, δ] using hScale
  have hLrho' : L ≤ ρ := by linarith
  have hδrho : δ ≤ ρ ^ (2 * s) := by
    rw [← hLpow]
    exact Real.rpow_le_rpow hL.le hLrho' (mul_nonneg (by positivity) hs.le)
  have hLspan : L ^ (2 * s) ≤ b - a := hLpow.le
  have hLeft : b - L ^ (2 * s) = a := by
    rw [hLpow]
    dsimp only [δ]
    ring
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hNormSq : ‖f‖ ^ 2 = ∫ z, (f z) ^ 2 :=
    Variational.l2_norm_sq_eq_integral_sq f
  have hExponentTwice : E + E =
      truncatedExponentialWeightConstant d s upper + 4 * κ * ρ - 2 * κ * σ := by
    dsimp only [E]
    ring
  have hEFactor : E = truncatedExponentialWeightConstant d s upper / 2 +
      (2 * κ * ρ - κ * σ) := by
    dsimp only [E]
    ring
  have hMsq : M ^ 2 =
      Real.exp (truncatedExponentialWeightConstant d s upper +
        4 * κ * ρ - 2 * κ * σ) * ∫ z, (f z) ^ 2 := by
    change (Real.exp E * ‖f‖) ^ 2 = _
    calc
      _ = Real.exp E ^ 2 * ‖f‖ ^ 2 := by rw [mul_pow]
      _ = (Real.exp E * Real.exp E) * ‖f‖ ^ 2 := by
        rw [show Real.exp E ^ 2 = Real.exp E * Real.exp E from pow_two _]
      _ = Real.exp (E + E) * ‖f‖ ^ 2 := by rw [← Real.exp_add]
      _ = _ := by rw [hExponentTwice, hNormSq]
  have hMass : ∀ᵐ t ∂volume.restrict (Ioo (b - L ^ (2 * s)) b),
      ∀ ht : a ≤ t,
        Real.sqrt (∫ z in Metric.ball x (2 * ρ), (evolution T A a t ht f z) ^ 2) ≤ M := by
    rw [hLeft]
    filter_upwards
      [ae_restrict_mem (measurableSet_Ioo (a := a) (b := b))] with t ht
    intro htA
    have hAt : a < t := lt_of_le_of_ne htA (ne_of_lt ht.1)
    have hTimeSpan : t - a ≤ δ := by
      dsimp only [δ]
      linarith only [ht.2]
    have hDavies :
        (∫ z in Metric.ball x (2 * ρ),
          (evolution T A a t hAt.le f z) ^ 2) ≤
          Real.exp (truncatedExponentialWeightConstant d s upper +
            4 * κ * ρ - 2 * κ * σ) * ∫ z, (f z) ^ 2 := by
      simpa only [T, A, κ] using
        wholeSpace_jumpTruncated_clipped_distance_local_L2_le_of_span_le
          hd hs hs₁ hK hlower hupper hρ hδ hδrho hσ x hAt hTimeSpan f hSupport
    have hSquare :
        (∫ z in Metric.ball x (2 * ρ),
          (evolution T A a t hAt.le f z) ^ 2) ≤ M ^ 2 := by
      calc
        _ ≤ Real.exp (truncatedExponentialWeightConstant d s upper +
            4 * κ * ρ - 2 * κ * σ) * ∫ z, (f z) ^ 2 := hDavies
        _ = M ^ 2 := hMsq.symm
    calc
      _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hSquare
      _ = M := by rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hM]
  have hTerminal₀ := hLocal K hK ρ hρ a b hab f x L hL hLrho hLspan M hM hMass
  have hTerminal : ∀ᵐ z ∂volume.restrict (Metric.ball x (L / 2)),
      evolution T A a b hab.le f z ≤
        C₀ * (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ)) *
          (Real.exp E * ‖f‖)) := by
    simpa only [T, A, M, mul_assoc] using hTerminal₀
  have hCoefficient :
      C₀ * (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ)) *
        (Real.exp E * ‖f‖)) =
        C * (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ)) *
          Real.exp (2 * κ * ρ - κ * σ) * ‖f‖) := by
    dsimp only [C]
    rw [hEFactor, Real.exp_add]
    ring
  filter_upwards [hTerminal] with z hz
  simpa only [T, A, κ, δ] using hz.trans_eq hCoefficient

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
