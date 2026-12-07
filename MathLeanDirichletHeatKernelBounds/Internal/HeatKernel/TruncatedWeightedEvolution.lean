/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TruncatedExponentialForm
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedLipschitzMultiplication
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionWeightedEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

/-! The actual short-jump evolution satisfies the weighted quadratic
estimate in the nonlocal Aronson argument. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal NNReal InnerProductSpace

private theorem l2_weight_pairing_eq {d : ℕ} {m : Space d → ℝ}
    {M : ℝ} {L : ℝ≥0} (hM : ∀ x, |m x| ≤ M) (hL : LipschitzWith L m)
    (f g : Lp ℝ 2 (volume : Measure (Space d))) :
    ⟪f, boundedLipschitzMulL2CLM m M hM hL g⟫_ℝ = ∫ x, f x * (m x * g x) := by
  rw [l2_inner_eq_integral_mul]
  apply integral_congr_ae
  filter_upwards [boundedLipschitzMulL2CLM_ae m M hM hL g] with x hx
  exact congrArg (f x * ·) hx

/-- The true short-jump evolution satisfies the exponential weighted L²
bound with the same structural coefficient as its spatial energy bound. -/
theorem wholeSpace_jumpTruncated_exponential_weighted_L2_le
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {ρ κ B : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (φ : Space d → ℝ) (hφ : LipschitzWith 1 φ) (hB : ∀ x, φ x ≤ B)
    {a b : ℝ} (hab : a < b) (f : Lp ℝ 2 (volume : Measure (Space d))) :
    let T := wholeSpaceEnergyTriple hd s hs hs₁
    let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
    let W := truncatedExponentialWeight κ φ
    let c := truncatedExponentialWeightConstant d s upper * κ ^ 2 *
      Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)
    (∫ x, (evolution T A a b hab.le f x) ^ 2 * W x ^ 2) ≤
      Real.exp (c * (b - a)) * ∫ x, (f x) ^ 2 * W x ^ 2 := by
  intro T A W c
  let m (x : Space d) := W x ^ 2
  let M₀ := Real.exp (2 * κ * B)
  obtain ⟨hmBd, L₀, hmLip⟩ := truncatedExponentialWeight_sq_bounded_lipschitz hκ φ hφ hB
  let M := boundedLipschitzMulL2CLM m M₀ hmBd hmLip
  let L := boundedLipschitzMulHsCLM hd hs hs₁ m M₀ hmBd hmLip
  have hI (u : Hs d s) : T.inclusion (L u) = M (T.inclusion u) := by
    have h := boundedLipschitzMulHs_wholeSpaceInclusion_commute
      hd hs hs₁ m M₀ hmBd hmLip
    exact congrArg (fun W : Hs d s →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) => W u) h
  have hPair (v w : Lp ℝ 2 (volume : Measure (Space d))) :
      ⟪v, M w⟫_ℝ = ∫ x, v x * (m x * w x) := l2_weight_pairing_eq hmBd hmLip v w
  have hSymm (v w : Lp ℝ 2 (volume : Measure (Space d))) :
      ⟪M v, w⟫_ℝ = ⟪v, M w⟫_ℝ := by
    refine (real_inner_comm w (M v)).trans ?_
    rw [hPair w v, hPair v w]
    apply integral_congr_ae
    filter_upwards [] with x
    ring
  have hWeight (v : Lp ℝ 2 (volume : Measure (Space d))) :
      ⟪v, M v⟫_ℝ = ∫ x, (v x) ^ 2 * W x ^ 2 := by
    rw [hPair]
    apply integral_congr_ae
    filter_upwards [] with x
    dsimp only [m]
    ring
  have hNonneg (v : Lp ℝ 2 (volume : Measure (Space d))) : 0 ≤ ⟪v, M v⟫_ℝ := by
    rw [hWeight]
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hUpper : 0 ≤ upper := hlower.le.trans hupper
  have hPower : 0 < 2 - 2 * s := by linarith only [hs₁]
  have hc : 0 ≤ c := by
    dsimp only [c, truncatedExponentialWeightConstant]
    positivity
  have hForm (t : ℝ) (u : Hs d s) :
      -2 * A.form t u (L u) ≤ c * ⟪T.inclusion u, M (T.inclusion u)⟫_ℝ := by
    have hRep := boundedLipschitzMulHsCLM_ae hd hs hs₁ m M₀ hmBd hmLip u
    have hRaw : A.form t u (L u) =
        energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s u) (Hs.toL2 s (L u)) :=
      jumpTruncatedForm_apply hd hs hs₁ hK hlower hupper hρ t u (L u)
    have hSame : A.form t u (L u) =
        energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s u)
          (fun x => W x ^ 2 * Hs.toL2 s u x) :=
      hRaw.trans (energyForm_congr_ae _ _ EventuallyEq.rfl hRep)
    rw [hSame, hWeight]
    change _ ≤ c * ∫ x, (Hs.toL2 s u x) ^ 2 * W x ^ 2
    exact truncated_exponential_weighted_short_jump_form_le hd hs hs₁ hK hlower hupper
      ρ κ hρ hκ φ hφ hmBd hmLip t u
  have hBound := homogeneous_evolution_weighted_energy_le T A hab L M hI hSymm hNonneg
    c hc hForm f b ⟨hab.le, le_rfl⟩
  let u := evolution T A a b hab.le f
  calc
    _ = ⟪u, M u⟫_ℝ := (hWeight u).symm
    _ ≤ Real.exp (c * (b - a)) * ⟪f, M f⟫_ℝ := hBound
    _ = _ := congrArg (Real.exp (c * (b - a)) * ·) (hWeight f)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
