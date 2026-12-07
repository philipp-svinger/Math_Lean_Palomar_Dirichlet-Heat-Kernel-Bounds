/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBallPairingComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpOffDiagonalPairing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceMeyerPairing
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! Passage from actual whole-space ball pairings to pointwise stable-profile bounds. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- A bound on arbitrarily small product balls bounds the continuous density at
their common center pair. The ball integrals exist even for signed densities. -/
theorem wholeSpace_density_le_of_ball_integrals
    {d : ℕ} {p : Space d × Space d → ℝ} (hp : Continuous p)
    (x y : Space d) {R c : ℝ} (hR : 0 < R)
    (hBound : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ z in ball x r, ∫ w in ball y r, p (z, w)) ≤
        c * (volume : Measure (Space d)).real (ball y r) *
          (volume : Measure (Space d)).real (ball x r)) :
    p (x, y) ≤ c := by
  by_contra! hBad
  let M := (c + p (x, y)) / 2
  have hcM : c < M := by dsimp only [M]; linarith only [hBad]
  have hxyM : M < p (x, y) := by dsimp only [M]; linarith only [hBad]
  have hOpen : IsOpen (p ⁻¹' Ioi M) := hp.isOpen_preimage _ isOpen_Ioi
  obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.mp hOpen (x, y) hxyM
  let r := min R δ
  have hr : 0 < r := lt_min hR hδ
  let X := ball x r
  let Y := ball y r
  let μ : Measure (Space d) := volume
  let Vx := μ.real X
  let Vy := μ.real Y
  have hVx : 0 < Vx := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne'
    measure_ball_lt_top.ne
  have hVy : 0 < Vy := ENNReal.toReal_pos (measure_ball_pos μ _ hr).ne'
    measure_ball_lt_top.ne
  have hPoint (z w : Space d) (hz : z ∈ X) (hw : w ∈ Y) : M ≤ p (z, w) := by
    apply le_of_lt
    apply hBall
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans_le (min_le_right _ _),
      (mem_ball.mp hw).trans_le (min_le_right _ _)⟩
  have hInt : Integrable p ((μ.restrict X).prod (μ.restrict Y)) := by
    have hCompact : IntegrableOn p (closedBall x r ×ˢ closedBall y r) (μ.prod μ) :=
      hp.continuousOn.integrableOn_compact
        ((isCompact_closedBall x r).prod (isCompact_closedBall y r))
    rw [Measure.prod_restrict]
    exact hCompact.mono_set (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hRow (z : Space d) (hz : z ∈ X) :
      M * Vy ≤ ∫ w in Y, p (z, w) ∂μ := by
    have hRowInt : IntegrableOn (fun w => p (z, w)) Y μ :=
      (((hp.comp (continuous_const.prodMk continuous_id)).continuousOn).integrableOn_compact
        (isCompact_closedBall y r)).mono_set ball_subset_closedBall
    calc
      _ = ∫ w in Y, M ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        hRowInt measurableSet_ball (fun w hw => hPoint z w hz hw)
  have hLower : M * Vy * Vx ≤ ∫ z in X, ∫ w in Y, p (z, w) ∂μ ∂μ := by
    calc
      _ = ∫ z in X, M * Vy ∂μ := by
        rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]
      _ ≤ _ := setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        hInt.integral_prod_left measurableSet_ball hRow
  have hLt : c * Vy * Vx < M * Vy * Vx :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hcM hVy) hVx
  exact (not_le_of_gt hLt) (hLower.trans (hBound r hr (min_le_left _ _)))

/-- The actual full whole-space evolution has the sharp off-diagonal gain in
ball-indicator pairings. The comparison radius and both constants are structural. -/
theorem wholeSpace_offDiagonal_ball_pairing_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ M C : ℝ, 1 ≤ M ∧ 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (a b : ℝ) (hab : a < b) (x y : Space d),
        M * (b - a) ^ (1 / (2 * s)) ≤ dist x y →
        ∀ r : ℝ, 0 < r → r ≤ ((b - a) / 2) ^ (1 / (2 * s)) / 2 →
        ⟪evolution (wholeSpaceEnergyTriple hd s hs hs₁)
          (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) a b hab.le
          (wholeSpaceBallIndicator y r), wholeSpaceBallIndicator x r⟫_ℝ ≤
          (C * ((b - a) / dist x y ^ ((d : ℝ) + 2 * s))) *
            (volume : Measure (Space d)).real (ball y r) *
            (volume : Measure (Space d)).real (ball x r) := by
  obtain ⟨N, hN, Cρ, hCρ, hShort⟩ := shortJump_offDiagonal_endpoint_pairing_exists
    hd hs hs₁ hlower hupper
  let q := (d : ℝ) + 2 * s
  let M : ℝ := 4 * (N : ℝ)
  let Cfar := Cρ + upper * (N : ℝ) ^ q
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr
    ((show 0 < (16 : ℕ) by norm_num).trans_le hN)
  have hM1 : 1 ≤ M := by
    have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [M]
    linarith only [hN']
  have hCfar : 0 < Cfar := add_pos hCρ
    (mul_pos (hlower.trans_le hupper) (Real.rpow_pos_of_pos hN0 _))
  refine ⟨M, Cfar, hM1, hCfar, ?_⟩
  intro K hK a c hac x y hFar r _hr hrB
  let ℓ := c - a
  let L := ℓ ^ (1 / (2 * s))
  let D := dist x y
  have hℓ : 0 < ℓ := sub_pos.mpr hac
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hLD : L ≤ D := (le_mul_of_one_le_left hL.le hM1).trans hFar
  have hD : 0 < D := hL.trans_le hLD
  obtain ⟨hρ, hTruncated⟩ := hShort K hK a c hac x y hFar
  let ρ := D / (N : ℝ)
  let L₁ := (ℓ / 2) ^ (1 / (2 * s))
  let F := wholeSpaceBallIndicator y r
  let G := wholeSpaceBallIndicator x r
  let T := wholeSpaceEnergyTriple hd s hs hs₁
  let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
  let Aρ := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
  let Vx := (volume : Measure (Space d)).real (ball x r)
  let Vy := (volume : Measure (Space d)).real (ball y r)
  obtain ⟨hF, hF0, hFSupp, hFM⟩ := wholeSpaceBallIndicator_data y r
  obtain ⟨hG, hG0, hGSupp, hGM⟩ := wholeSpaceBallIndicator_data x r
  have hFout : ∀ᵐ z ∂volume, z ∉ ball y (L₁ / 2) → F z = 0 := by
    filter_upwards [hFSupp] with z hz hzOut
    exact hz fun hw => hzOut (ball_subset_ball hrB hw)
  have hGout : ∀ᵐ z ∂volume, z ∉ ball x (L₁ / 2) → G z = 0 := by
    filter_upwards [hGSupp] with z hz hzOut
    exact hz fun hw => hzOut (ball_subset_ball hrB hw)
  have hTrunc : ⟪evolution T Aρ a c hac.le F, G⟫_ℝ ≤ Cρ * (ℓ / D ^ q) * (Vy * Vx) := by
    have h := hTruncated F G hF hG hF0 hG0 hFout hGout
    rw [hFM, hGM] at h
    exact h
  have hMeyer := wholeSpace_meyer_pairing_gain_bound hd hs hs₁ hK hlower hupper
    hρ hac F G hF hG hF0 hG0
  have hρPow : ρ ^ q = D ^ q / (N : ℝ) ^ q := Real.div_rpow hD.le hN0.le q
  have hDq : 0 < D ^ q := Real.rpow_pos_of_pos hD _
  have hNq : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hN0 _
  have hScale :
      ℓ * (upper / ρ ^ q) * Vy * Vx =
        (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) := by
    rw [hρPow]
    field_simp [hDq.ne', hNq.ne']
  have hFull : ⟪evolution T A a c hac.le F, G⟫_ℝ ≤
      ⟪evolution T Aρ a c hac.le F, G⟫_ℝ +
        (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) := by
    have hFmass : (∫ z, F z) = Vy := hFM
    have hGmass : (∫ z, G z) = Vx := hGM
    have h : ⟪evolution T A a c hac.le F, G⟫_ℝ -
        ⟪evolution T Aρ a c hac.le F, G⟫_ℝ ≤
          ℓ * (upper / ρ ^ q) * (∫ z, F z) * (∫ z, G z) := hMeyer
    rw [hFmass, hGmass, hScale] at h
    exact sub_le_iff_le_add'.mp h
  calc
    _ ≤ ⟪evolution T Aρ a c hac.le F, G⟫_ℝ +
        (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) := hFull
    _ ≤ Cρ * (ℓ / D ^ q) * (Vy * Vx) +
        (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) :=
      add_le_add hTrunc le_rfl
    _ = _ := by dsimp only [Cfar, Vy, Vx, ℓ, D, q]; ring

/-- A structural diagonal power bound combines with the canonical whole-space
off-diagonal pairing estimate to give the full stable profile. -/
theorem wholeSpace_endpoint_stable_upper_of_diagonal_exists
    {d : ℕ} (hd : 0 < d) {s lower upper Cdiag : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hCdiag : 0 < Cdiag) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (a b : ℝ) (hab : a < b) (p : Space d × Space d → ℝ), Continuous p →
        (∀ (x y : Space d) (r : ℝ), 0 < r →
          (∫ z in ball x r, ∫ w in ball y r, p (z, w)) =
            ⟪evolution (wholeSpaceEnergyTriple hd s hs hs₁)
              (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) a b hab.le
              (wholeSpaceBallIndicator y r), wholeSpaceBallIndicator x r⟫_ℝ) →
        ∀ x y : Space d,
          p (x, y) ≤ Cdiag / ((b - a) ^ (1 / (2 * s))) ^ d →
          p (x, y) ≤ C * wholeSpaceHeatKernelProfile s (b - a) x y := by
  obtain ⟨M, Cfar, hM1, hCfar, hFarPair⟩ :=
    wholeSpace_offDiagonal_ball_pairing_exists hd hs hs₁ hlower hupper
  let q := (d : ℝ) + 2 * s
  let Cnear := Cdiag * M ^ q
  have hM : 0 < M := zero_lt_one.trans_le hM1
  have hq : 0 < q := add_pos (Nat.cast_pos.mpr hd) (mul_pos zero_lt_two hs)
  have hCnear : 0 < Cnear := mul_pos hCdiag (Real.rpow_pos_of_pos hM _)
  refine ⟨Cfar + Cnear, add_pos hCfar hCnear, ?_⟩
  intro K hK a b hab p hp hPair x y hDiag
  let ℓ := b - a
  let L := ℓ ^ (1 / (2 * s))
  let D := dist x y
  let Ψ := wholeSpaceHeatKernelProfile s ℓ x y
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hΨ : Ψ = ℓ / max L D ^ q := by
    simpa only [Ψ, L, D, q, dist_eq_norm] using
      wholeSpaceHeatKernelProfile_eq_div_max hs hℓ x y
  have hΨ0 : 0 ≤ Ψ := by
    rw [hΨ]
    exact div_nonneg hℓ.le (Real.rpow_nonneg (hL.le.trans (le_max_left _ _)) _)
  by_cases hFar : M * L ≤ D
  · have hLD : L ≤ D := (le_mul_of_one_le_left hL.le hM1).trans hFar
    have hΨFar : Ψ = ℓ / D ^ q := hΨ.trans (by rw [max_eq_right hLD])
    have hB : 0 < (ℓ / 2) ^ (1 / (2 * s)) / 2 :=
      half_pos (Real.rpow_pos_of_pos (half_pos hℓ) _)
    have hDensity : p (x, y) ≤ Cfar * Ψ := by
      apply wholeSpace_density_le_of_ball_integrals hp x y hB
      intro r hr hrB
      rw [hPair x y r hr, hΨFar]
      exact hFarPair K hK a b hab x y hFar r hr hrB
    exact hDensity.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hCnear.le) hΨ0)
  · have hMax : max L D ≤ M * L :=
      max_le (le_mul_of_one_le_left hL.le hM1) (le_of_not_ge hFar)
    have hMul : 0 < M * L := mul_pos hM hL
    have hPower : max L D ^ q ≤ (M * L) ^ q :=
      Real.rpow_le_rpow (hL.le.trans (le_max_left _ _)) hMax hq.le
    have hRatio : ℓ / (M * L) ^ q ≤ Ψ := by
      rw [hΨ]
      exact div_le_div_of_nonneg_left hℓ.le
        (Real.rpow_pos_of_pos (hL.trans_le (le_max_left _ _)) _) hPower
    have hs₂ : 0 < 2 * s := mul_pos zero_lt_two hs
    have hLpow : L ^ (2 * s) = ℓ := by
      dsimp only [L]
      rw [← Real.rpow_mul hℓ.le, div_mul_cancel₀ 1 hs₂.ne', Real.rpow_one]
    have hLq : L ^ q = L ^ d * ℓ := by
      dsimp only [q]
      rw [Real.rpow_add hL, hLpow, Real.rpow_natCast]
    have hMN : 0 < M ^ q := Real.rpow_pos_of_pos hM _
    calc
      _ ≤ Cdiag / L ^ d := hDiag
      _ = Cnear * (ℓ / (M * L) ^ q) := by
        rw [Real.mul_rpow hM.le hL.le, hLq]
        dsimp only [Cnear]
        field_simp [hMN.ne', hℓ.ne', (pow_pos hL d).ne']
      _ ≤ Cnear * Ψ := mul_le_mul_of_nonneg_left hRatio hCnear.le
      _ ≤ (Cfar + Cnear) * Ψ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCfar.le) hΨ0

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
