/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceOffDiagonal
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.GlobalEvolutionEvaluations
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEvolutionAdjoint
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceDensityPairing

/-! The diagonal and stable-profile upper bounds for the actual whole-space evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

private theorem wholeSpace_inner_ballIndicator_le
    {d : ℕ} (v : Lp ℝ 2 (volume : Measure (Space d))) (x : Space d) (r : ℝ)
    {B : ℝ} (hB : ∀ᵐ z ∂volume, v z ≤ B) :
    ⟪v, wholeSpaceBallIndicator x r⟫_ℝ ≤
      B * (volume : Measure (Space d)).real (ball x r) := by
  let μ := (volume : Measure (Space d)).restrict (ball x r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hv : MemLp (v : Space d → ℝ) 2 μ :=
    (Lp.memLp v).mono_measure Measure.restrict_le_self
  have hInt : Integrable (v : Space d → ℝ) μ :=
    memLp_one_iff_integrable.mp (hv.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  rw [wholeSpace_inner_ballIndicator_eq_integral]
  calc
    _ ≤ ∫ z in ball x r, B :=
      integral_mono_ae hInt (integrable_const B) (ae_restrict_of_ae hB)
    _ = _ := by
      rw [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_comm]

/-- Splitting the true homogeneous evolution at the midpoint gives a
structural diagonal power bound on its ball pairings. -/
theorem wholeSpace_diagonal_ball_pairing_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (a b : ℝ) (hab : a < b) (x y : Space d) (r : ℝ),
        ⟪evolution (wholeSpaceEnergyTriple hd s hs hs₁)
          (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) a b hab.le
          (wholeSpaceBallIndicator y r), wholeSpaceBallIndicator x r⟫_ℝ ≤
        (C / ((b - a) ^ (1 / (2 * s))) ^ d) *
          (volume : Measure (Space d)).real (ball y r) *
          (volume : Measure (Space d)).real (ball x r) := by
  obtain ⟨Cev, hCev, hEval⟩ := wholeSpace_evolution_evaluations_exist hd hs hs₁ hlower hupper
  let B : ℝ := (1 / 4 : ℝ) ^ (1 / (2 * s)) / 2
  have hB : 0 < B := half_pos (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨Cev ^ 2 / B ^ d, div_pos (pow_pos hCev _) (pow_pos hB _), ?_⟩
  intro K hK a b hab x y r
  let H := Lp ℝ 2 (volume : Measure (Space d))
  let T := wholeSpaceEnergyTriple hd s hs hs₁
  let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith only [hab]
  have hmb : m < b := by dsimp only [m]; linarith only [hab]
  let Kᵣ := reverseKernel a m K
  have hKᵣ : IsEllipticKernel s lower upper Kᵣ := IsEllipticKernel.reverse hK a m
  let Aᵣ := wholeSpaceKernelForm hd hs hs₁ hKᵣ hlower hupper
  obtain ⟨evLast, _, hLastSection, hLastNorm⟩ := hEval m b hmb K hK
  obtain ⟨evFirstAdj, _, hFirstSection, hFirstNorm⟩ := hEval a m ham Kᵣ hKᵣ
  let ℓ := b - a
  let L := ℓ ^ (1 / (2 * s))
  let R := (ℓ / 4) ^ (1 / (2 * s)) / 2
  let e := -(d : ℝ) / 2
  let D := Cev * R ^ e
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  have hR : 0 < R := half_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hD : 0 ≤ D := mul_nonneg hCev.le (Real.rpow_nonneg hR.le _)
  have hLastDuration : (b - m) / 2 = ℓ / 4 := by dsimp only [m, ℓ]; ring
  have hFirstDuration : (m - a) / 2 = ℓ / 4 := by dsimp only [m, ℓ]; ring
  have hLast (v : H) : ∀ᵐ z ∂volume, evolution T A m b hmb.le v z ≤ D * ‖v‖ := by
    have ht : b ∈ Ioc m b := ⟨hmb, le_rfl⟩
    filter_upwards [hLastSection b ht v] with z hz
    let i : Ioc m b ×ˢ (univ : Set (Space d)) := ⟨(b, z), ⟨ht, mem_univ z⟩⟩
    have hNorm : ‖evLast i‖ ≤ D := by
      simpa only [i, hLastDuration, one_div, D, R, e] using hLastNorm i
    change evLast i v = evolution T A m b hmb.le v z at hz
    rw [← hz]
    have hAbs : |evLast i v| ≤ ‖evLast i‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using (evLast i).le_opNorm v
    exact (le_abs_self _).trans (hAbs.trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)))
  have hFirstAdj (v : H) :
      ∀ᵐ z ∂volume, evolution T Aᵣ a m ham.le v z ≤ D * ‖v‖ := by
    have ht : m ∈ Ioc a m := ⟨ham, le_rfl⟩
    filter_upwards [hFirstSection m ht v] with z hz
    let i : Ioc a m ×ˢ (univ : Set (Space d)) := ⟨(m, z), ⟨ht, mem_univ z⟩⟩
    have hNorm : ‖evFirstAdj i‖ ≤ D := by
      simpa only [i, hFirstDuration, one_div, D, R, e] using hFirstNorm i
    change evFirstAdj i v = evolution T Aᵣ a m ham.le v z at hz
    rw [← hz]
    have hAbs : |evFirstAdj i v| ≤ ‖evFirstAdj i‖ * ‖v‖ := by
      simpa only [Real.norm_eq_abs] using (evFirstAdj i).le_opNorm v
    exact (le_abs_self _).trans (hAbs.trans
      (mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)))
  let F := wholeSpaceBallIndicator y r
  let G := wholeSpaceBallIndicator x r
  let Vx := (volume : Measure (Space d)).real (ball x r)
  let Vy := (volume : Measure (Space d)).real (ball y r)
  let u := evolution T A a m ham.le F
  have hAdj := wholeSpace_evolution_reflected_adjoint hd hs hs₁ hK hlower hupper ham F u
  have hSq : ‖u‖ * ‖u‖ ≤ (D * Vy) * ‖u‖ := by
    calc
      ‖u‖ * ‖u‖ = ⟪u, u⟫_ℝ := by rw [real_inner_self_eq_norm_sq, pow_two]
      _ = ⟪evolution T Aᵣ a m ham.le u, F⟫_ℝ :=
        hAdj.trans (real_inner_comm _ _)
      _ ≤ (D * ‖u‖) * Vy :=
        wholeSpace_inner_ballIndicator_le _ y r (hFirstAdj u)
      _ = _ := by ring
  have hU : ‖u‖ ≤ D * Vy := by
    by_contra! h
    have hu : 0 < ‖u‖ := (mul_nonneg hD ENNReal.toReal_nonneg).trans_lt h
    exact (not_lt_of_ge hSq) (mul_lt_mul_of_pos_right h hu)
  have hComp : evolution T A m b hmb.le u = evolution T A a b hab.le F :=
    evolution_compose T A a m b ham.le hmb.le F
  have hRL : R = B * L := by
    dsimp only [R, B, L]
    rw [show ℓ / 4 = (1 / 4 : ℝ) * ℓ by ring, Real.mul_rpow (by norm_num) hℓ.le]
    ring
  have hPow : (R ^ e) ^ 2 = (R ^ d)⁻¹ := by
    rw [← Real.rpow_natCast (R ^ e) 2, ← Real.rpow_mul hR.le,
      ← Real.rpow_natCast R d, ← Real.rpow_neg hR.le]
    congr 1
    norm_num [e]
  have hScale : D * D = (Cev ^ 2 / B ^ d) / L ^ d := by
    calc
      D * D = Cev ^ 2 * (R ^ e) ^ 2 := by dsimp only [D]; ring
      _ = (Cev ^ 2 / B ^ d) / L ^ d := by
        rw [hPow, hRL, mul_pow, div_div, div_eq_mul_inv]
  calc
    _ = ⟪evolution T A m b hmb.le u, G⟫_ℝ := by rw [hComp]
    _ ≤ (D * ‖u‖) * Vx := wholeSpace_inner_ballIndicator_le _ x r (hLast u)
    _ ≤ (D * (D * Vy)) * Vx :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hD) ENNReal.toReal_nonneg
    _ = _ := by rw [← mul_assoc D D Vy, hScale]

/-- Every jointly spatially continuous kernel representing the actual
whole-space evolution on ball-indicator pairs satisfies the stable-profile
upper bound with a constant depending only on dimension, order and ellipticity. -/
theorem wholeSpace_endpoint_stable_upper_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (a b : ℝ) (hab : a < b) (p : Space d × Space d → ℝ), Continuous p →
        (∀ (x y : Space d) (r : ℝ), 0 < r →
          (∫ z in ball x r, ∫ w in ball y r, p (z, w)) =
            ⟪evolution (wholeSpaceEnergyTriple hd s hs hs₁)
              (wholeSpaceKernelForm hd hs hs₁ hK hlower hupper) a b hab.le
              (wholeSpaceBallIndicator y r), wholeSpaceBallIndicator x r⟫_ℝ) →
        ∀ x y : Space d,
          p (x, y) ≤ C * wholeSpaceHeatKernelProfile s (b - a) x y := by
  obtain ⟨Cdiag, hCdiag, hDiag⟩ :=
    wholeSpace_diagonal_ball_pairing_exists hd hs hs₁ hlower hupper
  obtain ⟨C, hC, hUpper⟩ :=
    wholeSpace_endpoint_stable_upper_of_diagonal_exists hd hs hs₁ hlower hupper hCdiag
  refine ⟨C, hC, ?_⟩
  intro K hK a b hab p hp hPair x y
  apply hUpper K hK a b hab p hp hPair x y
  apply wholeSpace_density_le_of_ball_integrals hp x y (show 0 < (1 : ℝ) by norm_num)
  intro r hr _
  rw [hPair x y r hr]
  exact hDiag K hK a b hab x y r

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
