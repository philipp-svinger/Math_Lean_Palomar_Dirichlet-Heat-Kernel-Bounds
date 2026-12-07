/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm

/-! Pointwise algebra for the squared-cutoff convex gluing step. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A scalar coercive defect estimate for squared-cutoff gluing. -/
theorem square_cutoff_gluing_scalar_defect
    (u₁ u₂ e₁ e₂ a b : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    ((u₁ + (1 - a ^ 2) * e₁) - (u₂ + (1 - b ^ 2) * e₂)) ^ 2 -
        ((u₁ + e₁) - (u₂ + e₂)) ^ 2 ≤
      -2 * (u₁ - u₂) * (a ^ 2 * e₁ - b ^ 2 * e₂) -
        (a ^ 2 + b ^ 2) / 4 * (e₁ - e₂) ^ 2 +
          16 * (((e₁ + e₂) / 2) * (a - b)) ^ 2 := by
  let err : ℝ := e₁ - e₂
  let comm : ℝ := ((e₁ + e₂) / 2) * (a - b)
  let t : ℝ := (a ^ 2 + b ^ 2) / 2
  let sum : ℝ := a + b
  let x : ℝ := a * err
  let y : ℝ := b * err
  let q : ℝ := a ^ 2 * e₁ - b ^ 2 * e₂
  have haSq : a ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) ha.1)]
  have hbSq : b ^ 2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2)
      (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hb.1)]
  have ht0 : 0 ≤ t := by
    dsimp [t]
    positivity
  have ht1 : t ≤ 1 := by
    dsimp [t]
    nlinarith only [haSq, hbSq]
  have hsum0 : 0 ≤ sum := by
    dsimp [sum]
    linarith only [ha.1, hb.1]
  have hsum1 : sum ≤ 2 := by
    dsimp [sum]
    linarith only [ha.2, hb.2]
  have hsumSq : sum ^ 2 ≤ 4 := by
    have hprod : 0 ≤ (2 - sum) * (2 + sum) :=
      mul_nonneg (sub_nonneg.mpr hsum1) (by linarith only [hsum0])
    nlinarith only [hprod]
  have hOneMinus0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hOneMinus1 : 1 - t ≤ 1 := by linarith only [ht0]
  have hOneMinusSq : (1 - t) ^ 2 ≤ 1 := by
    have hprod : 0 ≤ (1 - (1 - t)) * (1 + (1 - t)) :=
      mul_nonneg (sub_nonneg.mpr hOneMinus1)
        (add_nonneg (by norm_num : (0 : ℝ) ≤ 1) hOneMinus0)
    nlinarith only [hprod]
  have hQ : q = t * err + sum * comm := by
    dsimp [q, t, err, sum, comm]
    ring
  have hDefectRaw :
      ((u₁ + (1 - a ^ 2) * e₁) -
          (u₂ + (1 - b ^ 2) * e₂)) ^ 2 -
        ((u₁ + e₁) - (u₂ + e₂)) ^ 2 =
      -2 * (u₁ - u₂) * q - 2 * err * q + q ^ 2 := by
    dsimp [q, err]
    ring
  have hDefect :
      ((u₁ + (1 - a ^ 2) * e₁) -
          (u₂ + (1 - b ^ 2) * e₂)) ^ 2 -
        ((u₁ + e₁) - (u₂ + e₂)) ^ 2 =
      -2 * (u₁ - u₂) * q - t * (2 - t) * err ^ 2 -
        2 * (1 - t) * (x + y) * comm + sum ^ 2 * comm ^ 2 := by
    calc
      _ = -2 * (u₁ - u₂) * q - 2 * err * q + q ^ 2 := hDefectRaw
      _ = _ := by rw [hQ]; dsimp [x, y]; ring
  have hXYsq : x ^ 2 + y ^ 2 = 2 * t * err ^ 2 := by
    dsimp [x, y, t]
    ring
  have hSOS :
      0 ≤ (x + 4 * (1 - t) * comm) ^ 2 +
        (y + 4 * (1 - t) * comm) ^ 2 :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hCross :
      -2 * (1 - t) * (x + y) * comm ≤
        (x ^ 2 + y ^ 2) / 4 + 8 * (1 - t) ^ 2 * comm ^ 2 := by
    nlinarith only [hSOS]
  have hCross' :
      -2 * (1 - t) * (x + y) * comm ≤
        t / 2 * err ^ 2 + 8 * (1 - t) ^ 2 * comm ^ 2 := by
    calc
      _ ≤ (x ^ 2 + y ^ 2) / 4 + 8 * (1 - t) ^ 2 * comm ^ 2 := hCross
      _ = t / 2 * err ^ 2 + 8 * (1 - t) ^ 2 * comm ^ 2 := by
        rw [hXYsq]
        ring
  have hCoeff : -t * (2 - t) + t / 2 ≤ -t / 2 := by
    nlinarith only [mul_nonneg ht0 hOneMinus0]
  have hErrCoeff :
      (-t * (2 - t) + t / 2) * err ^ 2 ≤ (-t / 2) * err ^ 2 :=
    mul_le_mul_of_nonneg_right hCoeff (sq_nonneg err)
  have hCommCoeff : 8 * (1 - t) ^ 2 + sum ^ 2 ≤ 12 := by
    nlinarith only [hOneMinusSq, hsumSq]
  have hCommTerm :
      (8 * (1 - t) ^ 2 + sum ^ 2) * comm ^ 2 ≤ 16 * comm ^ 2 := by
    calc
      _ ≤ 12 * comm ^ 2 :=
        mul_le_mul_of_nonneg_right hCommCoeff (sq_nonneg comm)
      _ ≤ 16 * comm ^ 2 := by nlinarith only [sq_nonneg comm]
  have hCombined :
      -2 * (u₁ - u₂) * q - t * (2 - t) * err ^ 2 -
          2 * (1 - t) * (x + y) * comm + sum ^ 2 * comm ^ 2 ≤
        -2 * (u₁ - u₂) * q - t / 2 * err ^ 2 + 16 * comm ^ 2 := by
    calc
      _ = (-2 * (u₁ - u₂) * q - t * (2 - t) * err ^ 2 +
            sum ^ 2 * comm ^ 2) +
          (-2 * (1 - t) * (x + y) * comm) := by ring
      _ ≤ (-2 * (u₁ - u₂) * q - t * (2 - t) * err ^ 2 +
            sum ^ 2 * comm ^ 2) +
          (t / 2 * err ^ 2 + 8 * (1 - t) ^ 2 * comm ^ 2) :=
        add_le_add (le_refl _) hCross'
      _ = -2 * (u₁ - u₂) * q +
          ((-t * (2 - t) + t / 2) * err ^ 2 +
            (8 * (1 - t) ^ 2 + sum ^ 2) * comm ^ 2) := by ring
      _ ≤ -2 * (u₁ - u₂) * q + (-t / 2 * err ^ 2 + 16 * comm ^ 2) :=
        add_le_add (le_refl (-2 * (u₁ - u₂) * q))
          (add_le_add hErrCoeff hCommTerm)
      _ = -2 * (u₁ - u₂) * q - t / 2 * err ^ 2 + 16 * comm ^ 2 := by ring
  calc
    _ = -2 * (u₁ - u₂) * q - t * (2 - t) * err ^ 2 -
          2 * (1 - t) * (x + y) * comm + sum ^ 2 * comm ^ 2 := hDefect
    _ ≤ -2 * (u₁ - u₂) * q - t / 2 * err ^ 2 + 16 * comm ^ 2 := hCombined
    _ = -2 * (u₁ - u₂) * (a ^ 2 * e₁ - b ^ 2 * e₂) -
          (a ^ 2 + b ^ 2) / 4 * (e₁ - e₂) ^ 2 +
            16 * (((e₁ + e₂) / 2) * (a - b)) ^ 2 := by
      dsimp [q, t, err, comm]
      ring

/-- The scalar defect estimate, multiplied by any ENNReal kernel value and
rewritten as the corresponding public energy-integrand inequality. -/
theorem square_cutoff_gluing_energy_integrand_defect
    {d : ℕ} (K : Kernel d) (t : ℝ) (u e chi : Space d → ℝ)
    (z : Space d × Space d)
    (hchi₁ : chi z.1 ∈ Set.Icc (0 : ℝ) 1)
    (hchi₂ : chi z.2 ∈ Set.Icc (0 : ℝ) 1) :
    energyIntegrand K t
        (fun x => u x + (1 - (chi x) ^ 2) * e x)
        (fun x => u x + (1 - (chi x) ^ 2) * e x) z -
      energyIntegrand K t (fun x => u x + e x) (fun x => u x + e x) z ≤
    -2 * energyIntegrand K t u (fun x => (chi x) ^ 2 * e x) z -
      ((chi z.1) ^ 2 + (chi z.2) ^ 2) / 4 *
        energyIntegrand K t e e z +
      16 * (((e z.1 + e z.2) / 2) * (chi z.1 - chi z.2)) ^ 2 *
        (K t z.1 z.2).toReal := by
  let u₁ : ℝ := u z.1
  let u₂ : ℝ := u z.2
  let e₁ : ℝ := e z.1
  let e₂ : ℝ := e z.2
  let a : ℝ := chi z.1
  let b : ℝ := chi z.2
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := hchi₁
  have hb : b ∈ Set.Icc (0 : ℝ) 1 := hchi₂
  have hscalar := square_cutoff_gluing_scalar_defect u₁ u₂ e₁ e₂ a b ha hb
  have hkernel : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
  have hscaled := mul_le_mul_of_nonneg_right hscalar hkernel
  convert hscaled using 1 <;>
    simp only [energyIntegrand] <;>
    dsimp [u₁, u₂, e₁, e₂, a, b] <;>
    ring

end MathLeanDirichletHeatKernelBounds.Internal
