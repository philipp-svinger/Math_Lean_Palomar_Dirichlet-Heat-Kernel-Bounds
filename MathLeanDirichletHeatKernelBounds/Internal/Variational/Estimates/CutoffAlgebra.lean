/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Pointwise cutoff identities for scalar truncations. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MathLeanDirichletHeatKernelBounds.Internal

private theorem scalar_positive_negative_decomposition (x : ℝ) :
    x = positivePart x - negativePart x := by
  by_cases hx : 0 ≤ x
  · simp [positivePart, negativePart, max_eq_left hx,
      max_eq_right (neg_nonpos.mpr hx)]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [positivePart, negativePart, max_eq_right hx',
      max_eq_left (neg_nonneg.mpr hx')]

private theorem scalar_positive_negative_orthogonal (x : ℝ) :
    positivePart x * negativePart x = 0 := by
  by_cases hx : 0 ≤ x
  · simp [positivePart, negativePart, max_eq_left hx,
      max_eq_right (neg_nonpos.mpr hx)]
  · have hx' : x ≤ 0 := le_of_not_ge hx
    simp [positivePart, negativePart, max_eq_right hx',
      max_eq_left (neg_nonneg.mpr hx')]

/-- Positive truncation cutoff identity, including both nonnegative cross terms. -/
theorem cutoff_positivePart_identity (a b alpha beta : ℝ) :
    (a - b) * (alpha ^ 2 * positivePart a - beta ^ 2 * positivePart b) =
      (alpha * positivePart a - beta * positivePart b) ^ 2 -
        positivePart a * positivePart b * (alpha - beta) ^ 2 +
        alpha ^ 2 * positivePart a * negativePart b +
        beta ^ 2 * positivePart b * negativePart a := by
  let pa := positivePart a
  let na := negativePart a
  let pb := positivePart b
  let nb := negativePart b
  have ha : a = pa - na := scalar_positive_negative_decomposition a
  have hb : b = pb - nb := scalar_positive_negative_decomposition b
  have hpa : pa * na = 0 := by
    change positivePart a * negativePart a = 0
    exact scalar_positive_negative_orthogonal a
  have hpb : pb * nb = 0 := by
    change positivePart b * negativePart b = 0
    exact scalar_positive_negative_orthogonal b
  have hcrossA : alpha ^ 2 * na * pa = 0 := by
    calc
      alpha ^ 2 * na * pa = alpha ^ 2 * (na * pa) := by ring
      _ = alpha ^ 2 * (pa * na) := by rw [mul_comm na pa]
      _ = 0 := by rw [hpa]; ring
  have hcrossB : beta ^ 2 * nb * pb = 0 := by
    calc
      beta ^ 2 * nb * pb = beta ^ 2 * (nb * pb) := by ring
      _ = beta ^ 2 * (pb * nb) := by rw [mul_comm nb pb]
      _ = 0 := by rw [hpb]; ring
  calc
    (a - b) * (alpha ^ 2 * pa - beta ^ 2 * pb) =
        (pa - pb) * (alpha ^ 2 * pa - beta ^ 2 * pb) +
          alpha ^ 2 * pa * nb + beta ^ 2 * pb * na -
          alpha ^ 2 * na * pa - beta ^ 2 * nb * pb := by
      rw [ha, hb]
      ring
    _ = (pa - pb) * (alpha ^ 2 * pa - beta ^ 2 * pb) +
          alpha ^ 2 * pa * nb + beta ^ 2 * pb * na := by
      rw [hcrossA, hcrossB]
      ring
    _ = (alpha * pa - beta * pb) ^ 2 - pa * pb * (alpha - beta) ^ 2 +
          alpha ^ 2 * pa * nb + beta ^ 2 * pb * na := by
      rw [cutoff_two_point_identity]

/-- The positive cutoff pairing controls the weighted positive-part difference. -/
theorem cutoff_positivePart_energy_inequality (a b alpha beta : ℝ) :
    (a - b) * (alpha ^ 2 * positivePart a - beta ^ 2 * positivePart b) ≥
      (alpha * positivePart a - beta * positivePart b) ^ 2 -
        positivePart a * positivePart b * (alpha - beta) ^ 2 := by
  have hpa : 0 ≤ positivePart a := by
    change 0 ≤ max a 0
    exact le_max_right _ _
  have hpb : 0 ≤ positivePart b := by
    change 0 ≤ max b 0
    exact le_max_right _ _
  have hna : 0 ≤ negativePart a := by
    change 0 ≤ max (-a) 0
    exact le_max_right _ _
  have hnb : 0 ≤ negativePart b := by
    change 0 ≤ max (-b) 0
    exact le_max_right _ _
  have hcA : 0 ≤ alpha ^ 2 * positivePart a * negativePart b :=
    mul_nonneg (mul_nonneg (sq_nonneg alpha) hpa) hnb
  have hcB : 0 ≤ beta ^ 2 * positivePart b * negativePart a :=
    mul_nonneg (mul_nonneg (sq_nonneg beta) hpb) hna
  rw [cutoff_positivePart_identity]
  linarith

/-- The negative cutoff pairing has the reflected positive-part lower bound. -/
theorem cutoff_negativePart_energy_inequality (a b alpha beta : ℝ) :
    -((a - b) * (alpha ^ 2 * negativePart a - beta ^ 2 * negativePart b)) ≥
      (alpha * negativePart a - beta * negativePart b) ^ 2 -
        negativePart a * negativePart b * (alpha - beta) ^ 2 := by
  have h := cutoff_positivePart_energy_inequality (-a) (-b) alpha beta
  calc
    -((a - b) * (alpha ^ 2 * negativePart a - beta ^ 2 * negativePart b)) =
        (-a - -b) * (alpha ^ 2 * positivePart (-a) - beta ^ 2 * positivePart (-b)) := by
      simp only [positivePart, negativePart]
      ring
    _ ≥ (alpha * positivePart (-a) - beta * positivePart (-b)) ^ 2 -
        positivePart (-a) * positivePart (-b) * (alpha - beta) ^ 2 := by
      simpa only [positivePart, negativePart] using h

/-- The cutoff inequality holds at every real level, without a sign condition. -/
theorem cutoff_levelPositivePart_energy_inequality (k a b alpha beta : ℝ) :
    (a - b) * (alpha ^ 2 * levelPositivePart k a - beta ^ 2 * levelPositivePart k b) ≥
      (alpha * levelPositivePart k a - beta * levelPositivePart k b) ^ 2 -
        levelPositivePart k a * levelPositivePart k b * (alpha - beta) ^ 2 := by
  have h := cutoff_positivePart_energy_inequality (a - k) (b - k) alpha beta
  have ha : positivePart (a - k) = levelPositivePart k a := rfl
  have hb : positivePart (b - k) = levelPositivePart k b := rfl
  calc
    (a - b) * (alpha ^ 2 * levelPositivePart k a - beta ^ 2 * levelPositivePart k b) =
        ((a - k) - (b - k)) *
          (alpha ^ 2 * positivePart (a - k) - beta ^ 2 * positivePart (b - k)) := by
      rw [← ha, ← hb]
      ring
    _ ≥ (alpha * positivePart (a - k) - beta * positivePart (b - k)) ^ 2 -
        positivePart (a - k) * positivePart (b - k) * (alpha - beta) ^ 2 := h
    _ = (alpha * levelPositivePart k a - beta * levelPositivePart k b) ^ 2 -
        levelPositivePart k a * levelPositivePart k b * (alpha - beta) ^ 2 := by
      rw [ha, hb]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
