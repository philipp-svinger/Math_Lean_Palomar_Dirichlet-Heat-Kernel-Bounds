/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughEndpointNorms
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughForwardKernelColumns

/-! The diagonal power bound on a bounded open domain from positive-time evaluations. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
open MeasureTheory Metric Set

/-- A midpoint split gives the diagonal time decay uniformly on bounded open domains.
The regularity input is the actual family of continuous evaluations of the evolution. -/
theorem rough_transition_diagonal_bound_of_evaluations
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ)) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      has_dirichlet_evolution_evaluations hd hs hs₁ hlower hupper Ω hΩ hBounded →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) ≤
            C / ((b - a) ^ (1 / (2 * s))) ^ d := by
  let e := -(d : ℝ) / (4 * s)
  let D := dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper
  have hD : 0 < D := dirichletPointEvaluationConstant_pos hd hs hs₁ hds hlower hupper
  let B := (1 / 2 : ℝ) ^ e
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(D * B) ^ 2, pow_pos (mul_pos hD hB) _, ?_⟩
  intro Ω hΩ hBounded hev K hK S P Q k hComp a b ha hab hb x y
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith only [hab]
  have hmb : m < b := by dsimp only [m]; linarith only [hab]
  let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
  let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
  obtain ⟨F, hF, hFs⟩ := hev m b hmb K hK
  obtain ⟨R, hR, hRs⟩ := hev a m ham (reverseKernel a m K) (IsEllipticKernel.reverse hK a m)
  have hforward := dirichlet_endpoint_evaluation_le_sharp_norm hd hs hs₁ hds hlower hupper
    hmb Ω hΩ hBounded K hK F hF hFs (k mb).forward (k mb).continuous_forward (k mb).forward_ae x
  have hback := dirichlet_endpoint_evaluation_le_sharp_norm hd hs hs₁ hds hlower hupper
    ham Ω hΩ hBounded (reverseKernel a m K) (IsEllipticKernel.reverse hK a m) R hR hRs
    (k am).backward (k am).continuous_backward (k am).backward_ae y
  let L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hsplit : ((1 / 2 : ℝ) * L) ^ e = B * L ^ e := Real.mul_rpow (by norm_num) hL.le
  change ‖(k mb).forward x‖ ≤ D * (b - m) ^ e at hforward
  change ‖(k am).backward y‖ ≤ D * (m - a) ^ e at hback
  rw [show b - m = 1 / 2 * L by dsimp [m,L]; ring, hsplit] at hforward
  rw [show m - a = 1 / 2 * L by dsimp [m,L]; ring, hsplit] at hback
  have hpow : (L ^ e) ^ 2 = ((L ^ (1 / (2 * s))) ^ d)⁻¹ := by
    rw [← Real.rpow_natCast (L ^ e) 2, ← Real.rpow_mul hL.le, ← Real.rpow_natCast _ d,
      ← Real.rpow_mul hL.le, ← Real.rpow_neg hL.le]
    congr 1
    dsimp only [e]
    push_cast
    ring
  rw [hComp a m b ha ham hmb hb x y]
  calc
    _ ≤ |∫ z in Ω, (k mb).row x z * (k am).column y z| := le_abs_self _
    _ ≤ ‖(k mb).forward x‖ * ‖(k am).backward y‖ :=
      abs_chapman_integral_le_evaluation_norms Ω (k am) (k mb) x y
    _ ≤ (D * (B * L ^ e)) * (D * (B * L ^ e)) :=
      mul_le_mul hforward hback (norm_nonneg _) (hforward.trans' (norm_nonneg _))
    _ = (D * B) ^ 2 / ((L ^ (1 / (2 * s))) ^ d) := by
      rw [div_eq_mul_inv, ← hpow]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
