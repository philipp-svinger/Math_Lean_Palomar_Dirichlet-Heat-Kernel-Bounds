/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHolderImprovement
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHolderShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoBootstrapExponents
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ContinuousAEBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite Campanato bootstrap for bounded stationary forced weak solutions
with translation-invariant kernels. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

private theorem holder_iteration_radius_pos_le (n : ℕ) :
    let r : ℝ := Nat.rec (1 / 2) (fun _ ρ => ρ / 4) n
    0 < r ∧ r ≤ 1 / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      let ρ : ℝ := Nat.rec (1 / 2) (fun _ r => r / 4) n
      change 0 < ρ / 4 ∧ ρ / 4 ≤ 1 / 2
      have hρ : 0 < ρ ∧ ρ ≤ 1 / 2 := ih
      exact ⟨div_pos hρ.1 (by norm_num), by linarith [hρ.2]⟩

/-- Iterate the checked stationary Hölder seed and improvement with the
literal Campanato exponent recurrence. Each step gives a representative of
the same raw profile and a structural seminorm bound. -/
theorem stationary_bounded_holder_iterate_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ < min (2 * s) 1) (n : ℕ) :
    let D := (d : ℝ) + 2 * s
    let β : ℕ → ℝ := Nat.rec 0 (fun _ b =>
      Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ))
    let ρ : ℕ → ℝ := Nat.rec (1 / 2) (fun _ r => r / 4)
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ) (M : ℝ), 0 ≤ M →
        (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |u y| ≤ M) →
        MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b)
          (ball (0 : Space d) 2) (fun z => u z.2) (fun z => f z.2)) →
      ∃ w : ball (0 : Space d) (ρ n) → ℝ, Continuous w ∧
        (∀ᵐ y : ball (0 : Space d) (ρ n) ∂volume.comap Subtype.val, u y.val = w y) ∧
        weightedTailNorm s u < ⊤ ∧
        ∀ x y, |w x - w y| ≤ C * (M + (weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal) *
          ‖x.val - y.val‖ ^ β (n + 1) := by
  intro D β ρ
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by positivity)
  have hΓ₂ : Γ < 2 * s := hΓmax.trans_le (min_le_left _ _)
  obtain ⟨_, _, hβ, _, _⟩ := campanato_bootstrap_exponents_converge hD hs hΓ hΓ₂
  induction n with
  | zero =>
      have hβseed : β (0 + 1) = Γ * (1 - (D + 2 * Γ) / (D + 2 * (2 * s) + 2 * Γ)) := by
        change Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * 0)) * (0 - Γ) = _
        rw [mul_zero, sub_zero, zero_sub, show 4 * s = 2 * (2 * s) by ring]
        ring
      rw [hβseed]
      exact stationary_bounded_holder_representative_exists hd hs hs₁ hlower hupper Γ hΓ hΓmax
  | succ j ih =>
      obtain ⟨C₀, hC₀, hprev⟩ := ih
      have hρ₂ : ρ j ≤ 2 := (holder_iteration_radius_pos_le j).2.trans (by norm_num)
      obtain ⟨C₁, hC₁, himprove⟩ := stationary_holder_improve_exists hd hs hs₁ hlower hupper
        Γ hΓ hΓmax (hβ (j + 1)).1 (hβ (j + 1)).2.1 (holder_iteration_radius_pos_le j).1 hρ₂
      refine ⟨C₁ * (C₀ + 1), mul_pos hC₁ (by linarith), ?_⟩
      intro K₀ hK htrans u f M hM huM hf hweak
      obtain ⟨w, hw, huw, huTail, hpair⟩ := hprev K₀ hK htrans u f M hM huM hf hweak
      obtain ⟨v₀, hv₀, huv₀, _, _⟩ := stationary_publicWeak_exists_measurable_profile hweak
      have huMeas : AEMeasurable u volume := hv₀.aemeasurable.congr huv₀.symm
      obtain ⟨v, hv, huv, hvw⟩ :=
        measurable_spatial_patch_of_representative huMeas measurableSet_ball w hw huw
      let W := M + (weightedTailNorm s u).toReal +
        (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal
      have hW : 0 ≤ W := add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      have hTailEq := weightedTailNorm_congr_ae s huv
      have hvTail : weightedTailNorm s v < ⊤ := by rwa [← hTailEq]
      have hweakV (a b : ℝ) (hab : a < b) :
          IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) (ball (0 : Space d) 2)
            (fun z => v z.2) (fun z => f z.2) := by
        apply IsWeakSolution.congr_ae s (fun _ => K₀) (Ioo a b) (ball (0 : Space d) 2)
          _ _ _ _ (hweak a b hab) _ Filter.EventuallyEq.rfl
        rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
        exact Measure.quasiMeasurePreserving_snd.ae huv
      have huMsub : ∀ᵐ y : ball (0 : Space d) (ρ j) ∂volume.comap Subtype.val,
          |u y.val| ≤ M :=
        (ae_restrict_iff_subtype measurableSet_ball (p := fun y => |u y| ≤ M)).mp
          (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hρ₂) huM)
      have hwM : ∀ᵐ y : ball (0 : Space d) (ρ j) ∂volume.comap Subtype.val, |w y| ≤ M := by
        filter_upwards [huMsub, huw] with y hy heq
        simpa only [heq] using hy
      have hvM (y : Space d) (hy : y ∈ ball (0 : Space d) (ρ j)) : |v y| ≤ M := by
        have hpoint := Foundations.Regularity.continuous_le_of_ae_le volume
          (ball (0 : Space d) (ρ j)) measurableSet_ball
          (by rw [isOpen_ball.interior_eq]; exact subset_closure) (fun q => |w q|) hw.abs M hwM
        exact (congrArg abs (hvw ⟨y, hy⟩)).le.trans (hpoint ⟨y, hy⟩)
      have hvHolder (y : Space d) (hy : y ∈ ball (0 : Space d) (ρ j))
          (z : Space d) (hz : z ∈ ball (0 : Space d) (ρ j)) :
          |v y - v z| ≤ C₀ * W * ‖y - z‖ ^ β (j + 1) := by
        calc
          |v y - v z| = |w ⟨y, hy⟩ - w ⟨z, hz⟩| := by rw [← hvw ⟨y, hy⟩, ← hvw ⟨z, hz⟩]
          _ ≤ _ := hpair ⟨y, hy⟩ ⟨z, hz⟩
      obtain ⟨z, hz, hvz, hzPair⟩ := himprove K₀ hK htrans v f hv hvTail hf hweakV
        (C₀ * W) M (mul_nonneg hC₀.le hW) hM hvM hvHolder
      refine ⟨z, hz, ?_, huTail, ?_⟩
      · have hSub : ∀ᵐ y : ball (0 : Space d) (ρ j / 4) ∂volume.comap Subtype.val,
            u y.val = v y.val :=
          (ae_restrict_iff_subtype measurableSet_ball (p := fun y => u y = v y)).mp
            (ae_restrict_of_ae huv)
        filter_upwards [hSub, hvz] with y hy heq
        exact hy.trans heq
      · intro x y
        have hcoef : C₀ * W + M + (weightedTailNorm s v).toReal +
            (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal = (C₀ + 1) * W := by
          rw [← hTailEq]
          dsimp only [W]
          ring
        have h := hzPair x y
        rw [hcoef] at h
        exact h.trans_eq (by ring)

/-- Every exponent strictly below `min (2 * s) 1` is reached on a fixed
smaller ball for bounded stationary forced weak solutions. The radius and
seminorm constant depend only on the structural parameters and exponent. -/
theorem stationary_bounded_holder_bootstrap_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (α : ℝ) (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1 / 2 ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ) (M : ℝ), 0 ≤ M →
        (∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |u y| ≤ M) →
        MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b)
          (ball (0 : Space d) 2) (fun z => u z.2) (fun z => f z.2)) →
      ∃ w : ball (0 : Space d) ρ → ℝ, Continuous w ∧
        (∀ᵐ y : ball (0 : Space d) ρ ∂volume.comap Subtype.val, u y.val = w y) ∧
        weightedTailNorm s u < ⊤ ∧
        ∀ x y, |w x - w y| ≤ C * (M + (weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal) * ‖x.val - y.val‖ ^ α := by
  let Γ := (α + min (2 * s) 1) / 2
  have hαΓ : α < Γ := by dsimp only [Γ]; linarith
  have hΓmax : Γ < min (2 * s) 1 := by dsimp only [Γ]; linarith
  have hΓ : 0 < Γ := hα.trans hαΓ
  have hΓ₂ : Γ < 2 * s := hΓmax.trans_le (min_le_left _ _)
  let D := (d : ℝ) + 2 * s
  let β : ℕ → ℝ := Nat.rec 0 (fun _ b =>
    Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * b)) * (b - Γ))
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by positivity)
  obtain ⟨_, _, _, _, hexists⟩ := campanato_bootstrap_exponents_converge hD hs hΓ hΓ₂
  obtain ⟨N, hN⟩ := hexists α hαΓ
  change α < β N at hN
  have hNne : N ≠ 0 := by
    intro hzero
    rw [hzero] at hN
    exact hα.not_gt hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNne
  obtain ⟨C, hC, hiter⟩ :=
    stationary_bounded_holder_iterate_exists hd hs hs₁ hlower hupper Γ hΓ hΓmax n
  let ρ : ℝ := Nat.rec (1 / 2) (fun _ r => r / 4) n
  obtain ⟨hρ, hρhalf⟩ := holder_iteration_radius_pos_le n
  refine ⟨C, ρ, hC, hρ, hρhalf, ?_⟩
  intro K₀ hK htrans u f M hM huM hf hweak
  obtain ⟨w, hw, huw, hTail, hpair⟩ := hiter K₀ hK htrans u f M hM huM hf hweak
  refine ⟨w, hw, huw, hTail, ?_⟩
  intro x y
  have hdist : ‖x.val - y.val‖ ≤ 1 := by
    have hx := mem_ball.mp x.property
    have hy := mem_ball.mp y.property
    rw [← dist_eq_norm]
    apply (dist_triangle x.val 0 y.val).trans
    rw [dist_comm (0 : Space d) y.val]
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (x.val - y.val)) hdist hα.le hN.le
  have hW : 0 ≤ M + (weightedTailNorm s u).toReal +
      (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal :=
    add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  exact (hpair x y).trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hC.le hW))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
