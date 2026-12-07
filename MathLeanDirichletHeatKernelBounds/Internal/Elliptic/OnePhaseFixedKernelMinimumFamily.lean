/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialBufferedFreeBoundary
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.InverseKernelScales
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Actual fixed-kernel minimizing blow-up families on expanding inverse scales. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal Topology

private theorem onePhase_spatialAffine_domain {d : ℕ} {E : Set (Space d)}
    (ho : IsOpen E) (hb : Bornology.IsBounded E) (a : Space d) {R : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (hBuffer : closedBall a (4 * R) ⊆ E) :
    let S := spatialAffine a R hR O
    IsOpen (S ⁻¹' E) ∧ Bornology.IsBounded (S ⁻¹' E) ∧
      closedBall (0 : Space d) 1 ⊆ S ⁻¹' E := by
  intro S
  have hAnti : AntilipschitzWith (Real.toNNReal R⁻¹) S := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro x y
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr hR.le), spatialAffine_dist, ← mul_assoc,
      inv_mul_cancel₀ hR.ne', one_mul]
  refine ⟨ho.preimage S.continuous, hAnti.isBounded_preimage hb, ?_⟩
  intro x hx
  apply hBuffer
  rw [mem_closedBall] at hx ⊢
  have hSzero : S 0 = a := by simp [S, spatialAffine_apply]
  rw [← hSzero, spatialAffine_dist]
  calc
    R * dist x 0 ≤ R * 1 := mul_le_mul_of_nonneg_left hx hR.le
    _ ≤ 4 * R := by linarith only [hR]

private theorem onePhase_mem_closure_of_right_positive {D : Set (Space 1)} (u : Space 1 → ℝ)
    (hD : closedBall (0 : Space 1) 1 ⊆ D)
    (hPositive : ∀ x ∈ D, 0 < x 0 → 0 < u x) :
    (0 : Space 1) ∈ closure (D ∩ {x | 0 < u x}) := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let τ : ℝ := min (1 / 2) (ε / 2)
  have hτpos : 0 < τ := by
    dsimp only [τ]
    exact lt_min (by norm_num) (div_pos hε (by norm_num))
  have hτle : τ ≤ 1 := by
    dsimp only [τ]
    linarith only [min_le_left (1 / 2 : ℝ) (ε / 2)]
  have hτε : τ < ε := by
    dsimp only [τ]
    linarith only [min_le_right (1 / 2 : ℝ) (ε / 2), hε]
  let x : Space 1 := PiLp.single 2 (0 : Fin 1) τ
  have hxcoord : x 0 = τ := by simp [x]
  have hxnorm : ‖x‖ = τ := by
    dsimp only [x]
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hτpos]
  have hxunit : x ∈ closedBall (0 : Space 1) 1 := by
    change dist x 0 ≤ 1
    rw [dist_eq_norm, sub_zero, hxnorm]
    exact hτle
  have hxD : x ∈ D := hD hxunit
  have hpositive := hPositive x hxD (hxcoord.symm ▸ hτpos)
  refine ⟨x, ⟨hxD, hpositive⟩, ?_⟩
  have hdist : dist x 0 < ε := by
    rw [dist_eq_norm, sub_zero, hxnorm]
    exact hτε
  simpa only [dist_comm] using hdist

/-- Every positive scale sequence admits actual rescaled minima for one fixed
elliptic translation-invariant kernel, with the same positive phase coefficient. -/
theorem exists_onePhase_fixed_kernel_blowup_minimum_family
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ Mhat : ℝ, 0 < Mhat ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y c : Space 1, K0 (x + c) (y + c) = K0 x y) →
        ∀ R : ℕ → ℝ, (hR : ∀ n, 0 < R n) →
          ∃ K : ℕ → Space 1 → Space 1 → ℝ≥0∞,
          ∃ D : ℕ → Set (Space 1),
          ∃ u : ∀ n, InteractionLift 1 s (D n),
            (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n) ∧
              (∀ x y c : Space 1, K n (x + c) (y + c) = K n x y)) ∧
            (∀ n, IsOpen (D n) ∧ Bornology.IsBounded (D n) ∧
              closedBall (0 : Space 1) 1 ⊆ D n) ∧
            (∀ n, ∀ z : InteractionLift 1 s (D n),
              (z : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict (D n)ᶜ]
                (u n : Space 1 → ℝ) →
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K n) 0
                  (u n : Space 1 → ℝ) (u n : Space 1 → ℝ) q) +
                  Mhat * (volume (D n ∩ {x | 0 < (u n : Space 1 → ℝ) x})).toReal ≤
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K n) 0
                  (z : Space 1 → ℝ) (z : Space 1 → ℝ) q) +
                  Mhat * (volume (D n ∩ {x | 0 < z x})).toReal) ∧
            (∀ n, (∀ x, 0 ≤ (u n : Space 1 → ℝ) x ∧ (u n : Space 1 → ℝ) x ≤ 1) ∧
              ContinuousOn (u n : Space 1 → ℝ) (D n) ∧
              (u n : Space 1 → ℝ) 0 = 0 ∧
              (0 : Space 1) ∈ closure (D n ∩ {x | 0 < (u n : Space 1 → ℝ) x}) ∧
              (∀ x ∈ D n, x 0 ≤ 0 → (u n : Space 1 → ℝ) x = 0) ∧
              (∀ x ∈ D n, 0 < x 0 → 0 < (u n : Space 1 → ℝ) x) ∧
              (∀ x ∈ D n, ∀ y ∈ D n, x 0 ≤ y 0 →
                (u n : Space 1 → ℝ) x ≤ (u n : Space 1 → ℝ) y)) ∧
            (∀ n, rescaleKernel (fun _ : ℝ => K n) s 0 (0 : Space 1)
              (R n) (hR n)
              (LinearIsometryEquiv.refl ℝ (Space 1)) =
                (fun _ : ℝ => K0)) := by
  classical
  let I : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let O : Space 1 ≃ₗᵢ[ℝ] Space 1 := LinearIsometryEquiv.refl ℝ (Space 1)
  obtain ⟨M, r0, hM, hr0, _hr0le, hbufferedFactory⟩ :=
    exists_onePhase_initial_interval_uniformly_buffered_freeBoundary
      hs0 hs1 hlower hupper
  let Mhat : ℝ := M * r0 ^ (2 * s)
  have hMhat : 0 < Mhat := by
    dsimp only [Mhat]
    exact mul_pos hM (Real.rpow_pos_of_pos hr0 _)
  refine ⟨Mhat, hMhat, ?_⟩
  intro K0 hK0 htrans0 R hR
  have hIopen : IsOpen I := onePhase_initialInterval_geometry.1
  have hIbounded : Bornology.IsBounded I := onePhase_initialInterval_geometry.2.1
  have hInverse (n : ℕ) :=
    exists_ellipticKernel_inverse_two_spatial_scales K0 hK0 htrans0 r0 (R n) hr0 (hR n)
  let L : ℕ → Space 1 → Space 1 → ℝ≥0∞ := fun n => Classical.choose (hInverse n)
  have hInverseSpec (n : ℕ) := Classical.choose_spec (hInverse n)
  have hLell (n : ℕ) := (hInverseSpec n).1
  have hLtrans (n : ℕ) := (hInverseSpec n).2.1
  have hLidentity (n : ℕ) := (hInverseSpec n).2.2
  have hOriginal (n : ℕ) := hbufferedFactory (L n) (hLell n) (hLtrans n)
  let w : ℕ → InteractionLift 1 s I := fun n => Classical.choose (hOriginal n)
  have hOriginalW (n : ℕ) := Classical.choose_spec (hOriginal n)
  let a : ℕ → Space 1 := fun n => Classical.choose (hOriginalW n)
  have hOriginalData (n : ℕ) := Classical.choose_spec (hOriginalW n)
  have hOriginalRange (n : ℕ) := (hOriginalData n).2.1
  have hOriginalContinuous (n : ℕ) := (hOriginalData n).2.2.1
  have hOriginalMinimum (n : ℕ) := (hOriginalData n).2.2.2.1
  have hOriginalZero (n : ℕ) := (hOriginalData n).2.2.2.2.2.1
  have hOriginalBuffer (n : ℕ) := (hOriginalData n).2.2.2.2.2.2.2.1
  have hOriginalMonotone (n : ℕ) := (hOriginalData n).2.2.2.2.2.2.2.2.1
  have hOriginalLeftZero (n : ℕ) := (hOriginalData n).2.2.2.2.2.2.2.2.2.1
  have hOriginalRightPositive (n : ℕ) := (hOriginalData n).2.2.2.2.2.2.2.2.2.2
  let S : ℕ → Space 1 ≃ₜ Space 1 := fun n => spatialAffine (a n) r0 hr0 O
  let D : ℕ → Set (Space 1) := fun n => (S n) ⁻¹' I
  let K : ℕ → Space 1 → Space 1 → ℝ≥0∞ := fun n x y =>
    rescaleKernel (fun _ : ℝ => L n) s 0 (a n) r0 hr0 O 0 x y
  have hKslice (n : ℕ) : (fun _ : ℝ => K n) =
      rescaleKernel (fun _ : ℝ => L n) s 0 (a n) r0 hr0 O := by
    funext t x y
    rfl
  have hKell (n : ℕ) : IsEllipticKernel s lower upper (fun _ : ℝ => K n) := by
    rw [hKslice n]
    exact IsEllipticKernel.rescale (hLell n) 0 (a n) r0 hr0 O
  have hSzero (n : ℕ) : S n 0 = a n := by
    simp [S, O]
  have hScoord (n : ℕ) (x : Space 1) :
      (S n x) 0 = a n 0 + r0 * x 0 := by
    simp [S, O]
  have hKtrans (n : ℕ) :
      ∀ x y c : Space 1, K n (x + c) (y + c) = K n x y := by
    intro x y c
    change ENNReal.ofReal (r0 ^ (((1 : ℕ) : ℝ) + 2 * s)) *
        L n (S n (x + c)) (S n (y + c)) =
      ENNReal.ofReal (r0 ^ (((1 : ℕ) : ℝ) + 2 * s)) * L n (S n x) (S n y)
    have hshift (z : Space 1) : S n (z + c) = S n z + r0 • c := by
      simp [S, O, spatialAffine_apply, map_add, smul_add, add_assoc]
    rw [hshift x, hshift y]
    exact congrArg
      (fun q : ℝ≥0∞ => ENNReal.ofReal (r0 ^ (((1 : ℕ) : ℝ) + 2 * s)) * q)
      (hLtrans n (S n x) (S n y) (r0 • c))
  have hDomainProperties (n : ℕ) :=
    onePhase_spatialAffine_domain hIopen hIbounded (a n) hr0 O (hOriginalBuffer n)
  have hAffineMinimumFamily (n : ℕ) :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      (by norm_num : 0 < 1) hs0 (fun _ : ℝ => L n) (hLell n)
      hlower hupper I I hIopen hIbounded hIopen.measurableSet Subset.rfl
      M (w n) 0 (a n) r0 hr0 O 0
      (by
        intro z hz
        simpa only [timeAffine_apply, mul_zero, zero_add] using
          hOriginalMinimum n z hz)
      1 (by norm_num)
  let u : ∀ n : ℕ, InteractionLift 1 s (D n) :=
    fun n => Classical.choose (hAffineMinimumFamily n)
  have hAffineData (n : ℕ) := Classical.choose_spec (hAffineMinimumFamily n)
  have hformula (n : ℕ) (x : Space 1) :
      (u n : Space 1 → ℝ) x = (w n : Space 1 → ℝ) (S n x) := by
    simpa only [u, S, one_mul] using (hAffineData n).1 x
  have hminimum (n : ℕ) :
      ∀ z : InteractionLift 1 s (D n),
        (z : Space 1 → ℝ) =ᵐ[(volume : Measure (Space 1)).restrict (D n)ᶜ]
          (u n : Space 1 → ℝ) →
        (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K n) 0
            (u n : Space 1 → ℝ) (u n : Space 1 → ℝ) q) +
            Mhat * (volume (D n ∩ {x | 0 < (u n : Space 1 → ℝ) x})).toReal ≤
        (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K n) 0
            (z : Space 1 → ℝ) (z : Space 1 → ℝ) q) +
            Mhat * (volume (D n ∩ {x | 0 < z x})).toReal := by
    intro z hz
    have h := (hAffineData n).2 z hz
    simpa only [u, D, S, ← hKslice n, one_pow, mul_one, Mhat] using h
  have hKidentity (n : ℕ) :
      rescaleKernel (fun _ : ℝ => K n) s 0 (0 : Space 1)
        (R n) (hR n) O = (fun _ : ℝ => K0) := by
    funext t x y
    rw [hKslice n]
    exact hLidentity n (a n) t x y
  refine ⟨K, D, u, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨hKell n, hKtrans n⟩
  · exact hDomainProperties
  · exact hminimum
  · intro n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [hformula n x]
      constructor
      · simpa only [one_mul] using (hOriginalRange n (S n x)).1
      · simpa only [one_mul] using (hOriginalRange n (S n x)).2
    · have hcompose :
          ContinuousOn (fun x : Space 1 => (w n : Space 1 → ℝ) (S n x)) (D n) :=
        (hOriginalContinuous n).comp (S n).continuous.continuousOn
          (fun x hx => hx)
      have heq : (u n : Space 1 → ℝ) =
          fun x => (w n : Space 1 → ℝ) (S n x) := funext (hformula n)
      rw [heq]
      exact hcompose
    · rw [hformula n 0, hSzero n]
      simpa only [one_mul] using hOriginalZero n
    · exact onePhase_mem_closure_of_right_positive _ (hDomainProperties n).2.2
        (fun x hx hxp => by
          rw [hformula n x]
          apply hOriginalRightPositive n _ hx
          rw [hScoord n x]
          exact lt_add_of_pos_right _ (mul_pos hr0 hxp))
    · intro x hx hxleft
      have hSleft : (S n x) 0 ≤ a n 0 := by
        rw [hScoord n x]
        have hmul : r0 * x 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le hxleft
        linarith only [hmul]
      have hzeroOriginal := hOriginalLeftZero n (S n x) hx hSleft
      rw [hformula n x]
      simpa only [one_mul] using hzeroOriginal
    · intro x hx hxright
      have hSright : a n 0 < (S n x) 0 := by
        rw [hScoord n x]
        exact lt_add_of_pos_right _ (mul_pos hr0 hxright)
      have hpositiveOriginal := hOriginalRightPositive n (S n x) hx hSright
      rw [hformula n x]
      simpa only [one_mul] using hpositiveOriginal
    · intro x hx y hy hxy
      have hSorder : (S n x) 0 ≤ (S n y) 0 := by
        rw [hScoord n x, hScoord n y]
        have hmul := mul_le_mul_of_nonneg_left hxy hr0.le
        linarith only [hmul]
      have hmonoOriginal := hOriginalMonotone n (S n x) hx (S n y) hy hSorder
      rw [hformula n x, hformula n y]
      exact hmonoOriginal
  · exact hKidentity

end MathLeanDirichletHeatKernelBounds.Internal

end
