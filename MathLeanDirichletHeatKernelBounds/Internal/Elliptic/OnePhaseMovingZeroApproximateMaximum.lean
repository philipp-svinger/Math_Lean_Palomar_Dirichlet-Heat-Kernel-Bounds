/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMovingZeroBlowup
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseNestedPositivePhase
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveBallNormalizedHeight
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryMovingBallApproximateMaximum
import Mathlib.Tactic.NormNum

/-! Actual bounded minima cannot form an expanding sequence of approximate
maxima at positive tangent balls after recentering at their zeros. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- The limiting equation and global maximum are constructed from the original
minima, not assumed of a limit or of a rescaled minimizer. -/
theorem onePhase_moving_zero_approximate_maximum_sequence_impossible
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 < M)
    (K : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (htrans : ∀ n x z b, K n (x + b) (z + b) = K n x z)
    (D : ℕ → Set (Space d)) (hDopen : ∀ n, IsOpen (D n))
    (hDbounded : ∀ n, Bornology.IsBounded (D n))
    (hDunit : ∀ n, closedBall (0 : Space d) 1 ⊆ D n)
    (u : ∀ n, InteractionLift d s (D n))
    (hminimum : ∀ n, ∀ v : InteractionLift d s (D n),
      (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict (D n)ᶜ]
        (u n : Space d → ℝ) →
      (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => K n) 0
          (u n : Space d → ℝ) (u n : Space d → ℝ) q) +
          M * (volume (D n ∩ {x | 0 < (u n : Space d → ℝ) x})).toReal ≤
      (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => K n) 0
          (v : Space d → ℝ) (v : Space d → ℝ) q) +
          M * (volume (D n ∩ {x | 0 < (v : Space d → ℝ) x})).toReal)
    (hrange : ∀ n x, 0 ≤ u n x ∧ u n x ≤ 1)
    (hcontinuous : ∀ n, ContinuousOn (u n : Space d → ℝ) (D n))
    (y z : ℕ → Space d)
    (hy : ∀ n, y n ∈ ball (0 : Space d) (1 / 8 : ℝ))
    (hzero : ∀ n, u n (y n) = 0) (hz : ∀ n, ‖z n‖ = 1)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hrzero : Tendsto r atTop (𝓝 0))
    (hball : ∀ n, ball (y n + r n • z n) (r n) ⊆ D n)
    (hpositive : ∀ n, ∀ x ∈ ball (y n + r n • z n) (r n), 0 < u n x)
    (R ε : ℕ → ℝ) (hR : Tendsto R atTop atTop)
    (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ n x, ‖x‖ < R n →
      u n (y n + r n • x) ≤ (1 + ε n) * u n (y n + r n • z n)) :
    False := by
  obtain ⟨c, hc, hheight⟩ := onePhase_positive_ball_normalized_height_exists
    hd hs hs1 hlower hupper M hM
  obtain ⟨A, hA, hcompact⟩ := exists_onePhase_bounded_moving_zero_blowup_subsequence
    hd hs hs1 hlower hupper M hM.le
  obtain ⟨V, hV, hVtail, hVzero, hVnonneg, hVgrowth, σ, hσ,
      Kinf, hKinf, hKinftrans, hlocal, huniform, htail, hregional,
      hpreenergy, hpair⟩ :=
    hcompact K hK htrans D hDopen hDbounded hDunit u hminimum
      hrange hcontinuous y hy hzero r hr hrzero
  let F : ℕ → Space d → ℝ := fun n x =>
    ((2 * r (σ n)) ^ s)⁻¹ * u (σ n) (y (σ n) + r (σ n) • x)
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  let htwor : ∀ n, 0 < 2 * r n := fun n => mul_pos (by norm_num) (hr n)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Kn : ℕ → Kernel d := fun n =>
    rescaleKernel (rescaleKernel (fun _ : ℝ => K (σ n)) s 0 (y (σ n))
      (1 / 2 : ℝ) hhalf O) s 0 0 (2 * r (σ n)) (htwor (σ n)) O
  have hmark (n : ℕ) : c ≤ F n (z (σ n)) := by
    exact hheight (K (σ n)) (hK (σ n)) (D (σ n)) (hDopen (σ n))
      (hDbounded (σ n)) (u (σ n)) (hminimum (σ n))
      (fun x => (hrange (σ n) x).1) (hcontinuous (σ n))
      (y (σ n) + r (σ n) • z (σ n)) (r (σ n)) (hr (σ n))
      (hball (σ n)) (hpositive (σ n))
  have happroxF (n : ℕ) (x : Space d) (hx : ‖x‖ < R (σ n)) :
      F n x ≤ (1 + ε (σ n)) * F n (z (σ n)) := by
    have ha : 0 ≤ ((2 * r (σ n)) ^ s)⁻¹ :=
      inv_nonneg.mpr (Real.rpow_nonneg (htwor (σ n)).le s)
    have h := mul_le_mul_of_nonneg_left (happrox (σ n) x hx) ha
    simpa only [F, mul_left_comm] using h
  have hpairF (w : Space d → ℝ) (hw : MemHs s w)
      (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
        (ball (0 : Space d) 2)ᶜ, w x = 0) :
      Tendsto (fun n => energyForm (Kn n) 0 (F n) w) atTop
        (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 V w)) := by
    exact (hpair 2 (by norm_num)).2 w hw hwzero
  have hzeroF (n : ℕ) (w : Space d → ℝ) (hw : MemHs s w)
      (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
        (ball (z (σ n)) 1)ᶜ, w x = 0) :
      energyForm (Kn n) 0 (F n) w = 0 := by
    exact onePhase_nested_rescaled_positive_ball_energyForm_eq_zero
      hd hs hs1 hlower hupper (K (σ n)) (hK (σ n))
      (D (σ n)) (hDopen (σ n)) (hDbounded (σ n)) M hM.le
      (u (σ n)) (hminimum (σ n)) (y (σ n)) (z (σ n))
      (r (σ n)) (hr (σ n)) (hball (σ n)) (hpositive (σ n)) w hw hwzero
  exact stationary_moving_ball_approximate_maximum_impossible
    hd hs hs1 hlower hupper Kinf hKinf V hV hVzero hVnonneg
    (hregional 2 (by norm_num)).1 F hlocal
    (fun n => z (σ n)) (fun n => hz (σ n)) c hc hmark
    (fun n => R (σ n)) (fun n => ε (σ n))
    (hR.comp hσ.tendsto_atTop) (hε.comp hσ.tendsto_atTop)
    happroxF Kn hpairF hzeroF

end MathLeanDirichletHeatKernelBounds.Internal
