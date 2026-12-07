/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicMovingDomainSmoothLimit
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicMovingCapLocalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.HalfspaceBufferedSmoothSolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicLimitGrowth
import Mathlib.Tactic.Linarith

/-! Full weak stability on each ancient half-space cap, along one kernel subsequence. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- One density-kernel subsequence yields the original weak solution predicate
on every centered ancient half-space cap. At each cap, the weak tests are
recovered using the energy on the larger ball and the true weighted tail. -/
theorem exists_parabolic_moving_domain_weak_halfspace_limit
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (Ω : ℕ → Set (Space d)), (∀ n, IsOpen (Ω n)) →
      (∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
        ∀ᶠ n in atTop, A ⊆ Ω n) →
      ∀ (un gn : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ),
      let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
      let B (R : ℝ) := ball (0 : Space d) R
      (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
        IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R) (un n) (gn n)) →
      (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
        un n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (B R \ Ω n))] 0) →
      (∀ R : ℝ, 1 ≤ R → AEStronglyMeasurable u (volume.restrict (I R ×ˢ univ))) →
      (∀ R : ℝ, 1 ≤ R → ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        Tendsto (fun n => un n z) atTop (𝓝 (u z))) →
      ∀ γ : ℝ, 0 ≤ γ → γ < 2 * s →
      ∀ G : ℝ → ℝ, (∀ R : ℝ, 1 ≤ R → 0 ≤ G R) →
      (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
          |un n z| ≤ G R * (1 + ‖z.2‖ ^ γ)) →
      ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (Ω n ∩ B R)),
          |gn n z| ≤ e n) →
      ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => Kinf) (I R)
        ({x | 0 < inner ℝ x ν} ∩ B R) u 0 := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hSmooth⟩ :=
    exists_parabolic_moving_domain_smooth_limit_of_eventual_test_capture
      hd hs hs₁ hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro ν hν Ω hOpen hCapture un gn u I B hWeak hZero hu hConv γ hγ hγ₂ G hG hHeight
    e he heLim heBound R hR
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hTime : ∀ S : ℝ, R ≤ S → I R ⊆ I S := by
    intro S hRS
    exact Ioo_subset_Ioo_left (neg_le_neg (Real.rpow_le_rpow hR₀.le hRS
      (mul_nonneg (by norm_num) hs.le)))
  let S := 2 * (R + 4)
  have hS : 1 ≤ S := by dsimp [S]; linarith only [hR]
  have hSHalf : S / 2 = R + 4 := by dsimp [S]; ring
  have hBoundOne : ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I S ×ˢ (Ω n ∩ B S)),
        |gn n z| ≤ 1 := by
    filter_upwards [heLim.eventually_lt_const one_pos, heBound S hS] with n hn hfn
    exact hfn.mono fun _ hz => hz.trans hn.le
  have hEnergy := parabolic_moving_cap_limit_local_energy hd hs hs₁ hds hlower hupper
    hγ hγ₂ (hG S hS) zero_le_one S (zero_lt_one.trans_le hS) Ω (fun n _ => Kn n) hK un gn u
    ((hWeak S hS).mono fun n hn => ⟨hOpen n, hn⟩)
    (hZero S hS) (hHeight S hS) hBoundOne (hConv S hS)
  rw [hSHalf] at hEnergy
  have hEnergyR : (∫⁻ t in I R, fractionalEnergy s (B (R + 4)) (B (R + 4))
      (fun x => u (t, x))) < ⊤ :=
    (lintegral_mono_set (hTime (R + 4) (by linarith))).trans_lt hEnergy
  have hUGrowth := ae_abs_le_of_eventual_ae_of_tendsto
    (volume.restrict (I R ×ˢ univ)) un u (fun z => G R * (1 + ‖z.2‖ ^ γ))
    (hConv R hR) (hHeight R hR)
  rw [inter_comm]
  apply halfspace_buffered_isWeakSolution_of_smooth hd hs hs₁ hlower hupper
      hγ hγ₂ (hG R hR) (neg_lt_zero.mpr (Real.rpow_pos_of_pos hR₀ _)) ν hν R hR₀
      Kinf hKinf htransInf u (hu R hR) hUGrowth hEnergyR
  intro η hη hηc hηI φ hφ hφc hφH
  obtain ⟨T, hT, hφT⟩ := hφc.isBounded.subset_ball_lt R (0 : Space d)
  have hT₁ : 1 ≤ T := hR.trans hT.le
  let D (n : ℕ) := Ω n ∩ B T
  have hTest : ∀ᶠ n in atTop, tsupport φ ⊆ D n :=
    (hCapture (tsupport φ) hφc hφH).mono fun _ hn => subset_inter hn hφT
  have hEq : ∀ᶠ n in atTop, IsWeakSolution s (fun _ => Kn n) (I R) (D n) (un n) (gn n) :=
    (hWeak T hT₁).mono fun n hn => IsWeakSolution.restrict_time s (fun _ => Kn n)
      (I T) (I R) (D n) (un n) (gn n) hn isOpen_Ioo (hTime T hT.le)
  have hForce : ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ D n), |gn n z| ≤ e n :=
    (heBound T hT₁).mono fun _ hn =>
      ae_restrict_of_ae_restrict_of_subset (prod_mono_left (hTime T hT.le)) hn
  exact hSmooth (-(R ^ (2 * s))) 0 D un gn u hEq (hu R hR) (hConv R hR)
    γ hγ hγ₂ (G R) (hG R hR) (hHeight R hR) e he heLim hForce η hη hηc hηI φ hφ hφc hTest

end MathLeanDirichletHeatKernelBounds.Internal.Variational
