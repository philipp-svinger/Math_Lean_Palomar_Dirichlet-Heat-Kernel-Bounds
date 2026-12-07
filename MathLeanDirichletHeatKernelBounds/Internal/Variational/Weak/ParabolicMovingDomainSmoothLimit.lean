/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicSmoothOperatorStability
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicCompactTensorPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSmoothTensorOperator
import Mathlib.Tactic.Ring

/-! Passing smooth half-space tests through the actual moving-cap equations
along one subsequence of the original elliptic density kernels. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology InnerProductSpace ContDiff

/-- Smooth stability uses eventual capture of the particular spatial test.
The common kernel subsequence is available before the strips, bounded
moving domains, and tests are selected. -/
theorem exists_parabolic_moving_domain_smooth_limit_of_eventual_test_capture
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ a b : ℝ,
      let I := Ioo a b
      let Q := I ×ˢ (univ : Set (Space d))
      let μ := (volume : Measure (SpaceTime d)).restrict Q
      ∀ (D : ℕ → Set (Space d)),
      ∀ (un gn : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ),
      (∀ᶠ n in atTop, IsWeakSolution s (fun _ => Kn n) I (D n) (un n) (gn n)) →
      AEStronglyMeasurable u μ →
      (∀ᵐ z ∂μ, Tendsto (fun n => un n z) atTop (𝓝 (u z))) →
      ∀ γ : ℝ, 0 ≤ γ → γ < 2 * s → ∀ G : ℝ, 0 ≤ G →
      (∀ᶠ n in atTop, ∀ᵐ z ∂μ, |un n z| ≤ G * (1 + ‖z.2‖ ^ γ)) →
      ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      (∀ᶠ n in atTop, ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D n),
        |gn n z| ≤ e n) →
      ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∀ᶠ n in atTop, tsupport φ ⊆ D n) →
      let L (x : Space d) := ∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal;
      -(∫ t in I, deriv η t * ∫ x : Space d, u (t, x) * φ x) +
        (1 / 2 : ℝ) * (∫ t in I, ∫ x : Space d, u (t, x) * η t * L x) = 0 := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hOp⟩ :=
    exists_parabolic_smooth_operator_pairing_subsequence hd hs hs₁ hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro a b I Q μ D un gn u hWeak huMeas hConv γ hγ hγ₂ G hG hHeight
    e he heLim heBound η hη hηc hηI φ hφ hφc hφCap L
  have hI : (volume : Measure ℝ) I < ⊤ := measure_Ioo_lt_top
  have hUniMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (un n) μ :=
    hWeak.mono fun _ hn => hn.2.2.2.1
  obtain ⟨F, hF⟩ := hηc.exists_bound_of_continuousOn hη.continuous.continuousOn
  let E := max F 0
  have hEtaE : ∀ t ∈ I, |η t| ≤ E := by
    intro t _
    by_cases ht : t ∈ tsupport η
    · have h := (hF t ht).trans (le_max_left F 0)
      simpa only [Real.norm_eq_abs] using h
    · rw [image_eq_zero_of_notMem_tsupport ht, abs_zero]
      exact le_max_right _ _
  obtain ⟨_, _, hSpatial⟩ := hOp a b un u hUniMeas huMeas hConv γ hγ hγ₂ G hG hHeight
    η hη.continuous.measurable E (le_max_right _ _) hEtaE φ hφ hφc
  obtain ⟨R, hR, hφBall⟩ := hφc.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
  let B := ball (0 : Space d) R
  let μB := (volume : Measure (SpaceTime d)).restrict (I ×ˢ B)
  have hSub : I ×ˢ B ⊆ Q := prod_mono_right (subset_univ B)
  have hMeasure : μB ≤ μ := Measure.restrict_mono hSub le_rfl
  have hLocalMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (un (σ n)) μB :=
    (hσ.tendsto_atTop.eventually hUniMeas).mono fun _ hn => hn.mono_measure hMeasure
  have hLocalConv : ∀ᵐ z ∂μB, Tendsto (fun n => un (σ n) z) atTop (𝓝 (u z)) :=
    (hConv.filter_mono (ae_mono hMeasure)).mono fun _ hz => hz.comp hσ.tendsto_atTop
  have hLocalBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μB, |un (σ n) z| ≤ G * (1 + R ^ γ) := by
    filter_upwards [hσ.tendsto_atTop.eventually hHeight] with n hn
    filter_upwards [hn.filter_mono (ae_mono hMeasure),
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z hz hzB
    have hnorm : ‖z.2‖ ≤ R := (mem_ball_zero_iff.mp hzB.2).le
    exact hz.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) hnorm hγ)) hG)
  have hDerInt : Integrable (deriv η) (volume.restrict I) :=
    ((contDiff_infty_iff_deriv.mp hη).2.continuous.integrable_of_hasCompactSupport
      hηc.deriv).restrict
  have hTime := parabolic_compact_tensor_pairing_tendsto I (fun n => un (σ n)) u
    (deriv η) hDerInt φ hφ.continuous hφc R ((subset_tsupport φ).trans hφBall)
    (G * (1 + R ^ γ)) (by positivity) hLocalMeas (huMeas.mono_measure hMeasure)
    hLocalConv hLocalBound
  have hCapForceMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (gn (σ n))
      (volume.restrict (I ×ˢ D (σ n))) :=
    (hσ.tendsto_atTop.eventually hWeak).mono fun _ hn => hn.2.2.2.2.1
  have hForce := parabolic_forcing_tensor_pairing_tendsto_zero I (fun n => D (σ n))
    (fun n => gn (σ n)) η (hη.continuous.integrable_of_hasCompactSupport hηc).restrict
    φ (hφ.continuous.integrable_of_hasCompactSupport hφc) (fun n => e (σ n)) (fun n => he (σ n))
    (heLim.comp hσ.tendsto_atTop) hCapForceMeas (hσ.tendsto_atTop.eventually heBound)
  have hCap : ∀ᶠ n in atTop, tsupport φ ⊆ D (σ n) :=
    hσ.tendsto_atTop.eventually hφCap
  have hEq :
      (fun n => -(∫ t in I, deriv η t * ∫ x : Space d, un (σ n) (t, x) * φ x) +
        (1 / 2 : ℝ) * (∫ t in I, ∫ x : Space d, un (σ n) (t, x) * η t *
          (∫ h : Space d, (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal)))
      =ᶠ[atTop] (fun n => ∫ t in I, η t * ∫ x in D (σ n), gn (σ n) (t, x) * φ x) := by
    filter_upwards [hCap, hσ.tendsto_atTop.eventually hWeak] with n hn hWeakN
    exact publicWeak_smooth_tensor_symmetric_identity hd hs hs₁ hlower hupper (Kn (σ n))
      (hK (σ n)) (htrans (σ n)) hI hWeakN η hη hηc hηI φ hφ hφc ((subset_tsupport φ).trans hn)
  exact tendsto_nhds_unique (hTime.neg.add (hSpatial.const_mul (1 / 2 : ℝ)))
    (hForce.congr' hEq.symm)


/-- The limiting homogeneous equation holds against every compact smooth
half-space tensor on every finite negative-time strip with eventual
prelimit equations, uniform subcritical growth and vanishing forcing.
The one kernel subsequence is chosen before the strips and the tests. -/
theorem exists_parabolic_moving_domain_smooth_halfspace_limit
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ a b : ℝ,
      let I := Ioo a b
      let Q := I ×ˢ (univ : Set (Space d))
      let μ := (volume : Measure (SpaceTime d)).restrict Q
      ∀ (ν : Space d) (D : ℕ → Set (Space d)),
      (∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
        ∀ᶠ n in atTop, A ⊆ D n) →
      ∀ (un gn : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ),
      (∀ᶠ n in atTop, IsWeakSolution s (fun _ => Kn n) I (D n) (un n) (gn n)) →
      AEStronglyMeasurable u μ →
      (∀ᵐ z ∂μ, Tendsto (fun n => un n z) atTop (𝓝 (u z))) →
      ∀ γ : ℝ, 0 ≤ γ → γ < 2 * s → ∀ G : ℝ, 0 ≤ G →
      (∀ᶠ n in atTop, ∀ᵐ z ∂μ, |un n z| ≤ G * (1 + ‖z.2‖ ^ γ)) →
      ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
      (∀ᶠ n in atTop, ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D n),
        |gn n z| ≤ e n) →
      ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x | 0 < inner ℝ x ν} →
      let L (x : Space d) := ∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal;
      -(∫ t in I, deriv η t * ∫ x : Space d, u (t, x) * φ x) +
        (1 / 2 : ℝ) * (∫ t in I, ∫ x : Space d, u (t, x) * η t * L x) = 0 := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hLimit⟩ :=
    exists_parabolic_moving_domain_smooth_limit_of_eventual_test_capture
      hd hs hs₁ hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro a b I Q μ ν D hCapture un gn u hWeak huMeas hConv γ hγ hγ₂ G hG hHeight
    e he heLim heBound η hη hηc hηI φ hφ hφc hφH
  exact hLimit a b D un gn u hWeak huMeas hConv γ hγ hγ₂ G hG hHeight
    e he heLim heBound η hη hηc hηI φ hφ hφc (hCapture (tsupport φ) hφc hφH)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
