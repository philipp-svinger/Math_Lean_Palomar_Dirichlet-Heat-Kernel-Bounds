/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorDecay
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Stability of the smooth spatial operator term for translation-invariant kernels on a finite
time strip. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

/-- One actual elliptic limiting kernel works for all smooth spatial tests
and bounded measurable time multipliers. The uniform subcritical growth
and convergence of the solution give convergence of the integral on the
whole spatial domain, with the eventual hypotheses needed for expanding
time horizons. -/
theorem exists_parabolic_smooth_operator_pairing_subsequence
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
      ∀ (un : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ),
      (∀ᶠ n in atTop, AEStronglyMeasurable (un n) μ) →
      AEStronglyMeasurable u μ →
      (∀ᵐ z ∂μ, Tendsto (fun n => un n z) atTop (𝓝 (u z))) →
      ∀ γ : ℝ, 0 ≤ γ → γ < 2 * s → ∀ G : ℝ, 0 ≤ G →
      (∀ᶠ n in atTop, ∀ᵐ z ∂μ, |un n z| ≤ G * (1 + ‖z.2‖ ^ γ)) →
      ∀ (η : ℝ → ℝ), Measurable η → ∀ E : ℝ, 0 ≤ E → (∀ t ∈ I, |η t| ≤ E) →
      ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let L (K : Space d → Space d → ℝ≥0∞) (x : Space d) :=
        ∫ h : Space d, (2 * φ x - φ (x + h) - φ (x - h)) * (K 0 h).toReal
      (∀ᶠ n in atTop, Integrable (fun z => un (σ n) z * η z.1 * L (Kn (σ n)) z.2) μ) ∧
      Integrable (fun z => u z * η z.1 * L Kinf z.2) μ ∧
      Tendsto (fun n => ∫ t in I, ∫ x : Space d, un (σ n) (t, x) * η t * L (Kn (σ n)) x)
        atTop (𝓝 (∫ t in I, ∫ x : Space d, u (t, x) * η t * L Kinf x)) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hOp⟩ :=
    exists_ellipticKernel_smooth_operator_subsequence hd hs hs₁ hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro a b I Q μ un u hunMeas huMeas hConv γ hγ hγ₂ G hG hHeight η hη E hE hηBound
    φ hφ hCompact L
  obtain ⟨C, hC, hDecay⟩ := smooth_compact_kernel_operator_decay hd hs hs₁
    (hlower.trans_le hupper) φ hφ hCompact
  have hDecayN (n : ℕ) := hDecay lower hlower hupper (Kn (σ n)) (hK (σ n))
  have hDecayInf := hDecay lower hlower hupper Kinf hKinf
  let F (n : ℕ) (z : SpaceTime d) := un (σ n) z * η z.1 * L (Kn (σ n)) z.2
  let f (z : SpaceTime d) := u z * η z.1 * L Kinf z.2
  let D : ℝ := (d : ℝ) + 2 * s
  let H (x : Space d) := (2 * G * E * C) * (1 + ‖x‖) ^ (γ - D)
  let B (z : SpaceTime d) := H z.2
  have hMeasη : Measurable (fun z : SpaceTime d => η z.1) := hη.comp measurable_fst
  have hFMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ := by
    filter_upwards [hσ.tendsto_atTop.eventually hunMeas] with n hn
    exact (hn.mul hMeasη.aestronglyMeasurable).mul
      (((hDecayN n).1.comp measurable_snd).aestronglyMeasurable)
  have hfMeas : AEStronglyMeasurable f μ := (huMeas.mul hMeasη.aestronglyMeasurable).mul
    ((hDecayInf.1.comp measurable_snd).aestronglyMeasurable)
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod MeasurableSet.univ
  have hFBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖F n z‖ ≤ B z := by
    filter_upwards [hσ.tendsto_atTop.eventually hHeight] with n hn
    filter_upwards [hn, ae_restrict_mem hQ] with z hz hzQ
    have hBase : 0 < 1 + ‖z.2‖ := by positivity
    have hBase₁ : (1 : ℝ) ≤ 1 + ‖z.2‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hHeight' : |un (σ n) z| ≤ (2 * G) * (1 + ‖z.2‖) ^ γ := by
      have hOne : (1 : ℝ) ≤ (1 + ‖z.2‖) ^ γ := Real.one_le_rpow hBase₁ hγ
      have hNorm := Real.rpow_le_rpow (norm_nonneg z.2)
        (le_add_of_nonneg_left (zero_le_one : (0 : ℝ) ≤ 1)) hγ
      calc
        _ ≤ G * (1 + ‖z.2‖ ^ γ) := hz
        _ ≤ G * ((1 + ‖z.2‖) ^ γ + (1 + ‖z.2‖) ^ γ) :=
          mul_le_mul_of_nonneg_left (add_le_add hOne hNorm) hG
        _ = _ := by ring
    have hOpBound : |L (Kn (σ n)) z.2| ≤ C / (1 + ‖z.2‖) ^ D := ((hDecayN n).2 z.2).2
    calc
      ‖F n z‖ = |un (σ n) z| * |η z.1| * |L (Kn (σ n)) z.2| := by
        simp only [F, Real.norm_eq_abs, abs_mul]
      _ ≤ ((2 * G) * (1 + ‖z.2‖) ^ γ) * E * (C / (1 + ‖z.2‖) ^ D) :=
        mul_le_mul (mul_le_mul hHeight' (hηBound z.1 hzQ.1) (abs_nonneg _)
          (by positivity)) hOpBound (abs_nonneg _) (by positivity)
      _ = B z := by
        change _ = (2 * G * E * C) * (1 + ‖z.2‖) ^ (γ - D)
        rw [Real.rpow_sub hBase]
        ring
  have hFConv : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    filter_upwards [hConv] with z hz
    have hLn : Tendsto (fun n => L (Kn (σ n)) z.2) atTop (𝓝 (L Kinf z.2)) :=
      (hOp φ hφ hCompact z.2).2.2
    exact (((hz.comp hσ.tendsto_atTop).mul tendsto_const_nhds).mul hLn)
  have hBInt : Integrable B μ := by
    have hH : Integrable H (volume : Measure (Space d)) :=
      (integrable_subcritical_weighted_profile hd hs hγ₂).const_mul _
    change Integrable B ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d))))
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    change Integrable (fun z : SpaceTime d => H z.2)
      (((volume : Measure ℝ).restrict I).prod volume)
    simpa only [one_mul] using (integrable_const (1 : ℝ) :
      Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I)).mul_prod hH
  have hFInt : ∀ᶠ n in atTop, Integrable (F n) μ := by
    filter_upwards [hFMeas, hFBound] with n hn hBound
    exact hBInt.mono' hn hBound
  have hfBound : ∀ᵐ z ∂μ, ‖f z‖ ≤ B z := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hFBound
    have hAll : ∀ᵐ z ∂μ, ∀ n : ℕ, N ≤ n → ‖F n z‖ ≤ B z :=
      ae_all_iff.mpr fun n => by
        by_cases hn : N ≤ n
        · filter_upwards [hN n hn] with z hz _
          exact hz
        · exact Eventually.of_forall fun _ h => (hn h).elim
    filter_upwards [hFConv, hAll] with z hz hAllZ
    exact le_of_tendsto hz.norm ((eventually_ge_atTop N).mono fun n hn => hAllZ n hn)
  have hfInt : Integrable f μ := hBInt.mono' hfMeas hfBound
  have hT : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence B hFMeas hFBound hBInt hFConv
  refine ⟨hFInt, hfInt, ?_⟩
  have hμ : μ = ((volume : Measure ℝ).restrict I).prod (volume : Measure (Space d)) := by
    change (volume : Measure (SpaceTime d)).restrict (I ×ˢ univ) = _
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  have hProduct n (hn : Integrable (F n) μ) :
      (∫ z, F n z ∂μ) = ∫ t in I, ∫ x : Space d, F n (t, x) := by
    rw [hμ] at hn ⊢
    exact integral_prod _ hn
  have hProductInf : (∫ z, f z ∂μ) = ∫ t in I, ∫ x : Space d, f (t, x) := by
    rw [hμ] at hfInt ⊢
    exact integral_prod _ hfInt
  rw [hProductInf] at hT
  exact hT.congr' (hFInt.mono hProduct)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
