/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalStripBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L2SlicePath
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedPublicSolutionOfTensor
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedRawFormTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedSmoothTensorIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedTensorFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.HalfspaceBufferedTensorDensity

/-! Restore the full weak equation on a half-space cap from its compact smooth identities. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

private theorem finite_strip_local_norms_of_growth
    {d : ℕ} {γ G : ℝ} (hγ : 0 ≤ γ) (hG : 0 ≤ G)
    (I : Set ℝ) (hI : (volume : Measure ℝ) I < ⊤)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (R : ℝ) (hDR : D ⊆ ball (0 : Space d) R)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hGrowth : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      |u z| ≤ G * (1 + ‖z.2‖ ^ γ)) :
    MemLp u 2 (volume.restrict (I ×ˢ D)) ∧
      mixedLpNorm ∞ 2 I D u < ⊤ ∧ mixedLpNorm 2 2 I D u < ⊤ := by
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  have hFiniteD : (volume : Measure (Space d)) D < ⊤ :=
    (measure_mono hDR).trans_lt measure_ball_lt_top
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hI.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hFiniteD.ne
  let M := G * (1 + R ^ γ)
  have hSub : I ×ˢ D ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono_right (subset_univ _)
  have huD := hu.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |u z| ≤ M := by
    have hDae : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), z.2 ∈ D := by
      rw [spacetime_restrict_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hD)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hGrowth, hDae] with z hz hzd
    have hnorm := (mem_ball_zero_iff.mp (hDR hzd)).le
    exact hz.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg z.2) hnorm hγ)) hG)
  have hConst (q : ℝ≥0∞) : mixedLpNorm q 2 I D (fun _ => M) < ⊤ := by
    have hIn : eLpNorm (fun _ : Space d => M) 2 ν < ⊤ := (memLp_const M).eLpNorm_lt_top
    change eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => M) 2 ν) q μ < ⊤
    exact (memLp_const_eNorm (by simpa only [eNorm_eq_self] using hIn.ne)).eLpNorm_lt_top
  have hMixed (q : ℝ≥0∞) : mixedLpNorm q 2 I D u < ⊤ :=
    (mixedLpNorm_le_const_of_ae_bound q 2 I D huD M hBound).trans_lt (hConst q)
  exact ⟨memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I hI D hFiniteD u huD (hMixed 2),
    hMixed ∞, hMixed 2⟩

/-- An ancient-limit strip with the checked subcritical growth and regional
energy satisfies the frozen weak equation on the smaller half-space cap. -/
theorem halfspace_buffered_isWeakSolution_of_smooth
    {d : ℕ} (hd : 0 < d) {s lower upper γ G a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) (hG : 0 ≤ G) (hab : a < b)
    (ν : Space d) (hν : ‖ν‖ = 1) (R : ℝ) (hR : 0 < R)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (u : SpaceTime d → ℝ) :
    let I := Ioo a b
    let H : Set (Space d) := {x | 0 < inner ℝ x ν}
    let U := ball (0 : Space d) (R + 4)
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      |u z| ≤ G * (1 + ‖z.2‖ ^ γ)) →
    (∫⁻ t in I, fractionalEnergy s U U (fun x => u (t, x))) < ⊤ →
    (∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
      ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ H →
        let L (x : Space d) := ∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal;
        -(∫ t in I, deriv η t * ∫ x : Space d, u (t, x) * φ x) +
          (1 / 2 : ℝ) * (∫ t in I, ∫ x : Space d, u (t, x) * η t * L x) = 0) →
    IsWeakSolution s (fun _ => K₀) I (ball (0 : Space d) R ∩ H) u 0 := by
  intro I H U hu hGrowth hEnergy hSmooth
  let D := ball (0 : Space d) R ∩ H
  let E := ball (0 : Space d) (R + 3) ∩ H
  let K : Kernel d := fun _ => K₀
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hD : IsOpen D := isOpen_ball.inter hH
  have hE : IsOpen E := isOpen_ball.inter hH
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_left
  have hEb : Bornology.IsBounded E := isBounded_ball.subset inter_subset_left
  have hU : IsOpen U := isOpen_ball
  have hDU : closure D ⊆ U := (closure_minimal
    (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  have hEU : closure E ⊆ U := (closure_minimal
    (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  have hI : (volume : Measure ℝ) I < ⊤ := measure_Ioo_lt_top
  obtain ⟨hDLp, hDInf, hD₂⟩ := finite_strip_local_norms_of_growth hγ hG I hI D hD.measurableSet R
    inter_subset_left u hu hGrowth
  obtain ⟨hELp, _, _⟩ := finite_strip_local_norms_of_growth hγ hG I hI E hE.measurableSet (R + 3)
    inter_subset_left u hu hGrowth
  have hDEnergy : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ⊤ :=
    (lintegral_mono fun t => fractionalEnergy_mono s (fun x => u (t, x))
      (subset_closure.trans hDU) Subset.rfl).trans_lt hEnergy
  have hEEnergy : (∫⁻ t in I, fractionalEnergy s E U (fun x => u (t, x))) < ⊤ :=
    (lintegral_mono fun t => fractionalEnergy_mono s (fun x => u (t, x))
      (subset_closure.trans hEU) Subset.rfl).trans_lt hEnergy
  obtain ⟨A, _, hA, _, hTailData⟩ := parabolic_subcritical_strip_tail_budgets_exists
    hd hs hγ hγ₂ hG I hI (0 : Space d) R hR 2
  obtain ⟨hWeight, hTail, _⟩ := hTailData u hu hGrowth
  have hELpProd := hELp
  rw [spacetime_restrict_eq_prod] at hELpProd
  obtain ⟨P, hP⟩ := exists_l2SlicePath_of_memLp (volume.restrict I) (volume.restrict E) u hELpProd
  obtain ⟨B, hB⟩ := buffered_raw_energyForm_l2_dual_exists hd hs hs₁ hlower hupper
    I hI E U hE hEb hU hEU K hK u hu hELp hEEnergy A hA hWeight
  apply buffered_isWeakSolution_of_tensor hd hs hs₁ hlower hupper hab D U hD hDb hU hDU
    K hK u hu hDLp hDInf hD₂ hDEnergy hTail A hA hWeight
  intro η hη hηc hηI
  have hηLp : MemLp η 2 (volume.restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  have hDerGlobal : MemLp (deriv η) 2 volume :=
    (contDiff_infty_iff_deriv.mp hη).2.continuous.memLp_of_hasCompactSupport hηc.deriv
  have hDerLp : MemLp (deriv η) 2 (volume.restrict I) :=
    hDerGlobal.mono_measure Measure.restrict_le_self
  obtain ⟨F, hF⟩ := buffered_tensor_functional_exists hd hs hs₁ I E hE K u P B hP hB
    η (deriv η) hηLp hDerLp
  apply halfspace_buffered_tensor_identity_of_smooth hd hs hs₁ ν hν R hR I K u η (deriv η) F hF
  intro φ hφ hφc hφE
  have hEquation := hSmooth η hη hηc hηI φ hφ hφc (hφE.trans inter_subset_right)
  have hForm := buffered_smooth_tensor_energy_identity hd hs hs₁ hlower hupper
    I E U hE hEb hU hEU K₀ hK htrans u hu hELp hEEnergy hTail η φ hφ hφc
      ((subset_tsupport _).trans hφE)
  rw [hForm]
  exact hEquation

end MathLeanDirichletHeatKernelBounds.Internal.Variational
