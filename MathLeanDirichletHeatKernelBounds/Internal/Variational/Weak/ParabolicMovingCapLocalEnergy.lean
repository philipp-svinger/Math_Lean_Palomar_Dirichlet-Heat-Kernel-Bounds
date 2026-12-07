/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffCaccioppoliTimeTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalStripBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicLocalEnergyFatou
import Mathlib.Tactic.Linarith

/-! Use the original parabolic Caccioppoli estimate to obtain local energy
for the moving-domain limit, including across the flat boundary. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The genuine local energy is bounded uniformly over the spatial domain,
the weak solution, and the kernel on a fixed outer cap. -/
theorem parabolic_subcritical_cap_energy_budget_exists
    {d : ℕ} (hd : 0 < d) {s lower upper γ G F : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) (hG : 0 ≤ G) (_hF : 0 ≤ F)
    (R : ℝ) (hR : 0 < R) :
    ∃ E : ℝ≥0∞, E < ⊤ ∧
      let I := Ioo (-(R ^ (2 * s))) 0
      let B := ball (0 : Space d) R
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (u f : SpaceTime d → ℝ), IsWeakSolution s K I (Ω ∩ B) u f →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (B \ Ω))] 0 →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
        |u z| ≤ G * (1 + ‖z.2‖ ^ γ)) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Ω ∩ B)), |f z| ≤ F) →
      (∫⁻ t in Ioo (-((R / 2) ^ (2 * s))) 0,
        fractionalEnergy s (ball (0 : Space d) (R / 2)) (ball 0 (R / 2))
          (fun x => u (t, x))) ≤ E := by
  let I := Ioo (-(R ^ (2 * s))) (0 : ℝ)
  let B := ball (0 : Space d) R
  let Q := I ×ˢ B
  have hI : (volume : Measure ℝ) I < ⊤ := measure_Ioo_lt_top
  have hBall : (volume : Measure (Space d)) B < ⊤ := measure_ball_lt_top
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr hI.ne
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr hBall.ne
  have : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict Q) := by
    change IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B))
    rw [spacetime_restrict_eq_prod]
    infer_instance
  let U := eLpNorm (fun _ : SpaceTime d => G * (1 + R ^ γ)) 2 (volume.restrict Q)
  let W := mixedLpNorm ∞ ∞ I B (fun _ : SpaceTime d => F)
  have hU : U < ⊤ := (memLp_const _).eLpNorm_lt_top
  have hW : W < ⊤ := by
    have hIn : eLpNorm (fun _ : Space d => F) ∞ (volume.restrict B) < ⊤ :=
      (memLp_const F).eLpNorm_lt_top
    change eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => F) ∞ (volume.restrict B))
      ∞ (volume.restrict I) < ⊤
    exact (memLp_const_eNorm (by simpa only [eNorm_eq_self] using hIn.ne)).eLpNorm_lt_top
  obtain ⟨_, T, _, hT, hTail⟩ := parabolic_subcritical_strip_tail_budgets_exists
    hd hs hγ hγ₂ hG I hI (0 : Space d) (R / 2) (by positivity) 2
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero] using
      (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  obtain ⟨C, _, hCacc⟩ := publicWeak_nestedBallCutoff_inner_energy_timeTail_bound_exists
    hd hs hs₁ hds ∞ ∞ le_top le_top hGap lower upper hlower hupper
  let A := ENNReal.ofReal (C * (R / (3 * R / 4 - R / 2)) ^ (2 * (d : ℝ) + 2 * s + 2))
  let J₁ := ENNReal.ofReal (R ^ (-2 * s))
  let J₂ := ENNReal.ofReal (R ^ ((d : ℝ) - 4 * s * invExponent 2))
  let J₃ := ENNReal.ofReal (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent ∞ -
    4 * s * invExponent ∞))
  let E := A * ((J₁ * U ^ 2 + J₂ * T ^ 2) + J₃ * W ^ 2)
  have hE : E < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hU),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hT)⟩,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hW)⟩)
  refine ⟨E, hE, ?_⟩
  intro I' B' Ω hΩ K hK u f hu hZero hHeight hForce
  have hMeas := hu.2.2.2.1
  have hSub : Q ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono_right (subset_univ B)
  have huBound : eLpNorm u 2 (volume.restrict Q) ≤ U := by
    apply eLpNorm_mono_ae_real (hMeas.mono_measure (Measure.restrict_mono hSub le_rfl))
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball : MeasurableSet Q),
      ae_restrict_of_ae_restrict_of_subset hSub hHeight] with z hz hzB
    rw [Real.norm_eq_abs]
    have hnorm : ‖z.2‖ ≤ R := (mem_ball_zero_iff.mp hz.2).le
    exact hzB.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (Real.rpow_le_rpow (norm_nonneg z.2) hnorm hγ)) hG)
  have hfBound : mixedLpNorm ∞ ∞ I (Ω ∩ B) f ≤ W := by
    have hf := mixedLpNorm_le_const_of_ae_bound ∞ ∞ I (Ω ∩ B)
      hu.2.2.2.2.1 F hForce
    exact hf.trans (mixedLpNorm_mono_space ∞ ∞ I inter_subset_right _ measurable_const)
  have hTailBound : tailTimeNorm 2 I s (R / 2) 0 u ≤ T := (hTail u hMeas hHeight).2.2
  have hWeakCut : IsWeakSolution s K (Ioo ((0 : ℝ) - R ^ (2 * s)) 0) (Ω ∩ B) u f := by
    simpa only [zero_sub] using hu
  have hZeroCut : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo ((0 : ℝ) - R ^ (2 * s)) 0 ×ˢ (B \ Ω))] 0 := by
    simpa only [zero_sub] using hZero
  have hCut := hCacc 2 le_rfl 0 (0 : Space d) R (R / 2) (3 * R / 4) hR le_rfl
      (by linarith only [hR]) (by linarith only [hR]) Ω hΩ K hK u f hWeakCut hZeroCut
  simp only [zero_sub] at hCut
  refine le_trans (le_add_of_nonneg_left bot_le) (hCut.trans ?_)
  change A * ((J₁ * eLpNorm u 2 (volume.restrict Q) ^ 2 +
    J₂ * tailTimeNorm 2 I s (R / 2) 0 u ^ 2) + J₃ * mixedLpNorm ∞ ∞ I (Ω ∩ B) f ^ 2) ≤ E
  dsimp only [E]
  gcongr

/-- The whole inner spatial ball has finite energy in the limit. This
keeps the collar across the moving boundary and can be applied at a
larger outer radius for every ancient limiting cap. -/
theorem parabolic_moving_cap_limit_local_energy
    {d : ℕ} (hd : 0 < d) {s lower upper γ G F : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) (hG : 0 ≤ G) (hF : 0 ≤ F)
    (R : ℝ) (hR : 0 < R)
    (Ω : ℕ → Set (Space d)) (Kn : ℕ → Kernel d)
    (hK : ∀ n, IsEllipticKernel s lower upper (Kn n))
    (un fn : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ) :
    let I := Ioo (-(R ^ (2 * s))) 0
    let B := ball (0 : Space d) R
    (∀ᶠ n in atTop, IsOpen (Ω n) ∧ IsWeakSolution s (Kn n) I (Ω n ∩ B) (un n) (fn n)) →
    (∀ᶠ n in atTop,
      un n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (B \ Ω n))] 0) →
    (∀ᶠ n in atTop, ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      |un n z| ≤ G * (1 + ‖z.2‖ ^ γ)) →
    (∀ᶠ n in atTop, ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (Ω n ∩ B)),
      |fn n z| ≤ F) →
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      Tendsto (fun n => un n z) atTop (𝓝 (u z))) →
    (∫⁻ t in Ioo (-((R / 2) ^ (2 * s))) 0,
      fractionalEnergy s (ball (0 : Space d) (R / 2)) (ball 0 (R / 2))
        (fun x => u (t, x))) < ⊤ := by
  intro I B hWeak hZero hHeight hBound hConv
  obtain ⟨E, hE, hBudget⟩ := parabolic_subcritical_cap_energy_budget_exists
    hd hs hs₁ hds hlower hupper hγ hγ₂ hG hF R hR
  let Ih := Ioo (-((R / 2) ^ (2 * s))) (0 : ℝ)
  let Bh := ball (0 : Space d) (R / 2)
  have hTimePow := Real.rpow_le_rpow (by positivity : 0 ≤ R / 2)
    (show R / 2 ≤ R by linarith only [hR]) (by positivity : 0 ≤ 2 * s)
  have hSub : Ih ×ˢ (univ : Set (Space d)) ⊆ I ×ˢ univ :=
    prod_mono_left (Ioo_subset_Ioo_left (neg_le_neg hTimePow))
  have hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (un n) (volume.restrict (Ih ×ˢ univ)) :=
    hWeak.mono fun _ hn => hn.2.2.2.2.1.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hConvIh := ae_restrict_of_ae_restrict_of_subset hSub hConv
  have hEnergy : ∀ᶠ n in atTop,
      (∫⁻ t in Ih, fractionalEnergy s Bh Bh (fun x => un n (t, x))) ≤ E := by
    filter_upwards [hWeak, hZero, hHeight, hBound] with n hW hnZ hnH hnB
    exact hBudget (Ω n) hW.1 (Kn n) (hK n) (un n) (fn n) hW.2 hnZ hnH hnB
  exact (parabolic_fractionalEnergy_le_of_eventual_bound
    s Ih Bh Bh un u hMeas hConvIh E hEnergy).trans_lt hE

end MathLeanDirichletHeatKernelBounds.Internal.Variational
