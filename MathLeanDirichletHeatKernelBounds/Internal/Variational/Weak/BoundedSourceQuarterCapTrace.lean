/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTrace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalStripBudgets
import Mathlib.Tactic.NormNum

/-! A continuous cap trace and an admissible earlier time for bounded sources. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- On the quarter cap the original equation with bounded source supplies a
continuous trace and a time strictly before minus three quarters at
which the trace obeys the original solution bound. -/
theorem bounded_source_cap_quarter_trace_and_initial_bound
    {d : ℕ} (hd : 0 < d) {s lower upper M F : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (H : Set (Space d)) (hH : IsOpen H) (K : Kernel d)
    (hK : IsEllipticKernel s lower upper K) (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (H ∩ ball 0 1) u f)
    (hf : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) 1)), |f z| ≤ F)
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 1 \ H))] 0)
    (hBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (H ∩ ball (0 : Space d) (1 / 4))), |u z| ≤ M) :
    let D := H ∩ ball (0 : Space d) (1 / 4)
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc (-1 : ℝ) 0) ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) ∧
      ∃ t₀ ∈ Ioo (-1 : ℝ) (-3 / 4), ∀ᵐ x ∂volume.restrict D, |h t₀ x| ≤ M := by
  let I := Ioo (-1 : ℝ) 0
  let J := Ioo (-1 : ℝ) (-3 / 4)
  let D := H ∩ ball (0 : Space d) (1 / 4)
  let E := H ∩ ball (0 : Space d) (1 / 2)
  have hHalf : E ⊆ H ∩ ball (0 : Space d) 1 :=
    inter_subset_inter_right H (ball_subset_ball (by norm_num))
  have hEq := IsWeakSolution.restrict_space s K I (H ∩ ball 0 1) E u f hu
    (hH.inter isOpen_ball) hHalf
  have hZeroHalf : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (ball (0 : Space d) (1 / 2) \ H))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (prod_mono_right (sdiff_subset_sdiff_left (ball_subset_ball (by norm_num)))) hZero
  have hfnorm : mixedLpNorm ∞ ∞ I E f < ⊤ := by
    have hBoundE := ae_restrict_of_ae_restrict_of_subset (prod_mono_right hHalf) hf
    have hNorm := mixedLpNorm_le_const_of_ae_bound ∞ ∞ I E hEq.2.2.2.2.1 F hBoundE
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have : IsFiniteMeasure ((volume : Measure (Space d)).restrict E) :=
      isFiniteMeasure_restrict.mpr ((measure_mono inter_subset_right).trans_lt
        measure_ball_lt_top).ne
    have hFin : eLpNorm (fun _ : Space d => F) ∞ (volume.restrict E) < ⊤ :=
      (memLp_const _).eLpNorm_lt_top
    refine hNorm.trans_lt ?_
    change eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => F) ∞ (volume.restrict E))
      ∞ (volume.restrict I) < ⊤
    exact (memLp_const_eNorm (by simpa only [eNorm_eq_self] using hFin.ne)).eLpNorm_lt_top
  have hgap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero] using
      (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  obtain ⟨_, h, _, _, hh, hTrace, _⟩ := localizedWeak_timeTrace_exactRadius
    hd hs hs₁ hds le_top le_top hgap (by norm_num : (-1 : ℝ) < 0) H hH (0 : Space d)
    (R := 1 / 2) (by norm_num) hK hlower hupper hEq hfnorm hZeroHalf
  have hRad : (1 / 2 : ℝ) / 2 = 1 / 4 := by norm_num
  have hRaw : ∃ g : ℝ → Lp ℝ 2 (volume.restrict (H ∩ ball (0 : Space d) ((1 / 2 : ℝ) / 2))),
      ContinuousOn g (Icc (-1 : ℝ) 0) ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (g t : Space d → ℝ) =ᵐ[volume.restrict (H ∩ ball (0 : Space d) ((1 / 2 : ℝ) / 2))]
          (fun x => u (t, x)) := ⟨h, hh, hTrace⟩
  rw [hRad] at hRaw
  obtain ⟨g, hg, hGTrace⟩ := hRaw
  refine ⟨g, hg, hGTrace, ?_⟩
  have hJI : J ⊆ I := Ioo_subset_Ioo_right (by norm_num)
  have hOrd : ∀ᵐ t ∂(volume : Measure ℝ).restrict J, t ∈ J ∧
      (∀ᵐ x ∂volume.restrict D, |g t x| ≤ M) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet J),
      ae_restrict_of_ae_restrict_of_subset hJI hGTrace,
      ae_restrict_of_ae_restrict_of_subset hJI (ae_slices_of_ae_spacetime_restrict hBound)]
      with t ht hRep huBound
    refine ⟨ht, ?_⟩
    filter_upwards [hRep, huBound] with x hx hUx
    rw [hx]
    exact hUx
  have hJpos : 0 < (volume : Measure ℝ) J := by
    rw [show J = Ioo (-1 : ℝ) (-3 / 4) from rfl, Real.volume_Ioo]
    norm_num
  have hJNe : (volume : Measure ℝ).restrict J ≠ 0 := by
    intro he
    have he' := congrArg (fun μ : Measure ℝ => μ univ) he
    rw [Measure.restrict_apply_univ, show (0 : Measure ℝ) univ = 0 by simp] at he'
    exact hJpos.ne' he'
  let : NeBot (ae ((volume : Measure ℝ).restrict J)) := ae_neBot.mpr hJNe
  exact hOrd.exists

end MathLeanDirichletHeatKernelBounds.Internal.Variational
