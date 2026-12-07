/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms

/-! Continuous traces from actual common-source tensor equations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

private theorem common_tensor_dual_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : Set ℝ) (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (v : V) :
    Integrable (fun t => ζ t * F t v) (volume.restrict I) := by
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hz : MemLp ζ 2 (volume.restrict I) :=
    (hζ.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  exact memLp_one_iff_integrable.mp (hz.mul (E.comp_memLp' (Lp.memLp F)))

/-- Addition of actual temporal dual paths adds their compact tensor pairings. -/
theorem dualSource_add_tensor
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : Set ℝ) (F G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (v : V) :
    (∫ t in I, ζ t * (F + G) t v) =
      (∫ t in I, ζ t * F t v) + ∫ t in I, ζ t * G t v := by
  have hp : (fun t => ζ t * (F + G) t v) =ᵐ[volume.restrict I]
      (fun t => ζ t * F t v + ζ t * G t v) := by
    filter_upwards [Lp.coeFn_add F G] with t ht
    have hv := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
    simp only [Pi.add_apply, _root_.add_apply] at hv
    exact (congrArg (fun x : ℝ => ζ t * x) hv).trans (mul_add _ _ _)
  exact (integral_congr_ae hp).trans (integral_add
    (common_tensor_dual_integrable I F ζ hζ hc v)
    (common_tensor_dual_integrable I G ζ hζ hc v))

/-- A common L²-dual plus L¹-H source tensor equation has a continuous trace
when the actual path has the essential pivot bound. The distributional
derivative is constructed by subtracting the actual form action. -/
theorem energy_timeTrace_of_common_tensorEquation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (W : Lp V 2 (volume.restrict (Ioo a b)))
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k (volume.restrict (Ioo a b)))
    (hraw : ∀ ζ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ Ioo a b → ∀ v : V,
      -(∫ t in Ioo a b, deriv ζ t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in Ioo a b, ζ t * A.formOperator t (W t) v) =
        (∫ t in Ioo a b, ζ t * F t v) +
          ∫ t in Ioo a b, ζ t * T.pivot (k t) v)
    (M : ℝ) (hM : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖T.inclusion (W t)‖ ≤ M) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (W t)) := by
  let μ := volume.restrict (Ioo a b)
  let AW : Lp (V →L[ℝ] ℝ) 2 μ := A.timeAction μ W
  let g : Lp (V →L[ℝ] ℝ) 2 μ := F - AW
  have hw : HasMixedEnergyTimeDerivative T a b W g k := by
    intro ζ hζ hc hI v
    let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hF := common_tensor_dual_integrable (Ioo a b) F ζ hζ.continuous hc v
    have hAW := common_tensor_dual_integrable (Ioo a b) AW ζ hζ.continuous hc v
    have hzTop : MemLp ζ ∞ μ := hζ.continuous.memLp_top_of_hasCompactSupport hc μ
    have hkPair : Integrable (fun t => ζ t * T.pivot (k t) v) μ :=
      memLp_one_iff_integrable.mp (hzTop.mul
        (memLp_one_iff_integrable.mpr ((E.comp T.pivotCLM).integrable_comp hk)))
    have hp : (fun t => ζ t * (g t + T.pivot (k t)) v) =ᵐ[μ]
        (fun t => (ζ t * F t v - ζ t * AW t v) + ζ t * T.pivot (k t) v) := by
      filter_upwards [Lp.coeFn_sub F AW] with t ht
      have hv := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
      simp only [Pi.sub_apply, _root_.sub_apply] at hv
      change ζ t * ((F - AW) t v + T.pivot (k t) v) = _
      rw [hv]
      ring
    have hform : (∫ t in Ioo a b, ζ t * AW t v) =
        ∫ t in Ioo a b, ζ t * A.formOperator t (W t) v := by
      apply integral_congr_ae
      filter_upwards [A.timeAction_apply_ae W] with t ht
      exact congrArg (fun L : V →L[ℝ] ℝ => ζ t * L v) ht
    have hsplit : (∫ t in Ioo a b, ζ t * (g t + T.pivot (k t)) v) =
        ((∫ t in Ioo a b, ζ t * F t v) -
          ∫ t in Ioo a b, ζ t * A.formOperator t (W t) v) +
          ∫ t in Ioo a b, ζ t * T.pivot (k t) v := by
      calc
        _ = ∫ t, (ζ t * F t v - ζ t * AW t v) + ζ t * T.pivot (k t) v ∂μ :=
          integral_congr_ae hp
        _ = ((∫ t, ζ t * F t v ∂μ) - ∫ t, ζ t * AW t v ∂μ) +
            ∫ t, ζ t * T.pivot (k t) v ∂μ := by
          have hsub : Integrable (fun t => ζ t * F t v - ζ t * AW t v) μ :=
            hF.sub hAW
          exact (integral_add hsub hkPair).trans
            (congrArg (fun x : ℝ => x + ∫ t, ζ t * T.pivot (k t) v ∂μ)
              (integral_sub hF hAW))
        _ = _ := congrArg (fun x : ℝ =>
          ((∫ t in Ioo a b, ζ t * F t v) - x) +
            ∫ t in Ioo a b, ζ t * T.pivot (k t) v) hform
    have he := hraw ζ hζ hc hI v
    linarith only [he, hsplit]
  obtain ⟨h, _, hc, hae, _⟩ := energy_timeTrace_l1H T a b hab W g k hk hw M hM
  exact ⟨h, hc, hae⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
