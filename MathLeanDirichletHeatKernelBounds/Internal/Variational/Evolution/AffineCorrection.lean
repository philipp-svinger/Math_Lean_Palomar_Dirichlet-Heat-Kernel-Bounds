/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ExtendedForcing

/-! The actual correction solve for an admissible time-dependent lift. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal

private theorem affine_mixed_tensor_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : Continuous ζ) (hc : HasCompactSupport ζ) (v : V) :
    Integrable (fun t => ζ t * (F t + T.pivot (k t)) v) (volume.restrict I) := by
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hz : MemLp ζ 2 (volume.restrict I) :=
    (hζ.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  have hzTop : MemLp ζ ∞ (volume.restrict I) :=
    hζ.memLp_top_of_hasCompactSupport hc _
  have hF : Integrable (fun t => ζ t * F t v) (volume.restrict I) :=
    memLp_one_iff_integrable.mp (hz.mul (E.comp_memLp' (Lp.memLp F)))
  have hK : Integrable (fun t => ζ t * T.pivot (k t) v) (volume.restrict I) :=
    memLp_one_iff_integrable.mp (hzTop.mul
      (memLp_one_iff_integrable.mpr ((E.comp T.pivotCLM).integrable_comp hk)))
  convert hF.add hK using 1
  ext t
  simp only [Pi.add_apply, add_apply, mul_add]

/-- Solve the actual affine correction equation with source `F-g'-Ag` and
initial trace `h₀-hg(a)`. The lift needs a continuous interior H trace and its
distributional mixed derivative, but need not be a V-valued path. The returned
total trace satisfies the original derivative equation after the actual form
action and the supplied lift action are subtracted. -/
theorem parabolic_affine_correction_exists
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (F gD Ag : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k gK : ℝ → H) (hk : Integrable k (volume.restrict (Ioo a b)))
    (hgK : Integrable gK (volume.restrict (Ioo a b)))
    (hg : ℝ → H) (hgc : ContinuousOn hg (Icc a b))
    (hgd : ∀ ζ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ζ →
      HasCompactSupport ζ → tsupport ζ ⊆ Ioo a b → ∀ v : V,
      -(∫ t in Ioo a b, deriv ζ t * T.pivot (hg t) v) =
        ∫ t in Ioo a b, ζ t * (gD t + T.pivot (gK t)) v)
    (h₀ : H) :
    ∃ (W : Lp V 2 (volume.restrict (Ioo a b)))
      (dw : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (hw : ℝ → H),
      IsParabolicSolutionL1H T A a b (F - gD - Ag) (fun t => k t - gK t)
        (h₀ - hg a) W dw hw ∧
      ContinuousOn (fun t => hw t + hg t) (Icc a b) ∧
      hw a + hg a = h₀ ∧
      ∀ ζ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) ζ →
        HasCompactSupport ζ → tsupport ζ ⊆ Ioo a b → ∀ v : V,
        -(∫ t in Ioo a b, deriv ζ t * T.pivot (hw t + hg t) v) =
          ∫ t in Ioo a b, ζ t *
            ((F - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t +
              T.pivot (k t)) v := by
  let μ := volume.restrict (Ioo a b)
  have hsolve := parabolic_exists_unique_l1H T A a b hab (F - gD - Ag)
    (fun t => k t - gK t) (hk.sub hgK) (h₀ - hg a)
  obtain ⟨W, ⟨dw, hw, hsol⟩, _⟩ := hsolve
  have hsource : dw + gD = F - A.timeAction μ W - Ag := by
    have he := eq_sub_of_add_eq hsol.2.2.1
    rw [he]
    abel
  refine ⟨W, dw, hw, hsol, hsol.2.2.2.1.add hgc, ?_, ?_⟩
  · rw [hsol.2.2.2.2.2]
    exact sub_add_cancel _ _
  intro ζ hζ hc hI v
  let E : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hdζ : Continuous (deriv ζ) :=
    (contDiff_infty_iff_deriv.mp hζ).2.continuous
  have hwi : Integrable (fun t => deriv ζ t * T.pivot (hw t) v) μ := by
    exact (hdζ.continuousOn.mul
      (E.continuous.comp_continuousOn hsol.2.2.2.1)).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
  have hgi : Integrable (fun t => deriv ζ t * T.pivot (hg t) v) μ := by
    exact (hdζ.continuousOn.mul
      (E.continuous.comp_continuousOn hgc)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hwRaw := hsol.2.1 ζ hζ hc hI v
  have hwEq : -(∫ t in Ioo a b, deriv ζ t * T.pivot (hw t) v) =
      ∫ t in Ioo a b, ζ t * (dw t + T.pivot (k t - gK t)) v := by
    have htime : (∫ t in Ioo a b, deriv ζ t * T.pivot (hw t) v) =
        ∫ t in Ioo a b, deriv ζ t * T.pivot (T.inclusion (W t)) v := by
      apply integral_congr_ae
      filter_upwards [hsol.2.2.2.2.1] with t ht
      exact congrArg (fun x : H => deriv ζ t * T.pivot x v) ht
    exact (congrArg Neg.neg htime).trans hwRaw
  have hgEq := hgd ζ hζ hc hI v
  have htimeSum : (∫ t in Ioo a b, deriv ζ t * T.pivot (hw t + hg t) v) =
      (∫ t in Ioo a b, deriv ζ t * T.pivot (hw t) v) +
        ∫ t in Ioo a b, deriv ζ t * T.pivot (hg t) v := by
    calc
      _ = ∫ t, deriv ζ t * T.pivot (hw t) v + deriv ζ t * T.pivot (hg t) v ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with t
        change deriv ζ t * E (hw t + hg t) = deriv ζ t * E (hw t) + deriv ζ t * E (hg t)
        rw [map_add, mul_add]
      _ = _ := integral_add hwi hgi
  have hwSourceI := affine_mixed_tensor_integrable T (Ioo a b) dw
    (fun t => k t - gK t) (hk.sub hgK) ζ hζ.continuous hc v
  have hgSourceI := affine_mixed_tensor_integrable T (Ioo a b) gD gK hgK
    ζ hζ.continuous hc v
  have hright :
      (∫ t in Ioo a b, ζ t * ((F - A.timeAction μ W - Ag) t + T.pivot (k t)) v) =
      (∫ t in Ioo a b, ζ t * (dw t + T.pivot (k t - gK t)) v) +
        ∫ t in Ioo a b, ζ t * (gD t + T.pivot (gK t)) v := by
    have hreps : (fun t => (F - A.timeAction μ W - Ag) t) =ᵐ[μ]
        (fun t => dw t + gD t) := by
      have hclass := Lp.coeFn_add dw gD
      rwa [hsource] at hclass
    calc
      _ = ∫ t, ζ t * (dw t + T.pivot (k t - gK t)) v +
          ζ t * (gD t + T.pivot (gK t)) v ∂μ := by
        apply integral_congr_ae
        filter_upwards [hreps] with t ht
        have hp : T.pivot (k t - gK t) v = T.pivot (k t) v - T.pivot (gK t) v :=
          map_sub E (k t) (gK t)
        have hv := congrArg (fun L : V →L[ℝ] ℝ => L v) ht
        simp only [add_apply] at hv ⊢
        rw [hv, hp]
        ring
      _ = _ := integral_add hwSourceI hgSourceI
  linarith only [hwEq, hgEq, htimeSum, hright]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
