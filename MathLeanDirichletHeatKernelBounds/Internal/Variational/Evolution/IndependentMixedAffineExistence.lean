/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedIntervalSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.AffineTensorEquation

/-! Affine corrections with independently admissible mixed sources.

The two mixed sources are solved separately on the same interval, domain and
form. Subtraction constructs the correction; no common exponent pair or
existence premise for the combined source is required. The lift functional is
supplied with its genuine distributional equation. Its physical construction
and the concrete public solution assembly belong to the canonical consumer. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Topology ContDiff ENNReal

private theorem independentMixed_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] (x y : E) (B C : ℝ)
    (hx : ‖x‖ ^ 2 ≤ B) (hy : ‖y‖ ^ 2 ≤ C) :
    ‖x - y‖ ^ 2 ≤ 2 * B + 2 * C := by
  have hsq := mul_self_le_mul_self (norm_nonneg (x - y)) (norm_sub_le x y)
  nlinarith only [hsq, sq_nonneg (‖x‖ - ‖y‖), hx, hy]

private theorem independentMixed_scaled_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] (x y : E) (C D B F : ℝ)
    (hx : ‖x‖ ^ 2 ≤ C * B) (hy : ‖y‖ ^ 2 ≤ D * F) :
    ‖x - y‖ ^ 2 ≤ 2 * C * B + 2 * D * F := by
  simpa only [mul_assoc] using independentMixed_norm_sub_sq x y (C * B) (D * F) hx hy

private theorem independentMixed_initial {H : Type*} [AddCommGroup H]
    (x y h g : H) (hx : x = h - g) (hy : y = 0) : x - y + g = h := by
  rw [hx, hy, sub_zero, sub_add_cancel]

private theorem independentMixed_zero_energy_data
    {E H : Type*} [NormedAddCommGroup E] [NormedAddCommGroup H]
    (μ : Measure ℝ) (C N : ℝ) :
    C * (‖(0 : H)‖ ^ 2 + ‖(0 : E)‖ ^ 2 +
      (∫ _t, ‖(0 : H)‖ ∂μ) ^ 2 + N ^ 2) = C * N ^ 2 := by
  simp only [norm_zero, integral_zero, zero_pow (by decide : 2 ≠ 0), zero_add]

private theorem independentMixed_dual_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) (v : V) :
    Integrable (fun t => η t * G t v) (volume.restrict I) := by
  have hη₂ : MemLp η 2 (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hG : MemLp (fun t => G t v) 2 (volume.restrict I) :=
    E.comp_memLp' (Lp.memLp G)
  exact memLp_one_iff_integrable.mp (hη₂.mul hG)

private theorem independentMixed_zero_source
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ) (η : ℝ → ℝ) (v : V) :
    (∫ t in I, η t * (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) t v) = 0 ∧
      (∫ t in I, η t * T.pivot (0 : H) v) = 0 := by
  constructor
  · calc
      _ = ∫ _t in I, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_zero (V →L[ℝ] ℝ) 2 (volume.restrict I)] with t ht
        exact (congrArg (fun L : V →L[ℝ] ℝ => η t * L v) ht).trans (mul_zero _)
      _ = 0 := integral_zero _ _
  · simp only [HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]

private theorem independentMixed_remove_zero (x u v p : ℝ)
    (h : x = u + v + p) (hu : u = 0) (hv : v = 0) : x = p := by
  simpa only [hu, hv, zero_add] using h

private theorem independentMixed_raw_subtraction
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (Q : V →L[ℝ] K)
    (a b : ℝ) (Wf Wg : Lp V 2 (volume.restrict (Ioo a b)))
    (hwf hwg : ℝ → H)
    (hcf : ContinuousOn hwf (Icc a b)) (hcg : ContinuousOn hwg (Icc a b))
    (haef : hwf =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (Wf t)))
    (haeg : hwg =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (Wg t)))
    (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (k : ℝ → H)
    (Pf Pfg : EnergyIntersection Q (Ioo a b) →L[ℝ] ℝ)
    (heqf : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hi : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (Wf t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t (Wf t) v) =
        (∫ t in Ioo a b, η t * G t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) +
        Pf (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v))
    (heqg : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hi : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (Wg t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t (Wg t) v) =
        Pfg (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v)) :
    ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (_hi : tsupport η ⊆ Ioo a b), ∀ v : V,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion ((Wf - Wg) t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t ((Wf - Wg) t) v) =
        (∫ t in Ioo a b, η t * G t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) +
        (Pf - Pfg) (EnergyIntersection.smoothTensor Q (Ioo a b) η hη.continuous hc v) := by
  intro η hη hc hi v
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let E : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  let EV : V →L[ℝ] ℝ := E.comp T.inclusion
  have hdη : Continuous (deriv η) := (contDiff_infty_iff_deriv.mp hη).2.continuous
  have hdf_trace : Integrable (fun t => deriv η t * T.pivot (hwf t) v) μ :=
    ((hdη.continuousOn.mul (E.continuous.comp_continuousOn hcf)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hdg_trace : Integrable (fun t => deriv η t * T.pivot (hwg t) v) μ :=
    ((hdη.continuousOn.mul (E.continuous.comp_continuousOn hcg)).integrableOn_Icc).mono_set
      Ioo_subset_Icc_self
  have hdf : Integrable
      (fun t => deriv η t * T.pivot (T.inclusion (Wf t)) v) μ := by
    apply hdf_trace.congr
    filter_upwards [haef] with t ht
    rw [ht]
  have hdg : Integrable
      (fun t => deriv η t * T.pivot (T.inclusion (Wg t)) v) μ := by
    apply hdg_trace.congr
    filter_upwards [haeg] with t ht
    rw [ht]
  have hff : Integrable (fun t => η t * A.formOperator t (Wf t) v) μ := by
    apply (independentMixed_dual_integrable (A.timeAction μ Wf) η hη.continuous hc v).congr
    filter_upwards [A.timeAction_apply_ae Wf] with t ht
    rw [ht]
  have hfg : Integrable (fun t => η t * A.formOperator t (Wg t) v) μ := by
    apply (independentMixed_dual_integrable (A.timeAction μ Wg) η hη.continuous hc v).congr
    filter_upwards [A.timeAction_apply_ae Wg] with t ht
    rw [ht]
  have hderivAE :
      (fun t => deriv η t * T.pivot (T.inclusion ((Wf - Wg) t)) v) =ᵐ[μ]
        (fun t => deriv η t * T.pivot (T.inclusion (Wf t)) v -
          deriv η t * T.pivot (T.inclusion (Wg t)) v) := by
    filter_upwards [Lp.coeFn_sub Wf Wg] with t ht
    have hte : (Wf - Wg) t = Wf t - Wg t := ht
    rw [hte]
    change deriv η t * EV (Wf t - Wg t) =
      deriv η t * EV (Wf t) - deriv η t * EV (Wg t)
    rw [map_sub, mul_sub]
  have hformAE :
      (fun t => η t * A.formOperator t ((Wf - Wg) t) v) =ᵐ[μ]
        (fun t => η t * A.formOperator t (Wf t) v -
          η t * A.formOperator t (Wg t) v) := by
    filter_upwards [Lp.coeFn_sub Wf Wg] with t ht
    have hte : (Wf - Wg) t = Wf t - Wg t := ht
    rw [hte, map_sub, sub_apply, mul_sub]
  have hderiv :
      (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion ((Wf - Wg) t)) v) =
        (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (Wf t)) v) -
        (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (Wg t)) v) := by
    exact (integral_congr_ae hderivAE).trans (integral_sub hdf hdg)
  have hform :
      (∫ t in Ioo a b, η t * A.formOperator t ((Wf - Wg) t) v) =
        (∫ t in Ioo a b, η t * A.formOperator t (Wf t) v) -
        (∫ t in Ioo a b, η t * A.formOperator t (Wg t) v) := by
    exact (integral_congr_ae hformAE).trans (integral_sub hff hfg)
  have hf := heqf η hη hc hi v
  have hg := heqg η hη hc hi v
  rw [hderiv, hform, sub_apply]
  linarith only [hf, hg]

/-- An affine correction with two independently admissible mixed exponent pairs, including
infinite exponents. Each forcing functional keeps its own mixed-norm bound, and the total equation
retains the supplied lift functional. -/
theorem independentMixedSource_affine_functional_lift_correction_exists_interval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r qg rg : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqg : 1 ≤ qg) (hrg : 1 ≤ rg)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hgapg : 2 * s * invExponent qg + (d : ℝ) * invExponent rg < 2 * s) :
    ∃ Cs Csg : ℝ, 0 < Cs ∧ 0 < Csg ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      MeasurableSet D → Bornology.IsBounded D →
      ∃ R Rg : ℝ, 0 < R ∧ 0 < Rg ∧
      D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      D ⊆ Metric.ball 0 Rg ∧ b - a < Rg ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
        (A : MeasurableEnergyForm T)
        (_hT : T.inclusion = HsZero.toL2DomainCLM s D),
      ∃ Ce Ceg : ℝ, 0 < Ce ∧ 0 < Ceg ∧
      ∀ (f fg : SpaceTime d → ℝ)
        (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
        (_hfg : AEStronglyMeasurable fg (volume.restrict (Ioo a b ×ˢ D)))
        (_hN : mixedLpNorm q r (Ioo a b) D f < (∞ : ℝ≥0∞))
        (_hNg : mixedLpNorm qg rg (Ioo a b) D fg < (∞ : ℝ≥0∞))
        (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (k : ℝ → Lp ℝ 2 (volume.restrict D))
        (_hk : Integrable k (volume.restrict (Ioo a b)))
        (h₀ : Lp ℝ 2 (volume.restrict D))
        (hg : ℝ → Lp ℝ 2 (volume.restrict D))
        (_hg_cont : ContinuousOn hg (Icc a b))
        (gD Ag : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
        (gK : ℝ → Lp ℝ 2 (volume.restrict D))
        (_hgK : Integrable gK (volume.restrict (Ioo a b)))
        (Pg : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
        (_hgd : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
          (hc : HasCompactSupport η) (_hi : tsupport η ⊆ Ioo a b),
          ∀ v : HsZero d s D,
          -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
            (∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v) +
            Pg (EnergyIntersection.smoothTensor (V := HsZero d s D)
              (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v)),
      let data_f : ℝ := ‖h₀ - hg a‖ ^ 2 + ‖F₀ - gD - Ag‖ ^ 2 +
        (∫ t in Ioo a b, ‖k t - gK t‖) ^ 2 +
        (Cs * R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
          2 * s * invExponent q) * (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2
      let data_fg : ℝ :=
        (Csg * Rg ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent rg -
          2 * s * invExponent qg) * (mixedLpNorm qg rg (Ioo a b) D fg).toReal) ^ 2
      ∃ (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
        (hw : ℝ → Lp ℝ 2 (volume.restrict D))
        (Pf Pfg : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
        (‖W‖ ^ 2 ≤ 2 * Ce * data_f + 2 * Ceg * data_fg ∧
          ∀ t ∈ Icc a b, ‖hw t‖ ^ 2 ≤ 2 * Ce * data_f + 2 * Ceg * data_fg) ∧
        ‖Pf‖ ≤ Cs * R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
          2 * s * invExponent q) * (mixedLpNorm q r (Ioo a b) D f).toReal ∧
        ‖Pfg‖ ≤ Csg * Rg ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent rg -
          2 * s * invExponent qg) * (mixedLpNorm qg rg (Ioo a b) D fg).toReal ∧
        ContinuousOn hw (Icc a b) ∧
        hw =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (W t)) ∧
        ContinuousOn (fun t => hw t + hg t) (Icc a b) ∧
        hw a + hg a = h₀ ∧
        (∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U w →
          Integrable (fun z => f z * w z) (volume.restrict (Ioo a b ×ˢ D)) ∧
          Pf U = ∫ z in Ioo a b ×ˢ D, f z * w z) ∧
        (∀ (U : ParabolicEnergy d s D (Ioo a b)) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U w →
          Integrable (fun z => fg z * w z) (volume.restrict (Ioo a b ×ˢ D)) ∧
          Pfg U = ∫ z in Ioo a b ×ˢ D, fg z * w z) ∧
        (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
          (hc : HasCompactSupport η) (_hi : tsupport η ⊆ Ioo a b),
          ∀ v : HsZero d s D,
          -(∫ t in Ioo a b, deriv η t * T.pivot (hw t + hg t) v) =
            (∫ t in Ioo a b,
              η t * (F₀ - A.timeAction (volume.restrict (Ioo a b)) W - Ag) t v) +
            (∫ t in Ioo a b, η t * T.pivot (k t) v) +
            (Pf - Pfg + Pg) (EnergyIntersection.smoothTensor (V := HsZero d s D)
              (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v)) := by
  have hfconstruction :=
    mixedSource_exists_bounded_tensor_solution_interval hs hd q r hq hr hgap
  have hgconstruction :=
    mixedSource_exists_bounded_tensor_solution_interval hs hd qg rg hqg hrg hgapg
  let Cs : ℝ := Classical.choose hfconstruction
  let Csg : ℝ := Classical.choose hgconstruction
  have hCs : 0 < Cs := (Classical.choose_spec hfconstruction).1
  have hCsg : 0 < Csg := (Classical.choose_spec hgconstruction).1
  have hfgeometry := (Classical.choose_spec hfconstruction).2
  have hggeometry := (Classical.choose_spec hgconstruction).2
  refine ⟨Cs, Csg, hCs, hCsg, ?_⟩
  intro a b hab D hD hbD
  have hfgeo := hfgeometry a b hab D hD hbD
  have hggeo := hggeometry a b hab D hD hbD
  let R : ℝ := Classical.choose hfgeo
  let Rg : ℝ := Classical.choose hggeo
  have hRprops := Classical.choose_spec hfgeo
  have hRgprops := Classical.choose_spec hggeo
  refine ⟨R, Rg, hRprops.1, hRgprops.1, hRprops.2.1, hRprops.2.2.1,
    hRgprops.2.1, hRgprops.2.2.1, ?_⟩
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hT
  have hfenergy := hRprops.2.2.2 T A hT
  have hgenergy := hRgprops.2.2.2 T A hT
  let Ce : ℝ := Classical.choose hfenergy
  let Ceg : ℝ := Classical.choose hgenergy
  have hCe : 0 < Ce := (Classical.choose_spec hfenergy).1
  have hCeg : 0 < Ceg := (Classical.choose_spec hgenergy).1
  have hfdata := (Classical.choose_spec hfenergy).2
  have hgdata := (Classical.choose_spec hgenergy).2
  refine ⟨Ce, Ceg, hCe, hCeg, ?_⟩
  intro f fg hf hfg hN hNg F₀ k hk h₀ hg hg_cont gD Ag gK hgK Pg hgd
  let data_f : ℝ := ‖h₀ - hg a‖ ^ 2 + ‖F₀ - gD - Ag‖ ^ 2 +
    (∫ t in Ioo a b, ‖k t - gK t‖) ^ 2 +
    (Cs * R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
      2 * s * invExponent q) * (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2
  let data_fg : ℝ :=
    (Csg * Rg ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent rg -
      2 * s * invExponent qg) * (mixedLpNorm qg rg (Ioo a b) D fg).toReal) ^ 2
  have hfsolve := hfdata f hf hN (F₀ - gD - Ag)
    (fun t => k t - gK t) (hk.sub hgK) (h₀ - hg a)
  have hkzero : Integrable (fun _ : ℝ => (0 : Lp ℝ 2 (volume.restrict D)))
      (volume.restrict (Ioo a b)) := integrable_zero _ _ _
  have hgsolve := hgdata fg hfg hNg 0 (fun _ => 0) hkzero 0
  let Wf : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hfsolve
  let Wg : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hgsolve
  have hwfdata := Classical.choose_spec hfsolve
  have hwgdata := Classical.choose_spec hgsolve
  let hwf : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hwfdata
  let hwg : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hwgdata
  have hPfdata := Classical.choose_spec hwfdata
  have hPfgdata := Classical.choose_spec hwgdata
  let Pf : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hPfdata
  let Pfg : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ := Classical.choose hPfgdata
  have pf := Classical.choose_spec hPfdata
  have pg := Classical.choose_spec hPfgdata
  have hfbounds : ‖Wf‖ ^ 2 ≤ Ce * data_f ∧
      ∀ t ∈ Icc a b, ‖hwf t‖ ^ 2 ≤ Ce * data_f := pf.1
  have hgbounds : ‖Wg‖ ^ 2 ≤ Ceg * data_fg ∧
      ∀ t ∈ Icc a b, ‖hwg t‖ ^ 2 ≤ Ceg * data_fg := by
    have hz := independentMixed_zero_energy_data
      (E := Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (H := Lp ℝ 2 (volume.restrict D)) (volume.restrict (Ioo a b)) Ceg
      (Csg * Rg ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent rg -
        2 * s * invExponent qg) * (mixedLpNorm qg rg (Ioo a b) D fg).toReal)
    exact ⟨pg.1.1.trans_eq hz, fun t ht => (pg.1.2 t ht).trans_eq hz⟩
  have hwf_cont : ContinuousOn hwf (Icc a b) := pf.2.2.1
  have hwg_cont : ContinuousOn hwg (Icc a b) := pg.2.2.1
  have hwf_ae : hwf =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (Wf t)) := pf.2.2.2.1
  have hwg_ae : hwg =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (Wg t)) := pg.2.2.2.1
  have hwf_init : hwf a = h₀ - hg a := pf.2.2.2.2.1
  have hwg_init : hwg a = 0 := pg.2.2.2.2.1
  let W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Wf - Wg
  let hw : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => hwf t - hwg t
  have hw_cont : ContinuousOn hw (Icc a b) := hwf_cont.sub hwg_cont
  have hw_ae : hw =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (W t)) := by
    filter_upwards [hwf_ae, hwg_ae, Lp.coeFn_sub Wf Wg] with t ht₁ ht₂ ht₃
    have hte : (Wf - Wg) t = Wf t - Wg t := ht₃
    change hwf t - hwg t = T.inclusion ((Wf - Wg) t)
    exact (congrArg₂ (fun x y : Lp ℝ 2 (volume.restrict D) => x - y) ht₁ ht₂).trans
      ((map_sub T.inclusion (Wf t) (Wg t)).symm.trans
        (congrArg T.inclusion hte.symm))
  have heqg : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (hi : tsupport η ⊆ Ioo a b),
      ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (Wg t)) v) +
        (∫ t in Ioo a b, η t * A.formOperator t (Wg t) v) =
        Pfg (EnergyIntersection.smoothTensor (V := HsZero d s D)
          (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v) := by
    intro η hη hc hi v
    have heq := pg.2.2.2.2.2.2 η hη hc hi v
    have hz := independentMixed_zero_source T (Ioo a b) η v
    exact independentMixed_remove_zero _ _ _ _ heq hz.1 hz.2
  have hcorr := independentMixed_raw_subtraction T A
    (parabolicEnergyInclusion d s D) a b Wf Wg hwf hwg
    hwf_cont hwg_cont hwf_ae hwg_ae (F₀ - gD - Ag)
    (fun t => k t - gK t) Pf Pfg pf.2.2.2.2.2.2 heqg
  have htotal := affine_tensor_equation_of_correction_and_functional_lift
    T A (parabolicEnergyInclusion d s D) a b W hw hg hw_cont hw_ae hg_cont
    F₀ gD Ag k gK hk hgK (Pf - Pfg) Pg hcorr hgd
  refine ⟨W, hw, Pf, Pfg, ?_, pf.2.1, pg.2.1, hw_cont, hw_ae,
    hw_cont.add hg_cont, ?_, pf.2.2.2.2.2.1, pg.2.2.2.2.2.1, htotal⟩
  · constructor
    · exact independentMixed_scaled_norm_sub_sq Wf Wg Ce Ceg data_f data_fg
        hfbounds.1 hgbounds.1
    · intro t ht
      exact independentMixed_scaled_norm_sub_sq (hwf t) (hwg t) Ce Ceg data_f data_fg
        (hfbounds.2 t ht) (hgbounds.2 t ht)
  · exact independentMixed_initial (hwf a) (hwg a) h₀ (hg a) hwf_init hwg_init

end MathLeanDirichletHeatKernelBounds.Internal.Variational
