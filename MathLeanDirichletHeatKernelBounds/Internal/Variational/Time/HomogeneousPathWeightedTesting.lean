/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Pairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Function.Holder

/-! A dimension-free weighted energy identity for an actual homogeneous
parabolic-energy path with an L²-dual source and an L¹-H source. This is an
analytic energy-class lemma; it makes no source-PDE claim. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval ENNReal

private theorem homogeneousPath_tensor_weighted
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (W : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k (volume.restrict (Ioo a b)))
    (M : ℝ) (hM : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖T.inclusion (W t)‖ ≤ M)
      (hTensor : ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
        (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
        ∀ v : V,
        -(∫ t in Ioo a b,
          deriv ζ t * T.pivot
            (T.inclusion (W t)) v) =
          (∫ t in Ioo a b, ζ t * g t v) +
            ∫ t in Ioo a b, ζ t * T.pivot (k t) v) :
      ∃ h : ℝ → H,
        ContinuousOn h (Icc a b) ∧
        h =ᵐ[volume.restrict (Ioo a b)]
          (fun t => T.inclusion (W t)) ∧
        AbsolutelyContinuousOnInterval
          (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
        ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
          ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η),
            IntervalIntegrable
              (fun t => deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2))
              volume c e ∧
            IntervalIntegrable
              (fun t => η t * g t (W t))
              volume c e ∧
            IntervalIntegrable
              (fun t => η t * ⟪k t, h t⟫_ℝ) volume c e ∧
            η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
              (∫ t in c..e,
                deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                (∫ t in c..e,
                  η t * g t (W t)) +
                ∫ t in c..e, η t * ⟪k t, h t⟫_ℝ := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hw : HasMixedEnergyTimeDerivative T a b W g k := by
    intro ζ hζ hc hζI v
    let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ v
    have hζ₂ : MemLp ζ 2 μ :=
      (hζ.continuous.memLp_of_hasCompactSupport hc).mono_measure
        Measure.restrict_le_self
    have hζTop : MemLp ζ ⊤ μ :=
      hζ.continuous.memLp_top_of_hasCompactSupport hc μ
    have hgI : Integrable (fun t => ζ t * g t v) μ := by
      change Integrable (ζ * fun t => E (g t)) μ
      exact memLp_one_iff_integrable.mp
        (hζ₂.mul (E.comp_memLp' (Lp.memLp g)))
    have hkI : Integrable (fun t => ζ t * T.pivot (k t) v) μ := by
      have hp : Integrable (fun t => (E.comp T.pivotCLM) (k t)) μ :=
        (E.comp T.pivotCLM).integrable_comp hk
      change Integrable (ζ * fun t => (E.comp T.pivotCLM) (k t)) μ
      exact memLp_one_iff_integrable.mp
        (hζTop.mul (memLp_one_iff_integrable.mpr hp))
    have hsum :
        (∫ t in Ioo a b, ζ t * (g t + T.pivot (k t)) v) =
          (∫ t in Ioo a b, ζ t * g t v) +
            ∫ t in Ioo a b, ζ t * T.pivot (k t) v := by
      calc
        _ = ∫ t in Ioo a b,
            (ζ t * g t v + ζ t * T.pivot (k t) v) := by
          apply integral_congr_ae
          filter_upwards [] with t
          simp only [_root_.add_apply]
          ring
        _ = _ := integral_add hgI hkI
    exact (hTensor ζ hζ hc hζI v).trans hsum.symm
  obtain ⟨h, _, hh, hhae, _, _, _, _⟩ :=
    energy_timeTrace_l1H T a b hab W g k hk hw M hM
  have hbound : ∀ᵐ t ∂μ, ‖h t‖ ≤ M := by
    filter_upwards [hhae, hM] with t ht hb
    rw [ht]
    exact hb
  have hmeas : AEStronglyMeasurable h μ :=
    hh.aestronglyMeasurable_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hkPair : Integrable (fun t => ⟪k t, h t⟫_ℝ) μ :=
    (innerSL ℝ).integrable_of_bilin_of_bdd_right M hk hmeas hbound
  have hgPair : Integrable
      (fun t => g t (W t)) μ :=
    dualPair_integrable g W
  let ρ : ℝ → ℝ := fun t =>
    g t (W t) + ⟪k t, h t⟫_ℝ
  let E : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2
  have hρ : Integrable ρ μ := by
    exact hgPair.add hkPair
  have hρOn : IntegrableOn ρ (Ioo a b) volume := hρ
  have hρI : IntervalIntegrable ρ volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hρOn
  have hprimitive : ∀ t ∈ uIcc a b,
      E t = E a + ∫ x in a..t, ρ x := by
    intro t ht
    rw [uIcc_of_le hab.le] at ht
    have hbal := energy_identity_l1H T a b hab W g k hk hw M hM
      h hh hhae a t ⟨le_rfl, hab.le⟩ ht ht.1
    dsimp only [E, ρ] at hbal ⊢
    linarith only [hbal]
  have hAC : AbsolutelyContinuousOnInterval E a b :=
    energyBalance_absolutelyContinuous E ρ hρI hprimitive
  refine ⟨h, hh, hhae, hAC, ?_⟩
  intro c e hc he hce η hη
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hρCE : IntervalIntegrable ρ volume c e := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2
    exact IntegrableOn.mono_set (s := Ioo c e) hρOn hsub
  have hprimitiveCE : ∀ t ∈ uIcc c e,
      E t = E c + ∫ x in c..t, ρ x := by
    intro t ht
    rw [uIcc_of_le hce] at ht
    have htAB : t ∈ Icc a b :=
      ⟨hc.1.trans ht.1, ht.2.trans he.2⟩
    have hbal := energy_identity_l1H T a b hab W g k hk hw M hM
      h hh hhae c t hc htAB ht.1
    dsimp only [E, ρ] at hbal ⊢
    linarith only [hbal]
  have hweighted := energyBalance_weighted_identity E ρ hρCE hprimitiveCE η hη
  have hgOn : IntegrableOn
      (fun t => g t (W t)) (Ioo c e) volume :=
    IntegrableOn.mono_set (s := Ioo c e) hgPair hsub
  have hkOn : IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c e) volume :=
    IntegrableOn.mono_set (s := Ioo c e) hkPair hsub
  have hηGOn : IntegrableOn
      (fun t => η t * g t (W t))
      (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hη.continuous.continuousOn
      hgOn isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hηKOn : IntegrableOn
      (fun t => η t * ⟪k t, h t⟫_ℝ) (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hη.continuous.continuousOn
      hkOn isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hηG : IntervalIntegrable
      (fun t => η t * g t (W t)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hηGOn
  have hηK : IntervalIntegrable
      (fun t => η t * ⟪k t, h t⟫_ℝ) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 hηKOn
  have hsplit :
      (∫ t in c..e, η t * ρ t) =
        (∫ t in c..e,
          η t * g t (W t)) +
          ∫ t in c..e, η t * ⟪k t, h t⟫_ℝ := by
    calc
      _ = ∫ t in c..e,
          (η t * g t (W t) +
            η t * ⟪k t, h t⟫_ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp only [ρ]
        ring
      _ = _ := intervalIntegral.integral_add hηG hηK
  refine ⟨hweighted.1, hηG, hηK, ?_⟩
  rw [hsplit] at hweighted
  simpa only [E, add_assoc] using hweighted.2.2


private theorem homogeneousPath_inclusion_norm
    {d : ℕ} (s : ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))),
    T.inclusion = HsZero.toL2DomainCLM s D → ∀ v : HsZero d s D,
      ‖T.inclusion v‖ = ‖parabolicEnergyInclusion d s D v‖ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT v
  have hp : T.inclusion v = HsZero.toL2Domain s D v :=
    congrArg (fun L : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) => L v) hT
  exact (congrArg norm hp).trans
    (HsZero.norm_toL2_eq_norm_toL2Domain s D hD v).symm

private theorem homogeneousPath_pivot_bound
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} (hD : MeasurableSet D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))),
    T.inclusion = HsZero.toL2DomainCLM s D →
    ∀ U : ParabolicEnergy d s D (Ioo a b),
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        ‖T.inclusion ((U.val.1 : ℝ → HsZero d s D) t)‖ ≤ ‖U.val.2‖ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT U
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let W : Lp (HsZero d s D) 2 μ := U.val.1
  let Z : Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ μ := U.val.2
  have hcompatibility : ∀ᵐ t ∂μ,
      parabolicEnergyInclusion d s D (W t) = Z t := U.property
  let M : ℝ := ‖Z‖
  have hUbound : ∀ᵐ t ∂μ, ‖Z t‖ ≤ M := by
    have h := ae_le_lpNorm_exponent_top (Lp.memLp Z)
    simpa only [μ, M, lpNorm, Lp.norm_def] using h
  have hM : ∀ᵐ t ∂μ,
      ‖T.inclusion ((W : ℝ → HsZero d s D) t)‖ ≤ M := by
    filter_upwards [hcompatibility, hUbound] with t hcompat hb
    calc
      ‖T.inclusion ((W : ℝ → HsZero d s D) t)‖ =
          ‖parabolicEnergyInclusion d s D (W t)‖ :=
        homogeneousPath_inclusion_norm s D hD T hT (W t)
      _ = ‖Z t‖ := congrArg norm hcompat
      _ ≤ M := hb
  exact hM

/-- Weighted testing for an already actual parabolic-energy path whose
distributional pivot derivative is the sum of an L²-dual source and an
integrable Hilbert-valued source. The continuous trace, energy absolute
continuity, all weighted integrabilities, and endpoint identity are derived
from the path and tensor equation. -/
theorem homogeneous_parabolicEnergy_weighted_testing
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hab : a < b) (hD : MeasurableSet D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (U : ParabolicEnergy d s D (Ioo a b))
      (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (_hTensor : ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
        (_hc : HasCompactSupport ζ), tsupport ζ ⊆ Ioo a b →
        ∀ v : HsZero d s D,
        -(∫ t in Ioo a b,
          deriv ζ t * T.pivot
            (T.inclusion ((U.val.1 : ℝ → HsZero d s D) t)) v) =
          (∫ t in Ioo a b, ζ t * g t v) +
            ∫ t in Ioo a b, ζ t * T.pivot (k t) v),
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
        ContinuousOn h (Icc a b) ∧
        h =ᵐ[volume.restrict (Ioo a b)]
          (fun t => T.inclusion ((U.val.1 : ℝ → HsZero d s D) t)) ∧
        AbsolutelyContinuousOnInterval
          (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) a b ∧
        ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
          ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ 1 η),
            IntervalIntegrable
              (fun t => deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2))
              volume c e ∧
            IntervalIntegrable
              (fun t => η t * g t ((U.val.1 : ℝ → HsZero d s D) t))
              volume c e ∧
            IntervalIntegrable
              (fun t => η t * ⟪k t, h t⟫_ℝ) volume c e ∧
            η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
                η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
              (∫ t in c..e,
                deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
                (∫ t in c..e,
                  η t * g t ((U.val.1 : ℝ → HsZero d s D) t)) +
                ∫ t in c..e, η t * ⟪k t, h t⟫_ℝ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT U g k hk hTensor
  have hb := homogeneousPath_pivot_bound hD T hT U
  exact homogeneousPath_tensor_weighted T a b hab U.val.1 g k hk ‖U.val.2‖ hb hTensor

end MathLeanDirichletHeatKernelBounds.Internal.Variational
