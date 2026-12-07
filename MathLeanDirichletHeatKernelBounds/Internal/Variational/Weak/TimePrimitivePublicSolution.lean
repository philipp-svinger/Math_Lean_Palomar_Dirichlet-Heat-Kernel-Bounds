/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicConstant
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Primitive
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A spatially constant time primitive is an actual public weak solution.
All Hilbert-valued constants below belong to L²(D), never global L². -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem timePrimitive_compact_tensor {a b : ℝ} (hab : a ≤ b)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g volume a b)
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hηI : tsupport η ⊆ Ioo a b) :
    -(∫ t in Ioo a b, deriv η t * (∫ τ in a..t, g τ)) =
      ∫ t in Ioo a b, η t * g t := by
  let e : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let q : ℝ → ℝ →L[ℝ] ℝ := fun t => g t • e
  have hq : IntervalIntegrable q volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hg).smul_const e
  have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport (by
    intro ha
    exact (hηI ha).1.ne rfl)
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hb
    exact (hηI hb).2.ne rfl)
  have hp := dualPrimitive_eval_weak_derivative a b hab q hq η hη hηa hηb (1 : ℝ)
  have hprim (t : ℝ) : dualPrimitive a q t (1 : ℝ) = ∫ τ in a..t, g τ := by
    simp only [dualPrimitive, q, intervalIntegral.integral_smul_const,
      smul_apply, e, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  simp_rw [hprim] at hp
  simp only [q, smul_apply, e, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one] at hp
  simpa only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] using hp

private theorem timePrimitive_zeroDual_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure ℝ)
    (F : Lp (V →L[ℝ] ℝ) 2 μ) (hF : F = 0)
    (w : ℝ → V) (η : ℝ → ℝ) : (∫ t, η t * F t (w t) ∂μ) = 0 := by
  have hz : (fun t => F t) =ᵐ[μ] (fun _ => (0 : V →L[ℝ] ℝ)) := by
    rw [hF]
    exact Lp.coeFn_zero _ _ _
  calc
    _ = ∫ _t, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hz] with t ht
      rw [ht]
      simp only [zero_apply, mul_zero]
    _ = 0 := integral_zero _ _

/-- Pull a scalar tensor identity through an abstract Hilbert pivot. In
particular, no concrete energy triple or domain L² instances are unfolded. -/
private theorem timePrimitive_pivot_tensor
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (μ : Measure ℝ)
    (U : ℝ → H) (B g : ℝ → ℝ) (e : H)
    (hU : U =ᵐ[μ] (fun t => B t • e)) (η ηt : ℝ → ℝ)
    (hp : -(∫ t, ηt t * B t ∂μ) = ∫ t, η t * g t ∂μ) (v : V) :
    -(∫ t, ηt t * T.pivot (U t) v ∂μ) =
      ∫ t, η t * T.pivot (g t • e) v ∂μ := by
  have hsmul (c : ℝ) : T.pivot (c • e) v = c * T.pivot e v := by
    change (T.pivotCLM (c • e)) v = c * (T.pivotCLM e) v
    rw [map_smul]
    rfl
  have hleft : (∫ t, ηt t * T.pivot (U t) v ∂μ) =
      (∫ t, ηt t * B t ∂μ) * T.pivot e v := by
    calc
      _ = ∫ t, (ηt t * B t) * T.pivot e v ∂μ := by
        apply integral_congr_ae
        filter_upwards [hU] with t ht
        have heq : T.pivot (U t) v = B t * T.pivot e v :=
          (congrArg (fun x : H => T.pivot x v) ht).trans (hsmul (B t))
        exact (congrArg (fun x : ℝ => ηt t * x) heq).trans
          (mul_assoc (ηt t) (B t) (T.pivot e v)).symm
      _ = _ := integral_mul_const _ _
  have hright : (∫ t, η t * T.pivot (g t • e) v ∂μ) =
      (∫ t, η t * g t ∂μ) * T.pivot e v := by
    calc
      _ = ∫ t, (η t * g t) * T.pivot e v ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun t =>
          (congrArg (fun x : ℝ => η t * x) (hsmul (g t))).trans
            (mul_assoc (η t) (g t) (T.pivot e v)).symm)
      _ = _ := integral_mul_const _ _
  exact (congrArg Neg.neg hleft).trans
    ((neg_mul _ _).symm.trans
      ((congrArg (fun x : ℝ => x * T.pivot e v) hp).trans hright.symm))

private theorem timePrimitive_add_zero_terms (A B C : ℝ) (hA : A = 0) (hC : C = 0) :
    B = A + B + C := by
  rw [hA, hC, zero_add, add_zero]

/-- The scalar primitive has its literal zero initial value and a continuous
representative on the closed interval, with no pointwise regularity of g. -/
theorem timePrimitive_continuousOn_zero {a b : ℝ} (hab : a < b)
    (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    ContinuousOn (fun t => ∫ τ in a..t, g τ) (Icc a b) ∧
      (∫ τ in a..a, g τ) = 0 := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hgi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num)))
  refine ⟨?_, intervalIntegral.integral_same⟩
  have hcont : ContinuousOn (fun t => ∫ τ in a..t, g τ) (uIcc a b) :=
    intervalIntegral.continuousOn_primitive_interval' hgi left_mem_uIcc
  simpa only [uIcc_of_le hab.le] using hcont

/-- The literal time primitive of an L² scalar source is a public weak solution
on every bounded open spatial domain, for every kernel. Its spatial differences
are identically zero; no ellipticity or global spatial L² assumption is used. -/
theorem publicWeak_timePrimitive_spatial_const {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (g : ℝ → ℝ) (hg : MemLp g 2 (volume.restrict (Ioo a b))) (K : Kernel d) :
    IsWeakSolution s K (Ioo a b) D
      (fun z => ∫ τ in a..z.1, g τ) (fun z => g z.1) := by
  let I : Set ℝ := Ioo a b
  let B : ℝ → ℝ := fun t => ∫ τ in a..t, g τ
  let u : SpaceTime d → ℝ := fun z => B z.1
  let f : SpaceTime d → ℝ := fun z => g z.1
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hgi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2
      (memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num)))
  have hBcont : ContinuousOn B (Icc a b) := (timePrimitive_continuousOn_zero hab g hg).1
  have hBm : AEStronglyMeasurable B (volume.restrict I) :=
    hBcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hBound := (isCompact_Icc.image_of_continuousOn hBcont).isBounded.exists_norm_le
  refine hBound.elim ?_
  intro C hC
  have hBa : ∀ᵐ t ∂volume.restrict I, |B t| ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC (B t) (mem_image_of_mem B (Ioo_subset_Icc_self ht))
  have hBL2 : MemLp B 2 (volume.restrict I) :=
    MemLp.of_bound hBm C (by simpa only [Real.norm_eq_abs] using hBa)
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := by
    rw [spacetime_restrict_eq_prod]
    exact hBm.comp_fst
  have huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact hBL2.comp_fst (volume.restrict D)
  have hfL2 : MemLp f 2 (volume.restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact hg.comp_fst (volume.restrict D)
  have hEnergy : (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) < ∞ := by
    simp [u, fractionalEnergy]
  have hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ := by
    have he (t : ℝ) : weightedTailNorm s (fun x => u (t, x)) =
        ENNReal.ofReal |B t| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
      simpa only [u, mul_one] using weightedTailNorm_smul s (B t) (fun _ : Space d => (1 : ℝ))
    calc
      _ = ∫⁻ t in I, ENNReal.ofReal |B t| *
          weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := lintegral_congr he
      _ ≤ ∫⁻ _t in I, ENNReal.ofReal C *
          weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
        apply lintegral_mono_ae
        filter_upwards [hBa] with t ht
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ht) _
      _ < ∞ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weightedTailNorm_one_lt_top hd hs0))
          (by simpa only [Measure.restrict_apply_univ] using
            (measure_Ioo_lt_top : (volume : Measure ℝ) (Ioo a b) < ∞))
  let e : Lp ℝ 2 (volume.restrict D) := boundedDomainConstantL2 D hbD 1
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => B t • e
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := fun t => g t • e
  have he : (e : Space d → ℝ) =ᵐ[volume.restrict D] (fun _ => (1 : ℝ)) :=
    boundedDomainConstantL2_ae D hbD 1
  have hsmul (c : ℝ) : (c • e : Lp ℝ 2 (volume.restrict D)) =ᵐ[volume.restrict D]
      (fun _ : Space d => c) := by
    filter_upwards [Lp.coeFn_smul c e, he] with x hx hxe
    simpa only [Pi.smul_apply, smul_eq_mul, hxe, mul_one] using hx
  have hhcont : ContinuousOn h (Icc a b) := hBcont.smul continuousOn_const
  have hsections : ∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
      hm.toLp (fun x => u (t, x)) = h t := by
    intro t _
    refine ⟨memLp_const (B t), ?_⟩
    apply Lp.ext
    exact (memLp_const (B t)).coeFn_toLp.trans (hsmul (B t)).symm
  have hMixed := energyRepresentative_mixedNorms D u h hhcont hsections
  have hhm : AEStronglyMeasurable h (volume.restrict I) :=
    hhcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hhBound := (isCompact_Icc.image_of_continuousOn hhcont).isBounded.exists_norm_le
  refine hhBound.elim ?_
  intro Ch hCh
  have hhL2 : MemLp h 2 (volume.restrict I) := MemLp.of_bound hhm Ch (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hCh (h t) (mem_image_of_mem h (Ioo_subset_Icc_self ht)))
  let U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I) := hhL2.toLp h
  have hUpath : U =ᵐ[volume.restrict I] h := hhL2.coeFn_toLp
  have hUrepr : ∀ᵐ t ∂volume.restrict I,
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)) := by
    filter_upwards [hUpath] with t ht
    rw [ht]
    exact hsmul (B t)
  let L : ℝ →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hkL2 : MemLp k 2 (volume.restrict I) := L.comp_memLp' hg
  have hk : Integrable k (volume.restrict I) :=
    memLp_one_iff_integrable.mp (hkL2.mono_exponent (by norm_num))
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := 0
  let F : ParabolicEnergy d s D I →L[ℝ] ℝ := 0
  have heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : HsZero d s D,
      -(∫ t in I, deriv η t * T.pivot (U t) v) =
        (∫ t in I, η t * F₀ t v) + (∫ t in I, η t * T.pivot (k t) v) +
        F (EnergyIntersection.smoothTensor (V := HsZero d s D)
          (parabolicEnergyInclusion d s D) I η hη.continuous hc v) := by
    intro η hη hc hηI v
    have hp := timePrimitive_compact_tensor hab.le g hgi η hη hηI
    have hraw := timePrimitive_pivot_tensor T (volume.restrict I)
      (U : ℝ → Lp ℝ 2 (volume.restrict D)) B g e hUpath η (deriv η) hp v
    have hz := timePrimitive_zeroDual_integral (volume.restrict I) F₀ rfl (fun _ => v) η
    have hFzero : F (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) I η hη.continuous hc v) = 0 := rfl
    calc
      -(∫ t in I, deriv η t * T.pivot (U t) v) =
          ∫ t in I, η t * T.pivot (k t) v := hraw
      _ = (∫ t in I, η t * F₀ t v) + (∫ t in I, η t * T.pivot (k t) v) +
          F (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) I η hη.continuous hc v) := by
        exact timePrimitive_add_zero_terms _ _ _ hz hFzero
  refine ⟨isOpen_Ioo, hD, hbD, hum, hfL2.aestronglyMeasurable, hMixed.1, hMixed.2,
    ⟨univ, isOpen_univ, subset_univ _, hEnergy⟩, hTail, ?_⟩
  intro φ φt hφ
  have testing := pivotTensor_publicTest_variational_identity hd hs0 hs1 hab hD hbD
    T hT U F₀ k hk F heq φ φt hφ
  refine testing.elim ?_
  intro v hv
  refine hv.elim ?_
  intro z hz
  refine hz.elim ?_
  intro W p
  have hWv := p.1
  have hWrep := p.2.1
  have hzrep := p.2.2.1
  have hbalance := p.2.2.2.2.2.2
  have hvrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)) := by
    simpa only [hWv, parabolicEnergyInclusion, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, Hs.toL2CLM_apply] using hWrep.2
  have htime : (∫ t in I, ⟪U t, z t⟫_ℝ) =
      ∫ t in I, ∫ x in D, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [hUrepr, hzrep] with t hut hzt
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hut, hzt] with x hx hxt
    simp only [RCLike.inner_apply, conj_trivial, hx, hxt, mul_comm]
  have hsource : (∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ) =
      ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
    apply integral_congr_ae
    filter_upwards [hvrep] with t hvt
    have hdom : (T.inclusion (v t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v t : Hs d s))).trans
        (hvt.filter_mono (ae_mono Measure.restrict_le_self))
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hsmul (g t), hdom] with x hx hxv
    simp only [RCLike.inner_apply, conj_trivial, k, hx, hxv, f, mul_comm]
  have hzIntegral := timePrimitive_zeroDual_integral (volume.restrict I) F₀ rfl
    (fun t => v t) (fun _ => 1)
  simp only [one_mul] at hzIntegral
  change (∫ t in Ioo a b, F₀ t (v t)) = 0 at hzIntegral
  have hclean : -(∫ t in I, ⟪U t, z t⟫_ℝ) =
      ∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ := by
    simpa only [hzIntegral, zero_add, F, zero_apply, add_zero] using hbalance
  have hpair := publicTest_l2Pair_integrable huL2 hfL2 hφ
  refine ⟨hpair.1, hpair.2, ?_, ?_⟩
  · have he : (fun z : ℝ × Space d × Space d =>
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal) =
        fun _ => (0 : ℝ) := by
      funext z
      simp only [u, sub_self, zero_mul]
    rw [he]
    exact integrable_zero _ _ _
  · have htransport : -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) =
        ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) :=
      (congrArg Neg.neg htime.symm).trans (hclean.trans hsource)
    simpa only [u, energyForm_const_left_eq_zero, integral_zero, add_zero] using htransport

end MathLeanDirichletHeatKernelBounds.Internal.Variational
