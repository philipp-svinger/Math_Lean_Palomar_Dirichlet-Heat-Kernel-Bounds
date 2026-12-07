/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedEnergyTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyRecovery
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMixedUniqueness

/-! A bounded public-to-energy adapter for strict mixed-source solutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem mixedZeroDualTestIntegral
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (I : Set ℝ) (η : ℝ → ℝ) (v : V) :
    (∫ t in I, η t * ((0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) t) v) = 0 := by
  have hzero : (fun t : ℝ => η t *
      ((0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) t) v) =ᵐ[
        volume.restrict I] (fun _ => (0 : ℝ)) := by
    filter_upwards [Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict I)] with t ht
    have htv := congrArg (fun F : V →L[ℝ] ℝ => F v) ht
    exact (congrArg (fun r : ℝ => η t * r) htv).trans (mul_zero _)
  calc
    _ = ∫ t in I, (0 : ℝ) := integral_congr_ae hzero
    _ = 0 := integral_zero ℝ ℝ

private theorem mixedZeroTensorPivotIntegral
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ) (η : ℝ → ℝ) (v : V) :
    (∫ t in I, η t * T.pivot (0 : H) v) = 0 := by
  have hzero : (fun t : ℝ => η t * T.pivot (0 : H) v) =ᵐ[
      volume.restrict I] (fun _ => (0 : ℝ)) := by
    filter_upwards [] with t
    simp only [HilbertTriple.pivot_apply, inner_zero_left, mul_zero]
  calc
    _ = ∫ t in I, (0 : ℝ) := integral_congr_ae hzero
    _ = 0 := integral_zero ℝ ℝ

private theorem mixedZeroDualPathPairing
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (w : ℝ → V) :
    (fun t : ℝ => ((0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)) t) (w t)) =ᵐ[
      volume.restrict I] (fun _ => (0 : ℝ)) := by
  filter_upwards [Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2)
    (μ := volume.restrict I)] with t ht
  exact congrArg (fun F : V →L[ℝ] ℝ => F (w t)) ht

private theorem mixedPublic_zero_source_rearrange (L F K S : ℝ)
    (h : L = S) (hF : F = 0) (hK : K = 0) : L = F + K + S := by
  linarith only [h, hF, hK]

private theorem mixedPublic_physical_balance (Ec Ee A P F K S R : ℝ)
    (h : Ee - Ec + A = F + K + S) (hA : A = P)
    (hF : F = 0) (hK : K = 0) (hS : S = R) : Ee - Ec + P = R := by
  linarith only [h, hA, hF, hK, hS]

/-- A strict mixed-source public zero-exterior solution has an actual
zero-exterior parabolic-energy representative and satisfies the physical
energy identity on every closed subinterval. The only energy path used is
recovered from the public solution itself; no derivative, trace, or energy
identity is assumed for that solution. -/
theorem public_strictMixed_energy_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) {D : Set (Space d)}
    {lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (U : ParabolicEnergy d s D (Ioo a b))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)) (ψ : SpaceTime d → ℝ),
      U.val.1 = w ∧
      ParabolicEnergy.Represents U u ∧
      ParabolicEnergy.Represents U ψ ∧
      ψ =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u ∧
      (∀ t x, x ∉ D → ψ (t, x) = 0) ∧
      (∀ t, ∃ hm : MemLp (fun x => ψ (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => ψ (t, x)) = h t) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)]
        (fun t => HsZero.toL2Domain s D ((w : ℝ → HsZero d s D) t)) ∧
      Integrable (fun z => f z * u z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ z in Ioo a b ×ˢ D, f z * u z) =
        ∫ z in Ioo a b ×ˢ D, f z * ψ z ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        IntegrableOn (fun t => energyForm K t (fun x => u (t, x))
          (fun x => u (t, x))) (Ioo c e) volume ∧
        Integrable (fun z => f z * u z) (volume.restrict (Ioo c e ×ˢ D)) ∧
        (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2 +
          (∫ t in c..e, energyForm K t (fun x => u (t, x))
            (fun x => u (t, x))) = ∫ z in Ioo c e ×ˢ D, f z * u z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hdpos : 0 < d := by
    exact_mod_cast (show (0 : ℝ) < (d : ℝ) by linarith [hs.1, hd])
  have hD : IsOpen D := hu.2.1
  have hbD : Bornology.IsBounded D := hu.2.2.1
  have hwdata := publicZeroExterior_energyClass
    (d := d) (s := s) (I := Ioo a b) (D := D) (K := K) (u := u) (f := f)
    hdpos hs.1 hu hz
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := Classical.choose hwdata
  have hsections := Classical.choose_spec hwdata
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hdpos s hs.1 hs.2 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hdpos hs.1 hs.2 D hD hbD hK hlambda hLambda
  have hA : ∀ t v z, A.formOperator t v z =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)) := by
    intro t v z
    exact kernelEnergyForm_apply hdpos hs.1 hs.2 D hD hbD hK hlambda hLambda t v z
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) := 0
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hk : Integrable k (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  have hraw := publicWeak_energyTensor_identity hu T hT A hA w hsections
  have hEq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b,
        deriv η t * T.pivot (T.inclusion ((w : ℝ → HsZero d s D) t)) v) +
        (∫ t in Ioo a b,
          η t * A.formOperator t ((w : ℝ → HsZero d s D) t) v) =
      (∫ t in Ioo a b, η t * F₀ t v) +
        (∫ t in Ioo a b, η t * T.pivot (k t) v) +
        (∫ t in Ioo a b, η t * ∫ x in D, f (t, x) * energyTestRep v x) := by
    intro η hη hc hηI v
    have hsource := hraw η hη hc hηI v
    have hFzero := mixedZeroDualTestIntegral (Ioo a b) η v
    have hkzero := mixedZeroTensorPivotIntegral T (Ioo a b) η v
    exact mixedPublic_zero_source_rearrange _ _ _ _ hsource hFzero hkzero
  have hconsumer := mixed_energy_test_on_subinterval hs hd q r hq hr hgap
    a b hab D hD.measurableSet hbD T A hT f hu.2.2.2.2.1 hN F₀ k hk w hEq
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hconsumer
  have hconsumer₁ := Classical.choose_spec hconsumer
  let U : ParabolicEnergy d s D (Ioo a b) := Classical.choose hconsumer₁
  have hconsumer₂ := Classical.choose_spec hconsumer₁
  let φ : SpaceTime d → ℝ := Classical.choose hconsumer₂
  have hresult := Classical.choose_spec hconsumer₂
  have hUfst : U.val.1 = w := hresult.1
  have hrepφ : ParabolicEnergy.Represents U φ := hresult.2.1
  have hhcont : ContinuousOn h (Icc a b) := hresult.2.2.1
  have htraceT : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((w : ℝ → HsZero d s D) t)) := hresult.2.2.2.1
  have hglobalφ : Integrable (fun z => f z * φ z)
      (volume.restrict (Ioo a b ×ˢ D)) := hresult.2.2.2.2.1
  have hEndpoints := hresult.2.2.2.2.2
  have hcanonical : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((w : ℝ → HsZero d s D) t)) := by
    filter_upwards [htraceT] with t ht
    have hteq := congrArg
      (fun Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) =>
        Q ((w : ℝ → HsZero d s D) t)) hT
    exact ht.trans (hteq.trans (HsZero.toL2DomainCLM_apply s D _))
  have hfstFn : (U.val.1 : ℝ → HsZero d s D) = (w : ℝ → HsZero d s D) :=
    congrArg (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      (v : ℝ → HsZero d s D)) hUfst
  have hcanonicalU : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((U.val.1 : ℝ → HsZero d s D) t)) := by
    filter_upwards [hcanonical] with t ht
    exact ht.trans (congrArg (HsZero.toL2Domain s D) (congrFun hfstFn t)).symm
  have hψdata := ParabolicEnergy.exists_trace_representative
    hD.measurableSet U h hhcont hcanonicalU
  let ψ : SpaceTime d → ℝ := Classical.choose hψdata
  have hψresult := Classical.choose_spec hψdata
  have hrepψ : ParabolicEnergy.Represents U ψ := hψresult.1
  have hψzero := hψresult.2.1
  have hψsections := hψresult.2.2.1
  have hrepUu := ParabolicEnergy.represents_of_fst_eq U w hUfst u
    hu.2.2.2.1 hsections
  have hψu := EnergyIntersection.representatives_ae_eq
    (Q := parabolicEnergyInclusion d s D) hrepψ hrepUu
  have hglobalOriginal := ParabolicEnergy.source_pairing_congr
    hrepφ hrepUu (show Ioo a b ⊆ Ioo a b from subset_rfl) f hglobalφ
  have hglobalSource := ParabolicEnergy.source_pairing_congr
    hrepUu hrepψ (show Ioo a b ⊆ Ioo a b from subset_rfl) f hglobalOriginal.1
  have hformAE :
      (fun t => A.formOperator t ((w : ℝ → HsZero d s D) t)
        ((w : ℝ → HsZero d s D) t)) =ᵐ[volume.restrict (Ioo a b)]
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => u (t, x))) := by
    filter_upwards [hsections] with t ht
    exact (hA t ((w : ℝ → HsZero d s D) t) ((w : ℝ → HsZero d s D) t)).trans
      (energyForm_congr_ae K t ht ht)
  have hFpath : (fun t => F₀ t ((w : ℝ → HsZero d s D) t)) =ᵐ[
      volume.restrict (Ioo a b)] (fun _ => (0 : ℝ)) := by
    filter_upwards [mixedZeroDualPathPairing (w := (w : ℝ → HsZero d s D))] with t ht
    exact ht
  have hFendpoint (c e : ℝ) (hc : c ∈ Icc a b) (he : e ∈ Icc a b)
      (hce : c ≤ e) : (∫ t in c..e, F₀ t ((w : ℝ → HsZero d s D) t)) = 0 := by
    have hsub : Ioo c e ⊆ Ioo a b := by
      intro t ht
      exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
    have hFce := hFpath.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ t in Ioo c e, (0 : ℝ) := integral_congr_ae hFce
      _ = 0 := integral_zero ℝ ℝ
  have hkpath : (fun t => ⟪k t, h t⟫_ℝ) =ᵐ[
      volume.restrict (Ioo a b)] (fun _ => (0 : ℝ)) := by
    filter_upwards [] with t
    simp only [k, inner_zero_left]
  have hkendpoint (c e : ℝ) (hc : c ∈ Icc a b) (he : e ∈ Icc a b)
      (hce : c ≤ e) :
      (∫ t in c..e, ⟪k t, h t⟫_ℝ) = 0 := by
    rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
    have hsub : Ioo c e ⊆ Ioo a b := by
      intro t ht
      exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
    have hKce : (fun t => ⟪k t, h t⟫_ℝ) =ᵐ[
        volume.restrict (Ioo c e)] (fun _ => (0 : ℝ)) := by
      exact hkpath.filter_mono
        (ae_mono (Measure.restrict_mono hsub le_rfl))
    calc
      _ = ∫ t in Ioo c e, (0 : ℝ) := integral_congr_ae hKce
      _ = 0 := integral_zero ℝ ℝ
  refine ⟨w, U, h, ψ, hUfst, hrepUu, hrepψ, hψu, hψzero, hψsections,
    hhcont, hcanonical, hglobalOriginal.1, hglobalSource.2, ?_⟩
  intro c e hc he hce
  have hsub : Ioo c e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hendpoint := hEndpoints c e hc he hce
  have hformAEce := hformAE.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hformIntegrable : IntegrableOn
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => u (t, x)))
      (Ioo c e) volume := hendpoint.2.1.congr hformAEce
  have hformInterval :
      (∫ t in c..e, A.formOperator t ((w : ℝ → HsZero d s D) t)
        ((w : ℝ → HsZero d s D) t)) =
      (∫ t in c..e, energyForm K t (fun x => u (t, x)) (fun x => u (t, x))) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      (integral_congr_ae hformAEce)
  have hsourceEndpoint := ParabolicEnergy.source_pairing_congr
    hrepφ hrepUu hsub f hendpoint.2.2.2.1
  have hFzero := hFendpoint c e hc he hce
  have hkzero := hkendpoint c e hc he hce
  have hbalance := hendpoint.2.2.2.2
  refine ⟨hformIntegrable, hsourceEndpoint.1, ?_⟩
  exact mixedPublic_physical_balance _ _ _ _ _ _ _ _ hbalance hformInterval
    hFzero hkzero hsourceEndpoint.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
