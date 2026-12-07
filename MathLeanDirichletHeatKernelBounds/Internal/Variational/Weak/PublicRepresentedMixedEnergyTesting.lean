/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedEnergyTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyRecovery
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RepresentedCommonTensor

/-! An actual public endpoint adapter for represented common forcing and a
strict mixed function source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem representedCommon_public_physical_balance
    (E A P F K S R : ℝ)
    (h : E + A = F + K + S) (hA : A = P) (hS : S = R) :
    E + P = F + K + R := by
  linarith only [h, hA, hS]

/-- An arbitrary public zero-exterior solution with a represented common
L²V* + L¹H source and a strict mixed function source has an actual energy path,
a continuous true domain trace, and the physical endpoint identity on every
ordered closed subinterval. The common-source characterization is imposed on
every represented parabolic-energy path; it is used to derive the raw tensor
equation and is not an equation or endpoint hypothesis about this solution. -/
theorem public_strictMixed_representedCommon_energy_test_on_subinterval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) {D : Set (Space d)} {K : Kernel d}
    {u c f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u (fun z => c z + f z))
    (hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a b ×ˢ D))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t v z, A.formOperator t v z =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (_hcommon : ∀ (W : ParabolicEnergy d s D (Ioo a b))
          (χ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W χ →
        Integrable (fun z => c z * χ z)
          (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
            (∫ t in Ioo a b, T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =
          ∫ z in Ioo a b ×ˢ D, c z * χ z),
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
        Integrable (fun z => c z * u z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        ∀ c₀ e : ℝ, c₀ ∈ Icc a b → e ∈ Icc a b → c₀ ≤ e →
          IntegrableOn
              (fun t => F₀ t ((w : ℝ → HsZero d s D) t)) (Ioo c₀ e) volume ∧
          IntegrableOn (fun t => ⟪k t, h t⟫_ℝ) (Ioo c₀ e) volume ∧
          IntegrableOn (fun t => energyForm K t (fun x => u (t, x))
            (fun x => u (t, x))) (Ioo c₀ e) volume ∧
          Integrable (fun z => f z * u z)
            (volume.restrict (Ioo c₀ e ×ˢ D)) ∧
          (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c₀‖ ^ 2 +
              (∫ t in c₀..e, energyForm K t (fun x => u (t, x))
                (fun x => u (t, x))) =
            (∫ t in c₀..e, F₀ t ((w : ℝ → HsZero d s D) t)) +
              (∫ t in c₀..e, ⟪k t, h t⟫_ℝ) +
              ∫ z in Ioo c₀ e ×ˢ D, f z * u z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT A hA F₀ k hk hcommon
  have hdpos : 0 < d := by
    exact_mod_cast (show (0 : ℝ) < (d : ℝ) by linarith [hs.1, hd])
  have hD : IsOpen D := hu.2.1
  have hbD : Bornology.IsBounded D := hu.2.2.1
  have hwdata := publicZeroExterior_energyClass
    (d := d) (s := s) (I := Ioo a b) (D := D) (K := K) (u := u)
    (f := fun z => c z + f z) hdpos hs.1 hu hz
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hwdata
  have hsections := Classical.choose_spec hwdata
  have hraw := publicWeak_representedCommon_energyTensor_identity
    hs hd q r hq hr hgap hab hu w hsections hf hN hc T hT A hA F₀ k hk hcommon
  have hEq := hraw
  have hconsumer := mixed_energy_test_on_subinterval hs hd q r hq hr hgap
    a b hab D hD.measurableSet hbD T A hT f hf hN F₀ k hk w hEq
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
  have hfstFn : (U.val.1 : ℝ → HsZero d s D) =
      (w : ℝ → HsZero d s D) :=
    congrArg (fun v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) =>
      (v : ℝ → HsZero d s D)) hUfst
  have hcanonicalU : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D
        ((U.val.1 : ℝ → HsZero d s D) t)) := by
    filter_upwards [hcanonical] with t ht
    exact ht.trans (congrArg (HsZero.toL2Domain s D)
      (congrFun hfstFn t)).symm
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
  have hcommonOriginal := hcommon U u hrepUu
  have hformAE :
      (fun t => A.formOperator t ((w : ℝ → HsZero d s D) t)
        ((w : ℝ → HsZero d s D) t)) =ᵐ[volume.restrict (Ioo a b)]
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => u (t, x))) := by
    filter_upwards [hsections] with t ht
    exact (hA t ((w : ℝ → HsZero d s D) t) ((w : ℝ → HsZero d s D) t)).trans
      (energyForm_congr_ae K t ht ht)
  refine ⟨w, U, h, ψ, hUfst, hrepUu, hrepψ, hψu, hψzero, hψsections,
    hhcont, hcanonical, hglobalOriginal.1, hcommonOriginal.1, ?_⟩
  intro c₀ e hc₀ he hce
  have hendpoint := hEndpoints c₀ e hc₀ he hce
  have hsub : Ioo c₀ e ⊆ Ioo a b := by
    intro t ht
    exact ⟨hc₀.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hformAEce := hformAE.filter_mono
    (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hformIntegrable : IntegrableOn
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => u (t, x)))
      (Ioo c₀ e) volume := hendpoint.2.1.congr hformAEce
  have hformInterval :
      (∫ t in c₀..e, A.formOperator t ((w : ℝ → HsZero d s D) t)
        ((w : ℝ → HsZero d s D) t)) =
      (∫ t in c₀..e, energyForm K t (fun x => u (t, x))
        (fun x => u (t, x))) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      (integral_congr_ae hformAEce)
  have hsourceEndpoint := ParabolicEnergy.source_pairing_congr
    hrepφ hrepUu hsub f hendpoint.2.2.2.1
  have hbalance := hendpoint.2.2.2.2
  refine ⟨hendpoint.1, hendpoint.2.2.1, hformIntegrable,
    hsourceEndpoint.1, ?_⟩
  exact representedCommon_public_physical_balance _ _ _ _ _ _ _ hbalance
    hformInterval hsourceEndpoint.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
