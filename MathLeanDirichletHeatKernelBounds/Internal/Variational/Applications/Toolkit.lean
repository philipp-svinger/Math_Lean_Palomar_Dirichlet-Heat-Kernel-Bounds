/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedRepresentedPublicExistence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMixedEnergyTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrderComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.DimensionSafeLpSource
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy

/-! Final bounded-cylinder assembly of the strict mixed zero-data solver,
its canonical physical energy identity, and full-interaction comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal InnerProductSpace Interval Topology

private theorem toolkit_zero_dual_integral
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ : Measure ℝ) (v : ℝ → V) :
    (∫ t, (0 : Lp (V →L[ℝ] ℝ) 2 μ) t (v t) ∂μ) = 0 := by
  calc
    _ = ∫ t, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2) (μ := μ)] with t ht
      rw [ht]
      rfl
    _ = 0 := integral_zero _ _

private theorem toolkit_zero_pivot_integral
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (μ : Measure ℝ) (v : ℝ → V) :
    (∫ t, T.pivot (0 : H) (v t) ∂μ) = 0 := by
  have hzero : (fun t => T.pivot (0 : H) (v t)) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
    filter_upwards [] with t
    simp only [HilbertTriple.pivot_apply, inner_zero_left]
  calc
    _ = ∫ t, (0 : ℝ) ∂μ := integral_congr_ae hzero
    _ = 0 := integral_zero _ _

/-- Normalize the zero initial and auxiliary source contributions with the
Hilbert spaces abstract, before transporting an actual physical energy bound. -/
private theorem toolkit_zero_data_energy_rhs
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (_T : HilbertTriple V H) (μ : Measure ℝ)
    (h₀ : H) (F₀ : Lp (V →L[ℝ] ℝ) 2 μ) (k : ℝ → H)
    (C N : ℝ) (hh₀ : h₀ = 0) (hF₀ : F₀ = 0) (hk : ∀ t, k t = 0) :
    C * (‖h₀‖ ^ 2 + ‖F₀‖ ^ 2 + (∫ t, ‖k t‖ ∂μ) ^ 2 + N ^ 2) =
      C * N ^ 2 := by
  subst h₀
  subst F₀
  have hknorm : (fun t => ‖k t‖) = (fun _ => (0 : ℝ)) := by
    funext t
    exact (congrArg norm (hk t)).trans (norm_zero : ‖(0 : H)‖ = 0)
  rw [hknorm]
  simp only [norm_zero, integral_zero, zero_pow (by decide : 2 ≠ 0), zero_add]

private theorem toolkit_traces_eq
    {d : ℕ} {a b : ℝ} (hab : a < b) {D : Set (Space d)}
    {u ψ : SpaceTime d → ℝ} {h H : ℝ → Lp ℝ 2 (volume.restrict D)}
    (hh : ContinuousOn h (Icc a b)) (hH : ContinuousOn H (Icc a b))
    (hu : ∀ t ∈ Icc a b, (h t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x))
    (hψ : ∀ t ∈ Icc a b, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => ψ (t, x))
    (he : ψ =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u) :
    EqOn H h (Icc a b) := by
  have htraceAE : H =ᵐ[volume.restrict (Ioo a b)] h := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict he, ae_restrict_mem measurableSet_Ioo]
      with t heq ht
    have heq' : ∀ᵐ x ∂volume, ψ (t, x) = u (t, x) := by
      simpa only [Measure.restrict_univ] using heq
    have heqD : (fun x => ψ (t, x)) =ᵐ[volume.restrict D] fun x => u (t, x) :=
      ae_restrict_of_ae heq'
    have ht' := Ioo_subset_Icc_self ht
    exact Lp.ext ((hψ t ht').trans (heqD.trans (hu t ht').symm))
  exact Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    (ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc htraceAE) hH hh

/-- For bounded open data and the full strict mixed range, construct the actual
zero-exterior public solution with zero left trace, identify the energy
tester’s recovered trace with the solver’s continuous trace, and compare that
same solution against every naturally traced full-interaction supersolution.
The source and energy constants retain the solver’s source-before-geometry
and kernel-before-data quantifier order. -/
theorem stage2_zeroData_comparison_package
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      IsOpen D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      ∀ (lambda Lambda : ℝ) (K : Kernel d),
        IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
      ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞),
        ∃ (u : SpaceTime d → ℝ)
          (h : ℝ → Lp ℝ 2 (volume.restrict D)),
          IsWeakSolution s K (Ioo a b) D u f ∧
          (∀ t x, x ∉ D → u (t, x) = 0) ∧
          ContinuousOn h (Icc a b) ∧ h a = 0 ∧
          (∀ t ∈ Icc a b,
            ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
              hm.toLp (fun x => u (t, x)) = h t) ∧
          (∀ E : Set (Space d), E ⊆ D →
            Tendsto (fun t => eLpNorm (fun x => u (t, x)) 2 (volume.restrict E))
              (𝓝[>] a) (𝓝 0)) ∧
          (∫⁻ t in Ioo a b,
            fractionalEnergy s univ univ (fun x => u (t, x))) ≤
            ENNReal.ofReal (C_energy *
              (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                  (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) ∧
          (∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
            IntegrableOn (fun t => energyForm K t
              (fun x => u (t, x)) (fun x => u (t, x))) (Ioo c e) volume ∧
            Integrable (fun z => f z * u z)
              (volume.restrict (Ioo c e ×ˢ D)) ∧
            (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c‖ ^ 2 +
              (∫ t in c..e, energyForm K t
                (fun x => u (t, x)) (fun x => u (t, x))) =
              ∫ z in Ioo c e ×ˢ D, f z * u z) ∧
          ∀ (qv rv : ℝ≥0∞) (_hqv : 1 ≤ qv) (_hrv : 1 ≤ rv)
            (_hgapv : 2 * s * invExponent qv +
              (d : ℝ) * invExponent rv < 2 * s)
            (fv : SpaceTime d → ℝ)
            (_hNv : mixedLpNorm qv rv (Ioo a b) D fv < ∞)
            (_hsourceOrder : f ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] fv)
            (v : SpaceTime d → ℝ)
            (_hv : IsWeakSupersolution s K (Ioo a b) D v fv)
            (_hvEnergy : (∫⁻ t in Ioo a b,
              fractionalEnergy s D univ (fun x => v (t, x))) < ∞)
            (_hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] v)
            (hV : ℝ → Lp ℝ 2 (volume.restrict D))
            (_hVcont : ContinuousOn hV (Icc a b))
            (_hVsections : ∀ t ∈ Icc a b,
              ∃ hm : MemLp (fun x => v (t, x)) 2 (volume.restrict D),
                hm.toLp (fun x => v (t, x)) = hV t)
            (_hVinitial : (0 : Space d → ℝ) ≤ᵐ[volume.restrict D]
              (hV a : Space d → ℝ)),
            (∀ t ∈ Icc a b,
              (h t : Space d → ℝ) ≤ᵐ[volume.restrict D]
                (hV t : Space d → ℝ)) ∧
            u ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] v := by
  have hbase := mixedSource_representedCommon_bounded_publicSolution_exists_interval
    hs hd q r hq hr hgap
  obtain ⟨C_source, hC_source, hgeometry⟩ := hbase
  refine ⟨C_source, hC_source, ?_⟩
  intro a b hab D hD hbD
  have hRdata := hgeometry a b hab D hD hbD
  obtain ⟨R, hR, hDB, htime, hkernelData⟩ := hRdata
  refine ⟨R, hR, hDB, htime, ?_⟩
  have hdpos : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs.1) hd)
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  generalize hTeq : energyTriple hdpos s hs.1 hs.2 D hD = T
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := by
    rw [← hTeq]
    rfl
  intro lambda Lambda K hK hlambda hLambda
  let A : MeasurableEnergyForm T :=
    hTeq ▸ kernelEnergyForm hdpos hs.1 hs.2 D hD hbD hK hlambda hLambda
  have hA : ∀ t v w, A.formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
    subst T
    exact kernelEnergyForm_apply hdpos hs.1 hs.2 D hD hbD hK hlambda hLambda
  have hAphysical := hA
  generalize hAeq : A = B at hAphysical
  clear hAphysical
  have hB : ∀ t v w, B.formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
    intro t v w
    have hform := congrArg
      (fun F : MeasurableEnergyForm T => F.formOperator t v w) hAeq
    exact hform.symm.trans (hA t v w)
  have hKernelUpper t x y hxy := (hK.2.2 t x y hxy).2
  have henergyData := hkernelData T B hT K Lambda
    (le_trans hlambda.le hLambda) hK.1 hKernelUpper hB
  obtain ⟨C_energy, hC_energy, hforData⟩ := henergyData
  refine ⟨C_energy, hC_energy, ?_⟩
  intro f hf hN
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := 0
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hk : Integrable k (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  let c : SpaceTime d → ℝ := fun _ => 0
  have hc : AEStronglyMeasurable c
      (volume.restrict (Ioo a b ×ˢ D)) := measurable_const.aestronglyMeasurable
  have hcommon : ∀ (W : ParabolicEnergy d s D (Ioo a b))
      (φ : SpaceTime d → ℝ), ParabolicEnergy.Represents W φ →
      Integrable (fun z => c z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
        (∫ t in Ioo a b, T.pivot (k t)
          ((W.val.1 : ℝ → HsZero d s D) t)) =
        ∫ z in Ioo a b ×ˢ D, c z * φ z := by
    intro W φ _
    refine ⟨?_, ?_⟩
    · simp only [c, zero_mul, integrable_fun_zero]
    · have hdual := toolkit_zero_dual_integral
        (μ := volume.restrict (Ioo a b))
        (W.val.1 : ℝ → HsZero d s D)
      have hpivot := toolkit_zero_pivot_integral T
        (volume.restrict (Ioo a b)) (W.val.1 : ℝ → HsZero d s D)
      have hphysicalZero : (∫ z in Ioo a b ×ˢ D, (0 : ℝ) * φ z) = 0 := by
        simp only [zero_mul, integral_zero]
      exact (congrArg₂ (fun x y : ℝ => x + y) hdual hpivot).trans
        ((zero_add (0 : ℝ)).trans hphysicalZero.symm)
  let g₀ : Space d → ℝ := fun _ => 0
  have hg₀ : MemLp g₀ 2 (volume.restrict D) := MemLp.zero
  have hsolution := hforData F₀ k hk f hf hN c hc hcommon g₀ hg₀
  obtain ⟨_, h, u, _, _, huRaw, huz, hcont, hinit, hsections,
    hphysicalRaw, hinitialRaw⟩ := hsolution
  have hzeroLp : hg₀.toLp g₀ = 0 := hg₀.toLp_zero
  have hinitZero : h a = 0 := hinit.trans hzeroLp
  have hu : IsWeakSolution s K (Ioo a b) D u f := by
    simpa [c] using huRaw
  have hinitial : ∀ E : Set (Space d), E ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => u (t, x)) 2 (volume.restrict E))
        (𝓝[>] a) (𝓝 0) := by
    intro E hED
    simpa [g₀] using hinitialRaw E hED
  have hphysical : (∫⁻ t in Ioo a b,
      fractionalEnergy s univ univ (fun x => u (t, x))) ≤
      ENNReal.ofReal (C_energy *
        (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) := by
    have hrhs := toolkit_zero_data_energy_rhs T (volume.restrict (Ioo a b))
      (hg₀.toLp g₀) F₀ k C_energy
      (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
        (d : ℝ) * invExponent r - 2 * s * invExponent q) *
          (mixedLpNorm q r (Ioo a b) D f).toReal)
      hzeroLp rfl (fun _ => rfl)
    exact hphysicalRaw.trans_eq (congrArg ENNReal.ofReal hrhs)
  have hlocalEnergy : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x))) < ∞ :=
    ((lintegral_mono fun t =>
      fractionalEnergy_mono s (fun x => u (t, x)) (subset_univ D) (subset_univ univ)).trans
      hphysical).trans_lt ENNReal.ofReal_lt_top
  have hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
    exact huz z.1 z.2 hz.2
  have htested := public_strictMixed_energy_test_on_subinterval
    hs hd q r hq hr hgap a b hab hK hlambda hLambda hu hz hN
  obtain ⟨_, _, hEnergy, ψ, _, _, _, hΨu, _, hΨsections, hEnergyCont, _, _, _,
    hEndpoints⟩ := htested
  have hsolutionSectionsAE := domainL2Sections_eq_ae u h hsections
  have hEnergyEq := toolkit_traces_eq hab hcont hEnergyCont hsolutionSectionsAE
    (domainL2Sections_eq_ae ψ hEnergy (fun t _ => hΨsections t)) hΨu
  refine ⟨u, h, hu, huz, hcont, hinitZero, hsections, hinitial, hphysical, ?_, ?_⟩
  · intro c e hc he hce
    simpa only [hEnergyEq hc, hEnergyEq he] using hEndpoints c e hc he hce
  intro qv rv hqv hrv hgapv fv hNv hsourceOrder v hv hvEnergy
    hExterior hV hVcont hVsections hVinitial
  have htimes := ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo a b))
  have hVtrace := htimes.mono fun t ht => domainL2Sections_eq_ae v hV hVsections t
    (Ioo_subset_Icc_self ht)
  have htraceAEu := htimes.mono fun t ht => hsolutionSectionsAE t (Ioo_subset_Icc_self ht)
  have hinitialOrder : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hV a : Space d → ℝ) := by
    have hzeroAE : (h a : Space d → ℝ) =ᵐ[volume.restrict D] 0 := by
      rw [hinitZero]
      exact Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict D)
    filter_upwards [hVinitial, hzeroAE] with x hx hz
    rw [hz]
    exact hx
  have hIR : Ioo a b ⊆ Ioo (b - R ^ (2 * s)) b :=
    Ioo_subset_Ioo (sub_le_iff_le_add'.2 (sub_le_iff_le_add.1 htime.le)) le_rfl
  have hcomp := weakSubSup_comparison_of_fullInteraction
    hdpos s a b hs.1 hs.2 hab D u v hlocalEnergy hvEnergy hExterior h hV
    hinitialOrder hcont hVcont htraceAEu hVtrace hd q r qv rv
    hq hr hqv hrv hgap hgapv R hR b (0 : Space d) hDB hIR
    (le_trans hlambda.le hLambda) hK.1 hKernelUpper f fv hN hNv
    hsourceOrder (weakSolution_isWeakSubsolution hu) hv
  exact hcomp

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
