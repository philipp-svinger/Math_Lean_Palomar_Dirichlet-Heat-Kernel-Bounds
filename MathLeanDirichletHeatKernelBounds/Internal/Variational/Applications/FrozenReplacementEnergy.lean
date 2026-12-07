/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenReplacement
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MixedDerivativeWeightedTesting
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormRestriction

/-! Weighted self-testing for the frozen replacement correction. The correction, rather than the
full solution, is represented in full-space `Hˢ`. See the freezing equations in
`DirichletHeatKernelBounds.tex`, lines 1125–1155. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace Interval

private instance replacementEnergy_normedHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    NormedAddCommGroup (HsZero d s E) := inferInstance

private instance replacementEnergy_innerHsZero (d : ℕ) (s : ℝ) (E : Set (Space d)) :
    InnerProductSpace ℝ (HsZero d s E) := inferInstance

/-- Pure product L² recovery from a public mixed `2,2` clause. -/
private theorem replacementEnergy_productL2 {d : ℕ} {s : ℝ}
    {I : Set ℝ} {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) :
    MemLp u 2 (volume.restrict (I ×ˢ D)) := by
  have hm := hu.2.2.2.1.mono_measure
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have hnorm : mixedLpNorm 2 2 I D u < ∞ := hu.2.2.2.2.2.2.1
  have hmk : MemLp (hm.mk u) 2 (volume.restrict (I ×ˢ D)) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    calc
      eLpNorm (hm.mk u) 2 (volume.restrict (I ×ˢ D)) =
          mixedLpNorm 2 2 I D (hm.mk u) :=
        (mixedLpNorm_two_two_eq_prod I D _ hm.measurable_mk).symm
      _ = mixedLpNorm 2 2 I D u :=
        (mixedLpNorm_congr_ae 2 2 I D hm.ae_eq_mk).symm
      _ < ∞ := hnorm
  exact hmk.ae_eq hm.ae_eq_mk.symm

/-- The lift uses only measurable correction data, product L² and global energy.
In particular its hypotheses include no scalar-source PDE for the correction. -/
private theorem replacementEnergy_lift {d : ℕ} (s : ℝ)
    (I : Set ℝ) (E : Set (Space d)) (hE : MeasurableSet E)
    (w : SpaceTime d → ℝ)
    (hm : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp w 2 (volume.restrict (I ×ˢ E)))
    (hz : ∀ t x, x ∉ E → w (t, x) = 0)
    (henergy : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞) :
    ∃ W : Lp (HsZero d s E) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => w (t, x)) := by
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let S : Set (SpaceTime d) := univ ×ˢ E
  have hS : MeasurableSet S := MeasurableSet.univ.prod hE
  have hrestrict : μ.restrict S = volume.restrict (I ×ˢ E) := by
    rw [Measure.restrict_restrict hS]
    congr 1
    ext z
    simp only [S, mem_inter_iff, mem_prod, mem_univ, true_and, and_comm]
  have hrestrictc : μ.restrict Sᶜ = volume.restrict (I ×ˢ Eᶜ) := by
    rw [Measure.restrict_restrict hS.compl]
    congr 1
    ext z
    simp only [S, mem_inter_iff, mem_prod, mem_univ, true_and,
      mem_compl_iff, and_comm]
  have hwzero : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset
      (prod_mono (subset_univ I) Subset.rfl)
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE.compl)] with z hz'
    exact hz z.1 z.2 hz'.2
  have hz' : w =ᵐ[μ.restrict Sᶜ] 0 := by rwa [hrestrictc]
  have hindicator : w =ᵐ[μ] S.indicator w :=
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero hS hz').symm
  have hglobal : MemLp w 2 μ := by
    have hi : MemLp (S.indicator w) 2 μ :=
      (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr (hrestrict.symm ▸ hL2)
    exact hi.ae_eq hindicator.symm
  let wm := hm.mk w
  have hwm : Measurable wm := hm.measurable_mk
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => wm (t, x)) := by
    have hslices := ae_slices_of_ae_spacetime_restrict hm.ae_eq_mk
    rw [Measure.restrict_univ] at hslices
    exact hslices
  have hwmL2 : eLpNorm wm 2 (volume.restrict (I ×ˢ univ)) < ∞ :=
    (hglobal.ae_eq hm.ae_eq_mk).eLpNorm_lt_top
  have hwmEnergy :
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => wm (t, x))) < ∞ := by
    convert henergy using 1
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact (fractionalEnergy_congr_ae s univ univ ht).symm
  have hwmzero : wm =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    have hs : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] wm :=
      ae_restrict_of_ae_restrict_of_subset
        (prod_mono_right (subset_univ Eᶜ)) hm.ae_eq_mk
    exact hs.symm.trans hwzero
  have hpath := memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I E wm hwm hwmL2 hwmEnergy hwmzero
  have hrep := (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I E wm hwm hwmL2 hwmEnergy hwmzero).2
  refine ⟨hpath.toLp _, ?_⟩
  filter_upwards [hpath.coeFn_toLp, hrep, hslices] with t ht hr hs
  rw [ht]
  exact hr.trans hs.symm

private theorem replacementEnergy_pivot_pair {d : ℕ} {s : ℝ}
    {E : Set (Space d)} (hE : MeasurableSet E)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (h : Lp ℝ 2 (volume.restrict E)) (v : HsZero d s E)
    (u : Space d → ℝ) (hu : (h : Space d → ℝ) =ᵐ[volume.restrict E] u) :
    T.pivot h v = ∫ x in E, u x * energyTestRep v x := by
  have hv : (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E] energyTestRep v := by
    rw [hT]
    exact (LpToLpRestrictCLM_coeFn ℝ E (Hs.toL2 s (v : Hs d s))).trans
      ((energyTestRep_spec hE v).1.symm.filter_mono (ae_mono Measure.restrict_le_self))
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hx hy
  simp only [RCLike.inner_apply, conj_trivial, hx, hy, mul_comm]

private theorem replacementEnergy_traceDerivative_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (h : ℝ → H)
    (hh : ContinuousOn h (Icc a b)) (ζ : ℝ → ℝ)
    (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (v : V) :
    Integrable (fun t => deriv ζ t * T.pivot (h t) v)
      (volume.restrict (Ioo a b)) := by
  have hderiv := (contDiff_infty_iff_deriv.mp hζ).2.continuous
  have hpair : ContinuousOn (fun t => T.pivot (h t) v) (Icc a b) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (T.pivotCLM.continuous.comp_continuousOn hh)
  exact (hderiv.continuousOn.mul hpair).integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem replacementEnergy_compact_dual_integrable
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (I : Set ℝ) (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hc : HasCompactSupport ζ) (v : V) :
    Integrable (fun t => ζ t * G t v) (volume.restrict I) := by
  have hζ₂ : MemLp ζ 2 (volume.restrict I) :=
    (hζ.continuous.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  exact memLp_one_iff_integrable.mp
    (hζ₂.mul ((ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' (Lp.memLp G)))

/-- Linearity needs absolute integrability, not global Hs of the original field. -/
private theorem replacementEnergy_form_sub {d : ℕ} (K : Kernel d) (t : ℝ)
    (u w v : Space d → ℝ)
    (hu : Integrable (energyIntegrand K t u v) volume)
    (hw : Integrable (energyIntegrand K t w v) volume) :
    energyForm K t (fun x => u x - w x) v =
      energyForm K t u v - energyForm K t w v := by
  have halgebra : energyIntegrand K t (fun x => u x - w x) v =
      (energyIntegrand K t u v) - (energyIntegrand K t w v) := by
    funext z
    simp only [energyIntegrand, Pi.sub_apply]
    ring
  have hsub : Integrable (energyIntegrand K t (fun x => u x - w x) v) volume := by
    rw [halgebra]
    exact hu.sub hw
  have he (p : Space d → ℝ) (hp : Integrable (energyIntegrand K t p v) volume) :
      energyForm K t p v = (1 / 2 : ℝ) * ∫ z, energyIntegrand K t p v z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hp]
    rfl
  rw [he _ hsub, he _ hu, he _ hw, halgebra]
  simp only [Pi.sub_apply]
  rw [integral_sub hu hw, mul_sub]

private theorem replacementEnergy_memHs {d : ℕ} {s : ℝ}
    (v : Hs d s) (w : Space d → ℝ)
    (hr : (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume] w) : MemHs s w := by
  have hv := Hs.memHs_rep s v
  refine ⟨hv.1.ae_eq hr, ?_⟩
  rw [← fractionalEnergy_congr_ae s univ univ hr]
  exact hv.2

private theorem replacementEnergy_form_scalar_right {d : ℕ}
    (K : Kernel d) (t c : ℝ) (u v : Space d → ℝ) :
    energyForm K t u (fun x => c * v x) = c * energyForm K t u v := by
  have halgebra : ∀ x y,
      (u x - u y) * (c * v x - c * v y) * (K t x y).toReal =
        c * ((u x - u y) * (v x - v y) * (K t x y).toReal) := by
    intro x y
    ring
  unfold energyForm
  simp_rw [halgebra, integral_const_mul]
  ring

private theorem replacementEnergy_inclusion_rep {d : ℕ} {s : ℝ}
    (E : Set (Space d))
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (v : HsZero d s E) (f : Space d → ℝ)
    (hf : (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume] f) :
    (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict E] f := by
  rw [hT]
  exact (LpToLpRestrictCLM_coeFn ℝ E (Hs.toL2 s (v : Hs d s))).trans
    (hf.filter_mono (ae_mono Measure.restrict_le_self))

private theorem replacementEnergy_full_inclusion_apply {d : ℕ} {s : ℝ}
    (E : Set (Space d)) (v : HsZero d s E) :
    parabolicEnergyInclusion d s E v = Hs.toL2 s (v : Hs d s) := rfl

private theorem replacementEnergy_represents_of_first {d : ℕ} {s : ℝ}
    (E : Set (Space d)) (I : Set ℝ) (U : ParabolicEnergy d s E I)
    (W : Lp (HsZero d s E) 2 (volume.restrict I)) (w : SpaceTime d → ℝ)
    (hfirst : U.val.1 = W)
    (hwm : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hW : ∀ᵐ t ∂volume.restrict I,
      (parabolicEnergyInclusion d s E ((W : ℝ → HsZero d s E) t) : Space d → ℝ)
        =ᵐ[volume] (fun x => w (t, x))) :
    ParabolicEnergy.Represents U w := by
  refine ⟨hwm, ?_⟩
  simpa only [hfirst] using hW

private theorem replacementEnergy_section_rep {d : ℕ}
    (E : Set (Space d)) (v : Space d → ℝ)
    (h : Lp ℝ 2 (volume.restrict E))
    (hs : ∃ hm : MemLp v 2 (volume.restrict E), hm.toLp v = h) :
    (h : Space d → ℝ) =ᵐ[volume.restrict E] v := by
  obtain ⟨hm, he⟩ := hs
  have hrep := hm.coeFn_toLp
  rwa [he] at hrep

private theorem replacementEnergy_pivot_difference
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a : ℝ) (p q r z : H) (v : V)
    (hr : r = p - q) (hz : z = q) :
    a * T.pivot z v = a * T.pivot p v - a * T.pivot r v := by
  rw [hz, hr, HilbertTriple.pivot_apply, HilbertTriple.pivot_apply,
    HilbertTriple.pivot_apply, inner_sub_left]
  ring

/-- Subtract the actual public equations, with the same correction path and
continuous traces supplied by the reviewed replacement. All inputs are
constructed by the final natural-data theorem. -/
private theorem replacementEnergy_tensor
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (_hs0 : 0 < s) (_hs1 : s < 1)
    {E D : Set (Space d)} (hE : IsOpen E) (hED : E ⊆ D)
    (K K₀ : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hK₀ : IsEllipticKernel s lambda Lambda K₀)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f w : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hv : IsWeakSolution s K₀ (Ioo a b) E (fun z => u z - w z) 0)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (A : MeasurableEnergyForm T)
    (hA : ∀ t (p v : HsZero d s E), A.formOperator t p v =
      energyForm K₀ t (Hs.toL2 s (p : Hs d s)) (Hs.toL2 s (v : Hs d s)))
    (GK G₀ Gdiff : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hraw : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => u (t, x)) (energyTestRep v)) volume ∧
      Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (energyTestRep v)) volume ∧
      GK t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) ∧
      G₀ t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) ∧
      Gdiff t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
        energyForm K t (fun x => u (t, x)) (energyTestRep v))
    (W : Lp (HsZero d s E) 2 (volume.restrict (Ioo a b)))
    (hW : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)))
    (hU hw hV : ℝ → Lp ℝ 2 (volume.restrict E))
    (hUc : ContinuousOn hU (Icc a b)) (hVc : ContinuousOn hV (Icc a b))
    (hVr : ∀ t, hV t = hU t - hw t)
    (hUr : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hU t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => u (t, x)))
    (hVrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hV t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => u (t, x) - w (t, x)))
    (hwW : hw =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (W t))) :
    let g := Gdiff - A.timeAction (volume.restrict (Ioo a b)) W
    ∀ (ζ : ℝ → ℝ) (_hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (_hc : HasCompactSupport ζ),
      tsupport ζ ⊆ Ioo a b → ∀ v : HsZero d s E,
      -(∫ t in Ioo a b, deriv ζ t * T.pivot (T.inclusion (W t)) v) =
        (∫ t in Ioo a b, ζ t * g t v) +
        (∫ t in Ioo a b, ζ t * T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v) +
        (∫ t in Ioo a b, ζ t * ∫ x in E, f (t, x) * energyTestRep v x) := by
  intro g ζ hζ hc hζI v
  let I := Ioo a b
  have huE := IsWeakSolution.restrict_space s K I D E u f hu hE hED
  have htest := energyTensor_isWeakTestFunction hE.measurableSet hv.2.2.1 I v ζ hζ hc hζI
  -- These absolute pair integrals concern the original local solution only.
  have hcomparison := publicWeak_comparisonKernel_test_form_integrable
    hK hlambda hLambda hK₀ hlambda hLambda I D E hE hED u f hu _ _ htest
  have hEqU := publicWeak_tensor_identity huE v ζ hζ hc hζI
  have hEqV := publicWeak_tensor_identity hv v ζ hζ hc hζI
  have htimeU : (∫ t in I, deriv ζ t * T.pivot (hU t) v) =
      ∫ t in I, deriv ζ t * ∫ x in E, u (t, x) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [hUr] with t ht
    exact congrArg (fun c : ℝ => deriv ζ t * c)
      (replacementEnergy_pivot_pair hE.measurableSet T hT (hU t) v _ ht)
  have htimeV : (∫ t in I, deriv ζ t * T.pivot (hV t) v) =
      ∫ t in I, deriv ζ t * ∫ x in E, (u (t, x) - w (t, x)) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [hVrep] with t ht
    exact congrArg (fun c : ℝ => deriv ζ t * c)
      (replacementEnergy_pivot_pair hE.measurableSet T hT (hV t) v _ ht)
  have htimeW : (∫ t in I, deriv ζ t * T.pivot (T.inclusion (W t)) v) =
      (∫ t in I, deriv ζ t * T.pivot (hU t) v) -
        ∫ t in I, deriv ζ t * T.pivot (hV t) v := by
    have hpoint : (fun t => deriv ζ t * T.pivot (T.inclusion (W t)) v) =ᵐ[
        volume.restrict I]
        (fun t => deriv ζ t * T.pivot (hU t) v - deriv ζ t * T.pivot (hV t) v) := by
      filter_upwards [hwW] with t ht
      exact replacementEnergy_pivot_difference T (deriv ζ t)
        (hU t) (hw t) (hV t) (T.inclusion (W t)) v (hVr t) ht.symm
    exact (integral_congr_ae hpoint).trans
      (integral_sub
        (replacementEnergy_traceDerivative_integrable T a b hU hUc ζ hζ v)
        (replacementEnergy_traceDerivative_integrable T a b hV hVc ζ hζ v))
  have hformV : (fun t => energyForm K₀ t
      (fun x => u (t, x) - w (t, x)) (energyTestRep v)) =ᵐ[volume.restrict I]
      (fun t => G₀ t v - A.formOperator t (W t) v) := by
    filter_upwards [hraw, hW] with t ht hr
    have hwhs := replacementEnergy_memHs (W t : Hs d s) _ hr
    have hwint := energyIntegrand_integrable hd hK₀ hlambda hLambda t
      (fun x => w (t, x)) (energyTestRep v) hwhs (energyTestRep_spec hE.measurableSet v).2.1
    have hformW : A.formOperator t (W t) v =
        energyForm K₀ t (fun x => w (t, x)) (energyTestRep v) :=
      (hA t (W t) v).trans (energyForm_congr_ae K₀ t hr
        (energyTestRep_spec hE.measurableSet v).1.symm)
    exact (replacementEnergy_form_sub K₀ t _ _ _ (ht v).2.1 hwint).trans
      (congrArg₂ (fun p q : ℝ => p - q) (ht v).2.2.2.1.symm hformW.symm)
  have hGKint := replacementEnergy_compact_dual_integrable I GK ζ hζ hc v
  have hG₀int : Integrable (fun t => ζ t * G₀ t v) (volume.restrict I) := by
    apply hcomparison.1.congr
    filter_upwards [hraw] with t ht
    exact (replacementEnergy_form_scalar_right K₀ t (ζ t)
      (fun x => u (t, x)) (energyTestRep v)).trans
        (congrArg (fun c : ℝ => ζ t * c) (ht v).2.2.2.1.symm)
  have hAWint : Integrable (fun t => ζ t * A.formOperator t (W t) v)
      (volume.restrict I) := by
    apply (replacementEnergy_compact_dual_integrable I
      (A.timeAction (volume.restrict I) W) ζ hζ hc v).congr
    filter_upwards [A.timeAction_apply_ae W] with t ht
    exact congrArg (fun L : HsZero d s E →L[ℝ] ℝ => ζ t * L v) ht
  have hKU : (∫ t in I, ζ t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) =
      ∫ t in I, ζ t * GK t v := by
    apply integral_congr_ae
    filter_upwards [hraw] with t ht
    exact congrArg (fun c : ℝ => ζ t * c) (ht v).2.2.1.symm
  have h₀V : (∫ t in I, ζ t * energyForm K₀ t
      (fun x => u (t, x) - w (t, x)) (energyTestRep v)) =
      (∫ t in I, ζ t * G₀ t v) - ∫ t in I, ζ t * A.formOperator t (W t) v := by
    calc
      _ = ∫ t in I, ζ t * G₀ t v - ζ t * A.formOperator t (W t) v := by
        apply integral_congr_ae
        filter_upwards [hformV] with t ht
        exact (congrArg (fun c : ℝ => ζ t * c) ht).trans (mul_sub _ _ _)
      _ = _ := integral_sub hG₀int hAWint
  have hdiff : (∫ t in I, ζ t * Gdiff t v) =
      (∫ t in I, ζ t * G₀ t v) - ∫ t in I, ζ t * GK t v := by
    calc
      _ = ∫ t in I, ζ t * G₀ t v - ζ t * GK t v := by
        apply integral_congr_ae
        filter_upwards [hraw] with t ht
        have heq : Gdiff t v = G₀ t v - GK t v :=
          (ht v).2.2.2.2.trans
            (congrArg₂ (fun p q : ℝ => p - q)
              (ht v).2.2.2.1.symm (ht v).2.2.1.symm)
        exact (congrArg (fun c : ℝ => ζ t * c) heq).trans (mul_sub _ _ _)
      _ = _ := integral_sub hG₀int hGKint
  have hg : (∫ t in I, ζ t * g t v) =
      (∫ t in I, ζ t * Gdiff t v) - ∫ t in I, ζ t * A.formOperator t (W t) v := by
    have hsum : g + A.timeAction (volume.restrict I) W = Gdiff := sub_add_cancel _ _
    have h := dualSource_add_timeAction_tensor T A I g W ζ hζ hc v
    have he := congrArg (fun G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) =>
      ∫ t in I, ζ t * G t v) hsum
    linarith only [h, he]
  have hzeroF : (∫ t in I, ζ t * ∫ x in E, (0 : SpaceTime d → ℝ) (t, x) *
      energyTestRep v x) = 0 := by simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero]
  have hzeroK : (∫ t in I, ζ t * T.pivot (0 : Lp ℝ 2 (volume.restrict E)) v) = 0 := by
    simp only [HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]
  linarith only [hEqU, hEqV, htimeU, htimeV, htimeW, hKU, h₀V, hdiff, hg, hzeroF, hzeroK]

private theorem replacementEnergy_weighted_balance
    {d : ℕ} {s a b : ℝ} {E : Set (Space d)}
    (K K₀ : Kernel d) (u f w φ : SpaceTime d → ℝ)
    (h hw : ℝ → Lp ℝ 2 (volume.restrict E))
    (heq : EqOn h hw (Icc a b)) :
    let I := Ioo a b
    ∀ (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
      (A₀ : MeasurableEnergyForm T)
      (W : Lp (HsZero d s E) 2 (volume.restrict I))
      (Gdiff : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I)),
    let g := Gdiff - A₀.timeAction (volume.restrict I) W
    (φ =ᵐ[volume.restrict (I ×ˢ E)] w) →
    ((fun t => A₀.formOperator t (W t) (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)))) →
    ((fun t => Gdiff t (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) →
    (∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (η : ℝ → ℝ) (_ : ContDiff ℝ 1 η),
        IntervalIntegrable
          (fun t => deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) volume c e ∧
        IntervalIntegrable (fun t => η t * g t ((W : ℝ → HsZero d s E) t))
          volume c e ∧
        IntervalIntegrable (fun t => η t * ⟪(0 : Lp ℝ 2 (volume.restrict E)), h t⟫_ℝ) volume c e ∧
        Integrable (fun z : SpaceTime d => η z.1 * (f z * φ z))
          (volume.restrict (Ioo c e ×ˢ E)) ∧
        η e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) -
            η c * ((1 / 2 : ℝ) * ‖h c‖ ^ 2) =
          (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) +
            (∫ t in c..e, η t * g t ((W : ℝ → HsZero d s E) t)) +
            (∫ t in c..e, η t * ⟪(0 : Lp ℝ 2 (volume.restrict E)), h t⟫_ℝ) +
            ∫ z in Ioo c e ×ˢ E, η z.1 * (f z * φ z)) →
    ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η →
      IntervalIntegrable (fun t => deriv η t * ((1 / 2 : ℝ) * ‖hw t‖ ^ 2)) volume c e ∧
      IntervalIntegrable (fun t => η t *
        energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) volume c e ∧
      IntervalIntegrable (fun t => η t *
        (energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
          energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) volume c e ∧
      Integrable (fun z : SpaceTime d => η z.1 * f z * w z)
        (volume.restrict (Ioo c e ×ˢ E)) ∧
      η e * ((1 / 2 : ℝ) * ‖hw e‖ ^ 2) - η c * ((1 / 2 : ℝ) * ‖hw c‖ ^ 2) +
        (∫ t in c..e, η t * energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) =
      (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖hw t‖ ^ 2)) +
        (∫ z in Ioo c e ×ˢ E, η z.1 * f z * w z) +
        (∫ t in c..e, η t *
          (energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
            energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) := by
  intro I T A₀ W Gdiff g hφwE hpairA hpairDiff hbalance c e hc he hce η hη
  have hsub : Ioo c e ⊆ I := by
    intro t ht
    exact ⟨hc.1.trans_lt ht.1, ht.2.trans_le he.2⟩
  have hsubcc : Icc c e ⊆ Icc a b := by
    intro t ht
    exact ⟨hc.1.trans ht.1, ht.2.trans he.2⟩
  have hp := hbalance c e hc he hce η hη
  rcases hp with ⟨hderiv, hg, hk, hsourceη, hendpoint⟩
  have hnorm : (fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2) =ᵐ[volume.restrict (Ioo c e)]
      (fun t => (1 / 2 : ℝ) * ‖hw t‖ ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact congrArg (fun x : Lp ℝ 2 (volume.restrict E) => (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (heq (hsubcc (Ioo_subset_Icc_self ht)))
  have hderivAE := hnorm.mono fun t ht => congrArg (fun c : ℝ => deriv η t * c) ht
  have hderivw : IntervalIntegrable
      (fun t => deriv η t * ((1 / 2 : ℝ) * ‖hw t‖ ^ 2)) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hderiv).congr hderivAE)
  have hηA := ae_restrict_of_ae_restrict_of_subset hsub
    (hpairA.mono fun t ht => congrArg (fun c : ℝ => η t * c) ht)
  have hηDiff := ae_restrict_of_ae_restrict_of_subset hsub
    (hpairDiff.mono fun t ht => congrArg (fun c : ℝ => η t * c) ht)
  have hsplit := dualSource_add_timeAction_weighted_pair T A₀ hce hsub g W W
    η hη.continuous.continuousOn
  have hAη : IntervalIntegrable (fun t => η t *
      energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 (hsplit.2.1.congr hηA)
  have hdiffη : IntegrableOn (fun t => η t * Gdiff t (W t)) (Ioo c e) volume :=
    IntegrableOn.continuousOn_mul_of_subset hη.continuous.continuousOn
      ((show IntegrableOn (fun t => Gdiff t (W t)) I volume from
        dualPair_integrable Gdiff W).mono_set hsub) isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hphysicalDiffη : IntervalIntegrable (fun t => η t *
      (energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) volume c e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2 (hdiffη.congr hηDiff)
  have hsourceAE : (fun z : SpaceTime d => η z.1 * (f z * φ z)) =ᵐ[
      volume.restrict (Ioo c e ×ˢ E)] (fun z => η z.1 * f z * w z) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono hsub Subset.rfl) hφwE]
      with z hz
    rw [hz, mul_assoc]
  have hsourcePhysical := hsourceη.congr hsourceAE
  have hsum : g + A₀.timeAction (volume.restrict I) W = Gdiff := sub_add_cancel _ _
  have hsplitPhysical : (∫ t in c..e, η t * Gdiff t (W t)) =
      (∫ t in c..e, η t * g t (W t)) +
        (∫ t in c..e, η t * A₀.formOperator t (W t) (W t)) := by
    have heqSum := congrArg
      (fun G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) =>
        ∫ t in c..e, η t * G t (W t)) hsum
    exact heqSum.symm.trans hsplit.2.2
  have hDintegral : (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) =
      ∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖hw t‖ ^ 2) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      (integral_congr_ae hderivAE)
  have hAintegral : (∫ t in c..e, η t * A₀.formOperator t (W t) (W t)) =
      ∫ t in c..e, η t * energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      (integral_congr_ae hηA)
  have hDiffIntegral : (∫ t in c..e, η t * Gdiff t (W t)) =
      ∫ t in c..e, η t *
        (energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
          energyForm K t (fun x => u (t, x)) (fun x => w (t, x))) := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using
      (integral_congr_ae hηDiff)
  have hsourceIntegral := integral_congr_ae hsourceAE
  have hzero : (∫ t in c..e, η t * ⟪(0 : Lp ℝ 2 (volume.restrict E)), h t⟫_ℝ) = 0 := by
    simp only [inner_zero_left, mul_zero, intervalIntegral.integral_zero]
  have hendpointEq := congrArg₂
    (fun p q : Lp ℝ 2 (volume.restrict E) =>
      η e * ((1 / 2 : ℝ) * ‖p‖ ^ 2) - η c * ((1 / 2 : ℝ) * ‖q‖ ^ 2))
    (heq he) (heq hc)
  have hendpointPhysical := hendpointEq.symm.trans hendpoint
  refine ⟨hderivw, hAη, hphysicalDiffη, hsourcePhysical, ?_⟩
  linarith only [hendpointPhysical, hsplitPhysical, hDintegral, hAintegral,
    hDiffIntegral, hsourceIntegral, hzero]


private theorem replacementEnergy_raw_pairings
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ} {I : Set ℝ} {E : Set (Space d)}
    (hE : IsOpen E) (K K₀ : Kernel d) (hK₀ : IsEllipticKernel s lambda Lambda K₀)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (u w : SpaceTime d → ℝ)
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (A₀ : MeasurableEnergyForm T)
    (hA₀ : ∀ t (p v : HsZero d s E), A₀.formOperator t p v =
      energyForm K₀ t (Hs.toL2 s (p : Hs d s)) (Hs.toL2 s (v : Hs d s)))
    (W : Lp (HsZero d s E) 2 (volume.restrict I))
    (U : ParabolicEnergy d s E I) (hfirst : U.val.1 = W)
    (hUrepw : ParabolicEnergy.Represents U w)
    (GK G₀ Gdiff : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
    (hWrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W t) : Hs d s) : Space d → ℝ) =ᵐ[volume] fun x => w (t, x))
    (hWQ : ∀ᵐ t ∂volume.restrict I,
      (parabolicEnergyInclusion d s E (W t) : Space d → ℝ)
        =ᵐ[volume] (fun x => w (t, x)))
    (hraw : ∀ᵐ t ∂volume.restrict (I),
        ∀ v : HsZero d s E,
          Integrable (energyIntegrand K t (fun x => u (t, x))
            (energyTestRep v)) volume ∧
          Integrable (energyIntegrand K₀ t (fun x => u (t, x))
            (energyTestRep v)) volume ∧
          GK t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) ∧
          G₀ t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) ∧
          Gdiff t v =
            energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) -
              energyForm K t (fun x => u (t, x)) (energyTestRep v)) :
    ((fun t => A₀.formOperator t (W t) (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)))) ∧
    ((fun t => Gdiff t (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) ∧
    Integrable (fun t => energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)))
      (volume.restrict I) ∧
    Integrable (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)))
      (volume.restrict I) ∧
    Integrable (fun t => energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))
      (volume.restrict I) ∧
    (∀ᵐ t ∂volume.restrict I,
    Integrable (energyIntegrand K₀ t (fun x => w (t, x)) (fun x => w (t, x))) volume ∧
    Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x))) volume ∧
    Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x))) volume) := by
  -- Evaluate the ONE common raw-dual event at W(t).
  have hGK : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      GK t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) := by
    filter_upwards [hraw] with t ht v
    exact (ht v).2.2.1
  have hG₀ : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      G₀ t v = energyForm K₀ t (fun x => u (t, x)) (energyTestRep v) := by
    filter_upwards [hraw] with t ht v
    exact (ht v).2.2.2.1
  have hpairK : (fun t => GK t (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => w (t, x))) := by
    have hp := kernelDual_pairing_eq_energyForm_ae I E hE.measurableSet K u GK hGK U w hUrepw
    simpa only [hfirst] using hp
  have hpair₀ : (fun t => G₀ t (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x))) := by
    have hp := kernelDual_pairing_eq_energyForm_ae I E hE.measurableSet K₀ u G₀ hG₀ U w hUrepw
    simpa only [hfirst] using hp
  have hpairDiff : (fun t => Gdiff t (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
        energyForm K t (fun x => u (t, x)) (fun x => w (t, x))) := by
    filter_upwards [hraw, hWrep] with t ht hrW
    have hrtest := (energyTestRep_spec hE.measurableSet (W t)).1.trans hrW
    exact ((ht (W t)).2.2.2.2).trans
      (congrArg₂ (fun p q : ℝ => p - q)
        (energyForm_congr_ae K₀ t EventuallyEq.rfl hrtest)
        (energyForm_congr_ae K t EventuallyEq.rfl hrtest))
  have hpairA : (fun t => A₀.formOperator t (W t) (W t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) := by
    filter_upwards [hWrep] with t ht
    exact (hA₀ t (W t) (W t)).trans (energyForm_congr_ae K₀ t ht ht)
  have hform := representedTest_formPair_eq T A₀ (parabolicEnergyInclusion d s E)
    K₀ (by intro t v z; simpa only [replacementEnergy_full_inclusion_apply] using hA₀ t v z)
      W W w w hWQ hWQ
  have hKint := (dualPair_integrable GK W).congr hpairK
  have h₀int := (dualPair_integrable G₀ W).congr hpair₀
  have hrawPairs : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K₀ t (fun x => w (t, x)) (fun x => w (t, x))) volume ∧
      Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x))) volume ∧
      Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x))) volume := by
    filter_upwards [hraw, hWrep] with t ht hrW
    have hwhs := replacementEnergy_memHs (W t : Hs d s) _ hrW
    have hrtest := (energyTestRep_spec hE.measurableSet (W t)).1.trans hrW
    have hcongr (J : Kernel d) :
        energyIntegrand J t (fun x => u (t, x)) (energyTestRep (W t)) =ᵐ[volume]
          energyIntegrand J t (fun x => u (t, x)) (fun x => w (t, x)) := by
      have hp := ae_pair_difference_product (v := fun x => u (t, x)) EventuallyEq.rfl hrtest
      filter_upwards [hp] with z hz
      exact congrArg (fun c : ℝ => c * (J t z.1 z.2).toReal) hz
    exact ⟨energyIntegrand_integrable hd hK₀ hlambda hLambda t _ _ hwhs hwhs,
      (ht (W t)).2.1.congr (hcongr K₀), (ht (W t)).1.congr (hcongr K)⟩
  exact ⟨hpairA, hpairDiff, hform.1, h₀int, hKint, hrawPairs⟩

/-- Physical weighted energy identity for the actual correction constructed by
`frozenReplacement_exists`, from exactly its natural data. All energy paths,
raw duals and testing identities are constructed inside the proof. The original
solution is not assumed to be globally Hs and the forcing need not be L².
The three physical forms keep their existing half normalization. -/
theorem frozenReplacement_weighted_energy_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (tstar : ℝ) (xstar : Space d) (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict (Ioo a b)))
    (hN : mixedLpNorm q r (Ioo a b) (Ω ∩ Metric.ball x₀ R) f < ∞) :
    let I := Ioo a b
    let E := Ω ∩ Metric.ball x₀ (R / 4)
    let K₀ := frozenKernel K tstar xstar
    ∃ (w vGood uGood : SpaceTime d → ℝ)
      (hU hw hV : ℝ → Lp ℝ 2 (volume.restrict E))
      (W : Lp (HsZero d s E) 2 (volume.restrict I))
      (U : ParabolicEnergy d s E I),
      IsWeakSolution s K₀ I E (fun z => u z - w z) 0 ∧
      IsWeakSolution s K₀ I E vGood 0 ∧
      IsWeakSolution s K I (Ω ∩ Metric.ball x₀ R) uGood f ∧
      vGood =ᵐ[volume.restrict (I ×ˢ univ)] (fun z => u z - w z) ∧
      uGood =ᵐ[volume.restrict (I ×ˢ univ)] u ∧
      (∀ t x, x ∉ E → w (t, x) = 0) ∧
      (∀ t x, x ∉ E → vGood (t, x) = u (t, x)) ∧
      (∀ t x, x ∉ E → uGood (t, x) = u (t, x)) ∧
      (∀ z, uGood z = vGood z + w z) ∧
      (∀ z, w z = uGood z - vGood z) ∧
      ContinuousOn hU (Icc a b) ∧ ContinuousOn hw (Icc a b) ∧
      ContinuousOn hV (Icc a b) ∧ (∀ t, hV t = hU t - hw t) ∧ hw a = 0 ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => w (t, x)) = hw t) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => vGood (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => vGood (t, x)) = hV t) ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => uGood (t, x)) 2 (volume.restrict E),
        hm.toLp (fun x => uGood (t, x)) = hU t) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
          (volume.restrict A)) (𝓝[>] a) (𝓝 0)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (((W : ℝ → HsZero d s E) t) : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x =>
          w (t, x))) ∧
      U.val.1 = W ∧ ParabolicEnergy.Represents U w ∧
      (hw =ᵐ[volume.restrict I] (fun t => HsZero.toL2Domain s E (((W : ℝ → HsZero d s E) t)))) ∧
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ E)) ∧
      AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖hw t‖ ^ 2) a b ∧
      (∀ᵐ t ∂volume.restrict I,
        Integrable (energyIntegrand K₀ t (fun x => w (t, x)) (fun x => w (t, x))) volume ∧
        Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x))) volume ∧
        Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x))) volume) ∧
      Integrable (fun t => energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x)))
        (volume.restrict I) ∧
      Integrable (fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)))
        (volume.restrict I) ∧
      Integrable (fun t => energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))
        (volume.restrict I) ∧
      ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
        ∀ (η : ℝ → ℝ), ContDiff ℝ 1 η →
        IntervalIntegrable (fun t => deriv η t * ((1 / 2 : ℝ) * ‖hw t‖ ^ 2)) volume c e ∧
        IntervalIntegrable (fun t => η t *
          energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) volume c e ∧
        IntervalIntegrable (fun t => η t *
          (energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
            energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) volume c e ∧
        Integrable (fun z : SpaceTime d => η z.1 * f z * w z)
          (volume.restrict (Ioo c e ×ˢ E)) ∧
        η e * ((1 / 2 : ℝ) * ‖hw e‖ ^ 2) - η c * ((1 / 2 : ℝ) * ‖hw c‖ ^ 2) +
          (∫ t in c..e, η t * energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) =
        (∫ t in c..e, deriv η t * ((1 / 2 : ℝ) * ‖hw t‖ ^ 2)) +
          (∫ z in Ioo c e ×ˢ E, η z.1 * f z * w z) +
          (∫ t in c..e, η t *
            (energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
              energyForm K t (fun x => u (t, x)) (fun x => w (t, x)))) := by
  let I := Ioo a b
  let E := Ω ∩ Metric.ball x₀ (R / 4)
  let D := Ω ∩ Metric.ball x₀ R
  let K₀ := frozenKernel K tstar xstar
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hE : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := by
    intro x hx
    refine ⟨hx.1, Metric.ball_subset_ball ?_ hx.2⟩
    linarith only [hR]
  have hK₀ : IsEllipticKernel s lambda Lambda K₀ := frozenKernel_isElliptic hK tstar xstar
  -- Use the reviewed replacement itself; do not solve a second correction problem.
  have hreplacement := frozenReplacement_exists hd hs0 hs1 hds q r hq hr hgap hab
    Ω hΩ x₀ R hR K hK hlambda hLambda tstar xstar u f hu hzero hTail2 hN
  obtain ⟨w, pw⟩ := hreplacement
  obtain ⟨vGood, pv⟩ := pw
  obtain ⟨uGood, pu⟩ := pv
  obtain ⟨hU, pU⟩ := pu
  obtain ⟨hw, phw⟩ := pU
  obtain ⟨hV, pV⟩ := phw
  obtain ⟨gInitial, pInitial⟩ := pV
  rcases pInitial with ⟨hvLiteral, hvGood, huGood, hvAE, huAE, hwzero,
    hvExterior, huExterior, huAdd, hwSub, hUcont, hwcont, hVcont, hVsub,
    hwInitial, hUrep, hVrep, hwSections, hvSections, huSections,
    hgInitial, hgInitialRep, hVInitial, hwEnergy, hvTrace, huTrace, hwTrace, hunique⟩
  -- Recover product L² from public uGood and vGood, then zero extend.
  have huGoodE := IsWeakSolution.restrict_space s K I D E uGood f huGood hE hED
  have huL2 := replacementEnergy_productL2 huGoodE
  have hvL2 := replacementEnergy_productL2 hvGood
  have hwm : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := by
    have hm := huGood.2.2.2.1.sub hvGood.2.2.2.1
    exact hm.congr (Eventually.of_forall fun z => (hwSub z).symm)
  have hwL2 : MemLp w 2 (volume.restrict (I ×ˢ E)) :=
    (huL2.sub hvL2).ae_eq (Eventually.of_forall fun z => (hwSub z).symm)
  have hlift : ∃ W : Lp (HsZero d s E) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (((W : ℝ → HsZero d s E) t) : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => w (t, x)) :=
    replacementEnergy_lift (d := d) s I E hE.measurableSet w hwm hwL2 hwzero hwEnergy
  let W : Lp (HsZero d s E) 2 (volume.restrict I) := Classical.choose hlift
  have hWrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (((W : ℝ → HsZero d s E) t) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => w (t, x)) := Classical.choose_spec hlift
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hE
  have hT : T.inclusion = HsZero.toL2DomainCLM s E := rfl
  let A₀ : MeasurableEnergyForm T :=
    kernelEnergyForm hd hs0 hs1 E hE hbE hK₀ hlambda hLambda
  have hA₀ : ∀ t (p v : HsZero d s E), A₀.formOperator t p v =
      energyForm K₀ t (Hs.toL2 s (p : Hs d s)) (Hs.toL2 s (v : Hs d s)) :=
    kernelEnergyForm_apply hd hs0 hs1 E hE hbE hK₀ hlambda hLambda
  have hwW : hw =ᵐ[volume.restrict I] (fun t => T.inclusion (W t)) := by
    filter_upwards [hWrep, ae_restrict_mem measurableSet_Ioo] with t ht hti
    have hh := replacementEnergy_section_rep E (fun x => w (t, x)) (hw t)
      (hwSections t ⟨hti.1.le, hti.2.le⟩)
    have hpath : (T.inclusion (W t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => w (t, x)) :=
      replacementEnergy_inclusion_rep E T hT (W t) _ ht
    exact Lp.ext (hh.trans hpath.symm)
  -- All three raw duals are built from original hu and its original ordinary tail.
  have hduals := publicWeak_ballCutoff_rawEnergy_difference_dual hd hs0 hs1
    a b hab Ω hΩ x₀ R hR K hK hlambda hLambda u f hu hzero hTail2
    K₀ hK₀ hlambda hLambda
  obtain ⟨GK, pK⟩ := hduals
  obtain ⟨G₀, p₀⟩ := pK
  obtain ⟨Gdiff, pdiff⟩ := p₀
  obtain ⟨hDiff, hraw⟩ := pdiff
  let g := Gdiff - A₀.timeAction (volume.restrict I) W
  have htensor := replacementEnergy_tensor hd hs0 hs1 hE hED K K₀ hK hK₀
    hlambda hLambda u f w hu hvLiteral T hT A₀ hA₀ GK G₀ Gdiff hraw W hWrep
    hU hw hV hUcont hVcont hVsub hUrep hVrep hwW
  -- Restrict the physical strict mixed forcing with no loss at infinity.
  have hfD : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) := hu.2.2.2.2.1
  have hfE : AEStronglyMeasurable f (volume.restrict (I ×ˢ E)) :=
    hfD.mono_measure (Measure.restrict_mono (prod_mono_right hED) le_rfl)
  have hNE : mixedLpNorm q r I E f < ∞ :=
    (mixedLpNorm_mono_of_aestronglyMeasurable q r Subset.rfl hED hfD).trans_lt hN
  have hweighted := mixed_derivative_weighted_energy_test_on_subinterval
    ⟨hs0, hs1⟩ hds q r hq hr hgap a b hab E hE.measurableSet hbE T hT
    f hfE hNE g (fun _ => 0) (integrable_zero _ _ _) W htensor
  obtain ⟨h, ph⟩ := hweighted
  obtain ⟨U, pU⟩ := ph
  obtain ⟨φ, pφ⟩ := pU
  rcases pφ with ⟨hfirst, hφrep, hcont, hcompat, hsource, hAC, hbalance⟩
  have heq : EqOn h hw (Icc a b) :=
    energyTrace_unique T a b hab W h hw hcont hwcont hcompat hwW
  have hWQ : ∀ᵐ t ∂volume.restrict I,
      (parabolicEnergyInclusion d s E (W t) : Space d → ℝ)
        =ᵐ[volume] (fun x => w (t, x)) := by
    simpa only [replacementEnergy_full_inclusion_apply] using hWrep
  have hUrepw : ParabolicEnergy.Represents U w :=
    replacementEnergy_represents_of_first E I U W w hfirst hwm hWQ
  have hφw : φ =ᵐ[volume.restrict (I ×ˢ univ)] w :=
    EnergyIntersection.representatives_ae_eq (parabolicEnergyInclusion d s E) hφrep hUrepw
  have hφwE : φ =ᵐ[volume.restrict (I ×ˢ E)] w :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ E)) hφw
  have hsourcew : Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ E)) :=
    hsource.congr (hφwE.mono fun z hz => congrArg (fun c : ℝ => f z * c) hz)
  have hACw : AbsolutelyContinuousOnInterval (fun t => (1 / 2 : ℝ) * ‖hw t‖ ^ 2) a b := by
    apply hAC.congr
    intro t ht
    have ht' : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
    exact congrArg (fun x : Lp ℝ 2 (volume.restrict E) => (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (heq ht')
  obtain ⟨hpairA, hpairDiff, hform, h₀int, hKint, hrawPairs⟩ :=
    replacementEnergy_raw_pairings hd hE K K₀ hK₀ hlambda hLambda u w
      T A₀ hA₀ W U hfirst hUrepw GK G₀ Gdiff hWrep hWQ hraw
  refine ⟨w, vGood, uGood, hU, hw, hV, W, U, hvLiteral, hvGood, huGood,
    hvAE, huAE, hwzero, hvExterior, huExterior, huAdd, hwSub, hUcont, hwcont,
    hVcont, hVsub, hwInitial, hwSections, hvSections, huSections, hwTrace,
    hwEnergy, hWrep, hfirst, hUrepw, hwW, hsourcew, hACw, hrawPairs,
    hform, h₀int, hKint, ?_⟩
  exact replacementEnergy_weighted_balance K K₀ u f w φ h hw heq T A₀ W Gdiff
    hφwE hpairA hpairDiff hbalance

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
