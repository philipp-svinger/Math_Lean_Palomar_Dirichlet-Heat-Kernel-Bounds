/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Scalar time regularization for affine data with only an integrated weighted tail.

The spatial sections need not belong to full-space L² or Hˢ.  The positive,
finite weight in weightedTailNorm supplies scalar time integrability a.e. in
space, which is all that the actual time convolution uses.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Convolution ENNReal

variable {d : ℕ}

/-- Reverse the order of the two Fubini sections on a restricted spacetime
product. -/
private theorem ae_spatial_sections_of_ae_spacetime_restrict
    {I : Set ℝ} {D : Set (Space d)} {p : SpaceTime d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), p z) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I, p (t, x) := by
  rw [spacetime_restrict_eq_prod I D] at h
  have hswap : ∀ᵐ z ∂((volume : Measure (Space d)).restrict D).prod
      ((volume : Measure ℝ).restrict I), p (z.2, z.1) :=
    (measurePreserving_swap
      (μ := (volume : Measure (Space d)).restrict D)
      (ν := (volume : Measure ℝ).restrict I)).quasiMeasurePreserving.ae h
  exact Measure.ae_ae_of_ae_prod hswap

/-- Integrated weighted-tail finiteness gives integrable scalar time sections
for a.e. spatial point.  The conclusion concerns the original literal
representative, by transport from its measurable representative. -/
theorem integrableOn_orderedTimeSection_of_weightedTail
    (s : ℝ) (I : Set ℝ)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      IntegrableOn (fun t => u (t, x)) I (volume : Measure ℝ) := by
  let u₀ : SpaceTime d → ℝ := hu.mk u
  have hu₀ : Measurable u₀ := hu.measurable_mk
  have huEq : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))] u₀ := hu.ae_eq_mk
  have htimeSections := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huEq
  have hTailEq :
      (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[volume.restrict I]
      (fun t => weightedTailNorm s (fun x => u₀ (t, x))) := by
    filter_upwards [htimeSections] with t ht
    have ht' : (fun x => u (t, x)) =ᵐ[volume] (fun x => u₀ (t, x)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact weightedTailNorm_congr_ae s ht'
  have hTail₀ :
      (∫⁻ t in I, weightedTailNorm s (fun x => u₀ (t, x))) < ∞ := by
    rw [← lintegral_congr_ae hTailEq]
    exact hTail
  let wt : Space d → ℝ := fun x => (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)
  let F : SpaceTime d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (|u₀ z| / wt z.2)
  have hwt : Measurable (fun z : SpaceTime d => wt z.2) := by
    dsimp [wt]
    fun_prop
  have hF : Measurable F := by
    dsimp [F]
    exact ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu₀).div hwt)
  have hTailIter :
      (∫⁻ t in I, ∫⁻ x, F (t, x)) < ∞ := by
    simpa [F, wt, weightedTailNorm] using hTail₀
  have hTailSwap :
      (∫⁻ x, ∫⁻ t in I, F (t, x)) < ∞ := by
    have hProduct :
        (∫⁻ z, F z ∂((volume : Measure ℝ).restrict I).prod
          (volume : Measure (Space d))) < ∞ := by
      rw [lintegral_prod F hF.aemeasurable]
      exact hTailIter
    rw [lintegral_prod_symm F hF.aemeasurable] at hProduct
    exact hProduct
  have hSectionWeightMeasurable :
      Measurable (fun x => ∫⁻ t in I, F (t, x)) := hF.lintegral_prod_left
  have hSectionWeightFinite := ae_lt_top hSectionWeightMeasurable hTailSwap.ne
  have hSectionRep :
      ∀ᵐ x ∂(volume : Measure (Space d)),
        (fun t => u (t, x)) =ᵐ[volume.restrict I] (fun t => u₀ (t, x)) := by
    have h := ae_spatial_sections_of_ae_spacetime_restrict
      (I := I) (D := (Set.univ : Set (Space d))) huEq
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using h
  filter_upwards [hSectionWeightFinite, hSectionRep] with x hxWeight hxRep
  have hwtPos : 0 < wt x := by
    dsimp [wt]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hweight_identity (t : ℝ) :
      ENNReal.ofReal (wt x) * F (t, x) = ENNReal.ofReal |u₀ (t, x)| := by
    dsimp only [F]
    rw [← ENNReal.ofReal_mul hwtPos.le]
    congr 1
    field_simp [ne_of_gt hwtPos]
  have hsectionAbsFinite :
      (∫⁻ t in I, ENNReal.ofReal |u₀ (t, x)|) < ∞ := by
    have hbound :
        (∫⁻ t in I, ENNReal.ofReal |u₀ (t, x)|) ≤
          ENNReal.ofReal (wt x) * (∫⁻ t in I, F (t, x)) := by
      calc
        _ ≤ ∫⁻ t in I, ENNReal.ofReal (wt x) * F (t, x) := by
          apply lintegral_mono
          intro t
          exact (hweight_identity t).symm.le
        _ = ENNReal.ofReal (wt x) * (∫⁻ t in I, F (t, x)) := by
          exact lintegral_const_mul _
            (hF.comp (measurable_id.prodMk measurable_const))
    exact hbound.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hxWeight)
  have hu₀On : IntegrableOn (fun t => u₀ (t, x)) I (volume : Measure ℝ) := by
    change Integrable (fun t => u₀ (t, x)) (volume.restrict I)
    refine ⟨(hu₀.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using hsectionAbsFinite
  exact hu₀On.congr hxRep.symm

/-- Scalar time mollification of a spacetime representative, after zero
extension from the measurable time set I. -/
def orderedTimeMollify (I : Set ℝ) (ε : ℝ) (hε : 0 < ε)
    (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  timeMollify ε hε (I.indicator (fun τ => u (τ, x))) t

/-- The literal scalar input to the time convolution is globally integrable
for a.e. spatial point. -/
theorem orderedTimeMollify_input_integrable_ae
    (s : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      Integrable (I.indicator (fun τ => u (τ, x))) volume := by
  filter_upwards
    [integrableOn_orderedTimeSection_of_weightedTail s I u hu hTail] with x hx
  exact hx.integrable_indicator hI

/-- For a.e. spatial point, the actual zero-extended scalar section is smooth
at every time. -/
theorem orderedTimeMollify_smooth_ae
    (I : Set ℝ) (hI : MeasurableSet I) (ε : ℝ) (hε : 0 < ε)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun t => orderedTimeMollify I ε hε u t x) := by
  filter_upwards
    [orderedTimeMollify_input_integrable_ae s I hI u hu hTail] with x hinput
  exact timeMollify_smooth ε hε _ hinput.locallyIntegrable

/-- The actual scalar regularization is unchanged if the spacetime input is
changed on a null set of I × ℝᵈ; the conclusion retains the literal
representatives via sectionwise a.e. transport. -/
theorem orderedTimeMollify_congr_ae
    (I : Set ℝ) (ε : ℝ) (hε : 0 < ε)
    {u v : SpaceTime d → ℝ}
    (huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))] v) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∀ t,
      orderedTimeMollify I ε hε u t x = orderedTimeMollify I ε hε v t x := by
  have hsections := ae_spatial_sections_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huv
  have hsections' : ∀ᵐ x ∂(volume : Measure (Space d)),
      ∀ᵐ τ ∂(volume : Measure ℝ).restrict I, u (τ, x) = v (τ, x) := by
    simpa only [Measure.restrict_univ] using hsections
  filter_upwards [hsections'] with x hx
  intro t
  have hindicator : I.indicator (fun τ => u (τ, x)) =ᵐ[volume]
      I.indicator (fun τ => v (τ, x)) := by
    have hImp := ae_imp_of_ae_restrict hx
    filter_upwards [hImp] with τ hτ
    by_cases hτI : τ ∈ I
    · simp [Set.indicator_of_mem hτI, hτ hτI]
    · simp [Set.indicator_of_notMem hτI]
  exact congrFun (timeMollify_congr_ae ε hε hindicator) t

/-- A nonnegative time kernel preserves nonpositivity of an integrable scalar
section after zero extension.  The assertion holds at every evaluation time. -/
theorem timeMollify_indicator_nonpos
    (I : Set ℝ) (hI : MeasurableSet I) (ε : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : IntegrableOn f I (volume : Measure ℝ))
    (hfn : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, f t ≤ 0)
    (t : ℝ) :
    timeMollify ε hε (I.indicator f) t ≤ 0 := by
  have hinput : Integrable (I.indicator f) volume := hf.integrable_indicator hI
  have hnonpos : ∀ᵐ τ ∂(volume : Measure ℝ), I.indicator f τ ≤ 0 := by
    have hImp := ae_imp_of_ae_restrict hfn
    filter_upwards [hImp] with τ hτ
    by_cases hτI : τ ∈ I
    · simp [Set.indicator_of_mem hτI, hτ hτI]
    · simp [Set.indicator_of_notMem hτI]
  have hconv : Integrable
      (fun r => timeMollifier ε hε r • (I.indicator f) (t - r)) volume :=
    (timeMollifier_compact ε hε).convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (timeMollifier_smooth ε hε).continuous
      hinput.locallyIntegrable t
  have hshift :
      (fun r => timeMollifier ε hε r • (I.indicator f) (t - r)) ≤ᵐ[volume] 0 := by
    have htrans := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hnonpos
    filter_upwards [htrans] with r hr
    change timeMollifier ε hε r * (I.indicator f) (t - r) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos (timeMollifier_nonneg ε hε r) hr
  change (∫ r, timeMollifier ε hε r • (I.indicator f) (t - r)) ≤ 0
  have hle := integral_mono_ae hconv (integrable_zero ℝ ℝ volume) hshift
  simpa using hle

/-- Exterior order is preserved for every time by the actual scalar time
regularization, on one common full-measure spatial subset of the exterior. -/
theorem orderedTimeMollify_nonpos_outside
    (s : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (D : Set (Space d))
    (ε : ℝ) (hε : 0 < ε) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞)
    (huNonpos : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, ∀ t,
      orderedTimeMollify I ε hε u t x ≤ 0 := by
  have hsections := integrableOn_orderedTimeSection_of_weightedTail s I u hu hTail
  have hsectionsD := ae_restrict_of_ae (s := Dᶜ) hsections
  have horderSections := ae_spatial_sections_of_ae_spacetime_restrict
    (I := I) (D := Dᶜ) huNonpos
  filter_upwards [hsectionsD, horderSections] with x hxInt hxOrder
  intro t
  exact timeMollify_indicator_nonpos I hI ε hε (fun τ => u (τ, x)) hxInt hxOrder t

/-- The fixed-time Gagliardo difference of the actual spatially regularized
field is the time average of the original Gagliardo difference for a.e. spatial
pair.  This is a linear averaging identity; it makes no energy-convergence or
nonlinear commutation claim. -/
theorem orderedTimeMollify_gagliardoDifference
    (s : ℝ) (I : Set ℝ) (hI : MeasurableSet I)
    (ε : ℝ) (hε : 0 < ε) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞)
    (t : ℝ) :
    ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      gagliardoDifference s
        (fun x => orderedTimeMollify I ε hε u t x) z =
      timeMollify ε hε
        (I.indicator (fun τ => gagliardoDifference s (fun x => u (τ, x)) z)) t := by
  have hsections := integrableOn_orderedTimeSection_of_weightedTail s I u hu hTail
  have hfirst : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      IntegrableOn (fun τ => u (τ, z.1)) I (volume : Measure ℝ) := by
    rw [space_pair_volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hsections
  have hsecond : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      IntegrableOn (fun τ => u (τ, z.2)) I (volume : Measure ℝ) := by
    rw [space_pair_volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hsections
  filter_upwards [hfirst, hsecond] with z hz₁ hz₂
  let f : ℝ → ℝ := I.indicator (fun τ => u (τ, z.1))
  let g : ℝ → ℝ := I.indicator (fun τ => u (τ, z.2))
  let c : ℝ := (‖z.1 - z.2‖ ^ ((d : ℝ) / 2 + s))⁻¹
  have hf : Integrable f volume := hz₁.integrable_indicator hI
  have hg : Integrable g volume := hz₂.integrable_indicator hI
  have hinput : I.indicator (fun τ => gagliardoDifference s
      (fun x => u (τ, x)) z) = fun τ => c * (f τ - g τ) := by
    funext τ
    by_cases hτ : τ ∈ I
    · simp only [Set.indicator_of_mem hτ, f, g, c, gagliardoDifference,
        div_eq_mul_inv]
      ring
    · simp [Set.indicator_of_notMem hτ, f, g]
  have hinputAE : I.indicator (fun τ => gagliardoDifference s
      (fun x => u (τ, x)) z) =ᵐ[volume] (fun τ => c * (f τ - g τ)) :=
    Filter.Eventually.of_forall (fun τ => congrFun hinput τ)
  have havg : timeMollify ε hε
      (I.indicator (fun τ => gagliardoDifference s (fun x => u (τ, x)) z)) t =
      timeMollify ε hε (fun τ => c * (f τ - g τ)) t := by
    exact congrArg (fun q : ℝ → ℝ => q t)
      (timeMollify_congr_ae ε hε hinputAE)
  let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight
    (ContinuousLinearMap.id ℝ ℝ) c
  have hmap : timeMollify ε hε (fun τ => c * (f τ - g τ)) t =
      c * timeMollify ε hε (fun τ => f τ - g τ) t := by
    simpa [L, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm] using
      timeMollify_map ε hε L (fun τ => f τ - g τ) (hf.sub hg).locallyIntegrable t
  have hsub : timeMollify ε hε (fun τ => f τ - g τ) t =
      timeMollify ε hε f t - timeMollify ε hε g t :=
    timeMollify_sub ε hε f g hf.locallyIntegrable hg.locallyIntegrable t
  have hleft : gagliardoDifference s
      (fun x => orderedTimeMollify I ε hε u t x) z =
      c * (timeMollify ε hε f t - timeMollify ε hε g t) := by
    simp only [gagliardoDifference, orderedTimeMollify, c, div_eq_mul_inv]
    ring
  calc
    gagliardoDifference s (fun x => orderedTimeMollify I ε hε u t x) z =
        c * (timeMollify ε hε f t - timeMollify ε hε g t) := hleft
    _ = timeMollify ε hε
        (I.indicator (fun τ => gagliardoDifference s (fun x => u (τ, x)) z)) t := by
      exact (havg.trans (hmap.trans (congrArg (fun r : ℝ => c * r) hsub))).symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational

