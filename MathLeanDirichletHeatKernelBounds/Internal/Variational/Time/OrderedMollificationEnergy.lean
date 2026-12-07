/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedMollificationConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositiveMollificationTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarMollificationBochner
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BoundedEnergyPath

/-! Assemble the ordered positive-part averages into actual uniformly bounded
parabolic-energy representatives from physical spacetime data and a genuine
continuous interior pivot trace. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem orderedEnergy_time_product_restrict {X : Type*} [MeasurableSpace X]
    (I : Set ℝ) (ν : Measure X) [SFinite ν] :
    (volume.prod ν).restrict (I ×ˢ (Set.univ : Set X)) =
      (volume.restrict I).prod ν := by
  rw [← Measure.prod_restrict]
  simp

private theorem orderedEnergy_time_zeroExtend_aestronglyMeasurable
    {X : Type*} [MeasurableSpace X] (I : Set ℝ) (hI : MeasurableSet I)
    (ν : Measure X) [SFinite ν] {v : ℝ × X → ℝ}
    (hv : AEStronglyMeasurable v ((volume.restrict I).prod ν)) :
    AEStronglyMeasurable ((I ×ˢ (Set.univ : Set X)).indicator v)
      (volume.prod ν) := by
  rw [aestronglyMeasurable_indicator_iff (hI.prod MeasurableSet.univ)]
  rw [orderedEnergy_time_product_restrict]
  exact hv

private theorem orderedEnergy_time_zeroExtend_memLp
    {X : Type*} [MeasurableSpace X] (I : Set ℝ) (hI : MeasurableSet I)
    (ν : Measure X) [SFinite ν] {v : ℝ × X → ℝ}
    (hv : MemLp v 2 ((volume.restrict I).prod ν)) :
    MemLp ((I ×ˢ (Set.univ : Set X)).indicator v) 2 (volume.prod ν) := by
  rw [memLp_indicator_iff_restrict (hI.prod MeasurableSet.univ).nullMeasurableSet]
  rw [orderedEnergy_time_product_restrict]
  exact hv

private theorem orderedEnergy_bounded_of_tendsto {E : Type*}
    [NormedAddCommGroup E] (P : ℕ → E) (P₀ : E)
    (hP : Tendsto P atTop (𝓝 P₀)) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ n, ‖P n‖ ≤ C) ∧ ‖P₀‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := (Metric.isBounded_range_of_tendsto P hP).exists_pos_norm_le
  refine ⟨max C ‖P₀‖, (norm_nonneg P₀).trans (le_max_right _ _), ?_,
    le_max_right _ _⟩
  intro n
  exact (hC (P n) ⟨n, rfl⟩).trans (le_max_left _ _)

/-- The actual positive part of the Bochner time average of a continuous
interior L² trace, with zero extension at the interval endpoints. -/
def positivePartTraceAverage {d : ℕ} (a b : ℝ) (D : Set (Space d))
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (n : ℕ) (t : ℝ) :
    Lp ℝ 2 (volume.restrict D) :=
  positivePartL2 (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
    ((Ioo a b).indicator h) t)

/-- Positive Bochner averages of a continuous L² trace converge uniformly on
every closed interval strictly inside the original time interval. -/
theorem positivePartTraceAverage_tendstoUniformlyOn {d : ℕ} {a b c e : ℝ}
    (hac : a < c) (heb : e < b) (D : Set (Space d))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hh : ContinuousOn h (Icc a b)) :
    TendstoUniformlyOn (fun n t => positivePartTraceAverage a b D h n t)
      (fun t => positivePartL2 (h t)) atTop (Icc c e) := by
  simpa only [positivePartTraceAverage] using
    positivePart_timeMollify_indicator_tendstoUniformlyOn hac heb hh
      (Filter.EventuallyEq.rfl)

private theorem orderedEnergy_scalar_mollify_eq {d : ℕ} (I : Set ℝ)
    (u : SpaceTime d → ℝ) (n : ℕ) :
    scalarTimeMollifyProduct n ((I ×ˢ (univ : Set (Space d))).indicator u) =
      (fun z : SpaceTime d => orderedTimeMollify I (timeMollifyRadius n)
        (timeMollifyRadius_pos n) u z.1 z.2) := by
  let vD : SpaceTime d → ℝ := (I ×ˢ (univ : Set (Space d))).indicator u
  have hscalarSection (x : Space d) :
      (fun τ : ℝ => vD (τ, x)) = I.indicator (fun τ => u (τ, x)) := by
    funext τ
    by_cases hτ : τ ∈ I <;> simp [vD, hτ]
  funext z
  change timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (fun τ => vD (τ, z.2)) z.1 =
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (I.indicator (fun τ => u (τ, z.2))) z.1
  rw [hscalarSection z.2]

private theorem orderedEnergy_trace_average_rep {d : ℕ} {a b : ℝ}
    (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (hL2 : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x)) (n : ℕ) (t : ℝ) :
    (positivePartTraceAverage a b D h n t : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => positivePart (orderedTimeMollify (Ioo a b)
        (timeMollifyRadius n) (timeMollifyRadius_pos n) u t x)) := by
  classical
  let I : Set ℝ := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  let νD : Measure (Space d) := volume.restrict D
  have : SFinite νD := inferInstance
  have : SecondCountableTopology (Lp ℝ 2 νD) := inferInstance
  have hμD :
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) = μ.prod νD := by
    dsimp [μ, νD]
    exact spacetime_restrict_eq_prod I D
  have hInteriorL2 : MemLp u 2 (μ.prod νD) := by
    rw [← hμD]
    exact hL2
  let vD : SpaceTime d → ℝ := (I ×ˢ (Set.univ : Set (Space d))).indicator u
  have hvD : MemLp vD 2 (volume.prod νD) := by
    change MemLp ((I ×ˢ (Set.univ : Set (Space d))).indicator u) 2
      (volume.prod νD)
    exact orderedEnergy_time_zeroExtend_memLp I measurableSet_Ioo νD hInteriorL2
  have hraw := exists_l2SlicePath_with_timeMollify νD vD hvD
  let Uraw : Lp (Lp ℝ 2 νD) 2 volume := Classical.choose hraw
  have hUsections : ∀ᵐ τ ∂(volume : Measure ℝ),
      (Uraw τ : Space d → ℝ) =ᵐ[νD] (fun x => vD (τ, x)) :=
    (Classical.choose_spec hraw).1
  have hUmollify : ∀ n t,
      ((timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (Uraw : ℝ → Lp ℝ 2 νD) t : Lp ℝ 2 νD) : Space d → ℝ) =ᵐ[νD]
        (fun x => scalarTimeMollifyProduct n vD (t, x)) :=
    (Classical.choose_spec hraw).2
  have htraceGlobal : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ I →
      (h t : Space d → ℝ) =ᵐ[νD] (fun x => u (t, x)) :=
    (ae_restrict_iff' measurableSet_Ioo).mp htrace
  have hUrawTrace : Uraw =ᵐ[volume] (I.indicator h) := by
    filter_upwards [hUsections, htraceGlobal] with t hUsection htr
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht]
      apply Lp.ext
      filter_upwards [hUsection, htr ht] with x hu hh
      have hux : (Uraw t : Space d → ℝ) x = u (t, x) := by
        simpa [vD, ht] using hu
      exact hux.trans hh.symm
    · rw [Set.indicator_of_notMem ht]
      apply Lp.ext
      filter_upwards [hUsection, (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := νD))]
        with x hu hz
      have hux : (Uraw t : Space d → ℝ) x = 0 := by
        simpa [vD, ht] using hu
      exact hux.trans hz.symm
  have hAverageFromTrace (n : ℕ) (t : ℝ) :
      ((timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (I.indicator h) t : Lp ℝ 2 νD) : Space d → ℝ) =ᵐ[νD]
          (fun x => scalarTimeMollifyProduct n vD (t, x)) := by
    have htime := timeMollify_congr_ae (timeMollifyRadius n)
      (timeMollifyRadius_pos n) hUrawTrace
    have htimeAt :
        timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (I.indicator h) t =
        timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (Uraw : ℝ → Lp ℝ 2 νD) t :=
      (congrFun htime t).symm
    have htimeCoeff :
        ((timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (I.indicator h) t : Lp ℝ 2 νD) : Space d → ℝ) =
        ((timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (Uraw : ℝ → Lp ℝ 2 νD) t : Lp ℝ 2 νD) : Space d → ℝ) :=
      congrArg (fun q : Lp ℝ 2 νD => (q : Space d → ℝ)) htimeAt
    filter_upwards [hUmollify n t] with x hx
    exact congrFun htimeCoeff x |>.trans hx
  change (positivePartL2 (timeMollify (timeMollifyRadius n)
    (timeMollifyRadius_pos n) (I.indicator h) t) : Space d → ℝ) =ᵐ[νD] _
  have hpos := positivePartL2_ae
    (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (I.indicator h) t)
  filter_upwards [hpos, hAverageFromTrace n t] with x hp havg
  calc
    (positivePartL2 (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (I.indicator h) t) : Space d → ℝ) x =
        max ((timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (I.indicator h) t) x) 0 := hp
    _ = max (scalarTimeMollifyProduct n vD (t, x)) 0 := by rw [havg]
    _ = positivePart (orderedTimeMollify I (timeMollifyRadius n)
        (timeMollifyRadius_pos n) u t x) := by
      simpa only [positivePart] using
        congrArg (fun y : ℝ => max y 0) (congrFun (orderedEnergy_scalar_mollify_eq I u n) (t, x))

private theorem orderedEnergy_positive_mollify_aestronglyMeasurable {d : ℕ} (I : Set ℝ)
    (hI : MeasurableSet I) (n : ℕ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) :
    AEStronglyMeasurable
      (fun z : SpaceTime d => positivePart (orderedTimeMollify I
        (timeMollifyRadius n) (timeMollifyRadius_pos n) u z.1 z.2))
      (volume.restrict (I ×ˢ univ)) := by
  let μ : Measure ℝ := volume.restrict I
  have hμuniv :
      (volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d))) = μ.prod volume := by
    dsimp [μ]
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  have huProd : AEStronglyMeasurable u (μ.prod (volume : Measure (Space d))) := by
    rw [← hμuniv]
    exact hu
  have hvFull : AEStronglyMeasurable
      ((I ×ˢ (Set.univ : Set (Space d))).indicator u)
      (volume.prod (volume : Measure (Space d))) :=
    orderedEnergy_time_zeroExtend_aestronglyMeasurable I hI volume huProd
  have hleFull : μ.prod (volume : Measure (Space d)) ≤
      volume.prod (volume : Measure (Space d)) := by
    change (volume.restrict I).prod volume ≤ volume.prod volume
    rw [← orderedEnergy_time_product_restrict I volume]
    exact Measure.restrict_le_self
  have havg := scalarTimeMollifyProduct_aestronglyMeasurable
    (volume : Measure (Space d)) n
    ((I ×ˢ (Set.univ : Set (Space d))).indicator u) hvFull
  have hcomp : AEStronglyMeasurable
      (fun z : SpaceTime d => positivePart
        (scalarTimeMollifyProduct n
          ((I ×ˢ (Set.univ : Set (Space d))).indicator u) z))
      (volume.prod (volume : Measure (Space d))) := by
    simpa only [Function.comp_def] using
      positivePart_lipschitz.continuous.comp_aestronglyMeasurable havg
  have hcompOrdered := hcomp.congr <| Filter.Eventually.of_forall fun z =>
    congrArg positivePart (congrFun (orderedEnergy_scalar_mollify_eq I u n) z)
  rw [hμuniv]
  exact hcompOrdered.mono_measure hleFull

private theorem orderedEnergy_represents_of_first_eq {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} (U : ParabolicEnergy d s D I)
    (P : Lp (HsZero d s D) 2 (volume.restrict I)) (hFirst : U.val.1 = P)
    (w : SpaceTime d → ℝ) (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((P t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        fun x => w (t, x)) : ParabolicEnergy.Represents U w := by
  refine ⟨hw, ?_⟩
  filter_upwards [hrep] with t ht
  rw [hFirst]
  simpa only [parabolicEnergyInclusion, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply, Hs.toL2CLM_apply] using ht

/-- The literal ordered positive-part averages admit actual parabolic-energy
representatives with a uniform bound on the full intersection norm. The first
components converge strongly in `L²(I; Hˢ₀)`. The supplied continuous trace is
used for the pivot bound; the energy paths themselves are constructed from
the original physical spacetime data. -/
theorem orderedTimeMollify_positivePart_parabolicEnergy {d : ℕ}
    (s a b : ℝ) (hab : a < b) (D : Set (Space d)) (hD : MeasurableSet D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hEnergy : (∫⁻ t in Ioo a b,
      fractionalEnergy s D univ (fun x => u (t, x))) < ∞)
    (hTail : (∫⁻ t in Ioo a b,
      weightedTailNorm s (fun x => u (t, x))) < ∞)
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ U : ℕ → ParabolicEnergy d s D (Ioo a b),
    ∃ U₀ : ParabolicEnergy d s D (Ioo a b),
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ n, ParabolicEnergy.Represents (U n)
        (fun z => positivePart (orderedTimeMollify (Ioo a b)
          (timeMollifyRadius n) (timeMollifyRadius_pos n) u z.1 z.2))) ∧
      ParabolicEnergy.Represents U₀ (fun z => positivePart (u z)) ∧
      (∀ n, ‖U n‖ ≤ M) ∧ ‖U₀‖ ≤ M ∧
      (∀ n, ∀ᵐ t ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D ((U n).val.1 t) =
          positivePartTraceAverage a b D h n t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        HsZero.toL2Domain s D (U₀.val.1 t) = positivePartL2 (h t)) ∧
      (∀ n t,
        (positivePartTraceAverage a b D h n t : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => positivePart (orderedTimeMollify (Ioo a b)
            (timeMollifyRadius n) (timeMollifyRadius_pos n) u t x))) ∧
      (∀ n t, ‖positivePartTraceAverage a b D h n t‖ ≤ M) ∧
      Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1) := by
  classical
  let I : Set ℝ := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  let νD : Measure (Space d) := volume.restrict D
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hTraceAverageRep := orderedEnergy_trace_average_rep D u hL2 h htrace
  let hnorm : ℝ → ℝ := fun t => ‖h t‖
  have hnormContinuous : ContinuousOn hnorm (Icc a b) := hcont.norm
  have hmaxExists :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hnormContinuous
  let tmax : ℝ := Classical.choose hmaxExists
  have hmax : IsMaxOn hnorm (Icc a b) tmax :=
    (Classical.choose_spec hmaxExists).2
  let H : ℝ := ‖h tmax‖
  have hH : 0 ≤ H := norm_nonneg _
  have htraceBound : ∀ᵐ t ∂μ, ‖h t‖ ≤ H := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hmax (Ioo_subset_Icc_self ht)
  have htraceMeas : AEStronglyMeasurable h μ :=
    hcont.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hTraceAverageBound (n : ℕ) (t : ℝ) :
      ‖positivePartTraceAverage a b D h n t‖ ≤ H := by
    exact positivePart_timeMollify_indicator_norm_le I measurableSet_Ioo h
      htraceMeas H hH htraceBound (timeMollifyRadius n)
      (timeMollifyRadius_pos n) t
  obtain ⟨P, P₀, hPn, hP₀, hPconv⟩ :=
    orderedTimeMollify_positivePart_spacetime s I measurableSet_Ioo D hD u hu
      hL2 hEnergy hTail hExterior
  have hPdomain (n : ℕ) : ∀ᵐ t ∂μ,
      HsZero.toL2Domain s D (P n t) = positivePartTraceAverage a b D h n t := by
    filter_upwards [hPn n] with t hPt
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ D
        (Hs.toL2 s ((P n t : HsZero d s D) : Hs d s)),
      hPt.filter_mono (ae_mono Measure.restrict_le_self), hTraceAverageRep n t]
      with x hrestrict hfull havg
    exact hrestrict |>.trans ((hfull).trans (havg).symm)
  have hP₀domain : ∀ᵐ t ∂μ,
      HsZero.toL2Domain s D (P₀ t) = positivePartL2 (h t) := by
    filter_upwards [hP₀, htrace] with t hPt htr
    apply Lp.ext
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ D
        (Hs.toL2 s ((P₀ t : HsZero d s D) : Hs d s)),
      hPt.filter_mono (ae_mono Measure.restrict_le_self), htr,
      positivePartL2_ae (h t)] with x hrestrict hfull htraceX hpos
    calc
      HsZero.toL2Domain s D (P₀ t) x =
          (Hs.toL2 s ((P₀ t : HsZero d s D) : Hs d s) : Space d → ℝ) x :=
        hrestrict
      _ = positivePart (u (t, x)) := hfull
      _ = max (h t x) 0 := by
        simpa only [positivePart] using
          congrArg (fun y : ℝ => max y 0) (htraceX).symm
      _ = positivePartL2 (h t) x := (hpos).symm
  have hPbound (n : ℕ) : ∀ᵐ t ∂μ,
      ‖HsZero.toL2Domain s D (P n t)‖ ≤ H := by
    filter_upwards [hPdomain n] with t ht
    rw [ht]
    exact hTraceAverageBound n t
  have hP₀bound : ∀ᵐ t ∂μ,
      ‖HsZero.toL2Domain s D (P₀ t)‖ ≤ H := by
    filter_upwards [hP₀domain, htraceBound] with t ht hht
    rw [ht]
    exact (positivePartL2_norm_le (h t)).trans hht
  have hbounded := orderedEnergy_bounded_of_tendsto P P₀ hPconv
  let C : ℝ := Classical.choose hbounded
  have hC : 0 ≤ C := (Classical.choose_spec hbounded).1
  have hPnorm : ∀ n, ‖P n‖ ≤ C := (Classical.choose_spec hbounded).2.1
  have hP₀norm : ‖P₀‖ ≤ C := (Classical.choose_spec hbounded).2.2
  have hExists (n : ℕ) :
      ∃ W : ParabolicEnergy d s D I,
        W.val.1 = P n ∧ ‖W‖ ≤ max ‖P n‖ H :=
    parabolicEnergy_exists_of_ae_domain_bound s D hD I (P n) H hH (hPbound n)
  have hExists₀ :
      ∃ W : ParabolicEnergy d s D I,
        W.val.1 = P₀ ∧ ‖W‖ ≤ max ‖P₀‖ H :=
    parabolicEnergy_exists_of_ae_domain_bound s D hD I P₀ H hH hP₀bound
  let U : ℕ → ParabolicEnergy d s D I := fun n => Classical.choose (hExists n)
  let U₀ : ParabolicEnergy d s D I := Classical.choose hExists₀
  have hUfirst (n : ℕ) : (U n).val.1 = P n :=
    (Classical.choose_spec (hExists n)).1
  have hUnorm (n : ℕ) : ‖U n‖ ≤ max ‖P n‖ H :=
    (Classical.choose_spec (hExists n)).2
  have hU₀first : U₀.val.1 = P₀ := (Classical.choose_spec hExists₀).1
  have hU₀norm : ‖U₀‖ ≤ max ‖P₀‖ H := (Classical.choose_spec hExists₀).2
  let M : ℝ := max C H
  have hM : 0 ≤ M := le_trans hC (le_max_left C H)
  have hUnormM (n : ℕ) : ‖U n‖ ≤ M := by
    exact (hUnorm n).trans (max_le_max (hPnorm n) le_rfl)
  have hU₀normM : ‖U₀‖ ≤ M :=
    hU₀norm.trans (max_le_max hP₀norm le_rfl)
  have hPositiveRepMeas (n : ℕ) :=
    orderedEnergy_positive_mollify_aestronglyMeasurable I measurableSet_Ioo n u hu
  have hPositive₀RepMeas :
      AEStronglyMeasurable (fun z : SpaceTime d => positivePart (u z))
        ((volume : Measure (SpaceTime d)).restrict
          (I ×ˢ (Set.univ : Set (Space d)))) := by
    simpa only [Function.comp_def] using
      positivePart_lipschitz.continuous.comp_aestronglyMeasurable hu
  have hRepU (n : ℕ) := orderedEnergy_represents_of_first_eq (U n) (P n) (hUfirst n)
    _ (hPositiveRepMeas n) (hPn n)
  have hRepU₀ := orderedEnergy_represents_of_first_eq U₀ P₀ hU₀first _ hPositive₀RepMeas hP₀
  have hUdomain (n : ℕ) : ∀ᵐ t ∂μ,
      HsZero.toL2Domain s D ((U n).val.1 t) =
        positivePartTraceAverage a b D h n t := by
    filter_upwards [hPdomain n] with t ht
    exact (congrArg (fun q : Lp (HsZero d s D) 2 μ =>
      HsZero.toL2Domain s D (q t)) (hUfirst n)).trans ht
  have hU₀domain : ∀ᵐ t ∂μ,
      HsZero.toL2Domain s D (U₀.val.1 t) = positivePartL2 (h t) := by
    filter_upwards [hP₀domain] with t ht
    exact (congrArg (fun q : Lp (HsZero d s D) 2 μ =>
      HsZero.toL2Domain s D (q t)) hU₀first).trans ht
  have hfirstConv : Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1) := by
    have hfirstEq : (fun n => (U n).val.1) = P := funext hUfirst
    have heq : Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1) =
        Tendsto P atTop (𝓝 P₀) :=
      congrArg₂ (fun (q : ℕ → Lp (HsZero d s D) 2 μ)
        (r : Lp (HsZero d s D) 2 μ) => Tendsto q atTop (𝓝 r)) hfirstEq hU₀first
    exact heq.mpr hPconv
  refine ⟨U, U₀, M, hM, hRepU, hRepU₀, hUnormM, hU₀normM,
    hUdomain, hU₀domain, hTraceAverageRep, ?_, hfirstConv⟩
  intro n t
  exact (hTraceAverageBound n t).trans (le_max_right C H)

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
