/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedExteriorDifference
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.DimensionSafeLpSource

/-! The actual zero-data auxiliary solution for the patched-kernel exterior
difference source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

private theorem mixedLpNorm_timeSup_le_product_eLpNorm_top
    {d : ℕ} (p : ℝ≥0∞) (hp : 1 ≤ p)
    (I : Set ℝ) (hI : (volume : Measure ℝ) I ≤ 1)
    (D E : Set (Space d)) (hED : E ⊆ D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ D))) :
    mixedLpNorm p ∞ I E u ≤
      eLpNorm u ∞ (volume.restrict (I ×ˢ D)) := by
  let v : SpaceTime d → ℝ := hu.aemeasurable.mk u
  have hv : Measurable v := hu.aemeasurable.measurable_mk
  have huv : u =ᵐ[volume.restrict (I ×ˢ D)] v := hu.aemeasurable.ae_eq_mk
  have hIE : I ×ˢ E ⊆ I ×ˢ D := Set.prod_mono (subset_rfl) hED
  have hμIE : volume.restrict (I ×ˢ E) ≤ volume.restrict (I ×ˢ D) :=
    Measure.restrict_mono_set _ hIE
  have huvE : u =ᵐ[volume.restrict (I ×ˢ E)] v :=
    huv.filter_mono (ae_mono hμIE)
  have hprodStrong : AEStronglyMeasurable v
      (volume.restrict (I ×ˢ D)) := hv.aestronglyMeasurable
  have hprodBound : ∀ᵐ z ∂volume.restrict (I ×ˢ D),
      ‖v z‖ₑ ≤ eLpNorm v ∞ (volume.restrict (I ×ˢ D)) := by
    rw [eLpNorm_exponent_top hprodStrong]
    exact eNorm_ae_le_eLpNormEssSup v (volume.restrict (I ×ˢ D))
  have hprodBoundE : ∀ᵐ z ∂volume.restrict (I ×ˢ E),
      ‖v z‖ₑ ≤ eLpNorm v ∞ (volume.restrict (I ×ˢ D)) :=
    hprodBound.filter_mono (ae_mono hμIE)
  have hslices := ae_slices_of_ae_spacetime_restrict hprodBoundE
  have hvSlice (t : ℝ) : AEStronglyMeasurable
      (fun x : Space d => v (t, x)) (volume.restrict E) :=
    (hv.comp (Measurable.prodMk measurable_const measurable_id)).aestronglyMeasurable
  have hspatialBound : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x : Space d => v (t, x)) ∞ (volume.restrict E) ≤
        eLpNorm v ∞ (volume.restrict (I ×ˢ D)) := by
    filter_upwards [hslices] with t ht
    rw [eLpNorm_exponent_top (hvSlice t)]
    exact eLpNormEssSup_le_of_ae_eNorm_bound ht
  have htimeStrong : AEStronglyMeasurable
      (fun t : ℝ => eLpNorm (fun x : Space d => v (t, x)) ∞
        (volume.restrict E)) (volume.restrict I) :=
    (measurable_spatial_eLpNorm ∞ E v hv).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hmixedTop : mixedLpNorm ∞ ∞ I E v ≤
      eLpNorm v ∞ (volume.restrict (I ×ˢ D)) := by
    unfold mixedLpNorm
    rw [eLpNorm_exponent_top htimeStrong]
    exact eLpNormEssSup_le_of_ae_eNorm_bound
      (hspatialBound.mono fun _ ht => by simpa only [eNorm_eq_self] using ht)
  have hIlt : (volume : Measure ℝ) I < ∞ :=
    lt_of_le_of_lt hI ENNReal.one_lt_top
  have htimeEmbedding := mixedLpNorm_time_embedding p ∞ ∞ hp le_top I hIlt
    E v hv
  have hexp : 0 ≤ 1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal := by
    have htop : (⊤ : ℝ≥0∞).toReal = 0 := ENNReal.toReal_top
    rw [htop]
    simp only [one_div, inv_zero, sub_zero]
    positivity
  have htimeFactor : (volume : Measure ℝ) I ^
      (1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal) ≤ 1 :=
    ENNReal.rpow_le_one hI hexp
  have hmixed : mixedLpNorm p ∞ I E v ≤
      eLpNorm v ∞ (volume.restrict (I ×ˢ D)) := by
    calc
      mixedLpNorm p ∞ I E v ≤
          mixedLpNorm ∞ ∞ I E v *
            (volume : Measure ℝ) I ^
              (1 / p.toReal - 1 / (⊤ : ℝ≥0∞).toReal) := htimeEmbedding
      _ ≤ mixedLpNorm ∞ ∞ I E v * 1 :=
        mul_le_mul_of_nonneg_left htimeFactor bot_le
      _ = mixedLpNorm ∞ ∞ I E v := by simp
      _ ≤ eLpNorm v ∞ (volume.restrict (I ×ˢ D)) := hmixedTop
  calc
    mixedLpNorm p ∞ I E u = mixedLpNorm p ∞ I E v :=
      mixedLpNorm_congr_ae p ∞ I E huvE
    _ ≤ eLpNorm v ∞ (volume.restrict (I ×ˢ D)) := hmixed
    _ = eLpNorm u ∞ (volume.restrict (I ×ˢ D)) :=
      (eLpNorm_congr_ae huv).symm

/-- The spacetime supremum bounds the second cutoff source on time sets of measure at most one,
uniformly in the time exponent, including infinity. -/
theorem patchedCutoff_f2_mixedLpNorm_le_productSup
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ} {K : Kernel d}
    (hs : 0 < s) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ) (hI : volume I ≤ 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ))))) :
    mixedLpNorm p ∞ I (Ω ∩ Metric.ball 0 (6 / 9 : ℝ))
        (fun z => u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
          (patchedKernel K s lambda Lambda hlambda hLambda z.1 z.2 y).toReal -
            (K z.1 z.2 y).toReal)) ≤
      ENNReal.ofReal (2 * Lambda *
        (((d : ℝ) * (volume : Measure (Space d)).real
          (Metric.ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))) *
        eLpNorm u ∞
          (volume.restrict (I ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ)))) := by
  have hED : Ω ∩ Metric.ball 0 (6 / 9 : ℝ) ⊆
      Ω ∩ Metric.ball 0 (7 / 9 : ℝ) := by
    intro x hx
    exact ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩
  have huE := hu.mono_measure
    (Measure.restrict_mono (Set.prod_mono (subset_refl I) hED) le_rfl)
  exact (patchedExteriorDifference_mixedLpNorm_le hd hs hK hlambda hLambda
    p I Ω hΩ u huE).trans
    (mul_le_mul_of_nonneg_left
      (mixedLpNorm_timeSup_le_product_eLpNorm_top p hp I hI
        (Ω ∩ Metric.ball 0 (7 / 9 : ℝ))
        (Ω ∩ Metric.ball 0 (6 / 9 : ℝ)) hED u hu) bot_le)

/-- The exterior difference of the patched and original kernels drives a zero-data weak solution
on `Ω ∩ B(0,6/9)`. The interior spacetime supremum controls the source, uniformly in the time
exponent. The solution has a continuous L² trace and finite global fractional energy. -/
theorem patchedCutoff_f2_dimensionSafe_publicSolution_exists
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (hba : b - a ≤ 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 2 ≤ p)
    {lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (hproductSup : eLpNorm u ∞
      (volume.restrict
        (Ioo a b ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ)))) < ∞) :
    let I : Set ℝ := Ioo a b
    let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
    let Kpatch : Kernel d :=
      patchedKernel K s lambda Lambda hlambda hLambda
    let F : SpaceTime d → ℝ := fun z =>
      u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
        (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
    ∃ w : SpaceTime d → ℝ,
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      IsWeakSolution s Kpatch I E w F ∧
      (∀ t x, x ∉ E → w (t, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧
      h a = 0 ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
          hm.toLp (fun x => w (t, x)) = h t) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => w (t, x)) 2
          (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      ∀ v : SpaceTime d → ℝ,
        IsWeakSolution s Kpatch I E v F →
        v =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 →
        (∀ A : Set (Space d), IsCompact A → A ⊆ E →
          Tendsto (fun t => eLpNorm
            (fun x => v (t, x) - (fun _ : Space d => (0 : ℝ)) x) 2
            (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) →
        v =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))] w := by
  classical
  dsimp only
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let D : Set (Space d) := Ω ∩ Metric.ball 0 (7 / 9 : ℝ)
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let Kpatch : Kernel d :=
    patchedKernel K s lambda Lambda hlambda hLambda
  let F : SpaceTime d → ℝ := fun z =>
    u z * (∫ y in Uᶜ,
      (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
  have hIvolume : (volume : Measure ℝ) I ≤ 1 := by
    dsimp [I]
    rw [Real.volume_Ioo]
    calc
      ENNReal.ofReal (b - a) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal hba
      _ = 1 := ENNReal.ofReal_one
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hΩ.inter Metric.isOpen_ball
  have hEbounded : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := by
    intro x hx
    exact ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩
  have hglobalMeas : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) :=
    hsol.2.2.2.1
  have hID : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hglobalMeas.mono_measure (Measure.restrict_mono_set _
      (Set.prod_mono (subset_rfl) (subset_univ D)))
  have hIE : AEStronglyMeasurable u (volume.restrict (I ×ˢ E)) :=
    hID.mono_measure (Measure.restrict_mono_set _
      (Set.prod_mono (subset_rfl) hED))
  have hKpatch : IsEllipticKernel s lambda Lambda Kpatch := by
    dsimp [Kpatch]
    exact patchedKernel_isElliptic hs0 hlambda hLambda hK
  have hKpatchMeas : Measurable
      (fun z : ℝ × Space d × Space d =>
        (Kpatch z.1 z.2.1 z.2.2).toReal) := by
    have h := patchedKernel_measurable hlambda hLambda hK
    exact ENNReal.measurable_toReal.comp (by simpa only [Kpatch] using h)
  have hKMeas : Measurable
      (fun z : ℝ × Space d × Space d =>
        (K z.1 z.2.1 z.2.2).toReal) :=
    ENNReal.measurable_toReal.comp hK.1
  let g : SpaceTime d × Space d → ℝ := fun q =>
    if q.1.2 ∈ Metric.ball 0 (6 / 9 : ℝ) then
      (Kpatch q.1.1 q.1.2 q.2).toReal - (K q.1.1 q.1.2 q.2).toReal
    else 0
  let J : SpaceTime d → ℝ := fun z => ∫ y in Uᶜ, g (z, y)
  let wrep : SpaceTime d → ℝ := hIE.aemeasurable.mk u
  have hwrep : Measurable wrep := hIE.aemeasurable.measurable_mk
  have hcoord : Measurable (fun q : SpaceTime d × Space d =>
      ((q.1.1, (q.1.2, q.2)) : ℝ × Space d × Space d)) :=
    measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd)
  have hg : Measurable g := by
    dsimp [g]
    have hpatch := hKpatchMeas.comp hcoord
    have hkernel := hKMeas.comp hcoord
    have hset : MeasurableSet
        {q : SpaceTime d × Space d | q.1.2 ∈
          Metric.ball 0 (6 / 9 : ℝ)} :=
      Metric.isOpen_ball.measurableSet.preimage measurable_fst.snd
    exact Measurable.ite hset (hpatch.sub hkernel) measurable_const
  have hJmeas : Measurable J := by
    dsimp [J, U]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Space d)).restrict
        (Metric.ball 0 (7 / 9 : ℝ))ᶜ)).measurable
  have hJ_eq (z : SpaceTime d)
      (hz : z.2 ∈ Metric.ball 0 (6 / 9 : ℝ)) :
      J z = ∫ y in Uᶜ,
        (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal := by
    simp only [J, g, ite_eq_left hz]
  have hFmeasRep : Measurable (fun z => wrep z * J z) :=
    hwrep.mul hJmeas
  have hF_eq_rep : F =ᵐ[volume.restrict (I ×ˢ E)]
      (fun z => wrep z * J z) := by
    filter_upwards [hIE.aemeasurable.ae_eq_mk,
      ae_restrict_mem (measurableSet_Ioo.prod hEopen.measurableSet)]
      with z huz hz
    have hx : z.2 ∈ Metric.ball 0 (6 / 9 : ℝ) := inter_subset_right hz.2
    change u z *
        (∫ y in Uᶜ,
          (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal) =
      wrep z * J z
    rw [huz, ← hJ_eq z hx]
  have hFstrong : AEStronglyMeasurable F
      (volume.restrict (I ×ˢ E)) :=
    (hFmeasRep.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr
      hF_eq_rep.symm
  have hsourceBound : mixedLpNorm p ∞ I E F ≤
      ENNReal.ofReal
        (2 * Lambda *
          (((d : ℝ) * (volume : Measure (Space d)).real
              (Metric.ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))) *
        eLpNorm u ∞ (volume.restrict (I ×ˢ D)) := by
    simpa only [E, F, U, Kpatch, D] using
      patchedCutoff_f2_mixedLpNorm_le_productSup hd hs0 hK hlambda hLambda
        p (le_trans (by norm_num) hp) I hIvolume Ω hΩ u hID
  have hsourceFinite : mixedLpNorm p ∞ I E F < ∞ :=
    lt_of_le_of_lt hsourceBound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hproductSup)
  have hz : MemLp (fun _ : Space d => (0 : ℝ)) 2 (volume.restrict E) :=
    MemLp.zero
  have hsolution := finiteLpTimeSup_publicSolution_exists
    hd hs0 hs1 hab E hEopen hEbounded hKpatch hlambda hLambda hp F
    hFstrong hsourceFinite (fun _ : Space d => (0 : ℝ)) hz
  obtain ⟨w, h, hw, hwzero, hh, hinit, hsections, _, htrace, henergy⟩ :=
    hsolution
  have hzLp : hz.toLp (fun _ : Space d => (0 : ℝ)) = 0 := hz.toLp_zero
  have hinit0 : h a = 0 := hinit.trans hzLp
  have htraceZero : ∀ A : Set (Space d), A ⊆ E →
      Tendsto (fun t => eLpNorm (fun x => w (t, x)) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A hAE
    simpa only [sub_zero] using htrace A hAE
  have hwzeroAE : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod hEopen.measurableSet.compl)] with z hz'
    exact hwzero z.1 z.2 hz'.2
  have hwInitial : ∀ A : Set (Space d), IsCompact A → A ⊆ E →
      Tendsto (fun t => eLpNorm
        (fun x => w (t, x) - (fun _ : Space d => (0 : ℝ)) x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A _ hAE
    simpa only [sub_zero] using htraceZero A hAE
  refine ⟨w, h, hw, hwzero, hh, hinit0, hsections, htraceZero, henergy, ?_⟩
  intro v hv hvzero hvinitial
  exact finiteLpTimeSup_publicSolution_unique hd hs0 hs1 hab
    hKpatch hlambda hLambda (fun _ : Space d => (0 : ℝ)) hz
    hw hwzeroAE hwInitial hv hvzero hvinitial

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
