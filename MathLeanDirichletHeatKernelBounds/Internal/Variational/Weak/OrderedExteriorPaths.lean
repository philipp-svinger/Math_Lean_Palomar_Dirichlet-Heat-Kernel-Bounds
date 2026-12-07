/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExterior

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections

/-! Actual L²-in-time zero-exterior paths for positive parts of ordered
spacetime data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem memLp_restrict_of_localZero
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (D N : Set α) (hD : MeasurableSet D) (v : α → ℝ)
    (hv : MemLp v 2 (μ.restrict D))
    (hz : v =ᵐ[μ.restrict (N \ D)] 0) :
    MemLp v 2 (μ.restrict N) := by
  have hrestrict : (μ.restrict N).restrict Dᶜ = μ.restrict (N \ D) := by
    rw [Measure.restrict_restrict hD.compl]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
    exact and_comm
  have hz' : v =ᵐ[(μ.restrict N).restrict Dᶜ] 0 := by
    rwa [hrestrict]
  have heq : v =ᵐ[μ.restrict N] D.indicator v :=
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero hD hz').symm
  have hi : MemLp (D.indicator v) 2 (μ.restrict N) :=
    (memLp_indicator_iff_restrict hD.nullMeasurableSet).mpr
      (hv.mono_measure (Measure.restrict_mono le_rfl Measure.restrict_le_self))
  exact hi.ae_eq heq.symm

private theorem restrict_spatial_set {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict (univ ×ˢ D) =
      volume.restrict (I ×ˢ D) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD)]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and]
  exact and_comm

private theorem memLocalEnergy_ae_of_product_L2_and_interaction
    {d : ℕ} (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞) :
    ∀ᵐ t ∂volume.restrict I,
      MemLocalEnergy s D univ (fun x => u (t, x)) := by
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[volume.restrict (I ×ˢ univ)] V := hu.ae_eq_mk
  have hsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ D)) := hL2.ae_eq
    (heq.filter_mono (ae_mono (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)))
  have hL2sec : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => V (t, x)) 2 (volume.restrict D) := by
    have hi := hVL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht
  have hEm : Measurable (fun t : ℝ =>
      fractionalEnergy s D univ (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hm.lintegral_prod_right
  have hEEq : (fun t => fractionalEnergy s D univ
      (fun x => V (t, x))) =ᵐ[volume.restrict I]
      (fun t => fractionalEnergy s D univ (fun x => u (t, x))) := by
    filter_upwards [hsec] with t ht
    exact fractionalEnergy_congr_ae s D univ ht.symm
  have hVE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => V (t, x))) < ∞ := by
    rw [lintegral_congr_ae hEEq]
    exact hE
  have hVsection (t : ℝ) : Measurable (fun x : Space d => V (t, x)) :=
    hV.comp (measurable_const.prodMk measurable_id)
  filter_upwards [hsec, hL2sec, ae_lt_top hEm hVE.ne] with t ht hLt hEt
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using
      ((hVsection t).aestronglyMeasurable.congr ht.symm).aemeasurable
  · exact hLt.ae_eq (ae_restrict_of_ae ht.symm)
  · rw [fractionalEnergy_congr_ae s D univ ht]
    exact hEt

private theorem time_fractionalEnergy_measurable
    {d : ℕ} (s : ℝ) (D U : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    Measurable (fun t : ℝ => fractionalEnergy s D U (fun x => u (t, x))) := by
  unfold fractionalEnergy
  have hm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal ((u (z.1, z.2.1) - u (z.1, z.2.2)) ^ 2 /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  exact hm.lintegral_prod_right

/-- Ordered spacetime data with only interior product L² and integrated
interaction energies generate the actual comparison-test path in
L²(I; Hˢ₀(D)). The full energy bound is integrated in time; neither the
untruncated difference nor either input is assumed to belong to global Hˢ. -/
theorem orderedExterior_positivePart_energyPath
    {d : ℕ} (s : ℝ) (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (u v : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (hLu : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hLv : MemLp v 2 (volume.restrict (I ×ˢ D)))
    (hEu : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞)
    (hEv : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => v (t, x))) < ∞)
    (horder : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => positivePart (u (t, x) - v (t, x)))) ≤
        2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) +
          2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => v (t, x))) ∧
      ∃ path : Lp (HsZero d s D) 2 (volume.restrict I),
        ∀ᵐ t ∂volume.restrict I,
          (Hs.toL2 s (path t : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => positivePart (u (t, x) - v (t, x))) := by
  classical
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let U : SpaceTime d → ℝ := hu.mk u
  let V : SpaceTime d → ℝ := hv.mk v
  let P : SpaceTime d → ℝ := fun z => positivePart (U z - V z)
  have hU : Measurable U := hu.measurable_mk
  have hV : Measurable V := hv.measurable_mk
  have hP : Measurable P := by
    exact positivePart_lipschitz.continuous.measurable.comp (hU.sub hV)
  have hUeq : u =ᵐ[volume.restrict (I ×ˢ univ)] U := hu.ae_eq_mk
  have hVeq : v =ᵐ[volume.restrict (I ×ˢ univ)] V := hv.ae_eq_mk
  have hle (E : Set (Space d)) : volume.restrict (I ×ˢ E) ≤ μ :=
    Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl
  have hUL2 : MemLp U 2 (volume.restrict (I ×ˢ D)) :=
    hLu.ae_eq (hUeq.filter_mono (ae_mono (hle D)))
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ D)) :=
    hLv.ae_eq (hVeq.filter_mono (ae_mono (hle D)))
  have hPinterior : MemLp P 2 (volume.restrict (I ×ˢ D)) := by
    exact positivePart_lipschitz.comp_memLp (by simp [positivePart])
      (hUL2.sub hVL2)
  have hUsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hUeq
  have hVsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => v (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hVeq
  have hUEeq : (fun t => fractionalEnergy s D univ
      (fun x => U (t, x))) =ᵐ[volume.restrict I]
      (fun t => fractionalEnergy s D univ (fun x => u (t, x))) := by
    filter_upwards [hUsec] with t ht
    exact fractionalEnergy_congr_ae s D univ ht.symm
  have hVEeq : (fun t => fractionalEnergy s D univ
      (fun x => V (t, x))) =ᵐ[volume.restrict I]
      (fun t => fractionalEnergy s D univ (fun x => v (t, x))) := by
    filter_upwards [hVsec] with t ht
    exact fractionalEnergy_congr_ae s D univ ht.symm
  have hUEint : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => U (t, x))) < ∞ := by
    rw [lintegral_congr_ae hUEeq]
    exact hEu
  have hVEint : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => V (t, x))) < ∞ := by
    rw [lintegral_congr_ae hVEeq]
    exact hEv
  have hULocal := memLocalEnergy_ae_of_product_L2_and_interaction s I D U
    (hU.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    hUL2 hUEint
  have hVLocal := memLocalEnergy_ae_of_product_L2_and_interaction s I D V
    (hV.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    hVL2 hVEint
  have hleExterior : volume.restrict (I ×ˢ Dᶜ) ≤ μ := hle Dᶜ
  have hUeqExterior := hUeq.filter_mono (ae_mono hleExterior)
  have hVeqExterior := hVeq.filter_mono (ae_mono hleExterior)
  have horderUV : U ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] V := by
    filter_upwards [hUeqExterior, hVeqExterior, horder] with z hu' hv' ho
    calc
      U z = u z := hu'.symm
      _ ≤ v z := ho
      _ = V z := hv'
  have horderSec := ae_slices_of_ae_spacetime_restrict horderUV
  have hPzero : P =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [horderUV] with z hz
    change positivePart (U z - V z) = 0
    exact max_eq_right (sub_nonpos.mpr hz)
  have hPsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => P (t, x)) =ᵐ[volume]
        (fun x => positivePart (u (t, x) - v (t, x))) := by
    have hPa : P =ᵐ[volume.restrict (I ×ˢ univ)]
        (fun z => positivePart (u z - v z)) := by
      filter_upwards [hUeq, hVeq] with z hu' hv'
      dsimp [P]
      rw [hu', hv']
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hPa
  have hPenergyPoint : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ (fun x => P (t, x)) ≤
        2 * fractionalEnergy s D univ (fun x => U (t, x)) +
          2 * fractionalEnergy s D univ (fun x => V (t, x)) := by
    filter_upwards [hULocal, hVLocal, horderSec] with t hUt hVt hot
    exact (orderedExterior_positivePart_memHs s D hD
      (fun x => U (t, x)) (fun x => V (t, x)) hUt hVt hot).2.2
  have hUenergyMeas : AEMeasurable
      (fun t => fractionalEnergy s D univ (fun x => U (t, x)))
      (volume.restrict I) :=
    (time_fractionalEnergy_measurable s D univ U hU).aemeasurable.mono_measure
      Measure.restrict_le_self
  have hVenergyMeas : AEMeasurable
      (fun t => fractionalEnergy s D univ (fun x => V (t, x)))
      (volume.restrict I) :=
    (time_fractionalEnergy_measurable s D univ V hV).aemeasurable.mono_measure
      Measure.restrict_le_self
  have hPenergyBound :
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => P (t, x))) ≤
        2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => U (t, x))) +
          2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => V (t, x))) := by
    calc
      _ ≤ ∫⁻ t in I,
          2 * fractionalEnergy s D univ (fun x => U (t, x)) +
            2 * fractionalEnergy s D univ (fun x => V (t, x)) :=
          lintegral_mono_ae hPenergyPoint
      _ = _ := by
        rw [lintegral_add_left' (hUenergyMeas.const_mul (2 : ℝ≥0∞)),
          lintegral_const_mul'' (2 : ℝ≥0∞) hUenergyMeas,
          lintegral_const_mul'' (2 : ℝ≥0∞) hVenergyMeas]
  have hUfullEq : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => U (t, x))) =
      ∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x)) :=
    lintegral_congr_ae hUEeq
  have hVfullEq : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => V (t, x))) =
      ∫⁻ t in I, fractionalEnergy s D univ (fun x => v (t, x)) :=
    lintegral_congr_ae hVEeq
  have hPfullEq : (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => P (t, x))) =
      ∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => positivePart (u (t, x) - v (t, x))) := by
    apply lintegral_congr_ae
    filter_upwards [hPsec] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht
  have hPenergyBoundOriginal :
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => positivePart (u (t, x) - v (t, x)))) ≤
        2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) +
          2 * (∫⁻ t in I, fractionalEnergy s D univ (fun x => v (t, x))) := by
    calc
      _ = ∫⁻ t in I, fractionalEnergy s univ univ (fun x => P (t, x)) := hPfullEq.symm
      _ ≤ _ := hPenergyBound
      _ = _ := by rw [hUfullEq, hVfullEq]
  have hPfullFinite : (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => P (t, x))) < ∞ := by
    apply lt_of_le_of_lt hPenergyBound
    rw [hUfullEq, hVfullEq]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num) hEu,
        ENNReal.mul_lt_top (by norm_num) hEv⟩
  have hS : MeasurableSet (univ ×ˢ D : Set (SpaceTime d)) :=
    MeasurableSet.univ.prod hD
  let S : Set (SpaceTime d) := univ ×ˢ D
  have hμD : μ.restrict S = volume.restrict (I ×ˢ D) := by
    dsimp [μ, S]
    exact restrict_spatial_set I D hD
  have hμDc : μ.restrict Sᶜ = volume.restrict (I ×ˢ Dᶜ) := by
    rw [Measure.restrict_restrict hS.compl]
    congr 1
    ext z
    simp [and_comm]
  have hPinterior' : MemLp P 2 (μ.restrict S) := by
    rw [hμD]
    exact hPinterior
  have hPzero' : P =ᵐ[μ.restrict (univ \ S)] 0 := by
    rw [show μ.restrict (univ \ S) = μ.restrict Sᶜ by
      congr 1
      ext z
      simp only [mem_sdiff, mem_univ, mem_compl_iff, true_and]]
    rw [hμDc]
    exact hPzero
  have hPglobal : MemLp P 2 μ := by
    simpa only [Measure.restrict_univ] using
      memLp_restrict_of_localZero μ S univ hS P hPinterior' hPzero'
  have hPnorm : eLpNorm P 2 μ < ∞ := hPglobal.eLpNorm_lt_top
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hpath := memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D P hP hPnorm hPfullFinite hPzero
  have hpathRep := (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D P hP hPnorm hPfullFinite hPzero).2
  refine ⟨hPenergyBoundOriginal, hpath.toLp _, ?_⟩
  filter_upwards [hpath.coeFn_toLp, hpathRep, hPsec] with t ht hr hs
  rw [ht]
  exact hr.trans hs

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end

