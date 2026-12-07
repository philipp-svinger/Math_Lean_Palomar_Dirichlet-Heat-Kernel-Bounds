/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferCutoffData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffEnergy

/-! Regional data of original public solutions with local zero exterior values. -/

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
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  calc
    eLpNorm v 2 (μ.restrict N) = eLpNorm (D.indicator v) 2 (μ.restrict N) :=
      eLpNorm_congr_ae heq
    _ = eLpNorm v 2 ((μ.restrict N).restrict D) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet
    _ = eLpNorm v 2 (μ.restrict (N ∩ D)) := by
      rw [Measure.restrict_restrict hD, Set.inter_comm D N]
    _ ≤ eLpNorm v 2 (μ.restrict D) :=
      eLpNorm_mono_measure v (Measure.restrict_mono_set μ Set.inter_subset_right)
    _ < ∞ := hv.eLpNorm_lt_top

/-- A genuine public weak solution with local zero data has finite spatial
regional energy and product `L²` on any measurable set. The extracted buffer
is used only to construct an auxiliary indicator with finite interaction
energy; all conclusions retain the original representative. -/
theorem publicWeak_localZero_regionalData
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (a b : ℝ) (K : Kernel d) (D N : Set (Space d))
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hN : MeasurableSet N)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (N \ D))] 0) :
    MemLp u 2 (volume.restrict (Ioo a b ×ˢ N)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s N N (fun x => u (t, x))) < ∞ ∧
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLocalEnergy s N N (fun x => u (t, x)) := by
  let I : Set ℝ := Ioo a b
  have hI : IsOpen I := isOpen_Ioo
  have hD : IsOpen D := hu.2.1
  have hDmeas : MeasurableSet D := hD.measurableSet
  have hbD : Bornology.IsBounded D := hu.2.2.1
  have huMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1
  have hu22 : mixedLpNorm 2 2 I D u < (∞ : ℝ≥0∞) :=
    hu.2.2.2.2.2.2.1
  have hbuffer := hu.2.2.2.2.2.2.2.1
  have hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  obtain ⟨U, hU, hDU, hE⟩ := hbuffer
  have huMeasD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    huMeas.mono_measure (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)
  have huL2D : MemLp u 2 (volume.restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      D hbD.measure_lt_top u huMeasD hu22
  let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
  have hcut := bufferCutoff_data_of_localEnergy_tail hd hs hD hbD hU hDU
    u huMeas huL2D hE hTail
  have hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := hcut.1
  have hwL2D : MemLp w 2 (volume.restrict (I ×ˢ D)) := hcut.2.1
  have hwEnergy :
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ∞ :=
    hcut.2.2.1
  have hwTail : (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ :=
    hcut.2.2.2.1
  have hzeroW : w =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    filter_upwards [hzero] with z hz
    rcases z with ⟨t, x⟩
    by_cases hxU : x ∈ U
    · simp [w, hxU, hz]
    · simp [w, hxU]
  have hwRegionalLe := fractionalEnergy_localZero_spacetime_le_interaction (s := s)
    hDmeas hN MeasurableSet.univ (subset_univ N) w hzeroW
  have hwRegional :
      (∫⁻ t in I, fractionalEnergy s N N (fun x => w (t, x))) < ∞ :=
    hwRegionalLe.trans_lt hwEnergy
  have htimeDiff : (I ×ˢ N) \ (I ×ˢ D) = I ×ˢ (N \ D) := by
    ext z
    rcases z with ⟨t, x⟩
    simp only [Set.mem_sdiff, Set.mem_prod]
    tauto
  have hzeroTime : u =ᵐ[volume.restrict ((I ×ˢ N) \ (I ×ˢ D))] 0 := by
    rw [htimeDiff]
    exact hzero
  have huL2N := memLp_restrict_of_localZero (volume : Measure (SpaceTime d))
    (I ×ˢ D) (I ×ˢ N) (hI.measurableSet.prod hDmeas) u huL2D hzeroTime
  let A : Set (SpaceTime d) := univ ×ˢ D
  have hA : MeasurableSet A := MeasurableSet.univ.prod hDmeas
  have hrestrict :
      (volume.restrict (I ×ˢ N)).restrict Aᶜ =
        volume.restrict (I ×ˢ (N \ D)) := by
    rw [Measure.restrict_restrict hA.compl]
    congr 1
    ext z
    rcases z with ⟨t, x⟩
    simp only [A, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_sdiff]
    tauto
  have hzeroUA : u =ᵐ[(volume.restrict (I ×ˢ N)).restrict Aᶜ] 0 := by
    rw [hrestrict]
    exact hzero
  have hzeroWA : w =ᵐ[(volume.restrict (I ×ˢ N)).restrict Aᶜ] 0 := by
    rw [hrestrict]
    exact hzeroW
  have hEqW : w =ᵐ[volume.restrict (I ×ˢ N)] A.indicator w :=
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero hA hzeroWA).symm
  have hEqU : u =ᵐ[volume.restrict (I ×ˢ N)] A.indicator u :=
    (indicator_ae_eq_of_restrict_compl_ae_eq_zero hA hzeroUA).symm
  have hAwu : A.indicator w = A.indicator u := by
    funext z
    rcases z with ⟨t, x⟩
    by_cases hxD : x ∈ D
    · have hxU : x ∈ U := (subset_closure.trans hDU) hxD
      simp [A, w, hxD, hxU]
    · simp [A, hxD]
  have hwu : w =ᵐ[volume.restrict (I ×ˢ N)] u := by
    calc
      w =ᵐ[volume.restrict (I ×ˢ N)] A.indicator w := hEqW
      _ =ᵐ[volume.restrict (I ×ˢ N)] A.indicator u := by
        filter_upwards [] with z
        exact congrFun hAwu z
      _ =ᵐ[volume.restrict (I ×ˢ N)] u := hEqU.symm
  have hwuSlices := ae_slices_of_ae_spacetime_restrict hwu
  have huRegional :
      (∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x))) < ∞ := by
    have hEq :
        (∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x))) =
          ∫⁻ t in I, fractionalEnergy s N N (fun x => w (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [hwuSlices] with t ht
      exact fractionalEnergy_congr_ae_restrict s N N (Filter.EventuallyEq.symm ht)
    rw [hEq]
    exact hwRegional
  have hwSections := localZero_regionalEnergy_tail_ae s I D N univ D
    hDmeas hN (subset_univ N) inter_subset_left w hwMeas hwL2D
    hwEnergy hwTail hzeroW
  have huSections :
      ∀ᵐ t ∂volume.restrict I,
        MemLocalEnergy s N N (fun x => u (t, x)) := by
    filter_upwards [hwSections, hwuSlices] with t hwt htu
    rcases hwt.1 with ⟨hAEM, hLp, hEnergy⟩
    refine ⟨hAEM.congr htu, hLp.ae_eq htu, ?_⟩
    rw [fractionalEnergy_congr_ae_restrict s N N (Filter.EventuallyEq.symm htu)]
    exact hEnergy
  exact ⟨huL2N, huRegional, huSections⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
