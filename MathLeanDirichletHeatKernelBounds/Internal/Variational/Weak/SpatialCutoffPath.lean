/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections

/-! Spatial localization as an actual Bochner energy path.

The original function needs only local product L², integrated interaction
energy, and local zero exterior data. No equation or time derivative is used.
-/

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

private theorem time_energy_measurable
    {d : ℕ} (s : ℝ) (D U : Set (Space d))
    (v : SpaceTime d → ℝ) (hv : Measurable v) :
    Measurable (fun t : ℝ => fractionalEnergy s D U (fun x => v (t, x))) := by
  unfold fractionalEnergy
  have hm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal ((v (z.1, z.2.1) - v (z.1, z.2.2)) ^ 2 /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  exact hm.lintegral_prod_right

private theorem product_square_mass_finite
    {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (v : SpaceTime d → ℝ) (hv : Measurable v)
    (hL2 : MemLp v 2 (volume.restrict (I ×ˢ D))) :
    (∫⁻ t in I, ∫⁻ x in D, ENNReal.ofReal (v (t, x) ^ 2)) < ∞ := by
  have hi := hL2.integrable_sq
  have hfin : (∫⁻ z, ‖v z ^ 2‖ₑ ∂volume.restrict (I ×ˢ D)) < ∞ := hi.2
  rw [spacetime_restrict_eq_prod] at hfin
  have hnn : (fun z : SpaceTime d => ‖v z ^ 2‖ₑ) =
      (fun z => ENNReal.ofReal (v z ^ 2)) := by
    funext z
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hnn, lintegral_prod _ ((hv.pow_const 2).ennreal_ofReal.aemeasurable)] at hfin
  exact hfin

/-- Integrating the regional cutoff estimate gives finite actual full-space
energy. The cutoff constant is selected before the spacetime data. -/
theorem ballCutoff_integratedEnergy_of_regional
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (I : Set ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : SpaceTime d → ℝ) (hv : Measurable v)
    (hL2 : MemLp v 2 (volume.restrict (I ×ˢ Metric.ball x₀ (2 * R))))
    (hE : (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
      (Metric.ball x₀ (2 * R)) (fun x => v (t, x))) < ∞) :
    (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => ballCutoff x₀ R hR x * v (t, x))) < ∞ := by
  obtain ⟨C, hC, hbound⟩ := ballCutoff_regional_energy_bound hd hs0 hs1
  let N : Set (Space d) := Metric.ball x₀ (2 * R)
  let a : ℝ := C * R ^ (-2 * s)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg hC.le (Real.rpow_nonneg hR.le _)
  have hslices : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => v (t, x)) 2 (volume.restrict N) := by
    have hi := hL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((hv.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht
  have hmass := product_square_mass_finite I N v hv hL2
  have hm : Measurable (fun t : ℝ =>
      ∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) :=
    ((hv.pow_const 2).ennreal_ofReal).lintegral_prod_right
  have hEm := time_energy_measurable s N N v hv
  have hfinite : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s N N (fun x => v (t, x)) < ∞ :=
    ae_lt_top hEm hE.ne
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ
        (fun x => ballCutoff x₀ R hR x * v (t, x)) ≤
      ENNReal.ofReal 2 * fractionalEnergy s N N (fun x => v (t, x)) +
        ENNReal.ofReal a * (∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) := by
    filter_upwards [hslices, hfinite] with t htL2 htE
    have hlocal : MemLocalEnergy s N N (fun x => v (t, x)) :=
      ⟨(hv.comp (measurable_const.prodMk measurable_id)).aemeasurable.restrict,
        htL2, htE⟩
    have hcut := hlocal.mul_cutoff_memHs hd hs0 hs1 x₀ R hR
    have hmassEq : ENNReal.ofReal (∫ x in N, v (t, x) ^ 2) =
        ∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal htL2.integrable_sq
        (Filter.Eventually.of_forall fun x => sq_nonneg _)
    have hmassNonneg : 0 ≤ ∫ x in N, v (t, x) ^ 2 :=
      integral_nonneg (fun x => sq_nonneg _)
    calc
      _ = ENNReal.ofReal ((fractionalEnergy s univ univ
          (fun x => ballCutoff x₀ R hR x * v (t, x))).toReal) :=
        (ENNReal.ofReal_toReal hcut.2.ne).symm
      _ ≤ ENNReal.ofReal (2 * (fractionalEnergy s N N
          (fun x => v (t, x))).toReal + a * (∫ x in N, v (t, x) ^ 2)) :=
        ENNReal.ofReal_le_ofReal (hbound x₀ R hR (fun x => v (t, x)) hlocal)
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
          (mul_nonneg ha hmassNonneg), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_toReal htE.ne, ENNReal.ofReal_mul ha, hmassEq]
  have hle : (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => ballCutoff x₀ R hR x * v (t, x))) ≤
      ENNReal.ofReal 2 * (∫⁻ t in I, fractionalEnergy s N N (fun x => v (t, x))) +
        ENNReal.ofReal a * (∫⁻ t in I, ∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) := by
    calc
      _ ≤ ∫⁻ t in I, ENNReal.ofReal 2 *
          fractionalEnergy s N N (fun x => v (t, x)) +
          ENNReal.ofReal a * (∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) :=
        lintegral_mono_ae hpoint
      _ = _ := by
        have hfirst : Measurable (fun t : ℝ => ENNReal.ofReal 2 *
            fractionalEnergy s N N (fun x => v (t, x))) := measurable_const.mul hEm
        rw [lintegral_add_left hfirst,
          lintegral_const_mul _ hEm, lintegral_const_mul _ hm]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩)

private theorem restrict_spatial_set {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict (univ ×ˢ D) =
      volume.restrict (I ×ˢ D) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD)]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and]
  exact and_comm

private theorem ballCutoff_support_subset_largeBall
    {d : ℕ} (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    Function.support (ballCutoff x₀ R hR) ⊆ Metric.ball x₀ (2 * R) := by
  rw [ballCutoff_support]
  intro x hx
  change dist x x₀ < 2 * R
  have hx' : dist x x₀ < 3 * R / 4 := hx
  linarith

/-- The actual ball cutoff is a full-space represented L²(Hˢ₀) path,
constructed solely from the original local spacetime data. -/
theorem ballCutoff_energyClass_of_localZero
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {I : Set ℝ} {D₀ U Ω : Set (Space d)}
    (hD₀ : MeasurableSet D₀) (hU : MeasurableSet U) (hΩ : MeasurableSet Ω)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (hNU : Metric.ball x₀ (2 * R) ⊆ U)
    (hΩN : Ω ∩ Metric.ball x₀ (2 * R) ⊆ D₀)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D₀)))
    (hE : (∫⁻ t in I, fractionalEnergy s D₀ U (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ (2 * R) \ Ω))] 0) :
    letI : NormedAddCommGroup (HsZero d s (Ω ∩ Metric.ball x₀ R)) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s (Ω ∩ Metric.ball x₀ R)) := inferInstance
    ∃ W : Lp (HsZero d s (Ω ∩ Metric.ball x₀ R)) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
  let N : Set (Space d) := Metric.ball x₀ (2 * R)
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hD : MeasurableSet D := hΩ.inter Metric.isOpen_ball.measurableSet
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[μ] V := hu.ae_eq_mk
  have hle (E : Set (Space d)) : volume.restrict (I ×ˢ E) ≤ μ :=
    Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ D₀)) :=
    hL2.ae_eq (heq.filter_mono (ae_mono (hle D₀)))
  have hVz : V =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0 :=
    (heq.filter_mono (ae_mono (hle (N \ Ω)))).symm.trans hzero
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVE : (∫⁻ t in I, fractionalEnergy s D₀ U (fun x => V (t, x))) < ∞ := by
    have he : (∫⁻ t in I, fractionalEnergy s D₀ U (fun x => V (t, x))) =
        ∫⁻ t in I, fractionalEnergy s D₀ U (fun x => u (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [hslices] with t ht
      exact fractionalEnergy_congr_ae s D₀ U ht.symm
    rw [he]
    exact hE
  have hND₀ : N \ D₀ ⊆ N \ Ω := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    intro hxΩ
    exact hx.2 (hΩN ⟨hxΩ, hx.1⟩)
  have hVzD₀ : V =ᵐ[volume.restrict (I ×ˢ (N \ D₀))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right hND₀) hVz
  have hVL2N : MemLp V 2 (volume.restrict (I ×ˢ N)) := by
    rw [← restrict_spatial_set I N hN]
    apply memLp_restrict_of_localZero μ (univ ×ˢ D₀) (univ ×ˢ N)
      (MeasurableSet.univ.prod hD₀) V
      (by rwa [restrict_spatial_set I D₀ hD₀])
    have he : ((univ : Set ℝ) ×ˢ N) \ (univ ×ˢ D₀) = univ ×ˢ (N \ D₀) := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_univ, true_and]
    rw [he, restrict_spatial_set I (N \ D₀) (hN.diff hD₀)]
    exact hVzD₀
  have hVNE : (∫⁻ t in I, fractionalEnergy s N N (fun x => V (t, x))) < ∞ :=
    (fractionalEnergy_localZero_spacetime_le_interaction hD₀ hN hU hNU V hVzD₀).trans_lt hVE
  let Q : SpaceTime d → ℝ := fun z => ballCutoff x₀ R hR z.2 * V z
  have hQ : Measurable Q :=
    ((ballCutoff_contDiff x₀ R hR).continuous.measurable.comp measurable_snd).mul hV
  have hQE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => Q (t, x))) < ∞ :=
    ballCutoff_integratedEnergy_of_regional hd hs0 hs1 I x₀ R hR V hV hVL2N hVNE
  have hindicator : MemLp ((univ ×ˢ N).indicator V) 2 μ := by
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod hN).nullMeasurableSet).2
    rwa [restrict_spatial_set I N hN]
  have hQL2 : MemLp Q 2 μ := by
    apply hindicator.of_le (hQ.aestronglyMeasurable)
    filter_upwards [] with z
    by_cases hz : z.2 ∈ N
    · have hb := ballCutoff_mem_Icc x₀ R hR z.2
      simpa only [Q, Set.indicator_of_mem (show z ∈ univ ×ˢ N from ⟨mem_univ _, hz⟩),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1] using
        mul_le_of_le_one_left (abs_nonneg (V z)) hb.2
    · have hη : ballCutoff x₀ R hR z.2 = 0 := by
        by_contra hη
        exact hz (ballCutoff_support_subset_largeBall x₀ R hR
          (Function.mem_support.mpr hη))
      simp only [Q, hη, zero_mul, norm_zero]
      exact norm_nonneg _
  have hzcond : ∀ᵐ z ∂μ, z.2 ∈ N \ Ω → V z = 0 := by
    have hz' : V =ᵐ[μ.restrict (univ ×ˢ (N \ Ω))] 0 := by
      rwa [restrict_spatial_set I (N \ Ω) (hN.diff hΩ)]
    simpa only [Set.mem_prod, Set.mem_univ, true_and, Pi.zero_apply] using
      (ae_restrict_iff' (MeasurableSet.univ.prod (hN.diff hΩ))).1 hz'
  have hQzero : Q =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    rw [← restrict_spatial_set I Dᶜ hD.compl]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hD.compl),
      hzcond.filter_mono (ae_mono Measure.restrict_le_self)] with z hz hcond
    by_cases hη : ballCutoff x₀ R hR z.2 = 0
    · simp only [Q, hη, zero_mul, Pi.zero_apply]
    · have hxB : z.2 ∈ Metric.ball x₀ (3 * R / 4) := by
        rw [← ballCutoff_support x₀ R hR]
        exact Function.mem_support.mpr hη
      have hxR : z.2 ∈ Metric.ball x₀ R := by
        change dist z.2 x₀ < R
        have hxB' : dist z.2 x₀ < 3 * R / 4 := hxB
        linarith
      have hxN : z.2 ∈ N :=
        ballCutoff_support_subset_largeBall x₀ R hR (Function.mem_support.mpr hη)
      have hxΩ : z.2 ∉ Ω := fun hxΩ => hz.2 ⟨hxΩ, hxR⟩
      have hvzero := hcond ⟨hxN, hxΩ⟩
      simp only [Q, hvzero, mul_zero, Pi.zero_apply]
  have hw := memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D Q hQ hQL2.eLpNorm_lt_top hQE hQzero
  have hr := (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D Q hQ hQL2.eLpNorm_lt_top hQE hQzero).2
  refine ⟨hw.toLp _, ?_⟩
  filter_upwards [hw.coeFn_toLp, hr, hslices] with t ht htQ htV
  rw [ht]
  apply htQ.trans
  filter_upwards [htV] with x hx
  change ballCutoff x₀ R hR x * V (t, x) = ballCutoff x₀ R hR x * u (t, x)
  rw [hx]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
