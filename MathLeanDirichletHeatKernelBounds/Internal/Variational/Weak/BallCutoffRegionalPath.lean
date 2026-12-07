/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2

/-! Actual Bochner energy paths from regional data on the cutoff’s outer ball. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem exactRegional_time_energy_measurable
    {d : ℕ} (s : ℝ) (D U : Set (Space d))
    (v : SpaceTime d → ℝ) (hv : Measurable v) :
    Measurable (fun t : ℝ => fractionalEnergy s D U (fun x => v (t, x))) := by
  unfold fractionalEnergy
  have hm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal ((v (z.1, z.2.1) - v (z.1, z.2.2)) ^ 2 /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  exact hm.lintegral_prod_right

private theorem exactRegional_product_square_mass_finite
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

private theorem exactRegional_restrict_spatial_set {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict (univ ×ˢ D) =
      volume.restrict (I ×ˢ D) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD)]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, true_and]
  exact and_comm

private theorem ballCutoff_support_subset_exactBall
    {d : ℕ} (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    Function.support (ballCutoff x₀ R hR) ⊆ Metric.ball x₀ R := by
  rw [ballCutoff_support]
  intro x hx
  change dist x x₀ < R
  have hx' : dist x x₀ < 3 * R / 4 := hx
  linarith

/-- Integrating the exact-radius cutoff estimate gives finite actual full
space energy from regional data on the same outer ball. -/
theorem ballCutoff_integratedEnergy_of_exactRegional
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (I : Set ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : SpaceTime d → ℝ) (hv : Measurable v)
    (hL2 : MemLp v 2 (volume.restrict
      (I ×ˢ Metric.ball x₀ R)))
    (hE : (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ R)
      (Metric.ball x₀ R) (fun x => v (t, x))) < ∞) :
    (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => ballCutoff x₀ R hR x * v (t, x))) < ∞ := by
  obtain ⟨C, hC, hbound⟩ := ballCutoff_regional_energy_bound_exactRadius hd hs0 hs1
  let N : Set (Space d) := Metric.ball x₀ R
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
  have hmass := exactRegional_product_square_mass_finite I N v hv hL2
  have hm : Measurable (fun t : ℝ =>
      ∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) :=
    ((hv.pow_const 2).ennreal_ofReal).lintegral_prod_right
  have hEm := exactRegional_time_energy_measurable s N N v hv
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
    have hcut := MemLocalEnergy.mul_cutoff_memHs_exactRadius hd hs0 hs1 x₀ R hR hlocal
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
        ENNReal.ofReal a * (∫⁻ t in I, ∫⁻ x in N,
          ENNReal.ofReal (v (t, x) ^ 2)) := by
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

/-- The ball cutoff has a global Bochner path in `L²(I; Hˢ)` constructed from regional data on
`B(x₀,R)`. -/
theorem ballCutoff_energyPath_of_exactRegional
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (I : Set ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict
      (I ×ˢ Metric.ball x₀ R)))
    (hE : (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ R)
      (Metric.ball x₀ R) (fun x => u (t, x))) < ∞) :
    ∃ W : Lp (Hs d s) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (W t) : Space d → ℝ) =ᵐ[volume]
          (fun x => ballCutoff x₀ R hR x * u (t, x)) := by
  let N : Set (Space d) := Metric.ball x₀ R
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[μ] V := hu.ae_eq_mk
  have hle (E : Set (Space d)) : volume.restrict (I ×ˢ E) ≤ μ :=
    Measure.restrict_mono (prod_mono_right (subset_univ E)) le_rfl
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ N)) :=
    hL2.ae_eq (heq.filter_mono (ae_mono (hle N)))
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVNE : (∫⁻ t in I, fractionalEnergy s N N
      (fun x => V (t, x))) < ∞ := by
    have he : (∫⁻ t in I, fractionalEnergy s N N
        (fun x => V (t, x))) =
        ∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [hslices] with t ht
      exact fractionalEnergy_congr_ae s N N ht.symm
    rw [he]
    exact hE
  let Q : SpaceTime d → ℝ := fun z => ballCutoff x₀ R hR z.2 * V z
  have hQ : Measurable Q :=
    ((ballCutoff_contDiff x₀ R hR).continuous.measurable.comp measurable_snd).mul hV
  have hQE : (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => Q (t, x))) < ∞ :=
    ballCutoff_integratedEnergy_of_exactRegional hd hs0 hs1 I x₀ R hR
      V hV hVL2 hVNE
  have hindicator : MemLp ((univ ×ˢ N).indicator V) 2 μ := by
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod hN).nullMeasurableSet).2
    rw [exactRegional_restrict_spatial_set I N hN]
    exact hVL2
  have hQL2 : MemLp Q 2 μ := by
    apply hindicator.of_le (hQ.aestronglyMeasurable)
    filter_upwards [] with z
    by_cases hz : z.2 ∈ N
    · have hb := ballCutoff_mem_Icc x₀ R hR z.2
      simpa only [Q, Set.indicator_of_mem
        (show z ∈ univ ×ˢ N from ⟨mem_univ _, hz⟩),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1] using
        mul_le_of_le_one_left (abs_nonneg (V z)) hb.2
    · have hη : ballCutoff x₀ R hR z.2 = 0 := by
        by_contra hn
        exact hz (ballCutoff_support_subset_exactBall x₀ R hR
          (Function.mem_support.mpr hn))
      simp only [Q, hη, zero_mul, norm_zero]
      exact norm_nonneg _
  let G : ℝ → Hs d s := fun t => energyGraphSection s Q t
  have hG : MemLp G 2 (volume.restrict I) :=
    memLp_energyGraphSection_of_product_L2_and_energy
      s I Q hQ hQL2.eLpNorm_lt_top hQE
  have hGrep := measurable_energyGraphSection_of_product_L2_and_energy
    s I Q hQ hQL2.eLpNorm_lt_top hQE
  refine ⟨hG.toLp G, ?_⟩
  filter_upwards [hG.coeFn_toLp, hGrep.2, hslices] with t hto hrep huV
  rw [hto]
  apply hrep.1.trans
  filter_upwards [huV] with x hx
  change ballCutoff x₀ R hR x * V (t, x) =
    ballCutoff x₀ R hR x * u (t, x)
  rw [hx]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
