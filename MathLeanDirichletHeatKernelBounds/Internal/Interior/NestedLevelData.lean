/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Physical shifted data for the same supplied
nested cutoff. No equation, time derivative, or continuous trace is asserted. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal

private theorem givenCutoff_restrict_spatial_set {d : ℕ}
    (I : Set ℝ) (N : Set (Space d)) (hN : MeasurableSet N) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict
      (univ ×ˢ N) = volume.restrict (I ×ˢ N) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hN)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_prod, mem_univ, and_true, true_and]
  exact and_comm

private theorem givenCutoff_positivePart_mul (c y : ℝ) (hc : 0 ≤ c) :
    positivePart (c * y) = c * positivePart y := by
  unfold positivePart
  by_cases hy : 0 ≤ y
  · rw [max_eq_left hy, max_eq_left (mul_nonneg hc hy)]
  · have hy' := le_of_not_ge hy
    rw [max_eq_right hy', max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc hy')]
    simp only [mul_zero]

private theorem givenCutoff_exterior_nonpos
    {d : ℕ} {a b : ℝ} {Ω : Set (Space d)} (hΩ : MeasurableSet Ω)
    {x₀ : Space d} {r₀ r₁ sigma : ℝ} (hr₀r₁ : r₀ < r₁) (hr₁sigma : r₁ < sigma)
    {eta : Space d → ℝ} (hηrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hηsupport : tsupport eta ⊆ Metric.ball x₀ r₀)
    {u : SpaceTime d → ℝ}
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ sigma \ Ω))] 0)
    {k : ℝ} (hk : 0 ≤ k) :
    (fun z => eta z.2 * (u z - k)) ≤ᵐ[
      volume.restrict (Ioo a b ×ˢ (Ω ∩ Metric.ball x₀ r₁)ᶜ)] 0 := by
  let I := Ioo a b
  let N := Metric.ball x₀ sigma
  let E := Ω ∩ Metric.ball x₀ r₁
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := hΩ.inter Metric.isOpen_ball.measurableSet
  have hzcond : ∀ᵐ z ∂(volume : Measure (SpaceTime d)),
      z ∈ I ×ˢ (N \ Ω) → u z = 0 := by
    simpa only [Pi.zero_apply] using
      (ae_restrict_iff' (measurableSet_Ioo.prod (hN.diff hΩ))).mp hzero
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hE.compl),
    ae_restrict_of_ae hzcond] with z hz hcond
  by_cases heta : eta z.2 = 0
  · simp [heta]
  · have hx₀ := hηsupport (subset_tsupport eta (Function.mem_support.mpr heta))
    have hx₁ := Metric.ball_subset_ball hr₀r₁.le hx₀
    have hxN := Metric.ball_subset_ball (hr₀r₁.trans hr₁sigma).le hx₀
    have hxΩ : z.2 ∉ Ω := fun hx => hz.2 ⟨hx, hx₁⟩
    have hzu := hcond ⟨hz.1, hxN, hxΩ⟩
    change eta z.2 * (u z - k) ≤ 0
    rw [hzu]
    exact mul_nonpos_of_nonneg_of_nonpos (hηrange z.2).1 (sub_nonpos.mpr hk)

/-- The given smooth Lipschitz cutoff times the shifted original function
has an actual global Hs Bochner path. It retains its literal representative,
full energy and tail, exterior sign, and positive-level identity. -/
theorem nestedCutoff_level_physicalData
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (a b : ℝ) (Ω : Set (Space d)) (hΩ : MeasurableSet Ω)
    (x₀ : Space d) (r₀ r₁ sigma : ℝ)
    (hr₀ : 0 < r₀) (hr₀r₁ : r₀ < r₁) (hr₁sigma : r₁ < sigma)
    (eta : Space d → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hηrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hηsupport : tsupport eta ⊆ Metric.ball x₀ r₀)
    (L : ℝ≥0) (hηlip : LipschitzWith L eta)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ Metric.ball x₀ sigma)))
    (hEnergy : (∫⁻ t in Ioo a b, fractionalEnergy s
      (Metric.ball x₀ sigma) (Metric.ball x₀ sigma) (fun x => u (t, x))) < ∞)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ sigma \ Ω))] 0)
    (k : ℝ) (hk : 0 ≤ k) :
    ∃ W : Lp (Hs d s) 2 (volume.restrict (Ioo a b)),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (W t) : Space d → ℝ) =ᵐ[volume]
          (fun x => eta x * (u (t, x) - k))) ∧
      AEStronglyMeasurable (fun z => eta z.2 * (u z - k))
        (volume.restrict (Ioo a b ×ˢ univ)) ∧
      MemLp (fun z => eta z.2 * (u z - k)) 2
        (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => eta x * (u (t, x) - k))) < ∞ ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s
        (fun x => eta x * (u (t, x) - k))) < ∞ ∧
      (fun z => eta z.2 * (u z - k)) ≤ᵐ[
        volume.restrict (Ioo a b ×ˢ (Ω ∩ Metric.ball x₀ r₁)ᶜ)] 0 ∧
      ∀ z, positivePart (eta z.2 * (u z - k)) =
        eta z.2 * levelPositivePart k (u z) := by
  let I := Ioo a b
  let N := Metric.ball x₀ sigma
  let v : SpaceTime d → ℝ := fun z => u z - k
  let w : SpaceTime d → ℝ := fun z => eta z.2 * (u z - k)
  have hsigma : 0 < sigma := hr₀.trans (hr₀r₁.trans hr₁sigma)
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hIfin : volume I < ∞ := measure_Ioo_lt_top
  have : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hIfin.ne
  have : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hconst : MemLp (fun _ : SpaceTime d => k) 2 (volume.restrict (I ×ˢ N)) := by
    rw [spacetime_restrict_eq_prod]
    exact memLp_const k
  have hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    hu.sub aestronglyMeasurable_const
  have hvL2 : MemLp v 2 (volume.restrict (I ×ˢ N)) := hL2.sub hconst
  have hvE : (∫⁻ t in I, fractionalEnergy s N N (fun x => v (t, x))) < ∞ := by
    have he : (∫⁻ t in I, fractionalEnergy s N N (fun x => v (t, x))) =
        ∫⁻ t in I, fractionalEnergy s N N (fun x => u (t, x)) := by
      apply lintegral_congr
      intro t
      exact fractionalEnergy_sub_const_eq s k N N (fun x => u (t, x))
    rw [he]
    exact hEnergy
  let V : SpaceTime d → ℝ := hv.mk v
  have hV : Measurable V := hv.measurable_mk
  have heq : v =ᵐ[volume.restrict (I ×ˢ univ)] V := hv.ae_eq_mk
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ N)) := hvL2.ae_eq
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ N)) heq)
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => v (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVE : (∫⁻ t in I, fractionalEnergy s N N (fun x => V (t, x))) < ∞ := by
    have he : (∫⁻ t in I, fractionalEnergy s N N (fun x => V (t, x))) =
        ∫⁻ t in I, fractionalEnergy s N N (fun x => v (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [hslices] with t ht
      exact fractionalEnergy_congr_ae s N N ht.symm
    rw [he]
    exact hvE
  have hηzero {x : Space d} (hx : x ∉ N) : eta x = 0 := by
    by_contra hn
    have hx₀ := hηsupport (subset_tsupport eta (Function.mem_support.mpr hn))
    exact hx (Metric.ball_subset_ball (hr₀r₁.trans hr₁sigma).le hx₀)
  let Q : SpaceTime d → ℝ := fun z => eta z.2 * V z
  have hQ : Measurable Q := (hη.continuous.measurable.comp measurable_snd).mul hV
  have hind : MemLp ((univ ×ˢ N).indicator V) 2
      (volume.restrict (I ×ˢ univ)) := by
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod hN).nullMeasurableSet).2
    rw [givenCutoff_restrict_spatial_set I N hN]
    exact hVL2
  have hQL2 : MemLp Q 2 (volume.restrict (I ×ˢ univ)) := by
    apply hind.of_le hQ.aestronglyMeasurable
    filter_upwards [] with z
    by_cases hz : z.2 ∈ N
    · have hb := hηrange z.2
      simpa only [Q, Set.indicator_of_mem (show z ∈ univ ×ˢ N from ⟨mem_univ _, hz⟩),
        Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1] using
        mul_le_of_le_one_left (abs_nonneg (V z)) hb.2
    · simp only [Q, hηzero hz, zero_mul, norm_zero]
      exact norm_nonneg _
  let C : ℝ := 4 * ((L : ℝ) ^ 2 + 1) *
    ((d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
      ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  have hC : 0 ≤ C := by
    have h2 : 0 < 2 - 2 * s := by linarith
    dsimp [C]
    positivity
  have hEm : Measurable (fun t => fractionalEnergy s N N (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by fun_prop
    exact hm.lintegral_prod_right
  have hsliceL2 : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => V (t, x)) 2 (volume.restrict N) := by
    have hi := hVL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      (hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mpr ht
  have hmass : (∫⁻ t in I, ∫⁻ x in N, ENNReal.ofReal (V (t, x) ^ 2)) < ∞ := by
    have hi := hVL2.integrable_sq
    have hf : (∫⁻ z, ‖V z ^ 2‖ₑ ∂volume.restrict (I ×ˢ N)) < ∞ := hi.2
    rw [spacetime_restrict_eq_prod] at hf
    have hn : (fun z : SpaceTime d => ‖V z ^ 2‖ₑ) =
        (fun z => ENNReal.ofReal (V z ^ 2)) := funext fun z =>
          Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [hn, lintegral_prod _ ((hV.pow_const 2).ennreal_ofReal.aemeasurable)] at hf
    exact hf
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ (fun x => Q (t, x)) ≤
        ENNReal.ofReal 2 * fractionalEnergy s N N (fun x => V (t, x)) +
          ENNReal.ofReal C * ∫⁻ x in N, ENNReal.ofReal (V (t, x) ^ 2) := by
    filter_upwards [hsliceL2, ae_lt_top hEm hVE.ne] with t htL htE
    have hlocal : MemLocalEnergy s N N (fun x => V (t, x)) :=
      ⟨(hV.comp (measurable_const.prodMk measurable_id)).aemeasurable.restrict, htL, htE⟩
    have hcut := givenCutoff_local_energy_bound hd hs0 hs1 x₀ hsigma
      (show (0 : ℝ) < 1 by norm_num) (hr₀r₁.trans hr₁sigma) L.coe_nonneg
      eta hη hηrange hηsupport (by simpa using hηlip) (fun x => V (t, x)) hlocal
    have hG := (memHs_iff_memLp_gagliardo s (fun x => Q (t, x))).mp hcut.1
    have hGI := (memLp_two_iff_integrable_sq hG.2.aestronglyMeasurable).mp hG.2
    have hb := hcut.2
    rw [← fractionalEnergy_toReal_eq_integral_gagliardo_sq s (fun x => Q (t, x)) hGI,
      ← fractionalEnergy_ball_toReal_eq_integral_gagliardo_sq s x₀ sigma
        (fun x => V (t, x)) (integrableOn_ball_gagliardo_sq hsigma hlocal)] at hb
    have hb' : (fractionalEnergy s univ univ (fun x => Q (t, x))).toReal ≤
        2 * (fractionalEnergy s N N (fun x => V (t, x))).toReal +
          C * (∫ x in N, V (t, x) ^ 2) := by simpa [C] using hb
    have hmEq := ofReal_integral_eq_lintegral_ofReal htL.integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg (V (t, x)))
    calc
      _ = ENNReal.ofReal ((fractionalEnergy s univ univ (fun x => Q (t, x))).toReal) :=
        (ENNReal.ofReal_toReal hcut.1.2.ne).symm
      _ ≤ ENNReal.ofReal (2 * (fractionalEnergy s N N
          (fun x => V (t, x))).toReal + C * (∫ x in N, V (t, x) ^ 2)) :=
        ENNReal.ofReal_le_ofReal hb'
      _ = _ := by
        rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
          (mul_nonneg hC (integral_nonneg fun x => sq_nonneg (V (t, x)))),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_toReal htE.ne,
          ENNReal.ofReal_mul hC, hmEq]
  have hQE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => Q (t, x))) < ∞ := by
    have hle := lintegral_mono_ae hpoint
    have hfirst : Measurable (fun t : ℝ => ENNReal.ofReal 2 *
        fractionalEnergy s N N (fun x => V (t, x))) := measurable_const.mul hEm
    rw [lintegral_add_left hfirst, lintegral_const_mul _ hEm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hle
    exact hle.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVE,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩)
  have hGraph := memLp_energyGraphSection_of_product_L2_and_energy
    s I Q hQ hQL2.eLpNorm_lt_top hQE
  have hGraphRep := measurable_energyGraphSection_of_product_L2_and_energy
    s I Q hQ hQL2.eLpNorm_lt_top hQE
  let W := hGraph.toLp (energyGraphSection s Q)
  have hWrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (W t) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)) := by
    filter_upwards [hGraph.coeFn_toLp, hGraphRep.2, hslices] with t ht hr huV
    change W t = energyGraphSection s Q t at ht
    rw [ht]
    refine hr.1.trans ?_
    filter_upwards [huV] with x hx
    change eta x * V (t, x) = eta x * (u (t, x) - k)
    exact congrArg (fun y : ℝ => eta x * y) hx.symm
  have hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) :=
    (hη.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hv
  have hglobal := energyRepresentative_integratedEnergy (fun t => (W t : Hs d s))
    (Lp.memLp W) w hw (hWrep.mono fun _ ht => ht.symm)
  have hwLp : MemLp w 2 (volume.restrict (I ×ˢ univ)) :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hglobal.1
  have tailExists := weightedTailNorm_spacetime_lintegral_bound_exists hd hs0
  have htail := ((Classical.choose_spec tailExists).2 I hIfin w hwLp).2
  have hwExterior := givenCutoff_exterior_nonpos hΩ hr₀r₁ hr₁sigma
    hηrange hηsupport hzero hk
  refine ⟨W, hWrep, hw, hwLp, hglobal.2, htail, hwExterior, ?_⟩
  intro z
  simpa only [positivePart, levelPositivePart] using
    givenCutoff_positivePart_mul (eta z.2) (u z - k) (hηrange z.2).1

end MathLeanDirichletHeatKernelBounds.Internal.Interior
