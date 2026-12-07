/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffMultiplier
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsSections
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2

/-! One actual nested cutoff supplies both its represented zero-exterior energy
path and its bounded spatial test multiplier, before the public solution data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem nestedBallCutoff_restrict_spatial_set {d : ℕ}
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D) :
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict
        (univ ×ˢ D) = volume.restrict (I ×ˢ D) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD)]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
    true_and]
  exact and_comm

private theorem nestedBallCutoff_product_square_mass_finite {d : ℕ}
    (I : Set ℝ) (D : Set (Space d))
    (v : SpaceTime d → ℝ) (hv : Measurable v)
    (hL2 : MemLp v 2 (volume.restrict (I ×ˢ D))) :
    (∫⁻ t in I, ∫⁻ x in D, ENNReal.ofReal (v (t, x) ^ 2)) < ∞ := by
  have hi := hL2.integrable_sq
  have hfin :
      (∫⁻ z, ‖v z ^ 2‖ₑ ∂volume.restrict (I ×ˢ D)) < ∞ := hi.2
  rw [spacetime_restrict_eq_prod] at hfin
  have hnn : (fun z : SpaceTime d => ‖v z ^ 2‖ₑ) =
      (fun z => ENNReal.ofReal (v z ^ 2)) := by
    funext z
    rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
  rw [hnn, lintegral_prod _ ((hv.pow_const 2).ennreal_ofReal.aemeasurable)]
    at hfin
  exact hfin

private theorem nestedBallCutoff_timeEnergy_measurable {d : ℕ}
    (s : ℝ) (D U : Set (Space d)) (v : SpaceTime d → ℝ)
    (hv : Measurable v) :
    Measurable (fun t : ℝ =>
      fractionalEnergy s D U (fun x => v (t, x))) := by
  unfold fractionalEnergy
  have hm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal
        ((v (z.1, z.2.1) - v (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
    fun_prop
  exact hm.lintegral_prod_right

private theorem nestedBallCutoff_ofReal_sq_eq_enorm_sq (r : ℝ) :
    ENNReal.ofReal (r ^ 2) = ‖r‖ₑ ^ (2 : ℕ) := by
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg r)]
  congr 1
  exact (sq_abs r).symm

private theorem nestedBallCutoff_globalEnergy_eq_gagliardo {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) :
    fractionalEnergy s univ univ v =
      ∫⁻ z, ‖gagliardoDifference s v z‖ₑ ^ (2 : ℕ)
        ∂(volume : Measure (Space d × Space d)) := by
  calc
    fractionalEnergy s univ univ v =
        ∫⁻ z, fractionalEnergyIntegrand s v z
          ∂(volume : Measure (Space d × Space d)) := by
      simp [fractionalEnergy, fractionalEnergyIntegrand]
    _ = _ := by
      apply lintegral_congr
      intro z
      exact fractionalEnergyIntegrand_eq_gagliardo s v z

private theorem nestedBallCutoff_globalEnergy_eq_realIntegral {d : ℕ} (s : ℝ)
    (v : Space d → ℝ) (hv : MemHs s v) :
    fractionalEnergy s univ univ v = ENNReal.ofReal
      (∫ z : Space d × Space d, (gagliardoDifference s v z) ^ 2) := by
  have hG := ((memHs_iff_memLp_gagliardo s v).mp hv).2
  have hInt : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) volume :=
    (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG
  have hOfReal := ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun z : Space d × Space d =>
      sq_nonneg (gagliardoDifference s v z))
  calc
    fractionalEnergy s univ univ v =
        ∫⁻ z, ‖gagliardoDifference s v z‖ₑ ^ (2 : ℕ)
          ∂(volume : Measure (Space d × Space d)) :=
      nestedBallCutoff_globalEnergy_eq_gagliardo s v
    _ = ∫⁻ z, ENNReal.ofReal ((gagliardoDifference s v z) ^ 2)
          ∂(volume : Measure (Space d × Space d)) := by
      apply lintegral_congr
      intro z
      exact (nestedBallCutoff_ofReal_sq_eq_enorm_sq
        (gagliardoDifference s v z)).symm
    _ = _ := hOfReal.symm

private theorem nestedBallCutoff_regionalEnergy_eq_gagliardo {d : ℕ}
    (s : ℝ) (N : Set (Space d)) (hN : MeasurableSet N)
    (v : Space d → ℝ) (_hv : Measurable v) :
    fractionalEnergy s N N v =
      ∫⁻ z in N ×ˢ N, ‖gagliardoDifference s v z‖ₑ ^ (2 : ℕ) := by
  have hactive : energyInteraction N N = N ×ˢ N := by
    ext z
    change ((z.1 ∈ N ∧ z.2 ∈ N) ∧ ¬(z.1 ∉ N ∧ z.2 ∉ N)) ↔
      (z.1 ∈ N ∧ z.2 ∈ N)
    exact ⟨fun h => h.1, fun h => ⟨h, fun hc => hc.1 h.1⟩⟩
  calc
    fractionalEnergy s N N v =
        ∫⁻ z in N ×ˢ N, fractionalEnergyIntegrand s v z := by
      change (∫⁻ z in energyInteraction N N, fractionalEnergyIntegrand s v z) = _
      rw [hactive]
    _ = _ := by
      apply setLIntegral_congr_fun (hN.prod hN)
      intro z hz
      exact fractionalEnergyIntegrand_eq_gagliardo s v z

private theorem nestedBallCutoff_regionalEnergy_lt_top_iff_memLp
    {d : ℕ} (s : ℝ) (N : Set (Space d)) (hN : MeasurableSet N)
    (v : Space d → ℝ) (hv : Measurable v) :
    fractionalEnergy s N N v < ∞ ↔
      MemLp (gagliardoDifference s v) 2
        (volume.restrict (N ×ˢ N)) := by
  have hnorm := eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
    (p := (2 : ℝ≥0∞))
    (μ := volume.restrict (N ×ˢ N))
    (by norm_num) (by norm_num)
    (measurable_gagliardoDifference s hv).aestronglyMeasurable
  rw [nestedBallCutoff_regionalEnergy_eq_gagliardo s N hN v hv]
  simpa [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)] using hnorm.symm

private theorem nestedBallCutoff_regionalEnergy_eq_realIntegral
    {d : ℕ} (s : ℝ) (N : Set (Space d)) (hN : MeasurableSet N)
    (v : Space d → ℝ) (hv : Measurable v)
    (hE : fractionalEnergy s N N v < ∞) :
    ENNReal.ofReal
        (∫ z in N ×ˢ N, (gagliardoDifference s v z) ^ 2) =
      fractionalEnergy s N N v := by
  have hG := (nestedBallCutoff_regionalEnergy_lt_top_iff_memLp
    s N hN v hv).mp hE
  have hInt : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2)
      (volume.restrict (N ×ˢ N)) :=
    (memLp_two_iff_integrable_sq hG.aestronglyMeasurable).mp hG
  have hOfReal := ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall fun z : Space d × Space d =>
      sq_nonneg (gagliardoDifference s v z))
  calc
    ENNReal.ofReal
        (∫ z in N ×ˢ N, (gagliardoDifference s v z) ^ 2) =
        ∫⁻ z in N ×ˢ N,
          ENNReal.ofReal ((gagliardoDifference s v z) ^ 2) := by
      exact hOfReal
    _ = ∫⁻ z in N ×ˢ N,
          ‖gagliardoDifference s v z‖ₑ ^ (2 : ℕ) := by
      apply lintegral_congr
      intro z
      exact nestedBallCutoff_ofReal_sq_eq_enorm_sq _
    _ = fractionalEnergy s N N v :=
      (nestedBallCutoff_regionalEnergy_eq_gagliardo s N hN v hv).symm

private theorem nestedBallCutoff_timeMass_measurable {d : ℕ}
    (N : Set (Space d)) (v : SpaceTime d → ℝ) (hv : Measurable v) :
    Measurable (fun t : ℝ =>
      ∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) :=
  ((hv.pow_const 2).ennreal_ofReal).lintegral_prod_right

private theorem nestedBallCutoff_integrated_model_bound
    {d : ℕ} (s A : ℝ) (hAmul : 0 ≤ A) (I : Set ℝ) (N : Set (Space d))
    (hN : MeasurableSet N) (V : SpaceTime d → ℝ) (hV : Measurable V)
    (eta : Space d → ℝ)
    (hlocalV : ∀ᵐ t ∂volume.restrict I, MemLocalEnergy s N N (fun x => V (t, x)))
    (henergy : ∀ u : Space d → ℝ, MemLocalEnergy s N N u →
      MemHs s (fun x => eta x * u x) ∧
        (∫ z : Space d × Space d, (gagliardoDifference s (fun x => eta x * u x) z) ^ 2) ≤
          2 * (∫ z in N ×ˢ N, (gagliardoDifference s u z) ^ 2) +
          A * (∫ x in N, (u x) ^ 2)) :
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => eta x * V (t, x))) ≤
      ENNReal.ofReal 2 * (∫⁻ t in I, fractionalEnergy s N N (fun x => V (t, x))) +
      ENNReal.ofReal A * (∫⁻ t in I, ∫⁻ x in N, ENNReal.ofReal (V (t, x) ^ 2)) := by
  let Q : SpaceTime d → ℝ := fun z => eta z.2 * V z
  have hRegionalMeas := nestedBallCutoff_timeEnergy_measurable
    s N N V hV
  have hMassMeas := nestedBallCutoff_timeMass_measurable N V hV
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ (fun x => Q (t, x)) ≤
        ENNReal.ofReal 2 * fractionalEnergy s N N
            (fun x => V (t, x)) +
          ENNReal.ofReal A *
            (∫⁻ x in N, ENNReal.ofReal (V (t, x) ^ 2)) := by
    filter_upwards [hlocalV] with t htlocal
    let vₜ : Space d → ℝ := fun x => V (t, x)
    let wₜ : Space d → ℝ := fun x => eta x * vₜ x
    have hvₜ : Measurable vₜ :=
      hV.comp (measurable_const.prodMk measurable_id)
    have hcut := henergy vₜ htlocal
    have hglobalEq := nestedBallCutoff_globalEnergy_eq_realIntegral s wₜ hcut.1
    have hregionalRealEq := nestedBallCutoff_regionalEnergy_eq_realIntegral
      s N hN vₜ hvₜ htlocal.2.2
    have hregionalNonneg :
        0 ≤ ∫ z in N ×ˢ N, (gagliardoDifference s vₜ z) ^ 2 :=
      integral_nonneg (fun z => sq_nonneg (gagliardoDifference s vₜ z))
    have hmassEq : ENNReal.ofReal (∫ x in N, vₜ x ^ 2) =
        ∫⁻ x in N, ENNReal.ofReal (vₜ x ^ 2) :=
      ofReal_integral_eq_lintegral_ofReal htlocal.2.1.integrable_sq
        (Filter.Eventually.of_forall fun x => sq_nonneg (vₜ x))
    have hmassNonneg : 0 ≤ ∫ x in N, vₜ x ^ 2 :=
      integral_nonneg (fun x => sq_nonneg (vₜ x))
    have hreal := hcut.2
    have hsumNonneg :
        0 ≤ 2 * (∫ z in N ×ˢ N,
          (gagliardoDifference s vₜ z) ^ 2) :=
      mul_nonneg (by norm_num) hregionalNonneg
    have hmassTermNonneg :
        0 ≤ A * (∫ x in N, vₜ x ^ 2) :=
      mul_nonneg hAmul hmassNonneg
    calc
      fractionalEnergy s univ univ (fun x => Q (t, x)) =
          ENNReal.ofReal (∫ z : Space d × Space d,
            (gagliardoDifference s wₜ z) ^ 2) := by
        exact hglobalEq
      _ ≤ ENNReal.ofReal
          (2 * (∫ z in N ×ˢ N,
            (gagliardoDifference s vₜ z) ^ 2) +
            A * (∫ x in N, vₜ x ^ 2)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal 2 * fractionalEnergy s N N vₜ +
          ENNReal.ofReal A * (∫⁻ x in N, ENNReal.ofReal (vₜ x ^ 2)) := by
        rw [ENNReal.ofReal_add hsumNonneg hmassTermNonneg,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_mul hAmul, hregionalRealEq, hmassEq]
  have hIntegratedV :
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => Q (t, x))) ≤
        ENNReal.ofReal 2 *
          (∫⁻ t in I, fractionalEnergy s N N
            (fun x => V (t, x))) +
        ENNReal.ofReal A *
          (∫⁻ t in I, ∫⁻ x in N,
            ENNReal.ofReal (V (t, x) ^ 2)) := by
    calc
      _ ≤ ∫⁻ t in I,
          ENNReal.ofReal 2 * fractionalEnergy s N N
              (fun x => V (t, x)) +
            ENNReal.ofReal A *
              (∫⁻ x in N, ENNReal.ofReal (V (t, x) ^ 2)) :=
        lintegral_mono_ae hpoint
      _ = _ := by
        have hfirst : Measurable (fun t : ℝ =>
            ENNReal.ofReal 2 * fractionalEnergy s N N
              (fun x => V (t, x))) :=
          measurable_const.mul hRegionalMeas
        rw [lintegral_add_left hfirst,
          lintegral_const_mul _ hRegionalMeas,
          lintegral_const_mul _ hMassMeas]
  exact hIntegratedV

private theorem nestedBallCutoff_model_product
    {d : ℕ} (I : Set ℝ) (Ω N : Set (Space d)) (hΩ : MeasurableSet Ω) (hN : MeasurableSet N)
    (V : SpaceTime d → ℝ) (hV : Measurable V) (hVL2 : MemLp V 2 (volume.restrict (I ×ˢ N)))
    (hVzeroN : V =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0)
    (eta : Space d → ℝ) (heta : Measurable eta) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hetaZero : ∀ x ∉ N, eta x = 0) :
    let Q := fun z : SpaceTime d => eta z.2 * V z
    Measurable Q ∧ MemLp Q 2 (volume.restrict (I ×ˢ univ)) ∧
      Q =ᵐ[volume.restrict (I ×ˢ (Ω ∩ N)ᶜ)] 0 := by
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let E := Ω ∩ N
  have hE : MeasurableSet E := hΩ.inter hN
  let S : Set (SpaceTime d) := univ ×ˢ N
  let Q : SpaceTime d → ℝ := fun z => eta z.2 * V z
  have hQ : Measurable Q :=
    (heta.comp measurable_snd).mul hV
  have hindicator : MemLp (S.indicator V) 2 μ := by
    apply (memLp_indicator_iff_restrict (MeasurableSet.univ.prod hN).nullMeasurableSet).2
    rw [nestedBallCutoff_restrict_spatial_set I N hN]
    exact hVL2
  have hQL2 : MemLp Q 2 μ := by
    apply hindicator.of_le hQ.aestronglyMeasurable
    filter_upwards [] with z
    by_cases hz : z ∈ S
    · have hxN : z.2 ∈ N := hz.2
      rcases hrange z.2 with ⟨hη0, hη1⟩
      simpa only [Q, Set.indicator_of_mem hz, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg hη0] using
        mul_le_of_le_one_left (abs_nonneg (V z)) hη1
    · have hxN : z.2 ∉ N := by
        intro hx
        exact hz ⟨mem_univ _, hx⟩
      simpa only [Q, Set.indicator_of_notMem hz, hetaZero z.2 hxN,
        zero_mul, norm_zero] using (le_refl (0 : ℝ))
  have hVzeroRegion : V =ᵐ[μ.restrict (univ ×ˢ (N \ Ω))] 0 := by
    rw [nestedBallCutoff_restrict_spatial_set I (N \ Ω) (hN.diff hΩ)]
    exact hVzeroN
  have hzcond : ∀ᵐ z ∂μ, z.2 ∈ N \ Ω → V z = 0 := by
    have hz' := (ae_restrict_iff'
      (MeasurableSet.univ.prod (hN.diff hΩ))).1 hVzeroRegion
    simpa only [Set.mem_prod, Set.mem_univ, true_and, Pi.zero_apply] using hz'
  have hQzero : Q =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    rw [← nestedBallCutoff_restrict_spatial_set I Eᶜ hE.compl]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hE.compl),
      hzcond.filter_mono (ae_mono Measure.restrict_le_self)] with z hz hcond
    by_cases hxN : z.2 ∈ N
    · have hxΩ : z.2 ∉ Ω := fun hx => hz.2 ⟨hx, hxN⟩
      simp only [Q, hcond ⟨hxN, hxΩ⟩, mul_zero, Pi.zero_apply]
    · simp only [Q, hetaZero z.2 hxN, zero_mul, Pi.zero_apply]
  exact ⟨hQ, hQL2, hQzero⟩

private theorem nestedBallCutoff_transport_energy_path
    {d : ℕ} (s : ℝ) (I : Set ℝ) (E : Set (Space d))
    (Q : SpaceTime d → ℝ) (hQ : Measurable Q)
    (hQL2 : MemLp Q 2 (volume.restrict (I ×ˢ univ)))
    (hQEnergy : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => Q (t, x))) < ∞)
    (hQzero : Q =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0)
    (q : SpaceTime d → ℝ) (hq : Q =ᵐ[volume.restrict (I ×ˢ univ)] q) :
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∃ W : Lp (HsZero d s E) 2 (volume.restrict I),
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume] fun x => q (t, x)) ∧
      MemLp q 2 (volume.restrict (I ×ˢ univ)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => q (t, x))) =
        ∫⁻ t in I, fractionalEnergy s univ univ (fun x => Q (t, x)) := by
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hWmem := memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I E Q hQ hQL2.eLpNorm_lt_top hQEnergy hQzero
  have hWrep :=
    (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
      s I E Q hQ hQL2.eLpNorm_lt_top hQEnergy hQzero).2
  let W : Lp (HsZero d s E) 2 (volume.restrict I) :=
    hWmem.toLp (fun t => zeroExteriorEnergyGraphSection s E Q t)
  have hWrepQ : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => Q (t, x)) := by
    filter_upwards [hWmem.coeFn_toLp, hWrep] with t hto hrep
    rw [hto]
    exact hrep
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => Q (t, x)) =ᵐ[volume] (fun x => q (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hq
  refine ⟨W, ?_, hQL2.ae_eq hq, ?_⟩
  · filter_upwards [hWrepQ, hslices] with t hrep hslice
    exact hrep.trans hslice
  · apply lintegral_congr_ae
    filter_upwards [hslices] with t hslice
    exact fractionalEnergy_congr_ae s univ univ hslice.symm

/-- The same actual nested cutoff provides the energy path and the bounded
spatial test operator. Constants, cutoff and ambient multiplier precede the
interval, domain, kernel and public solution. Both the path and legal tensor
tests are constructed from original data; no time energy balance or absorption
is asserted here. -/
theorem publicWeak_nestedBallCutoff_testingPath_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cenergy : ℝ, 0 < Cenergy ∧
        ∀ (x₀ : Space d) (rho sigma R : ℝ),
          0 ≤ rho → rho < sigma → sigma ≤ R → 0 < R →
          ∃ eta : Space d → ℝ,
            ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
            (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
            HasCompactSupport eta ∧
            tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
            LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
            ∃ M : Hs d s →L[ℝ] Hs d s,
              (∀ v : Hs d s,
                (Hs.toL2 s (M v) : Space d → ℝ) =ᵐ[volume]
                  (fun x => eta x * Hs.toL2 s v x)) ∧
              (∀ v : Hs d s, ‖M v‖ ≤
                Real.sqrt (2 + Cenergy * (sigma - rho) ^ (-2 * s)) * ‖v‖) ∧
            ∀ (a b : ℝ), a < b →
              ∀ (Ω : Set (Space d)), IsOpen Ω →
                ∀ (K : Kernel d) (u f : SpaceTime d → ℝ),
                  IsWeakSolution s K (Ioo a b)
                    (Ω ∩ Metric.ball x₀ R) u f →
                  u =ᵐ[volume.restrict
                    (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
                  let I : Set ℝ := Ioo a b
                  let N : Set (Space d) := Metric.ball x₀ sigma
                  let E : Set (Space d) := Ω ∩ N
                  letI : NormedAddCommGroup (HsZero d s E) := inferInstance
                  letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
                  ∃ M_E : HsZero d s E →L[ℝ] HsZero d s E,
                    (∀ v : HsZero d s E,
                      (Hs.toL2 s (M_E v : Hs d s) : Space d → ℝ) =ᵐ[volume]
                        (fun x => eta x * Hs.toL2 s (v : Hs d s) x)) ∧
                    (∀ v : HsZero d s E, ‖M_E v‖ ≤
                      Real.sqrt (2 + Cenergy * (sigma - rho) ^ (-2 * s)) * ‖v‖) ∧
                    (∀ v : HsZero d s E, (M_E v : Hs d s) = M (v : Hs d s)) ∧
                    (∀ (F : Set (Space d)) (hEF : E ⊆ F), MeasurableSet F →
                      Bornology.IsBounded F → ∀ (J : Set ℝ) (v : HsZero d s E)
                        (ζ : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) ζ →
                        HasCompactSupport ζ → tsupport ζ ⊆ J →
                        IsWeakTestFunction s J F
                          (fun z => ζ z.1 * energyTestRep
                            (hsZeroDomainInclusionCLM s hEF (M_E v)) z.2)
                          (fun z => deriv ζ z.1 * energyTestRep
                            (hsZeroDomainInclusionCLM s hEF (M_E v)) z.2)) ∧
                  ∃ W : Lp (HsZero d s E) 2 (volume.restrict I),
                    (∀ᵐ t ∂volume.restrict I,
                      (Hs.toL2 s
                        ((W : ℝ → HsZero d s E) t : Hs d s) : Space d → ℝ) =ᵐ[volume]
                        (fun x => eta x * u (t, x))) ∧
                    AEStronglyMeasurable
                      (fun z : SpaceTime d => eta z.2 * u z)
                      (volume.restrict (I ×ˢ univ)) ∧
                    MemLp (fun z : SpaceTime d => eta z.2 * u z) 2
                      (volume.restrict (I ×ˢ univ)) ∧
                    (∫⁻ t in I, fractionalEnergy s univ univ
                      (fun x => eta x * u (t, x))) < ∞ ∧
                    (∫⁻ t in I, fractionalEnergy s univ univ
                      (fun x => eta x * u (t, x))) ≤
                      ENNReal.ofReal 2 *
                        (∫⁻ t in I, fractionalEnergy s N N
                          (fun x => u (t, x))) +
                      ENNReal.ofReal
                          (Cenergy * (sigma - rho) ^ (-2 * s)) *
                        (∫⁻ t in I, ∫⁻ x in N,
                          ENNReal.ofReal (u (t, x) ^ 2)) := by
  obtain ⟨Cchi, hCchi, Cenergy, hCenergy, hcutoff⟩ :=
    exists_nested_ball_cutoff_energy_multiplier hd hs0 hs1
  refine ⟨Cchi, hCchi, Cenergy, hCenergy, ?_⟩
  intro x₀ rho sigma R hrho hrs hSigmaR hR
  obtain ⟨eta, heta, hrange, hone, hcompact, houter, hlip, henergy, M, hM⟩ :=
    hcutoff x₀ rho sigma hrho hrs
  refine ⟨eta, heta, hrange, hone, hcompact, houter, hlip, M, hM.1, hM.2.1, ?_⟩
  intro a b hab Ω hΩ K u f hu hzero
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ sigma
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let E : Set (Space d) := Ω ∩ N
  obtain ⟨M_E, hME⟩ := hM.2.2 E
  refine ⟨M_E, hME.1, hME.2.1, hME.2.2.1, hME.2.2.2, ?_⟩
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hNsubR : N ⊆ Metric.ball x₀ R := by
    intro x hx
    change dist x x₀ < R
    have hx' : dist x x₀ < sigma := hx
    linarith
  have hNDsub : N \ D ⊆ Metric.ball x₀ R \ Ω := by
    intro x hx
    refine ⟨hNsubR hx.1, ?_⟩
    intro hxΩ
    exact hx.2 ⟨hxΩ, hNsubR hx.1⟩
  have hNΩsub : N \ Ω ⊆ Metric.ball x₀ R \ Ω := by
    intro x hx
    exact ⟨hNsubR hx.1, hx.2⟩
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right hNDsub) hzero
  have hdata := publicWeak_localZero_regionalData
    hd hs0 a b K D N u f hu hN hzeroN
  have hum : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  let V : SpaceTime d → ℝ := hum.mk u
  have hV : Measurable V := hum.measurable_mk
  have heq : u =ᵐ[volume.restrict (I ×ˢ univ)] V := hum.ae_eq_mk
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  have hle (F : Set (Space d)) : volume.restrict (I ×ˢ F) ≤ μ :=
    Measure.restrict_mono (prod_mono_right (subset_univ F)) le_rfl
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ N)) :=
    hdata.1.ae_eq (heq.filter_mono (ae_mono (hle N)))
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hregionalEq :
      (∫⁻ t in I, fractionalEnergy s N N
        (fun x => V (t, x))) =
      (∫⁻ t in I, fractionalEnergy s N N
        (fun x => u (t, x))) := by
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact fractionalEnergy_congr_ae s N N ht.symm
  have hlocalV : ∀ᵐ t ∂volume.restrict I,
      MemLocalEnergy s N N (fun x => V (t, x)) := by
    filter_upwards [hdata.2.2, hslices] with t htlocal htuV
    refine ⟨(hV.comp (measurable_const.prodMk measurable_id)).aemeasurable.restrict,
      htlocal.2.1.ae_eq (htuV.filter_mono (ae_mono Measure.restrict_le_self)), ?_⟩
    rw [← fractionalEnergy_congr_ae s N N htuV]
    exact htlocal.2.2
  let A : ℝ := Cenergy * (sigma - rho) ^ (-2 * s)
  have hAmul : 0 ≤ A := mul_nonneg hCenergy.le (Real.rpow_nonneg (sub_nonneg.mpr hrs.le) _)
  let Q : SpaceTime d → ℝ := fun z => eta z.2 * V z
  have hetaZero : ∀ x ∉ N, eta x = 0 := by
    intro x hx
    by_contra hη
    have hxT : x ∈ tsupport eta :=
      subset_tsupport eta (Function.mem_support.mpr hη)
    have hxmid := houter hxT
    apply hx
    change dist x x₀ < sigma
    have hxmid' : dist x x₀ < (rho + sigma) / 2 := hxmid
    linarith only [hrs, hxmid']
  have hMassVFinite := nestedBallCutoff_product_square_mass_finite
    I N V hV hVL2
  have hMassEq :
      (∫⁻ t in I, ∫⁻ x in N, ENNReal.ofReal (V (t, x) ^ 2)) =
      (∫⁻ t in I, ∫⁻ x in N, ENNReal.ofReal (u (t, x) ^ 2)) := by
    apply lintegral_congr_ae
    filter_upwards [hslices] with t htuV
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae htuV] with x hx
    rw [hx]
  have hMassFinite :
      (∫⁻ t in I, ∫⁻ x in N, ENNReal.ofReal (u (t, x) ^ 2)) < ∞ := by
    rw [← hMassEq]
    exact hMassVFinite
  have hVzeroN : V =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0 := by
    have hheq : u =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] V :=
      heq.filter_mono (ae_mono (hle (N \ Ω)))
    have hzeroNΩ : u =ᵐ[volume.restrict (I ×ˢ (N \ Ω))] 0 :=
      ae_restrict_of_ae_restrict_of_subset (prod_mono_right hNΩsub) hzero
    exact hheq.symm.trans hzeroNΩ
  obtain ⟨hQ, hQL2, hQzero⟩ := nestedBallCutoff_model_product I Ω N hΩ.measurableSet hN
    V hV hVL2 hVzeroN eta heta.continuous.measurable hrange hetaZero
  have hIntegratedV := nestedBallCutoff_integrated_model_bound s A hAmul I N hN V hV
    eta hlocalV henergy
  have hIntegrated :
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => Q (t, x))) ≤
        ENNReal.ofReal 2 *
          (∫⁻ t in I, fractionalEnergy s N N
            (fun x => u (t, x))) +
        ENNReal.ofReal A *
          (∫⁻ t in I, ∫⁻ x in N,
            ENNReal.ofReal (u (t, x) ^ 2)) := by
    rw [hregionalEq, hMassEq] at hIntegratedV
    exact hIntegratedV
  have hRhsFinite :
      ENNReal.ofReal 2 *
          (∫⁻ t in I, fractionalEnergy s N N
            (fun x => u (t, x))) +
        ENNReal.ofReal A *
          (∫⁻ t in I, ∫⁻ x in N,
            ENNReal.ofReal (u (t, x) ^ 2)) < ∞ := by
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdata.2.1,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMassFinite⟩
  have hQEnergy :
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => Q (t, x))) < ∞ :=
    lt_of_le_of_lt hIntegrated hRhsFinite
  have hQactual : Q =ᵐ[μ] (fun z => eta z.2 * u z) := by
    filter_upwards [heq] with z hz
    change eta z.2 * V z = eta z.2 * u z
    rw [hz]
  obtain ⟨W, hactualRep, hactualL2, hactualEnergyEq⟩ :=
    nestedBallCutoff_transport_energy_path s I E Q hQ hQL2 hQEnergy hQzero _ hQactual
  exact ⟨W, hactualRep, hactualL2.aestronglyMeasurable, hactualL2,
    hactualEnergyEq.trans_lt hQEnergy, hactualEnergyEq.trans_le hIntegrated⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
