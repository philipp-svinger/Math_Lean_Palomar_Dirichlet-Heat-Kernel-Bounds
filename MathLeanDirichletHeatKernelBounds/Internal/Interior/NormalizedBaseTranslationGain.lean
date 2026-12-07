/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedBaseCutoffEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTranslation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual original signed-PDE first-difference seed. This is only a local
joint-spacetime L² translation estimate from the fixed-cutoff base energy; it
does not assert a Besov bootstrap or Hölder conclusion. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem normalizedBaseTranslation_spacetimeShiftPreserving
    {d : ℕ} (I : Set ℝ) (h : Space d) :
    MeasurePreserving (fun z : SpaceTime d => (z.1, z.2 + h))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  exact (MeasurePreserving.id (volume.restrict I)).prod
    (measurePreserving_add_right (volume : Measure (Space d)) h)

private theorem normalizedBaseTranslation_energy_aemeasurable
    {d : ℕ} (s : ℝ) (I : Set ℝ) (v : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    AEMeasurable (fun t => fractionalEnergy s Set.univ Set.univ
      (fun x => v (t, x))) (volume.restrict I) := by
  let V : SpaceTime d → ℝ := hv.mk v
  have hV : Measurable V := hv.measurable_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => v (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict (D := Set.univ) hv.ae_eq_mk
  have hmodel : Measurable (fun t =>
      fractionalEnergy s Set.univ Set.univ (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hintegrand : Measurable
        (fun z : ℝ × Space d × Space d =>
          ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
            ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hintegrand.lintegral_prod_right
  apply hmodel.aemeasurable.congr
  filter_upwards [hsections] with t ht
  exact fractionalEnergy_congr_ae s Set.univ Set.univ ht.symm

private theorem normalizedBaseTranslation_norm_sq_eq_lintegral
    {d : ℕ} (I : Set ℝ) (v : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    (eLpNorm v 2 (volume.restrict (I ×ˢ Set.univ))) ^ 2 =
      ∫⁻ z, ENNReal.ofReal (v z ^ 2) ∂volume.restrict (I ×ˢ Set.univ) := by
  have hp := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num : (2 : NNReal) ≠ 0) hv
  norm_num at hp
  rw [hp]
  apply lintegral_congr_ae
  filter_upwards [] with z
  rw [← eNorm_pow, Real.eNorm_eq_ofReal (sq_nonneg _)]

/-- Integrate the concrete spatial Hˢ translation estimate over time. The
finite extended energy is an input, so every `toReal` is taken only after its
finiteness has been recorded. -/
private theorem normalizedBaseTranslation_timeIntegrated
    {d : ℕ} (_hd : 0 < d) {s : ℝ} (_hs0 : 0 < s) (_hs1 : s < 1)
    (Ctrans : ℝ) (hCtrans : 0 < Ctrans)
    (htranslation : ∀ (v : Space d → ℝ) (hv : MemHs s v) (h : Space d),
      ‖Hs.toL2 s (Hs.translate s h (Hs.ofMemHs s v hv)) -
        Hs.toL2 s (Hs.ofMemHs s v hv)‖ ^ 2 ≤
        Ctrans * ‖h‖ ^ (2 * s) *
          (fractionalEnergy s Set.univ Set.univ v).toReal)
    (I : Set ℝ) (v : SpaceTime d → ℝ)
    (hv : MemLp v 2 (volume.restrict (I ×ˢ Set.univ)))
    (hHs : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => v (t, x)))
    (hE : (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
      (fun x => v (t, x))) < ∞) :
    Integrable (fun t => (fractionalEnergy s Set.univ Set.univ
      (fun x => v (t, x))).toReal) (volume.restrict I) ∧
    ∀ h : Space d,
      MemLp (fun z : SpaceTime d => v (z.1, z.2 + h) - v z) 2
        (volume.restrict (I ×ˢ Set.univ)) ∧
      (eLpNorm (fun z : SpaceTime d => v (z.1, z.2 + h) - v z) 2
        (volume.restrict (I ×ˢ Set.univ))) ^ 2 ≤
        ENNReal.ofReal (Ctrans * ‖h‖ ^ (2 * s) *
          (∫ t in I, (fractionalEnergy s Set.univ Set.univ
            (fun x => v (t, x))).toReal)) := by
  let E : ℝ → ℝ≥0∞ := fun t =>
    fractionalEnergy s Set.univ Set.univ (fun x => v (t, x))
  have hEm : AEMeasurable E (volume.restrict I) :=
    normalizedBaseTranslation_energy_aemeasurable s I v hv.aestronglyMeasurable
  have hEI : Integrable (fun t => (E t).toReal) (volume.restrict I) :=
    integrable_toReal_of_lintegral_ne_top hEm hE.ne
  have hEae : ∀ᵐ t ∂volume.restrict I, E t < ∞ := by
    filter_upwards [hHs] with t ht
    exact ht.2
  have hEreal : ENNReal.ofReal (∫ t in I, (E t).toReal) = ∫⁻ t in I, E t := by
    rw [integral_toReal hEm hEae, ENNReal.ofReal_toReal hE.ne]
  refine ⟨hEI, ?_⟩
  intro h
  let a : ℝ := Ctrans * ‖h‖ ^ (2 * s)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact mul_nonneg hCtrans.le (Real.rpow_nonneg (norm_nonneg _) _)
  let delta : SpaceTime d → ℝ := fun z => v (z.1, z.2 + h) - v z
  have hshift : MemLp (fun z : SpaceTime d => v (z.1, z.2 + h)) 2
      (volume.restrict (I ×ˢ Set.univ)) := by
    simpa only [Function.comp_def] using
      hv.comp_measurePreserving (normalizedBaseTranslation_spacetimeShiftPreserving I h)
  have hdelta : MemLp delta 2 (volume.restrict (I ×ˢ Set.univ)) :=
    hshift.sub hv
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      (∫⁻ x : Space d, ENNReal.ofReal (delta (t, x) ^ 2)) ≤
        ENNReal.ofReal a * E t := by
    filter_upwards [hHs] with t ht
    have hspatial := htranslation (fun x => v (t, x)) ht h
    calc
      _ = ENNReal.ofReal
          (‖Hs.toL2 s (Hs.translate s h
              (Hs.ofMemHs s (fun x => v (t, x)) ht)) -
            Hs.toL2 s (Hs.ofMemHs s (fun x => v (t, x)) ht)‖ ^ 2) := by
          simpa only [delta, add_comm] using
            translation_L2_lintegral_sq_concrete s (fun x => v (t, x)) ht h
      _ ≤ ENNReal.ofReal (a * (E t).toReal) :=
          ENNReal.ofReal_le_ofReal hspatial
      _ = _ := by
          rw [ENNReal.ofReal_mul ha, ENNReal.ofReal_toReal ht.2.ne]
  have hjoint :
      (∫⁻ z, ENNReal.ofReal (delta z ^ 2)
        ∂volume.restrict (I ×ˢ Set.univ)) ≤
        ENNReal.ofReal a * ∫⁻ t in I, E t := by
    have hdm := (hdelta.aestronglyMeasurable.aemeasurable.pow_const 2).ennreal_ofReal
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hdm ⊢
    rw [lintegral_prod _ hdm]
    calc
      _ ≤ ∫⁻ t in I, ENNReal.ofReal a * E t := lintegral_mono_ae hpoint
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ⟨hdelta, ?_⟩
  change (eLpNorm delta 2 (volume.restrict (I ×ˢ Set.univ))) ^ 2 ≤ _
  rw [normalizedBaseTranslation_norm_sq_eq_lintegral I delta
    hdelta.aestronglyMeasurable]
  calc
    _ ≤ ENNReal.ofReal a * ∫⁻ t in I, E t := hjoint
    _ = ENNReal.ofReal (a * (∫ t in I, (E t).toReal)) := by
        rw [ENNReal.ofReal_mul ha, hEreal]

/-- The original signed normalized weak solution yields an actual first
spatial difference in joint `L²` on `(-1/4,0) × B_(1/16)`. The data constant
is selected before the kernel, solution, or shift. -/
theorem publicWeak_normalized_base_translation_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cdata : ℝ, 0 < Cdata ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
      ∀ (h : Space d), ‖h‖ ≤ (1 : ℝ) / 16 →
      let J : Set ℝ := Ioo (-(1 : ℝ) / 4) 0
      let B : Set (Space d) := ball (0 : Space d) (1 / 16 : ℝ)
      let delta : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
      MemLp delta 2 ((volume : Measure (SpaceTime d)).restrict (J ×ˢ B)) ∧
      (eLpNorm delta 2 ((volume : Measure (SpaceTime d)).restrict (J ×ˢ B))) ^ 2 ≤
        ENNReal.ofReal (Cdata * ‖h‖ ^ (2 * s) *
          (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) ^ 2) := by
  obtain ⟨Cbase, hCbase, hbase⟩ :=
    publicWeak_normalized_base_cutoff_energy hd hs0 hs1 hlambda hLambda
  obtain ⟨Ctrans, hCtrans, htranslation⟩ := translation_L2_bound hd hs0 hs1
  let Cdata : ℝ := Cbase * Ctrans
  have hCdata : 0 < Cdata := by dsimp [Cdata]; positivity
  refine ⟨Cdata, hCdata, ?_⟩
  intro K hK u hu hlocal htail h hh
  let J : Set ℝ := Ioo (-(1 : ℝ) / 4) 0
  let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
  let f : SpaceTime d → ℝ := fun z => eta z.2 * u z
  let S : ℝ := (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
  have henergy := hbase hK hu hlocal htail
  rcases henergy with ⟨hfLp, hfHs, hfFinite, _hfExtBound, _hfInt, hfRealBound⟩
  have hfRealBound' :
      (∫ t in J, (fractionalEnergy s Set.univ Set.univ
        (fun x => f (t, x))).toReal) ≤ Cbase * (1 + S) ^ 2 := by
    simpa only [J, f, eta, S] using hfRealBound
  obtain ⟨_, hdiff⟩ := normalizedBaseTranslation_timeIntegrated
    hd hs0 hs1 Ctrans hCtrans htranslation J f hfLp hfHs hfFinite
  obtain ⟨hdelta, hdeltaBound⟩ := hdiff h
  let B : Set (Space d) := ball (0 : Space d) (1 / 16 : ℝ)
  let mu : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (J ×ˢ B)
  let deltaU : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  have hsubset : J ×ˢ B ⊆ J ×ˢ Set.univ :=
    prod_mono_right (subset_univ B)
  have hlocalAE :
      (fun z : SpaceTime d => f (z.1, z.2 + h) - f z) =ᵐ[mu] deltaU := by
    filter_upwards [ae_restrict_mem
      (isOpen_Ioo.measurableSet.prod Metric.isOpen_ball.measurableSet)] with z hz
    have hxlt : ‖z.2‖ < (1 : ℝ) / 16 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hz.2
    have hxshift : ‖z.2 + h‖ ≤ (1 : ℝ) / 8 := by
      calc
        ‖z.2 + h‖ ≤ ‖z.2‖ + ‖h‖ := norm_add_le _ _
        _ ≤ (1 : ℝ) / 16 + 1 / 16 := add_le_add (le_of_lt hxlt) hh
        _ = (1 : ℝ) / 8 := by norm_num
    have hxclosed : z.2 ∈ Metric.closedBall (0 : Space d) ((1 / 4 : ℝ) / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith only [hxlt]
    have hxshiftClosed : z.2 + h ∈
        Metric.closedBall (0 : Space d) ((1 / 4 : ℝ) / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      norm_num at hxshift ⊢
      exact hxshift
    change eta (z.2 + h) * u (z.1, z.2 + h) -
      eta z.2 * u (z.1, z.2) =
      u (z.1, z.2 + h) - u (z.1, z.2)
    dsimp only [eta]
    rw [ballCutoff_one (0 : Space d) (1 / 4) (by norm_num) hxshiftClosed,
      ballCutoff_one (0 : Space d) (1 / 4) (by norm_num) hxclosed]
    ring
  have hdeltaLocal : MemLp deltaU 2 mu :=
    MemLp.ae_eq hlocalAE
      (hdelta.mono_measure (Measure.restrict_mono hsubset le_rfl))
  have hlocalBound :
      (eLpNorm deltaU 2 mu) ^ 2 ≤
        ENNReal.ofReal (Cdata * ‖h‖ ^ (2 * s) * (1 + S) ^ 2) := by
    have hglobalBound :
        (eLpNorm (fun z : SpaceTime d => f (z.1, z.2 + h) - f z) 2
          (volume.restrict (J ×ˢ Set.univ))) ^ 2 ≤
        ENNReal.ofReal (Cdata * ‖h‖ ^ (2 * s) * (1 + S) ^ 2) := by
      calc
        _ ≤ ENNReal.ofReal (Ctrans * ‖h‖ ^ (2 * s) *
            (∫ t in J, (fractionalEnergy s Set.univ Set.univ
              (fun x => f (t, x))).toReal)) := hdeltaBound
        _ ≤ ENNReal.ofReal (Ctrans * ‖h‖ ^ (2 * s) *
            (Cbase * (1 + S) ^ 2)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left hfRealBound'
            (mul_nonneg hCtrans.le (Real.rpow_nonneg (norm_nonneg _) _))
        _ = _ := by
          congr 1
          dsimp [Cdata]
          ring
    rw [← eLpNorm_congr_ae hlocalAE]
    exact (pow_le_pow_left₀ zero_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono hsubset le_rfl)) 2).trans
      hglobalBound
  simpa only [J, B, mu, deltaU, S] using ⟨hdeltaLocal, hlocalBound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
