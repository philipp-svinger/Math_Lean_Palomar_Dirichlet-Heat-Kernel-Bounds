/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSourceInterval
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RawForcedHalflineTests
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalForcedSignedDirichletWeightedBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.StationarySpacetimeNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyAbsolutePairBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryPublicTimeCancellation
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A stationary public weak adapter on a single spatial buffer and its scalar
half-line signed local bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem stationary_pair_aestronglyMeasurable
    {d : ℕ} {s lower upper : ℝ} {I : Set ℝ} {D : Set (Space d)}
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (huMeas : AEMeasurable u (volume : Measure (Space d)))
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s I D φ φt) :
    AEStronglyMeasurable (fun z : ℝ × Space d × Space d =>
      (u z.2.1 - u z.2.2) * (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
        (K0 z.2.1 z.2.2).toReal) (volume.restrict (I ×ˢ univ)) := by
  have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ univ) =
      (volume.restrict I).prod (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hproj :
      QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
        (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) ∧
      QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
        (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
    rw [htriple, spacetime_restrict_eq_prod, Measure.restrict_univ, space_pair_volume_eq_prod]
    exact ⟨QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      quasiMeasurePreserving_fst,
      QuasiMeasurePreserving.prodMap
        (MeasureTheory.QuasiMeasurePreserving.id _) quasiMeasurePreserving_snd⟩
  have hum : AEStronglyMeasurable (fun z : SpaceTime d => u z.2)
      (volume.restrict (I ×ˢ univ)) :=
    by
      rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
      exact huMeas.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  have hφm := hφ.1.1.aestronglyMeasurable
  have hKm : AEStronglyMeasurable (fun z : ℝ × Space d × Space d => (K0 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) := hK.1.ennreal_toReal.aestronglyMeasurable.restrict
  exact (((hum.comp_quasiMeasurePreserving hproj.1).sub
    (hum.comp_quasiMeasurePreserving hproj.2)).mul
      ((hφm.comp_quasiMeasurePreserving hproj.1).sub
        (hφm.comp_quasiMeasurePreserving hproj.2))).mul hKm

private theorem stationary_buffered_pair_integrable
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (D U : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hU : IsOpen U) (hclosure : closure D ⊆ U)
    (u : Space d → ℝ) (huMeas : AEMeasurable u (volume : Measure (Space d)))
    (hu : MemLocalEnergy s D U u) (hutail : weightedTailNorm s u < ⊤)
    (a b : ℝ) {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u z.2.1 - u z.2.2) * (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
        (K0 z.2.1 z.2.2).toReal) (volume.restrict (Ioo a b ×ˢ univ)) := by
  let I : Set ℝ := Ioo a b
  let f : ℝ × Space d × Space d → ℝ := fun z =>
    (u z.2.1 - u z.2.2) * (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K0 z.2.1 z.2.2).toReal
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hbD hU hclosure
  obtain ⟨C, _, hbound⟩ := localEnergy_testPair_absIntegral_hs_bound
    hd hs hlower hupper D U hbD hD.measurableSet hU.measurableSet hclosure
    δ hδ hsep u hu huMeas.restrict hutail
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hvnorm : Integrable (fun t => ‖v t‖) ((volume : Measure ℝ).restrict I) :=
    MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2) (Lp.memLp v).norm
  have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ univ) =
      (volume.restrict I).prod (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hfm : AEStronglyMeasurable f
      ((volume.restrict I).prod (volume : Measure (Space d × Space d))) := by
    have hm := stationary_pair_aestronglyMeasurable K0 hK u huMeas hφ
    rw [htriple] at hm
    exact hm
  have hrows : ∀ᵐ t ∂volume.restrict I,
      Integrable (fun z : Space d × Space d => f (t, z)) volume ∧
        (∫ z : Space d × Space d, ‖f (t, z)‖) ≤ C * ‖v t‖ := by
    filter_upwards [hv] with t ht
    have htest : MemHs s (fun x => φ (t, x)) :=
      (Hs.memHs_iff_exists_graph s _).2 ⟨(v t : Hs d s), ht⟩
    have htestzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, φ (t, x) = 0 := by
      have hrepD := ht.filter_mono
        (ae_mono (Measure.restrict_le_self (μ := (volume : Measure (Space d))) (s := Dᶜ)))
      filter_upwards [hrepD, HsZero.exterior_ae_zero s D (v t)] with x hx hz
      exact hx.symm.trans hz
    have hgraph : Hs.ofMemHs s (fun x => φ (t, x)) htest = (v t : Hs d s) :=
      (Hs.ofMemHs_eq_iff s _ htest (v t : Hs d s)).2 ht
    refine ⟨localEnergy_testPair_integrable hd hs hK hlower hupper 0 D U hbD
      hD.measurableSet hU.measurableSet hclosure δ hδ hsep u (fun x => φ (t, x)) hu
      huMeas.restrict hutail htest htestzero, ?_⟩
    have hb := hbound (fun _ : ℝ => K0) hK 0 (fun x => φ (t, x)) htest htestzero
    rw [hgraph] at hb
    simpa only [f, energyIntegrand, Real.norm_eq_abs, Submodule.norm_coe] using hb
  have hrowIntegrable : Integrable (fun t => ∫ z : Space d × Space d, ‖f (t, z)‖)
      (volume.restrict I) := by
    apply Integrable.mono' (hvnorm.const_mul C) hfm.norm.integral_prod_right'
    filter_upwards [hrows] with t ht
    have hn : 0 ≤ ∫ z : Space d × Space d, ‖f (t, z)‖ :=
      integral_nonneg fun z => norm_nonneg (f (t, z))
    have houter : ‖(∫ z : Space d × Space d, ‖f (t, z)‖)‖ =
        ∫ z : Space d × Space d, ‖f (t, z)‖ := by
      calc
        _ = |(∫ z : Space d × Space d, ‖f (t, z)‖)| := Real.norm_eq_abs _
        _ = _ := abs_of_nonneg hn
    exact houter.le.trans ht.2
  change Integrable f (volume.restrict (I ×ˢ univ))
  rw [htriple]
  exact (integrable_prod_iff hfm).2 ⟨hrows.mono (fun _ ht => ht.1), hrowIntegrable⟩

/-- The spatial equation for a raw stationary profile gives the full public
weak equation on a bounded open set with a single open energy buffer. -/
theorem stationary_isWeakSolution_of_buffered_energyForm_eq_source
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (D U : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hU : IsOpen U) (hclosure : closure D ⊆ U)
    (u : Space d → ℝ) (huMeas : AEMeasurable u (volume : Measure (Space d)))
    (huDU : MemLocalEnergy s D U u) (hutail : weightedTailNorm s u < ⊤)
    (f : Space d → ℝ)
    (hf : MemLp f ⊤ ((volume : Measure (Space d)).restrict D))
    (hform : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) :
    ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D
        (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2) := by
  intro a b hab
  let I : Set ℝ := Ioo a b
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μD : Measure (Space d) := (volume : Measure (Space d)).restrict D
  let : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have htimevol : ((volume : Measure ℝ).restrict I) univ < ⊤ := measure_lt_top _ _
  have hfProd : MemLp (fun z : SpaceTime d => f z.2) ⊤ (μI.prod μD) :=
    hf.comp_snd μI
  have hfMeas : AEStronglyMeasurable (fun z : SpaceTime d => f z.2)
      (volume.restrict (I ×ˢ D)) := by
    simpa only [spacetime_restrict_eq_prod I D] using hfProd.aestronglyMeasurable
  have hnorms := energyRepresentative_mixedNorms D (a := a) (b := b)
    (fun z : SpaceTime d => u z.2)
    (fun _ : ℝ => huDU.2.1.toLp u)
    continuousOn_const (fun _ _ => ⟨huDU.2.1, rfl⟩)
  have henergy : (∫⁻ t in I, fractionalEnergy s D U u) < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top huDU.2.2 htimevol
  have htail : (∫⁻ t in I, weightedTailNorm s u) < ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hutail htimevol
  have huProd : AEStronglyMeasurable (fun z : SpaceTime d => u z.2)
      (volume.restrict (I ×ˢ univ)) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact huMeas.aestronglyMeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_snd
  refine ⟨isOpen_Ioo, hD, hbD, huProd, hfMeas, hnorms.1, hnorms.2,
    ⟨U, hU, hclosure, henergy⟩, htail, ?_⟩
  intro φ φt hφ
  have htime := stationary_publicTest_time_pairing_eq_zero hd hs0 hs1 hab
    D hD hbD u huDU.2.1 φ φt hφ
  have hpair := stationary_buffered_pair_integrable hd hs0 hlower hupper
    K0 hK D U hD hbD hU hclosure u huMeas huDU hutail a b hφ
  have hφRestrict : MemLp φ 2 (volume.restrict (I ×ˢ D)) :=
    hφ.1.1.mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have hφProd : MemLp (fun z : SpaceTime d => φ z) 2 (μI.prod μD) := by
    simpa only [spacetime_restrict_eq_prod I D] using hφRestrict
  have hφOne : MemLp (fun z : SpaceTime d => φ z) 1 (μI.prod μD) :=
    hφProd.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hsourceProd : Integrable (fun z : SpaceTime d => f z.2 * φ z) (μI.prod μD) :=
    hfProd.integrable_mul hφOne
  have hsource : Integrable (fun z : SpaceTime d => f z.2 * φ z)
      (volume.restrict (I ×ˢ D)) := by
    simpa only [spacetime_restrict_eq_prod I D] using hsourceProd
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨v, hv⟩ := publicTest_energyPath hφ
  have hEsource : (fun t => energyForm (fun _ : ℝ => K0) t u
      (fun x => φ (t, x))) =ᵐ[volume.restrict I]
      (fun t => ∫ x in D, f x * φ (t, x)) := by
    filter_upwards [hv] with t ht
    have hrep := energyForm_congr_ae (fun _ : ℝ => K0) t
      (Filter.EventuallyEq.rfl : u =ᵐ[volume] u) ht.symm
    have htestD : (fun x => φ (t, x)) =ᵐ[volume.restrict D]
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) :=
      ht.symm.filter_mono
        (ae_mono (Measure.restrict_le_self (μ := (volume : Measure (Space d)))
          (s := D)))
    have hsourceRep : (∫ x in D, f x * φ (t, x)) =
        ∫ x in D, f x * (Hs.toL2 s (v t : Hs d s)) x := by
      apply integral_congr_ae
      filter_upwards [htestD] with x hx
      exact congrArg (fun y : ℝ => f x * y) hx
    exact hrep.trans ((hform (v t)).trans hsourceRep.symm)
  refine ⟨htime.1, hsource, hpair, ?_⟩
  rw [htime.2, neg_zero, zero_add]
  exact integral_congr_ae hEsource

end MathLeanDirichletHeatKernelBounds.Internal.Variational

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem stationary_source_norm_le
    {d : ℕ} (I : Set ℝ) (D : Set (Space d))
    (hIfinite : (volume : Measure ℝ) I < ⊤)
    (hDfinite : (volume : Measure (Space d)) D < ⊤)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict D)) :
    MemLp (fun z : SpaceTime d => f z.2) ⊤ (volume.restrict (I ×ˢ D)) ∧
      (eLpNorm (fun z : SpaceTime d => f z.2) ⊤
        (volume.restrict (I ×ˢ D))).toReal ≤ (eLpNorm f ⊤ (volume.restrict D)).toReal := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr hIfinite.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDfinite.ne
  have hfProd := hf.comp_snd ((volume : Measure ℝ).restrict I)
  have hfTime : MemLp (fun z : SpaceTime d => f z.2) ⊤
      (volume.restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact hfProd
  have hfBound : ∀ᵐ x ∂volume.restrict D,
      ‖f x‖ ≤ (eLpNorm f ⊤ (volume.restrict D)).toReal := by
    filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx
    simpa only [toReal_eLpNorm] using hx
  have hbound : ∀ᵐ z ∂volume.restrict (I ×ˢ D),
      ‖f z.2‖ ≤ (eLpNorm f ⊤ (volume.restrict D)).toReal := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict I)
      (ν := (volume : Measure (Space d)).restrict D)).ae hfBound
  have hENN : eLpNorm (fun z : SpaceTime d => f z.2) ⊤
      (volume.restrict (I ×ˢ D)) ≤
        ENNReal.ofReal (eLpNorm f ⊤ (volume.restrict D)).toReal := by
    have h := eLpNorm_le_of_ae_bound (p := ⊤) hfTime.aestronglyMeasurable hbound
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN
  exact ⟨hfTime, hreal.trans_eq (ENNReal.toReal_ofReal ENNReal.toReal_nonneg)⟩

/-- The all-positive-dimension forced estimate on a smaller ball for a raw
stationary profile with a single energy buffer. -/
theorem stationary_forced_dirichlet_ae_local_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (U : Set (Space d)), IsOpen U → closure (ball x₀ R) ⊆ U →
      ∀ (u : Space d → ℝ), AEMeasurable u (volume : Measure (Space d)) →
      MemLocalEnergy s (ball x₀ R) U u →
      weightedTailNorm s u < ∞ →
      ∀ f : Space d → ℝ,
      MemLp f ⊤ (volume.restrict (Ω ∩ ball x₀ R)) →
      (∀ p : HsZero d s (Ω ∩ ball x₀ R),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ y in Ω ∩ ball x₀ R, f y * (Hs.toL2 s (p : Hs d s)) y) →
      u =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R \ Ω)] 0 →
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)),
        |u x| ≤ C *
          (R ^ (-(d : ℝ) / 2) *
            (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal +
            (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal +
            R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball x₀ R))).toReal) := by
  obtain ⟨C, hC, hphysical⟩ :=
    publicWeak_physical_forced_signed_local_bound_exists
      hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K0 hK x₀ R hR U hU hBU u huMeas huLocal hutail f hf hform hzeroSpace
  have hhalf : 0 < R / 2 := div_pos hR (by norm_num)
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hfullTime : (0 : ℝ) - R ^ (2 * s) < 0 := sub_neg.mpr hRpow
  have hDopen : IsOpen (Ω ∩ ball x₀ R) := hΩ.inter isOpen_ball
  have hDbounded : Bornology.IsBounded (Ω ∩ ball x₀ R) :=
    isBounded_ball.subset inter_subset_right
  have hclosure : closure (Ω ∩ ball x₀ R) ⊆ U :=
    (closure_mono inter_subset_right).trans hBU
  have huDU : MemLocalEnergy s (Ω ∩ ball x₀ R) U u :=
    ⟨huLocal.1, huLocal.2.1.mono_measure (Measure.restrict_mono_set volume inter_subset_right),
      (fractionalEnergy_mono s u inter_subset_right Subset.rfl).trans_lt huLocal.2.2⟩
  have hweak : IsWeakSolution s (fun _ => K0) (backwardInterval s 0 R)
      (Ω ∩ ball x₀ R) (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2) := by
    change IsWeakSolution s (fun _ => K0) (Ioo (0 - R ^ (2 * s)) 0)
      (Ω ∩ ball x₀ R) (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)
    exact stationary_isWeakSolution_of_buffered_energyForm_eq_source
      hd hs0 hs1 hlambda hLambda K0 hK (Ω ∩ ball x₀ R) U hDopen hDbounded hU
      hclosure u huMeas huDU hutail f hf hform (0 - R ^ (2 * s)) 0 hfullTime
  have hzero : (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict
      (backwardInterval s 0 R ×ˢ (ball x₀ R \ Ω))] 0 := by
    rw [spacetime_restrict_eq_prod]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict (backwardInterval s 0 R))
      (ν := (volume : Measure (Space d)).restrict (ball x₀ R \ Ω))).ae hzeroSpace
  have htail : tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hutail x₀ (R / 2) hhalf
  have hsourceData := stationary_source_norm_le
    (backwardInterval s 0 R) (Ω ∩ ball x₀ R)
    (by simpa only [backwardInterval] using (measure_Ioo_lt_top :
      (volume : Measure ℝ) (Ioo (0 - R ^ (2 * s)) 0) < ⊤))
    hDbounded.measure_lt_top f hf
  have hfTime : MemLp (fun z : SpaceTime d => f z.2) ⊤
      (volume.restrict (backwardInterval s 0 R ×ˢ (Ω ∩ ball x₀ R))) := hsourceData.1
  let H : ℝ := (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal +
    R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (Ω ∩ ball x₀ R))).toReal
  have hH : 0 ≤ H := add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg hRpow.le ENNReal.toReal_nonneg)
  have hforcingHeight : R ^ (2 * s) *
      (eLpNorm (fun z : SpaceTime d => f z.2) ⊤
        (volume.restrict (backwardInterval s 0 R ×ˢ (Ω ∩ ball x₀ R)))).toReal ≤ H :=
    (mul_le_mul_of_nonneg_left hsourceData.2 hRpow.le).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)
  have htailRealHeight : (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤ H :=
    le_add_of_nonneg_right (mul_nonneg hRpow.le ENNReal.toReal_nonneg)
  have htailHeight : ∀ᵐ t ∂volume.restrict (backwardInterval s 0 R),
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) t ≤ ENNReal.ofReal H := by
    apply Filter.Eventually.of_forall
    intro t
    change tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 ≤ ENNReal.ofReal H
    exact (le_of_eq (ENNReal.ofReal_toReal htail.ne).symm).trans
      (ENNReal.ofReal_le_ofReal htailRealHeight)
  have hbound := hphysical Ω hΩ (fun _ => K0) hK 0 x₀ R hR
    (fun z : SpaceTime d => u z.2) (fun z : SpaceTime d => f z.2)
    hweak hzero hfTime H hH hforcingHeight htailHeight
  change ∀ᵐ z ∂volume.restrict
      (centeredCylinder s (univ : Set (Space d)) 0 x₀ (R / 2)),
      |u z.2| ≤ C * (R ^ (-(d : ℝ) / 2 - s) *
        (eLpNorm (fun z : SpaceTime d => u z.2) 2
          (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal + H)
    at hbound
  have huL2 := huLocal.2.1
  have hnorm : (eLpNorm (fun z : SpaceTime d => u z.2) 2
      (volume.restrict (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal =
        R ^ s * (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal := by
    simpa only [centeredCylinder, univ_inter] using
      eLpNorm_stationary_two_backwardInterval_toReal s 0 R hR (ball x₀ R)
        u huL2.aestronglyMeasurable
  have hfactor : R ^ (-(d : ℝ) / 2 - s) * R ^ s =
      R ^ (-(d : ℝ) / 2) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hboundProd : ∀ᵐ z ∂volume.restrict
      (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
      |u z.2| ≤ C * (R ^ (-(d : ℝ) / 2) *
        (eLpNorm u 2 (volume.restrict (ball x₀ R))).toReal + H) := by
    have hb : ∀ᵐ z ∂volume.restrict
        (backwardInterval s 0 (R / 2) ×ˢ ball x₀ (R / 2)),
        |u z.2| ≤ C * (R ^ (-(d : ℝ) / 2 - s) *
          (eLpNorm (fun z : SpaceTime d => u z.2) 2
            (volume.restrict
              (centeredCylinder s (univ : Set (Space d)) 0 x₀ R))).toReal + H) := by
      simpa only [centeredCylinder, univ_inter] using hbound
    filter_upwards [hb] with z hz
    rw [hnorm, ← mul_assoc, hfactor] at hz
    exact hz
  refine ⟨htail, ?_⟩
  change ∀ᵐ z ∂volume.restrict
    (Ioo (0 - (R / 2) ^ (2 * s)) 0 ×ˢ ball x₀ (R / 2)), _ at hboundProd
  have hspatial := ae_spatial_of_stationary_ae_on_cylinder
    (p := fun x => |u x| ≤ _) (show 0 - (R / 2) ^ (2 * s) < 0 by
      linarith only [Real.rpow_pos_of_pos hhalf (2 * s)]) (ball x₀ (R / 2)) hboundProd
  simpa only [H, add_assoc] using hspatial

/-- A scalar weak solution on `(0,2R)` with regional Sobolev energy on
`(-2R,2R)` has a signed essential height bound on `(0,R/2)`. The spatial
equation uses the full symmetric pairing of the source. -/
theorem forced_halfline_interval_ae_local_bound_exists {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      ∀ R : ℝ, 0 < R → ∀ v g : ℝ → ℝ, AEMeasurable v (volume : Measure ℝ) →
      MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))) →
      (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 →
      MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (∀ p : HsZero 1 s ({z : Space 1 | 0 < z 0} ∩ ball 0 R),
        energyForm (fun _ : ℝ => K₀) 0 (fun z => v (z 0)) (Hs.toL2 s (p : Hs 1 s)) =
          ∫ z in {x : Space 1 | 0 < x 0} ∩ ball 0 R,
            ((2 : ℝ)⁻¹ * g (z 0)) * (Hs.toL2 s (p : Hs 1 s)) z) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 (R / 2)),
        |v t| ≤ C * (R ^ (-1 / 2 : ℝ) * (eLpNorm v 2 (volume.restrict (Ioo (-R) R))).toReal +
          (ENNReal.ofReal ((R / 2) ^ (2 * s)) * ∫⁻ y in (Ioo (-(R / 2)) (R / 2))ᶜ,
            ENNReal.ofReal (|v y| / |y| ^ (1 + 2 * s))).toReal +
          R ^ (2 * s) * (eLpNorm g ⊤ (volume.restrict (Ioo 0 R))).toReal) := by
  obtain ⟨C, hC, hheight⟩ :=
    stationary_forced_dirichlet_ae_local_bound_exists (d := 1) (by norm_num) hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro K₀ hK R hR v g hv hvL2 hvEnergy hvTail hvZero hg hform
  let H : Set (Space 1) := {z | 0 < z 0}
  let B (r : ℝ) := ball (0 : Space 1) r
  let u (z : Space 1) := v (z 0)
  let f (z : Space 1) := (2 : ℝ)⁻¹ * g (z 0)
  let e (t : ℝ) := (PiLp.single 2 (0 : Fin 1) t : Space 1)
  have hH : IsOpen H := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hMP : MeasurePreserving e := one_dimensional_coordinate_measurePreserving.2
  have heIso : Isometry e := isometry_iff_dist_eq.mpr (fun x y => PiLp.dist_single_same ..)
  have hEmb : MeasurableEmbedding e := heIso.isClosedEmbedding.measurableEmbedding
  have hpre (r : ℝ) : e ⁻¹' B r = Ioo (-r) r := by
    ext t
    change dist (e t) 0 < r ↔ t ∈ Ioo (-r) r
    dsimp only [e]
    rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_lt, mem_Ioo]
  have hMPBall (r : ℝ) : MeasurePreserving e (volume.restrict (Ioo (-r) r))
      (volume.restrict (B r)) := by
    rw [← hpre]
    exact hMP.restrict_preimage_emb hEmb _
  have huMeas : AEMeasurable u (volume : Measure (Space 1)) :=
    hv.comp_quasiMeasurePreserving
      one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving
  have hbig : MemLocalEnergy s (B (2 * R)) (B (2 * R)) u := by
    apply (one_dimensional_memLocalEnergy_iff_scalar s (2 * R) u).mpr
    simpa only [u, PiLp.single_eq_same] using And.intro hvL2 hvEnergy
  have hR2 : R < 2 * R := by linarith only [hR]
  have hRB : B R ⊆ B (2 * R) := ball_subset_ball hR2.le
  have hclosure : closure (B R) ⊆ B (2 * R) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hR2)
  have huLocal : MemLocalEnergy s (B R) (B (2 * R)) u :=
    ⟨hbig.1, hbig.2.1.mono_measure (Measure.restrict_mono_set volume hRB),
      (fractionalEnergy_mono s u hRB Subset.rfl).trans_lt hbig.2.2⟩
  have huTail : weightedTailNorm s u < ⊤ := by
    rw [one_dimensional_weightedTailNorm_eq_scalar]
    simpa only [u, PiLp.single_eq_same] using hvTail
  have huZero : u =ᵐ[volume.restrict (B R \ H)] 0 := by
    have hext := (ae_restrict_iff' measurableSet_Iic).mp hvZero
    have hpull : ∀ᵐ z ∂(volume : Measure (Space 1)), z 0 ∈ Iic (0 : ℝ) → v (z 0) = 0 :=
      one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving.ae hext
    filter_upwards [ae_restrict_of_ae hpull, ae_restrict_mem (measurableSet_ball.diff
      hH.measurableSet)]
      with z hz h
    exact hz (le_of_not_gt h.2)
  have hfBig : MemLp f ⊤ (volume.restrict (H ∩ B (2 * R))) := by
    apply (halfline_cap_source_norm (2 * R) ⊤ f).1.mpr
    simpa only [f, PiLp.single_eq_same, Pi.smul_apply, smul_eq_mul] using hg.const_mul (2 : ℝ)⁻¹
  have hsub : H ∩ B R ⊆ H ∩ B (2 * R) := inter_subset_inter Subset.rfl hRB
  have hf : MemLp f ⊤ (volume.restrict (H ∩ B R)) :=
    hfBig.mono_measure (Measure.restrict_mono_set volume hsub)
  have h := (hheight H hH K₀ hK 0 R hR (B (2 * R)) isOpen_ball hclosure
    u huMeas huLocal huTail f hf hform huZero).2
  have hL2 : eLpNorm u 2 (volume.restrict (B R)) = eLpNorm v 2 (volume.restrict (Ioo (-R) R)) := by
    rw [← (hMPBall R).map_eq, hEmb.eLpNorm_map_measure]
    simp only [Function.comp_def, u, e, PiLp.single_eq_same]
  have htail : tail s (R / 2) 0 (fun z : SpaceTime 1 => u z.2) 0 =
      ENNReal.ofReal ((R / 2) ^ (2 * s)) * ∫⁻ y in (Ioo (-(R / 2)) (R / 2))ᶜ,
        ENNReal.ofReal (|v y| / |y| ^ (1 + 2 * s)) := by
    have hp : MeasurePreserving e (volume.restrict (Ioo (-(R / 2)) (R / 2))ᶜ)
        (volume.restrict (B (R / 2))ᶜ) := by
      rw [← hpre, ← preimage_compl]
      exact hMP.restrict_preimage_emb hEmb _
    unfold tail
    rw [← hp.lintegral_comp_emb hEmb]
    simp only [u, e, PiLp.single_eq_same, sub_zero, PiLp.norm_single, Real.norm_eq_abs,
      Nat.cast_one]
  have hF : (eLpNorm f ⊤ (volume.restrict (H ∩ B R))).toReal ≤
      (eLpNorm g ⊤ (volume.restrict (Ioo 0 R))).toReal := by
    rw [(halfline_cap_source_norm R ⊤ f).2]
    simp only [f, PiLp.single_eq_same]
    change (eLpNorm ((2 : ℝ)⁻¹ • g) ⊤ (volume.restrict (Ioo 0 R))).toReal ≤ _
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by norm_num)]
    linarith [ENNReal.toReal_nonneg (a := eLpNorm g ⊤ (volume.restrict (Ioo 0 R)))]
  have hcap := ae_restrict_of_ae_restrict_of_subset
    (inter_subset_right : H ∩ B (R / 2) ⊆ B (R / 2)) h
  filter_upwards [(halfline_single_preserves_interval (R / 2)).quasiMeasurePreserving.ae hcap]
    with t ht
  change |v (e t 0)| ≤ C * (R ^ (-((1 : ℕ) : ℝ) / 2) *
    (eLpNorm u 2 (volume.restrict (B R))).toReal +
    (tail s (R / 2) 0 (fun z : SpaceTime 1 => u z.2) 0).toReal +
    R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict (H ∩ B R))).toReal) at ht
  dsimp only [e] at ht
  rw [PiLp.single_eq_same, hL2, htail, Nat.cast_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hF (Real.rpow_nonneg hR.le _)))
    (zero_le_one.trans hC))

/-- An essential height bound on the half-interval from nonnegative weak tests, with the local and
exterior terms evaluated on the given representative. -/
theorem raw_forced_halfline_ae_height_exists {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      (∀ t, k (-t) = k t) →
      (∀ t : ℝ, t ≠ 0 →
        ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
        k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))) →
      ∀ R : ℝ, 0 < R → ∀ v g : ℝ → ℝ, AEMeasurable v (volume : Measure ℝ) →
      MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))) →
      (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 →
      MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (let I := Ioo (0 : ℝ) (2 * R)
       ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
        (∀ x, 0 ≤ φ x) → (∀ x ∉ I, φ x = 0) →
        (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
          ∫ t in I, g t * φ t) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 (R / 2)),
        |v t| ≤ C * (R ^ (-1 / 2 : ℝ) * (eLpNorm v 2 (volume.restrict (Ioo (-R) R))).toReal +
          (ENNReal.ofReal ((R / 2) ^ (2 * s)) * ∫⁻ y in (Ioo (-(R / 2)) (R / 2))ᶜ,
            ENNReal.ofReal (|v y| / |y| ^ (1 + 2 * s))).toReal +
          R ^ (2 * s) * (eLpNorm g ⊤ (volume.restrict (Ioo 0 R))).toReal) := by
  obtain ⟨C, hC, hbound⟩ := forced_halfline_interval_ae_local_bound_exists hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro k hk heven hell R hR v g hv hvL2 hvE hvTail hvZero hg hweak
  have hsub : Ioo (0 : ℝ) R ⊆ Ioo 0 (2 * R) := Ioo_subset_Ioo le_rfl (by linarith)
  refine hbound _ (one_dimensional_displacement_kernel k hk heven hell).1 R hR v g
    hv hvL2 hvE hvTail hvZero hg ?_
  intro p
  refine (raw_forced_halfline_nonnegative_tests_to_signed_energyForm hs hlower hupper
    hR (by linarith : R < 2 * R) k hk heven hell v g hv hvL2 hvE hvTail hg ?_ p).2
  intro I φ hφ hE hpos hsupp _ _
  exact hweak φ hφ hE hpos (fun x hx => hsupp x (fun hxR => hx (hsub hxR)))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
