/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineNonnegativeTests
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineSourceInterval
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Signed graph testing for the raw scalar forced half-line equation. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

/-- The nonnegative weak tests of Ros-Oton et al. on `(0,2R)` give the
stationary graph equation on `(0,r)` for every `0 < r < 2R`. Only tests
supported in `(0,r)` are needed. The regional energy on `(-2R,2R)`
and the weighted tail give absolute integrability for these tests.
The project form carries a factor of one half, so its source is `g / 2`. -/
theorem raw_forced_halfline_nonnegative_tests_to_signed_energyForm
    {s lower upper R r : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (_hr : 0 < r) (hrR : r < 2 * R)
    (k : ℝ → ℝ≥0∞) (hk : Measurable k) (heven : ∀ t, k (-t) = k t)
    (hkBounds : ∀ t : ℝ, t ≠ 0 →
      ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
      k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s)))
    (v g : ℝ → ℝ) (hv : AEMeasurable v (volume : Measure ℝ))
    (hvL2 : MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))))
    (hvEnergy : (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
    (hvTail : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
    (hg : MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))))
    (hweak :
      let I := Ioo (0 : ℝ) (2 * R)
      ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
      (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
        ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∀ x, 0 ≤ φ x) → (∀ x ∉ Ioo 0 r, φ x = 0) →
      IntegrableOn (fun z : ℝ × ℝ =>
        (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal)
        (Iᶜ ×ˢ Iᶜ)ᶜ volume →
      IntegrableOn (fun x => g x * φ x) I volume →
      (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
        (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
        ∫ x in I, g x * φ x) :
    let K : Kernel 1 := fun _ x y => k (x 0 - y 0)
    let u : Space 1 → ℝ := fun x => v (x 0)
    let f : Space 1 → ℝ := fun x => (2 : ℝ)⁻¹ * g (x 0)
    let D := {x : Space 1 | 0 < x 0} ∩ ball 0 r
    ∀ p : HsZero 1 s D,
      let q : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
      Integrable (energyIntegrand K 0 u q) (volume : Measure (Space 1 × Space 1)) ∧
        energyForm K 0 u q = ∫ x in D, f x * q x := by
  intro K u f D p q
  let I := Ioo (0 : ℝ) (2 * R)
  let J := Ioo (0 : ℝ) r
  let A := (Iᶜ ×ˢ Iᶜ)ᶜ
  let U := ball (0 : Space 1) (2 * R)
  let e (t : ℝ) := (PiLp.single 2 (0 : Fin 1) t : Space 1)
  let scalarTest (w : Space 1 → ℝ) (t : ℝ) := w (e t)
  let pair (φ : ℝ → ℝ) (z : ℝ × ℝ) :=
    (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal
  have hJI : J ⊆ I := Ioo_subset_Ioo le_rfl hrR.le
  have heD (t : ℝ) : e t ∈ D ↔ t ∈ J := by
    change 0 < e t 0 ∧ dist (e t) 0 < r ↔ 0 < t ∧ t < r
    simp only [e, PiLp.single_eq_same, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
    exact and_congr_right fun ht => by rw [abs_of_pos ht]
  have hDopen : IsOpen D := (isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)).inter isOpen_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hDU : closure D ⊆ U :=
    (closure_mono (inter_subset_right : D ⊆ ball (0 : Space 1) r)).trans
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hrR))
  obtain ⟨δ, hδ, hsep⟩ := Variational.publicBuffer_separation hDb isOpen_ball hDU
  have hK : IsEllipticKernel s lower upper K :=
    (one_dimensional_displacement_kernel k hk heven hkBounds).1
  have huMeas : AEMeasurable u (volume : Measure (Space 1)) :=
    hv.comp_quasiMeasurePreserving
      one_dimensional_coordinate_measurePreserving.1.quasiMeasurePreserving
  have huBig : MemLocalEnergy s U U u := by
    apply (one_dimensional_memLocalEnergy_iff_scalar s (2 * R) u).2
    simpa only [u, PiLp.single_eq_same] using And.intro hvL2 hvEnergy
  have huLocal : MemLocalEnergy s D U u :=
    ⟨huBig.1, huBig.2.1.mono_measure (Measure.restrict_mono_set volume (subset_closure.trans hDU)),
      (fractionalEnergy_mono s u (subset_closure.trans hDU) Subset.rfl).trans_lt huBig.2.2⟩
  have huTail : weightedTailNorm s u < ⊤ := by
    rw [one_dimensional_weightedTailNorm_eq_scalar]
    simpa only [u, PiLp.single_eq_same] using hvTail
  have hpair (w : Space 1 → ℝ) (hw : MemHs s w)
      (hwext : ∀ᵐ x ∂(volume : Measure (Space 1)).restrict Dᶜ, w x = 0) :
      Integrable (energyIntegrand K 0 u w) (volume : Measure (Space 1 × Space 1)) :=
    localEnergy_testPair_integrable (by decide) hs hK hlower hupper 0 D U hDb
      hDopen.measurableSet isOpen_ball.measurableSet hDU δ hδ hsep u w
      huLocal huMeas.restrict huTail hw hwext
  have hpointwisePair (w : Space 1 → ℝ) (hwext : ∀ x ∉ D, w x = 0) :
      ∀ᵐ x ∂(volume : Measure (Space 1)).restrict Dᶜ, w x = 0 :=
    (ae_restrict_iff' hDopen.measurableSet.compl).2 (Filter.Eventually.of_forall hwext)
  have he : MeasurePreserving e := one_dimensional_coordinate_measurePreserving.2
  have hePair : MeasurePreserving (Prod.map e e)
      (volume : Measure (ℝ × ℝ)) (volume : Measure (Space 1 × Space 1)) := by
    rw [Measure.volume_eq_prod ℝ ℝ, space_pair_volume_eq_prod]
    exact he.prod he
  have hscalarPair (w : Space 1 → ℝ) (hw : MemHs s w)
      (hwext : ∀ x ∉ D, w x = 0) : Integrable (pair (scalarTest w)) volume := by
    have h := hePair.integrable_comp_of_integrable (hpair w hw (hpointwisePair w hwext))
    simpa only [Function.comp_def, Prod.map, energyIntegrand, K, u, e,
      PiLp.single_eq_same, pair, scalarTest] using h
  have hscalarForm (w : Space 1 → ℝ)
      (hw : Integrable (energyIntegrand K 0 u w) (volume : Measure (Space 1 × Space 1))) :
      2 * energyForm K 0 u w = ∫ z, pair (scalarTest w) z := by
    have hm : AEStronglyMeasurable (energyIntegrand K 0 u w)
        ((volume : Measure (ℝ × ℝ)).map (Prod.map e e)) := by
      rw [hePair.map_eq]
      exact hw.aestronglyMeasurable
    calc
      _ = ∫ z, energyIntegrand K 0 u w z := by
        rw [integral_space_pair_eq_iterated _ hw]
        simp only [energyForm, energyIntegrand]
        ring
      _ = _ := by
        rw [← hePair.map_eq, integral_map hePair.measurable.aemeasurable hm];
          simp only [Prod.map, energyIntegrand, K, u, e, PiLp.single_eq_same, pair, scalarTest]
  have hforcing (φ : ℝ → ℝ) (hφ : MemLp φ 2 volume) :
      IntegrableOn (fun x => g x * φ x) I volume := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hφI : MemLp φ 2 (volume.restrict I) :=
      hφ.mono_measure Measure.restrict_le_self
    have hmul : MemLp (g * φ) 2 (volume.restrict I) := hg.mul hφI
    exact hmul.integrable (by norm_num)
  have hnonneg (w : Space 1 → ℝ) (hw : MemHs s w)
      (hwpos : ∀ x, 0 ≤ w x) (hwext : ∀ x ∉ D, w x = 0) :
      (∫ z, pair (scalarTest w) z) = ∫ x in J, g x * scalarTest w x := by
    obtain ⟨hL2, hE⟩ := (one_dimensional_memHs_iff_scalar s w).1 hw
    have hz (x : ℝ) (hx : x ∉ J) : scalarTest w x = 0 :=
      hwext (e x) (fun h => hx ((heD x).mp h))
    have hcut : (∫ z in A, pair (scalarTest w) z) = ∫ z, pair (scalarTest w) z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hzA
      have hzI : z ∈ Iᶜ ×ˢ Iᶜ := by
        simpa only [A, mem_compl_iff, not_not] using hzA
      have hz₁ := hz z.1 (fun h => hzI.1 (hJI h))
      have hz₂ := hz z.2 (fun h => hzI.2 (hJI h))
      simp only [pair, hz₁, hz₂, sub_self, mul_zero, zero_mul]
    calc
      _ = ∫ z in A, pair (scalarTest w) z := hcut.symm
      _ = ∫ x in I, g x * scalarTest w x :=
        hweak (scalarTest w) hL2 hE (fun x => hwpos (e x)) hz
          (hscalarPair w hw hwext).integrableOn (hforcing (scalarTest w) hL2)
      _ = _ :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hJI (by
          intro x hx
          rw [hz x hx.2, mul_zero])
  have hqMem : MemHs s q := Hs.memHs_rep s (p : Hs 1 s)
  have hqZero : ∀ᵐ x ∂(volume : Measure (Space 1)).restrict Dᶜ, q x = 0 :=
    HsZero.exterior_ae_zero s D p
  -- Choose a pointwise supported representative before taking the two parts.
  let w : Space 1 → ℝ := D.indicator q
  have hqw : q =ᵐ[volume] w := by
    have hqExterior := (ae_restrict_iff' hDopen.measurableSet.compl).1 hqZero
    filter_upwards [hqExterior] with x hx
    by_cases hxd : x ∈ D
    · exact (indicator_of_mem hxd q).symm
    · exact (hx hxd).trans (indicator_of_notMem hxd q).symm
  have hwMem : MemHs s w := ⟨(memLp_congr_ae hqw).mp hqMem.1, by
    rw [← fractionalEnergy_congr_ae s univ univ hqw]
    exact hqMem.2⟩
  have hwZero (x : Space 1) (hx : x ∉ D) : w x = 0 := indicator_of_notMem hx q
  let wPos : Space 1 → ℝ := Internal.positivePart ∘ w
  let wNeg : Space 1 → ℝ := Internal.negativePart ∘ w
  have hpMem : MemHs s wPos := hwMem.positivePart s
  have hnMem : MemHs s wNeg := hwMem.negativePart s
  have hpZero (x : Space 1) (hx : x ∉ D) : wPos x = 0 := by
    simp only [wPos, Function.comp_def, Internal.positivePart, hwZero x hx, max_self]
  have hnZero (x : Space 1) (hx : x ∉ D) : wNeg x = 0 := by
    simp only [wNeg, Function.comp_def, Internal.negativePart, hwZero x hx, neg_zero, max_self]
  have hpEq := hnonneg wPos hpMem (fun x => le_max_right (w x) 0) hpZero
  have hnEq := hnonneg wNeg hnMem (fun x => le_max_right (-w x) 0) hnZero
  have hwSplit (t : ℝ) : scalarTest w t = scalarTest wPos t - scalarTest wNeg t :=
    (max_zero_sub_max_neg_zero_eq_self (w (e t))).symm
  have hforcingSmall (a : Space 1 → ℝ) (ha : MemHs s a) :
      Integrable (fun t => g t * scalarTest a t) (volume.restrict J) :=
    (hforcing (scalarTest a) ((one_dimensional_memHs_iff_scalar s a).1 ha).1).mono_set hJI
  have hsign :
      (∫ z, pair (scalarTest w) z) = ∫ t in J, g t * scalarTest w t := by
    calc
      _ = ∫ z, (pair (scalarTest wPos) z - pair (scalarTest wNeg) z) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          simp only [pair, hwSplit z.1, hwSplit z.2]
          ring
      _ = (∫ z, pair (scalarTest wPos) z) - ∫ z, pair (scalarTest wNeg) z :=
        integral_sub (hscalarPair wPos hpMem hpZero) (hscalarPair wNeg hnMem hnZero)
      _ = (∫ t in J, g t * scalarTest wPos t) - ∫ t in J, g t * scalarTest wNeg t := by
        rw [hpEq, hnEq]
      _ = ∫ t in J, (g t * scalarTest wPos t - g t * scalarTest wNeg t) :=
        (integral_sub (hforcingSmall wPos hpMem) (hforcingSmall wNeg hnMem)).symm
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => by
          change g t * scalarTest wPos t - g t * scalarTest wNeg t = g t * scalarTest w t
          rw [hwSplit t, mul_sub]
  have hsourceRep : (∫ t in J, g t * scalarTest w t) = ∫ t in J, g t * scalarTest q t := by
    apply integral_congr_ae
    have heq := he.quasiMeasurePreserving.ae hqw
    filter_upwards [ae_restrict_of_ae heq] with t ht
    exact congrArg (fun a : ℝ => g t * a) ht.symm
  have htwice : 2 * energyForm K 0 u w = ∫ t in J, g t * scalarTest q t :=
    (hscalarForm w (hpair w hwMem (hpointwisePair w hwZero))).trans (hsign.trans hsourceRep)
  refine ⟨hpair q hqMem hqZero, ?_⟩
  calc
    energyForm K 0 u q = energyForm K 0 u w :=
      energyForm_congr_ae K 0 Filter.EventuallyEq.rfl hqw
    _ = (2 : ℝ)⁻¹ * ∫ t in J, g t * scalarTest q t := by
      rw [← htwice]
      ring
    _ = ∫ x in D, f x * q x := by
      rw [halfline_source_test_integral]
      simp only [f, J, scalarTest, e, PiLp.single_eq_same, mul_assoc, integral_const_mul]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
