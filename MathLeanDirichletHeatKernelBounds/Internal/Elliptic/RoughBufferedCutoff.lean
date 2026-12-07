/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ExteriorTailForcingBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedEquationRestriction
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A raw one-ball cutoff and its signed far-force identity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

private theorem raw_local_energy_far_cutoff_forcing_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D : Set (Space d)) (hDmeas : MeasurableSet D)
    (hDbounded : Bornology.IsBounded D)
    (δ : ℝ) (hδ : 0 < δ)
    (hclosure : closure D ⊆ ball (0 : Space d) (1 / 2))
    (hsep : ∀ x ∈ D, ∀ y ∈ (ball (0 : Space d) (1 / 2))ᶜ,
      δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      ∀ (u : Space d → ℝ), AEMeasurable u (volume : Measure (Space d)) →
        MemLocalEnergy s (ball (0 : Space d) (4 / 3)) (ball (0 : Space d) (4 / 3)) u →
        weightedTailNorm s u < ⊤ →
      let η : Space d → ℝ := ballCutoff (0 : Space d) 1 (by norm_num)
      let v : Space d → ℝ := fun x => η x * u x
      let F : Space d → ℝ := fun x =>
        ∫ y in (ball (0 : Space d) (1 / 2))ᶜ, (u y - v y) * (K0 x y).toReal
      MemHs s v ∧
        (∀ x ∈ D, IntegrableOn
          (fun y => (u y - v y) * (K0 x y).toReal)
          (ball (0 : Space d) (1 / 2))ᶜ volume) ∧
        (∀ x ∈ D, |F x| ≤ C * (weightedTailNorm s u).toReal) ∧
        AEMeasurable F ((volume : Measure (Space d)).restrict D) ∧
        MemLp F 2 ((volume : Measure (Space d)).restrict D) ∧
        (∀ x ∈ ball (0 : Space d) (1 / 2), v x = u x) ∧
        ∀ p : HsZero d s D,
          energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) =
            energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) +
              ∫ x in D, F x * (Hs.toL2 s (p : Hs d s)) x := by
  classical
  let U : Set (Space d) := ball 0 (1 / 2)
  have hUmeas : MeasurableSet U := measurableSet_ball
  have hDsubU : D ⊆ U := subset_closure.trans hclosure
  have hUsubB : U ⊆ ball (0 : Space d) (4 / 3) :=
    ball_subset_ball (by norm_num)
  have hDsubB : D ⊆ ball (0 : Space d) (4 / 3) := hDsubU.trans hUsubB
  have hBηsub : ball (0 : Space d) 1 ⊆ ball (0 : Space d) (4 / 3) :=
    ball_subset_ball (by norm_num)
  obtain ⟨C₂, hC₂, hforcing⟩ := separated_exterior_tail_forcing_bounds
    hd s lower upper hs0 hlower hupper D U hDbounded hDmeas hUmeas δ hδ hsep
  refine ⟨C₂ / 2, half_pos hC₂, ?_⟩
  intro K0 hK u huMeas huLocal huTail
  dsimp only
  let η : Space d → ℝ := ballCutoff 0 1 (by norm_num)
  let v : Space d → ℝ := fun x => η x * u x
  let δu : Space d → ℝ := fun x => u x - v x
  let F : Space d → ℝ := fun x => ∫ y in Uᶜ, δu y * (K0 x y).toReal
  let F₂ : Space d → ℝ := fun x => 2 * F x
  have hη (x : Space d) : η x ∈ Icc (0 : ℝ) 1 :=
    ballCutoff_mem_Icc 0 1 (by norm_num) x
  have huηLocal : MemLocalEnergy s (ball (0 : Space d) 1)
      (ball (0 : Space d) 1) u :=
    ⟨huMeas.restrict,
      huLocal.2.1.mono_measure (Measure.restrict_mono_set volume hBηsub),
      (fractionalEnergy_mono s u hBηsub hBηsub).trans_lt huLocal.2.2⟩
  have hvHs : MemHs s v := Variational.MemLocalEnergy.mul_cutoff_memHs_exactRadius
    hd hs0 hs1 0 1 (by norm_num) huηLocal
  have hηmeas : AEMeasurable η (volume : Measure (Space d)) :=
    (ballCutoff_contDiff 0 1 (by norm_num)).continuous.measurable.aemeasurable
  have hvMeas : AEMeasurable v (volume : Measure (Space d)) :=
    hηmeas.mul huMeas
  have hδmeas : AEMeasurable δu (volume : Measure (Space d)) := huMeas.sub hvMeas
  have hδfactor (x : Space d) : δu x = (1 - η x) * u x := by
    dsimp only [δu, v]
    ring
  have hδabs (x : Space d) : |δu x| ≤ |u x| := by
    rw [hδfactor, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hη x).2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hη x).1)
  have hδtailLe : weightedTailNorm s δu ≤ weightedTailNorm s u := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (hδabs y) (Real.rpow_nonneg (by positivity) _)
  have hδtail : weightedTailNorm s δu < ⊤ := hδtailLe.trans_lt huTail
  obtain ⟨hFarInt, hF₂bound, hF₂meas, hF₂Lp, _hF₂sign⟩ :=
    hforcing (fun _ : ℝ => K0) hK 0 δu hδmeas.restrict hδtail
  have hFhalf : F = fun x => (1 / 2 : ℝ) * F₂ x := by
    funext x
    dsimp only [F₂]
    ring
  have hFbound : ∀ x ∈ D, |F x| ≤ (C₂ / 2) * (weightedTailNorm s u).toReal := by
    intro x hx
    have hrealTail := ENNReal.toReal_mono huTail.ne hδtailLe
    have h := (hF₂bound x hx).trans (mul_le_mul_of_nonneg_left hrealTail hC₂.le)
    have htwo : 2 * |F x| ≤ C₂ * (weightedTailNorm s u).toReal := by
      change |2 * F x| ≤ C₂ * (weightedTailNorm s u).toReal at h
      simpa only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] using h
    linarith only [htwo]
  have hFmeas : AEMeasurable F ((volume : Measure (Space d)).restrict D) := by
    rw [hFhalf]
    exact hF₂meas.const_mul (1 / 2 : ℝ)
  have hFLp : MemLp F 2 ((volume : Measure (Space d)).restrict D) := by
    rw [hFhalf]
    exact hF₂Lp.const_mul (1 / 2 : ℝ)
  have hvEq (x : Space d) (hx : x ∈ U) : v x = u x := by
    have hxnorm : dist x (0 : Space d) < 1 / 2 := Metric.mem_ball.mp hx
    have hxclosed : dist x (0 : Space d) ≤ (1 : ℝ) / 2 := by
      have heq : (1 : ℝ) / 2 = 1 / 2 := by norm_num
      rw [heq]
      exact hxnorm.le
    have hone : η x = 1 :=
      ballCutoff_one 0 1 (by norm_num) (mem_closedBall.mpr hxclosed)
    change η x * u x = u x
    rw [hone, one_mul]
  have huClass : MemLocalEnergy s D U u :=
    ⟨huMeas.restrict,
      huLocal.2.1.mono_measure (Measure.restrict_mono_set volume hDsubB),
      (fractionalEnergy_mono s u hDsubB hUsubB).trans_lt huLocal.2.2⟩
  refine ⟨hvHs, hFarInt, hFbound, hFmeas, hFLp, hvEq, ?_⟩
  intro p
  let w : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hw : MemHs s w := Hs.memHs_rep s (p : Hs d s)
  have hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 :=
    HsZero.exterior_ae_zero s D p
  let Eu : Space d × Space d → ℝ := energyIntegrand (fun _ : ℝ => K0) 0 u w
  let Ev : Space d × Space d → ℝ := energyIntegrand (fun _ : ℝ => K0) 0 v w
  have hEu : Integrable Eu (volume : Measure (Space d × Space d)) :=
    localEnergy_testPair_integrable hd hs0 hK hlower hupper 0 D U hDbounded hDmeas
      hUmeas hclosure δ hδ hsep u w huClass huMeas.restrict huTail hw hwzero
  have hEv : Integrable Ev (volume : Measure (Space d × Space d)) :=
    energyIntegrand_integrable hd hK hlower hupper 0 v w hvHs hw
  have hdecU := localEnergy_full_integral_decomposition hK 0 D U hUmeas hDsubU u w hwzero hEu
  have hdecV := localEnergy_full_integral_decomposition hK 0 D U hUmeas hDsubU v w hwzero hEv
  have hnear : (∫ z in U ×ˢ U, Ev z) = ∫ z in U ×ˢ U, Eu z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hUmeas.prod hUmeas)] with z hz
    change (v z.1 - v z.2) * (w z.1 - w z.2) * (K0 z.1 z.2).toReal =
      (u z.1 - u z.2) * (w z.1 - w z.2) * (K0 z.1 z.2).toReal
    rw [hvEq z.1 hz.1, hvEq z.2 hz.2]
  let Hpair : Space d × Space d → ℝ := fun z => δu z.2 * w z.1 * (K0 z.1 z.2).toReal
  have hwzeroU : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ, w y = 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hDsubU) hwzero
  have huu : u =ᵐ[(volume : Measure (Space d)).restrict D] u :=
    Eventually.of_forall fun _ => rfl
  have hCrossAE : (fun z => Ev z - Eu z) =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)] Hpair := by
    filter_upwards [ae_pair_of_ae_restrict huu hwzeroU,
      ae_restrict_mem (hDmeas.prod hUmeas.compl)] with z hz hmem
    change (v z.1 - v z.2) * (w z.1 - w z.2) * (K0 z.1 z.2).toReal -
      (u z.1 - u z.2) * (w z.1 - w z.2) * (K0 z.1 z.2).toReal =
      (u z.2 - v z.2) * w z.1 * (K0 z.1 z.2).toReal
    rw [hvEq z.1 (hDsubU hmem.1), hz.2]
    ring
  have hCross : IntegrableOn Hpair (D ×ˢ Uᶜ) volume :=
    (hEv.sub hEu).integrableOn.congr hCrossAE
  have hCrossProd : Integrable Hpair
      (((volume : Measure (Space d)).restrict D).prod
        ((volume : Measure (Space d)).restrict Uᶜ)) := by
    rw [← space_pair_restrict_eq_prod]
    exact hCross
  have hCrossFubini : (∫ z in D ×ˢ Uᶜ, Hpair z) = ∫ x in D, F x * w x := by
    rw [space_pair_restrict_eq_prod, integral_prod Hpair hCrossProd]
    apply integral_congr_ae
    filter_upwards with x
    have hfactor : (fun y : Space d => Hpair (x, y)) =
        (fun y => (δu y * (K0 x y).toReal) * w x) := by
      funext y
      dsimp only [Hpair]
      ring
    rw [hfactor]
    exact integral_mul_const _ _
  have hcrossDiff : (∫ z in D ×ˢ Uᶜ, Ev z) - (∫ z in D ×ˢ Uᶜ, Eu z) =
      ∫ x in D, F x * w x := by
    rw [← integral_sub (hEv.integrableOn : IntegrableOn Ev (D ×ˢ Uᶜ) volume)
      (hEu.integrableOn : IntegrableOn Eu (D ×ˢ Uᶜ) volume)]
    exact (integral_congr_ae hCrossAE).trans hCrossFubini
  have hformU : energyForm (fun _ : ℝ => K0) 0 u w =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, Eu z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated Eu hEu]
    rfl
  have hformV : energyForm (fun _ : ℝ => K0) 0 v w =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, Ev z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated Ev hEv]
    rfl
  change energyForm (fun _ : ℝ => K0) 0 v w =
    energyForm (fun _ : ℝ => K0) 0 u w + ∫ x in D, F x * w x
  rw [hformV, hformU, hdecV, hdecU, hnear, ← hcrossDiff]
  ring

/-- A bounded source controls its actual pairing by the L¹ mass of the test. -/
theorem abs_signed_source_pairing_le_of_ae_bound
    {d : ℕ} {D : Set (Space d)} (hDbounded : Bornology.IsBounded D)
    {F w : Space d → ℝ} {M : ℝ}
    (hF : MemLp F 2 ((volume : Measure (Space d)).restrict D))
    (hw : MemLp w 2 (volume : Measure (Space d)))
    (hFbound : ∀ᵐ x ∂volume.restrict D, |F x| ≤ M) :
    |∫ x in D, F x * w x| ≤ M * ∫ x in D, |w x| := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have hwD : MemLp w 2 ((volume : Measure (Space d)).restrict D) :=
    hw.mono_measure Measure.restrict_le_self
  have hprod : Integrable (fun x => F x * w x)
      ((volume : Measure (Space d)).restrict D) := hF.integrable_mul hwD
  have hwInt : Integrable w ((volume : Measure (Space d)).restrict D) :=
    hwD.integrable (by norm_num)
  have hpoint : ∀ᵐ x ∂((volume : Measure (Space d)).restrict D),
      |F x * w x| ≤ M * |w x| := by
    filter_upwards [hFbound] with x hx
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  calc
    |∫ x in D, F x * w x| ≤ ∫ x in D, |F x * w x| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ x in D, M * |w x| :=
      integral_mono_ae hprod.abs (hwInt.abs.const_mul M) hpoint
    _ = M * ∫ x in D, |w x| := by rw [integral_const_mul]

/-- Raw half-line localization on one regional ball. The smooth bump is one on
the weak-test buffer. A supplied a.e. height on its support makes the localized
profile globally a.e. bounded; the signed weak equation acquires the actual
far-force term, with an L¹-test bound proportional to the weighted tail. -/
theorem raw_halfline_buffered_cutoff_weak_form_exists
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      ∀ (u : Space 1 → ℝ), AEMeasurable u (volume : Measure (Space 1)) →
        MemLocalEnergy s (ball (0 : Space 1) (4 / 3)) (ball (0 : Space 1) (4 / 3)) u →
        weightedTailNorm s u < ⊤ →
        u =ᵐ[(volume : Measure (Space 1)).restrict
          {x : Space 1 | x 0 ≤ 0}] 0 →
        ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ x ∂(volume : Measure (Space 1)).restrict
            ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) (3 / 4)),
              |u x| ≤ M) →
        ∀ (f : Space 1 → ℝ),
          MemLp f ⊤ (volume.restrict
            ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
          (∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩
              ball (0 : Space 1) 1),
            energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) =
              ∫ x in ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
                f x * (Hs.toL2 s (p : Hs 1 s)) x) →
          let η : Space 1 → ℝ := ballCutoff (0 : Space 1) 1 (by norm_num)
          let v : Space 1 → ℝ := fun x => η x * u x
          let D : Set (Space 1) := {x : Space 1 | 0 < x 0} ∩
            ball (0 : Space 1) (1 / 4)
          let U : Set (Space 1) := ball (0 : Space 1) (1 / 2)
          ∃ F : Space 1 → ℝ,
            MemHs s v ∧
            (∀ x ∈ U, v x = u x) ∧
            (∀ᵐ x ∂(volume : Measure (Space 1)), |v x| ≤ M) ∧
            MemLp f ⊤ (volume.restrict D) ∧
            (∀ x ∈ D, IntegrableOn
              (fun y => (u y - v y) * (K0 x y).toReal) Uᶜ volume) ∧
            (∀ x ∈ D, |F x| ≤ C * (weightedTailNorm s u).toReal) ∧
            AEMeasurable F (volume.restrict D) ∧
            MemLp F 2 (volume.restrict D) ∧
            (∀ p : HsZero 1 s D,
              let w : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
              energyForm (fun _ : ℝ => K0) 0 v w =
                (∫ x in D, f x * w x) + (∫ x in D, F x * w x)) ∧
            (∀ p : HsZero 1 s D,
              let w : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
              |energyForm (fun _ : ℝ => K0) 0 v w -
                energyForm (fun _ : ℝ => K0) 0 u w| ≤
                  (C * (weightedTailNorm s u).toReal) *
                    ∫ x in D, |w x|) := by
  let H : Set (Space 1) := {x : Space 1 | 0 < x 0}
  let N : Set (Space 1) := {x : Space 1 | x 0 ≤ 0}
  let P : Set (Space 1) := H ∩ ball (0 : Space 1) (3 / 4)
  let E : Set (Space 1) := H ∩ ball (0 : Space 1) 1
  let D : Set (Space 1) := H ∩ ball (0 : Space 1) (1 / 4)
  let U : Set (Space 1) := ball (0 : Space 1) (1 / 2)
  have hHopen : IsOpen H := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hDmeas : MeasurableSet D := (hHopen.inter isOpen_ball).measurableSet
  have hDbounded : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hclosure : closure D ⊆ U := by
    calc
      closure D ⊆ closure (ball (0 : Space 1) (1 / 4)) :=
        closure_mono inter_subset_right
      _ ⊆ closedBall (0 : Space 1) (1 / 4) := closure_ball_subset_closedBall
      _ ⊆ ball (0 : Space 1) (1 / 2) := closedBall_subset_ball (by norm_num)
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 / 4 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxnorm : ‖x‖ < (1 / 4 : ℝ) := by
      simpa only [D, mem_inter_iff, mem_ball, dist_zero_right] using hx.2
    have hynorm : (1 / 2 : ℝ) ≤ ‖y‖ := by
      apply le_of_not_gt
      intro h
      exact hy (mem_ball.mpr (by simpa only [dist_zero_right] using h))
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using norm_add_le (y - x) x
    linarith only [hxnorm, hynorm, htri]
  obtain ⟨C, hC, hraw⟩ := raw_local_energy_far_cutoff_forcing_exists
    (d := 1) (by norm_num) hs0 hs1 hlower hupper D hDmeas hDbounded
    (1 / 4) (by norm_num) hclosure hsep
  refine ⟨C, hC, ?_⟩
  intro K0 hK u huMeas huLocal huTail huZero M hM hHeight f hf hForm
  dsimp only
  let η : Space 1 → ℝ := ballCutoff 0 1 (by norm_num)
  let v : Space 1 → ℝ := fun x => η x * u x
  let F : Space 1 → ℝ := fun x =>
    ∫ y in Uᶜ, (u y - v y) * (K0 x y).toReal
  have hNmeas : MeasurableSet N := measurableSet_le
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable measurable_const
  have hPmeas : MeasurableSet P := hHopen.measurableSet.inter measurableSet_ball
  have hHeightGlobal : ∀ᵐ x ∂(volume : Measure (Space 1)), x ∈ P → |u x| ≤ M :=
    (ae_restrict_iff' hPmeas).mp hHeight
  have hZeroGlobal : ∀ᵐ x ∂(volume : Measure (Space 1)), x ∈ N → u x = 0 :=
    (ae_restrict_iff' hNmeas).mp huZero
  have hηzero (x : Space 1) (hx : x ∉ ball (0 : Space 1) (3 / 4)) : η x = 0 := by
    have hsupp : Function.support η = ball (0 : Space 1) (3 / 4) := by
      simpa only [show (3 * (1 : ℝ)) / 4 = 3 / 4 by norm_num] using
        (ballCutoff_support (0 : Space 1) 1 (by norm_num))
    by_contra hn
    exact hx (hsupp ▸ Function.mem_support.mpr hn)
  have hηrange (x : Space 1) : η x ∈ Icc (0 : ℝ) 1 :=
    ballCutoff_mem_Icc 0 1 (by norm_num) x
  have hvBound : ∀ᵐ x ∂(volume : Measure (Space 1)), |v x| ≤ M := by
    filter_upwards [hHeightGlobal, hZeroGlobal] with x hxHeight hxZero
    by_cases hxB : x ∈ ball (0 : Space 1) (3 / 4)
    · by_cases hxH : x ∈ H
      · have hux := hxHeight ⟨hxH, hxB⟩
        calc
          |v x| = |η x| * |u x| := by simp only [v, abs_mul]
          _ ≤ 1 * |u x| :=
            mul_le_mul_of_nonneg_right
              (by rw [abs_of_nonneg (hηrange x).1]; exact (hηrange x).2)
              (abs_nonneg _)
          _ = |u x| := one_mul _
          _ ≤ M := hux
      · have hxN : x ∈ N := by
          change ¬ 0 < x 0 at hxH
          exact le_of_not_gt hxH
        have hux := hxZero hxN
        simp only [v, hux, mul_zero, abs_zero]
        exact hM
    · have hηx := hηzero x hxB
      simp only [v, hηx, zero_mul, abs_zero]
      exact hM
  have hDsubE : D ⊆ E := by
    intro x hx
    exact ⟨hx.1, ball_subset_ball (by norm_num) hx.2⟩
  have hfD : MemLp f ⊤ (volume.restrict D) :=
    hf.mono_measure (Measure.restrict_mono_set volume hDsubE)
  have hFormD := forced_energyForm_eq_source_on_subset
    (hHopen.measurableSet.inter measurableSet_ball) hDmeas hDsubE
    K0 u f hForm
  have hCut := hraw K0 hK u huMeas huLocal huTail
  dsimp only [η, v, F, U, D] at hCut
  rcases hCut with ⟨hvHs, hFarInt, hFbound, hFmeas, hFLp, hvEq, hComm⟩
  have hEqOnBuffer (x : Space 1) (hx : x ∈ U) : v x = u x := hvEq x hx
  refine ⟨F, hvHs, hEqOnBuffer, hvBound, hfD, hFarInt, hFbound, hFmeas, hFLp,
    ?_, ?_⟩
  · intro p
    let w : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
    have hcomm := hComm p
    have hsource := hFormD p
    change energyForm (fun _ : ℝ => K0) 0 v w =
      (∫ x in D, f x * w x) + (∫ x in D, F x * w x)
    rw [hcomm, hsource]
  · intro p
    let w : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
    have hcomm := hComm p
    have hw : MemLp w 2 (volume : Measure (Space 1)) :=
      (Hs.memHs_rep s (p : Hs 1 s)).1
    calc
      |energyForm (fun _ : ℝ => K0) 0 v w -
          energyForm (fun _ : ℝ => K0) 0 u w| =
        |∫ x in D, F x * w x| := by
          rw [hcomm]
          congr 1
          ring
      _ ≤ (C * (weightedTailNorm s u).toReal) * ∫ x in D, |w x| :=
        abs_signed_source_pairing_le_of_ae_bound hDbounded hFLp hw
          (ae_restrict_of_forall_mem hDmeas hFbound)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
