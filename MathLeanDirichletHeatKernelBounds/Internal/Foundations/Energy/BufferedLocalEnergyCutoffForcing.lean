/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactLocalEnergyComposition
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ExteriorTailForcingBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrary smooth compact cutoffs with a strict inner buffer produce actual
linear-tail forcing on the natural regional-energy carrier. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal

/-- A smooth compact cutoff equal to one on the buffer ball gives global Hs
and the actual supported-test forcing identity. The forcing constant precedes
kernel, profile and cutoff, and uses no cutoff derivative bound. -/
theorem buffered_local_energy_cutoff_forcing_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (a b c : ℝ) (ha : 0 < a) (hab : a < b) (_hbc : b < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ L : ℝ, 0 < L →
          MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u) →
        weightedTailNorm s u < ⊤ →
      ∀ (χ : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) χ → HasCompactSupport χ →
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
        (∀ x ∈ ball (0 : Space d) b, χ x = 1) →
        tsupport χ ⊆ ball (0 : Space d) c →
        let v : Space d → ℝ := fun x => χ x * u x
        let F : Space d → ℝ := fun x =>
          ∫ y in (ball (0 : Space d) b)ᶜ, (u y - v y) * (K0 x y).toReal
        MemHs s v ∧
          (∀ x ∈ ball (0 : Space d) a, IntegrableOn
            (fun y => (u y - v y) * (K0 x y).toReal)
            (ball (0 : Space d) b)ᶜ volume) ∧
          (∀ x ∈ ball (0 : Space d) a, |F x| ≤ C * (weightedTailNorm s u).toReal) ∧
          AEMeasurable F ((volume : Measure (Space d)).restrict (ball 0 a)) ∧
          MemLp F 2 ((volume : Measure (Space d)).restrict (ball 0 a)) ∧
          ((∀ x, 0 ≤ u x) → ∀ x ∈ ball (0 : Space d) a, 0 ≤ F x) ∧
          ∀ p : HsZero d s (ball (0 : Space d) a),
            energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) =
              energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) +
                ∫ x in ball (0 : Space d) a, F x * (Hs.toL2 s (p : Hs d s)) x := by
  classical
  let D : Set (Space d) := ball 0 a
  let U : Set (Space d) := ball 0 b
  have hb : 0 < b := ha.trans hab
  have hgap : 0 < b - a := sub_pos.mpr hab
  have hDmeas : MeasurableSet D := measurableSet_ball
  have hUmeas : MeasurableSet U := measurableSet_ball
  have hDsubU : D ⊆ U := ball_subset_ball hab.le
  have hclosure : closure D ⊆ U := by
    intro x hx
    have hxa : dist x (0 : Space d) ≤ a :=
      mem_closedBall.mp (closure_ball_subset_closedBall hx)
    exact mem_ball.mpr (lt_of_le_of_lt hxa hab)
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, b - a ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxa : ‖x‖ < a := by simpa only [D, mem_ball, dist_zero_right] using hx
    have hyb : b ≤ ‖y‖ := by
      apply le_of_not_gt
      intro h
      exact hy (mem_ball.mpr (by simpa only [dist_zero_right] using h))
    have ht := norm_add_le (y - x) x
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using ht
    linarith only [hxa, hyb, htri]
  obtain ⟨C₂, hC₂, hforcing⟩ := separated_exterior_tail_forcing_bounds hd s lower upper
    hs0 hlower hupper D U isBounded_ball hDmeas hUmeas (b - a) hgap hsep
  refine ⟨C₂ / 2, half_pos hC₂, ?_⟩
  intro K0 hK u hucont huLocal hutail χ hχsmooth hχcompact hχrange hχone _hχsupport
  dsimp only
  let v : Space d → ℝ := fun x => χ x * u x
  let δu : Space d → ℝ := fun x => u x - v x
  let F : Space d → ℝ := fun x => ∫ y in Uᶜ, δu y * (K0 x y).toReal
  let F₂ : Space d → ℝ := fun x => 2 * F x
  have hχ (x : Space d) : χ x ∈ Icc (0 : ℝ) 1 := hχrange x
  obtain ⟨vHs, hvRep⟩ := exists_compact_local_energy_lipschitz_comp_mul_memHs
    hd hs0 hs1 u hucont huLocal
    (LipschitzWith.id : LipschitzWith 1 (fun q : ℝ => q)) rfl χ hχsmooth hχcompact
  have hvHs : MemHs s v := (Hs.memHs_iff_exists_graph s v).2 ⟨vHs, hvRep⟩
  have hvcont : Continuous v := hχsmooth.continuous.mul hucont
  have hδcont : Continuous δu := hucont.sub hvcont
  have hδfactor (x : Space d) : δu x = (1 - χ x) * u x := by dsimp only [δu, v]; ring
  have hδabs (x : Space d) : |δu x| ≤ |u x| := by
    rw [hδfactor, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ x).2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ (hχ x).1)
  have hδtailLe : weightedTailNorm s δu ≤ weightedTailNorm s u := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro y
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_right (hδabs y) (Real.rpow_nonneg (by positivity) _)
  have hδtail : weightedTailNorm s δu < ⊤ := hδtailLe.trans_lt hutail
  obtain ⟨hFarInt, hF₂bound, hF₂meas, hF₂Lp, hF₂sign⟩ :=
    hforcing (fun _ : ℝ => K0) hK 0 δu hδcont.measurable.aemeasurable.restrict hδtail
  have hFhalf : F = fun x => (1 / 2 : ℝ) * F₂ x := by funext x; dsimp only [F₂]; ring
  have hFbound : ∀ x ∈ D, |F x| ≤ (C₂ / 2) * (weightedTailNorm s u).toReal := by
    intro x hx
    have hrealTail := ENNReal.toReal_mono hutail.ne hδtailLe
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
  have hFsign : (∀ x, 0 ≤ u x) → ∀ x ∈ D, 0 ≤ F x := by
    intro hu0 x hx
    have hδ0 : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ, 0 ≤ δu y :=
      Eventually.of_forall fun y => by
        rw [hδfactor]
        exact mul_nonneg (sub_nonneg.mpr (hχ y).2) (hu0 y)
    have h := hF₂sign hδ0 x hx
    change 0 ≤ 2 * F x at h
    linarith only [h]
  have hvEq (x : Space d) (hx : x ∈ U) : v x = u x := by
    change χ x * u x = u x
    rw [hχone x hx, one_mul]
  refine ⟨hvHs, hFarInt, hFbound, hFmeas, hFLp, hFsign, ?_⟩
  intro p
  let w : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hw : MemHs s w := Hs.memHs_rep s (p : Hs d s)
  have hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 :=
    HsZero.exterior_ae_zero s D p
  have huBig := huLocal b hb
  have huClass : MemLocalEnergy s D U u :=
    ⟨huBig.1, huBig.2.1.mono_measure (Measure.restrict_mono_set volume hDsubU),
      (fractionalEnergy_mono s u hDsubU (Subset.rfl)).trans_lt huBig.2.2⟩
  let Eu : Space d × Space d → ℝ := energyIntegrand (fun _ : ℝ => K0) 0 u w
  let Ev : Space d × Space d → ℝ := energyIntegrand (fun _ : ℝ => K0) 0 v w
  have hEu : Integrable Eu (volume : Measure (Space d × Space d)) :=
    localEnergy_testPair_integrable hd hs0 hK hlower hupper 0 D U isBounded_ball hDmeas
      hUmeas hclosure (b - a) hgap hsep u w huClass hucont.measurable.aemeasurable.restrict hutail
        hw hwzero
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
  let H : Space d × Space d → ℝ := fun z => δu z.2 * w z.1 * (K0 z.1 z.2).toReal
  have hwzeroU : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ, w y = 0 :=
    ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hDsubU) hwzero
  have huu : u =ᵐ[(volume : Measure (Space d)).restrict D] u := Eventually.of_forall fun _ => rfl
  have hCrossAE : (fun z => Ev z - Eu z) =ᵐ[
      (volume : Measure (Space d × Space d)).restrict (D ×ˢ Uᶜ)] H := by
    filter_upwards [ae_pair_of_ae_restrict huu hwzeroU,
      ae_restrict_mem (hDmeas.prod hUmeas.compl)] with z hz hmem
    change (v z.1 - v z.2) * (w z.1 - w z.2) * (K0 z.1 z.2).toReal -
      (u z.1 - u z.2) * (w z.1 - w z.2) * (K0 z.1 z.2).toReal =
      (u z.2 - v z.2) * w z.1 * (K0 z.1 z.2).toReal
    rw [hvEq z.1 (hDsubU hmem.1), hz.2]
    ring
  have hCross : IntegrableOn H (D ×ˢ Uᶜ) volume := (hEv.sub hEu).integrableOn.congr hCrossAE
  have hCrossProd : Integrable H (((volume : Measure (Space d)).restrict D).prod
      ((volume : Measure (Space d)).restrict Uᶜ)) := by
    rw [← space_pair_restrict_eq_prod]
    exact hCross
  have hCrossFubini : (∫ z in D ×ˢ Uᶜ, H z) = ∫ x in D, F x * w x := by
    rw [space_pair_restrict_eq_prod, integral_prod H hCrossProd]
    apply integral_congr_ae
    filter_upwards with x
    have hfactor : (fun y : Space d => H (x, y)) =
        (fun y => (δu y * (K0 x y).toReal) * w x) := by funext y; dsimp only [H]; ring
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

end MathLeanDirichletHeatKernelBounds.Internal
