/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalRelativeEnergyVariation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialNontriviality
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConcreteLogarithmicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A buffered, strictly negative relative variation of the right step.
Only the quadratic difference is integrated; the step's individual active
energy across its jump is not required to be finite. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

private theorem bufferedStep_norm (x : Space 1) : ‖x‖ = |x 0| := by
  have hx : x = PiLp.single 2 (0 : Fin 1) (x 0) := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  calc
    ‖x‖ = ‖PiLp.single 2 (0 : Fin 1) (x 0)‖ := congrArg norm hx
    _ = |x 0| := by rw [PiLp.norm_single, Real.norm_eq_abs]

private theorem bufferedStep_ball_geometry (x₀ : Space 1) {r : ℝ} (hr : 0 < r) :
    closure (ball x₀ r) ⊆ ball x₀ (2 * r) ∧
      (∀ x ∈ ball x₀ r, ∀ y ∈ (ball x₀ (2 * r))ᶜ, r ≤ ‖x - y‖) := by
  constructor
  · apply (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
    exact closedBall_subset_ball (by linarith only [hr])
  · intro x hx y hy
    have hx' : dist x x₀ < r := hx
    have hy' : 2 * r ≤ dist y x₀ := by
      simpa only [mem_compl_iff, mem_ball, not_lt] using hy
    have ht := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at ht
    linarith only [hx', hy', ht]

private theorem bufferedStep_small_power {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ε ^ (2 * s) < δ := by
  have hexp : 0 < 2 * s := mul_pos (by norm_num) hs
  have hlim : Filter.Tendsto (fun ε : ℝ => ε ^ (2 * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (0 : ℝ)) := by
    have hc : ContinuousAt (fun ε : ℝ => ε ^ (2 * s)) 0 :=
      (Real.continuous_rpow_const hexp.le).continuousAt
    have ht := hc.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)
    simpa only [Real.zero_rpow hexp.ne'] using ht
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε ^ (2 * s) < δ :=
    hlim (Iio_mem_nhds hδ)
  have hhalf : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε < 1 / 2 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)).filter_mono
      nhdsWithin_le_nhds
  have hall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      0 < ε ∧ ε ≤ 1 / 2 ∧ ε ^ (2 * s) < δ := by
    filter_upwards [self_mem_nhdsWithin, hhalf, hsmall] with ε hε hεhalf hp
    exact ⟨hε, hεhalf.le, hp⟩
  exact hall.exists

private theorem bufferedStep_pairing_bound
    {s lower upper ε : ℝ} {K : Kernel 1}
    (hs0 : 0 < s) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (hε : 0 < ε) (u : Space 1 → ℝ)
    (hu : u =ᵐ[volume] (fun x => if 0 ≤ x 0 then 1 else 0))
    (hf : Integrable (energyIntegrand K t u
      (ballCutoff
        ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4))
        (ε / 16) (by positivity))) (volume : Measure (Space 1 × Space 1))) :
    energyForm K t u
      (ballCutoff
        ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4))
        (ε / 16) (by positivity)) ≤
      -(lower * ((volume : Measure (Space 1)).real (ball 0 1)) ^ 2 /
        (256 * (2 : ℝ) ^ ((1 : ℝ) + 2 * s))) * ε ^ ((1 : ℝ) - 2 * s) := by
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let c : Space 1 := e.symm (-3 * ε / 4)
  let d : Space 1 := e.symm (ε / 2)
  let η : Space 1 → ℝ := ballCutoff c (ε / 16) (by positivity)
  let A : Set (Space 1 × Space 1) := ball c (ε / 32) ×ˢ ball d (ε / 4)
  let V : ℝ := (volume : Measure (Space 1)).real (ball 0 1)
  have hc : c 0 = -3 * ε / 4 := by
    change e (e.symm (-3 * ε / 4)) = _
    exact e.apply_symm_apply _
  have hd : d 0 = ε / 2 := by
    change e (e.symm (ε / 2)) = _
    exact e.apply_symm_apply _
  have hηnonneg (x : Space 1) : 0 ≤ η x :=
    (ballCutoff_mem_Icc c (ε / 16) (by positivity) x).1
  have hηRight (x : Space 1) (hx : 0 ≤ x 0) : η x = 0 := by
    apply Function.notMem_support.mp
    intro hxη
    rw [ballCutoff_support] at hxη
    have hdist : dist x c < 3 * (ε / 16) / 4 := hxη
    rw [dist_eq_norm, bufferedStep_norm, PiLp.sub_apply, hc] at hdist
    have hxright := (abs_lt.mp hdist).2
    linarith only [hxright, hx, hε]
  have hfnonpos := onePhase_step_cutoff_integrand_nonpos K t u η hu hηnonneg hηRight
  have hAmeas : MeasurableSet A := measurableSet_ball.prod measurableSet_ball
  have hAvol : volume A = volume (ball c (ε / 32)) * volume (ball d (ε / 4)) := by
    rw [space_pair_volume_eq_prod]
    exact Measure.prod_prod _ _
  have hAfin : volume A < ∞ := by
    rw [hAvol]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hAreal : (volume A).toReal = ε ^ 2 / 128 * V ^ 2 := by
    rw [hAvol, ENNReal.toReal_mul]
    have hleft := ball_volume_real_eq_radius_pow
      (by norm_num : 0 < 1) c (R := ε / 32) (by positivity)
    have hright := ball_volume_real_eq_radius_pow
      (by norm_num : 0 < 1) d (R := ε / 4) (by positivity)
    change (volume : Measure (Space 1)).real (ball c (ε / 32)) *
      (volume : Measure (Space 1)).real (ball d (ε / 4)) = _
    rw [hleft, hright]
    dsimp only [V]
    norm_num only [pow_one]
    ring
  have hcd : dist c d = 5 * ε / 4 := by
    rw [dist_eq_norm, bufferedStep_norm, PiLp.sub_apply, hc, hd]
    rw [abs_of_nonpos (by linarith only [hε] : -3 * ε / 4 - ε / 2 ≤ 0)]
    ring
  have hCross : ∀ᵐ z ∂volume.restrict A,
      energyIntegrand K t u η z ≤ -(lower / (2 * ε) ^ ((1 : ℝ) + 2 * s)) := by
    have hp := ae_pair_of_ae hu hu
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hAmeas] with z hz hzA
    have hxball : dist z.1 c < ε / 32 := hzA.1
    have hyball : dist z.2 d < ε / 4 := hzA.2
    have hxcoord : |z.1 0 - c 0| < ε / 32 := by
      simpa only [dist_eq_norm, bufferedStep_norm, PiLp.sub_apply] using hxball
    have hycoord : |z.2 0 - d 0| < ε / 4 := by
      simpa only [dist_eq_norm, bufferedStep_norm, PiLp.sub_apply] using hyball
    rw [hc] at hxcoord
    rw [hd] at hycoord
    have hxneg : z.1 0 < 0 := by
      have hxright := (abs_lt.mp hxcoord).2
      linarith only [hxright, hε]
    have hypos : 0 ≤ z.2 0 := by
      have hyleft := (abs_lt.mp hycoord).1
      linarith only [hyleft, hε]
    have hηone : η z.1 = 1 := by
      apply ballCutoff_one
      change dist z.1 c ≤ (ε / 16) / 2
      linarith only [hxball]
    have hdist : ‖z.1 - z.2‖ ≤ 2 * ε := by
      have ht1 := dist_triangle z.1 c z.2
      have ht2 := dist_triangle c d z.2
      rw [dist_comm d z.2, hcd] at ht2
      rw [← dist_eq_norm]
      linarith only [ht1, ht2, hxball, hyball, hε]
    have hux : u z.1 = 0 := by rw [hz.1, ite_eq_right (not_le.mpr hxneg)]
    have huy : u z.2 = 1 := by rw [hz.2, ite_eq_left hypos]
    exact onePhase_step_cutoff_cross_pair_bound hs0 hε hK hlower hupper t u η
      z.1 z.2 hux huy hηone (hηRight z.2 hypos) hxneg hypos hdist
  have hIntegral := onePhase_negative_pairing_rectangle hf hAmeas hAfin hfnonpos hCross
  have hForm : energyForm K t u η =
      (1 / 2 : ℝ) * ∫ z : Space 1 × Space 1, energyIntegrand K t u η z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hf]
    rfl
  have hpower : ε ^ 2 / (2 * ε) ^ ((1 : ℝ) + 2 * s) =
      ε ^ ((1 : ℝ) - 2 * s) / (2 : ℝ) ^ ((1 : ℝ) + 2 * s) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.le]
    calc
      ε ^ 2 / ((2 : ℝ) ^ ((1 : ℝ) + 2 * s) * ε ^ ((1 : ℝ) + 2 * s)) =
          (ε ^ (2 : ℝ) / ε ^ ((1 : ℝ) + 2 * s)) /
            (2 : ℝ) ^ ((1 : ℝ) + 2 * s) := by
        rw [Real.rpow_two]
        ring
      _ = _ := by
        rw [← Real.rpow_sub hε]
        congr 2
        ring
  calc
    energyForm K t u η ≤ (1 / 2 : ℝ) *
        (-(lower / (2 * ε) ^ ((1 : ℝ) + 2 * s)) * (volume A).toReal) := by
      rw [hForm]
      exact mul_le_mul_of_nonneg_left hIntegral (by norm_num)
    _ = -(lower * V ^ 2 / 256) *
        (ε ^ 2 / (2 * ε) ^ ((1 : ℝ) + 2 * s)) := by
      rw [hAreal]
      ring
    _ = _ := by rw [hpower]; ring

/-- A single supported perturbation strictly lowers the literal relative
one-phase energy of every representative of the right step. The comparison
ball has a closed fourfold buffer in the initial interval, and all witnesses
are chosen before the elliptic kernel, time and representative. -/
theorem exists_onePhase_buffered_step_negative_relative_competitor
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∃ (x₀ : Space 1) (r : ℝ) (w : Space 1 → ℝ),
      0 < r ∧ closedBall x₀ (4 * r) ⊆ D ∧ MemHs s w ∧
      Function.support w ⊆ ball x₀ r ∧
      ∀ (K : Kernel 1), IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (u : Space 1 → ℝ),
        u =ᵐ[volume] (fun x => if 0 ≤ x 0 then 1 else 0) →
        Integrable (fun z =>
          energyIntegrand K t (fun x => u x + w x) (fun x => u x + w x) z -
            energyIntegrand K t u u z) (volume : Measure (Space 1 × Space 1)) ∧
        Integrable (fun z =>
          energyIntegrand K t (fun x => u x + w x) (fun x => u x + w x) z -
            energyIntegrand K t u u z)
          ((volume : Measure (Space 1 × Space 1)).restrict
            (((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ)) ∧
        (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
          energyIntegrand K t (fun x => u x + w x) (fun x => u x + w x) z -
            energyIntegrand K t u u z) +
          M * ((volume (ball x₀ r ∩ {x | 0 < u x + w x})).toReal -
            (volume (ball x₀ r ∩ {x | 0 < u x})).toReal) < 0 := by
  classical
  dsimp only
  let V : ℝ := (volume : Measure (Space 1)).real (ball 0 1)
  let F : ℝ := (fractionalEnergy s univ univ
    (ballCutoff (0 : Space 1) 1 zero_lt_one)).toReal
  let C : ℝ := 1 + (upper / 2) * (1 / 16 : ℝ) ^ ((1 : ℝ) - 2 * s) * F
  let c : ℝ := lower * V ^ 2 / (256 * (2 : ℝ) ^ ((1 : ℝ) + 2 * s))
  let a : ℝ := c / (2 * C)
  let P : ℝ := M * V / 8
  have hV : 0 < V := unit_ball_volume_real_pos (by norm_num : 0 < 1)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hupper0 : 0 ≤ upper := hlower.le.trans hupper
  have hCterm : 0 ≤ (upper / 2) * (1 / 16 : ℝ) ^ ((1 : ℝ) - 2 * s) * F :=
    mul_nonneg (mul_nonneg (div_nonneg hupper0 (by norm_num))
      (Real.rpow_nonneg (by norm_num) _)) hF
  have hC : 0 < C := by dsimp only [C]; linarith only [hCterm]
  have hc : 0 < c := by
    dsimp only [c]
    exact div_pos (mul_pos hlower (sq_pos_of_pos hV))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
  have ha : 0 < a := div_pos hc (mul_pos (by norm_num) hC)
  have hP : 0 ≤ P := div_nonneg (mul_nonneg hM hV.le) (by norm_num)
  have haC : 2 * a * C = c := by
    dsimp only [a]
    field_simp [hC.ne']
  have haC' : 2 * a ^ 2 * C = a * c := by
    calc
      _ = a * (2 * a * C) := by ring
      _ = _ := by rw [haC]
  have hδ : 0 < a * c / (P + 1) :=
    div_pos (mul_pos ha hc) (by linarith only [hP])
  obtain ⟨ε, hε, hεhalf, hεsmall⟩ := bufferedStep_small_power hs0 hδ
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let x₀ : Space 1 := e.symm (-3 * ε / 4)
  let r : ℝ := ε / 8
  let η : Space 1 → ℝ := ballCutoff x₀ (ε / 16) (by positivity)
  let w : Space 1 → ℝ := a • η
  let B : Set (Space 1) := ball x₀ r
  let U : Set (Space 1) := ball x₀ (2 * r)
  have hr : 0 < r := by dsimp only [r]; positivity
  have hx₀ : x₀ 0 = -3 * ε / 4 := by
    change e (e.symm (-3 * ε / 4)) = _
    exact e.apply_symm_apply _
  have hbuffer : closedBall x₀ (4 * r) ⊆
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} := by
    intro x hx
    have hxdist : dist x x₀ ≤ 4 * r := hx
    rw [dist_eq_norm, bufferedStep_norm, PiLp.sub_apply, hx₀] at hxdist
    have hleft := (abs_le.mp hxdist).1
    have hright := (abs_le.mp hxdist).2
    dsimp only [r] at hleft hright
    constructor <;> linarith only [hleft, hright, hε, hεhalf]
  have hUleft (x : Space 1) (hx : x ∈ U) : x 0 < 0 := by
    have hUfour : U ⊆ closedBall x₀ (4 * r) := by
      exact (ball_subset_ball (by linarith only [hr] : 2 * r ≤ 4 * r)).trans
        ball_subset_closedBall
    exact (hbuffer (hUfour hx)).2
  have hBU : B ⊆ U := ball_subset_ball (by linarith only [hr])
  have hηmem : MemHs s η := ballCutoff_memHs (by norm_num) s hs0 hs1 x₀ _ _
  have hwmem : MemHs s w := hηmem.smul s a
  have hηsupp : Function.support η ⊆ B := by
    intro x hx
    rw [ballCutoff_support] at hx
    exact ball_subset_ball (by dsimp only [r]; linarith only [hε]) hx
  have hwsupp : Function.support w ⊆ B := by
    intro x hx
    apply hηsupp
    change η x ≠ 0
    intro hz
    apply hx
    change a * η x = 0
    rw [hz, mul_zero]
  have hηzero : ∀ᵐ x ∂volume.restrict Bᶜ, η x = 0 := by
    apply ae_restrict_of_forall_mem measurableSet_ball.compl
    intro x hx
    exact Function.notMem_support.mp (fun hn => hx (hηsupp hn))
  obtain ⟨hclosure, hsep⟩ := bufferedStep_ball_geometry x₀ hr
  refine ⟨x₀, r, w, hr, hbuffer, hwmem, hwsupp, ?_⟩
  intro K hK t u hu
  have hcoord : Continuous (fun x : Space 1 => x 0) := by
    change Continuous (fun x => e x)
    exact e.continuous
  have hstepmeas : Measurable (fun x : Space 1 => if 0 ≤ x 0 then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_le measurable_const hcoord.measurable)
      measurable_const measurable_const
  have humeas : AEMeasurable u (volume : Measure (Space 1)) :=
    hstepmeas.aemeasurable.congr hu.symm
  have hzeroU : u =ᵐ[volume.restrict U] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem measurableSet_ball] with x hx hxU
    rw [hx, ite_eq_right (not_le.mpr (hUleft x hxU))]
  have hzeroB : u =ᵐ[volume.restrict B] (fun _ => (0 : ℝ)) := by
    filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem measurableSet_ball] with x hx hxB
    rw [hx, ite_eq_right (not_le.mpr (hUleft x (hBU hxB)))]
  have hlocal : MemLocalEnergy s B U u := by
    refine ⟨humeas.restrict, (memLp_congr_ae hzeroB).2 MemLp.zero', ?_⟩
    rw [fractionalEnergy_congr_ae_restrict s B U hzeroU]
    simp [fractionalEnergy]
  have hutail : weightedTailNorm s u < ⊤ := by
    have hbound : weightedTailNorm s u ≤ weightedTailNorm s (fun _ : Space 1 => (1 : ℝ)) := by
      unfold weightedTailNorm
      apply lintegral_mono_ae
      filter_upwards [hu] with x hx
      rw [hx]
      split_ifs <;> simp
    exact lt_of_le_of_lt hbound (weightedTailNorm_one_lt_top (by norm_num) hs0)
  have hf : Integrable (energyIntegrand K t u η) (volume : Measure (Space 1 × Space 1)) :=
    localEnergy_testPair_integrable (by norm_num) hs0 hK hlower hupper t B U
      isBounded_ball measurableSet_ball measurableSet_ball hclosure r hr hsep
      u η hlocal humeas.restrict hutail hηmem hηzero
  have hrelative := localEnergy_relative_increment (by norm_num) hs0 hK hlower hupper
    t B U isBounded_ball measurableSet_ball measurableSet_ball hclosure r hr hsep
    u η hlocal humeas.restrict hutail hηmem hηzero a
  have hεq : 0 < ε ^ ((1 : ℝ) - 2 * s) := Real.rpow_pos_of_pos hε _
  have hεp : 0 ≤ ε ^ (2 * s) := (Real.rpow_pos_of_pos hε _).le
  have hηEnergy : energyForm K t η η ≤ C * ε ^ ((1 : ℝ) - 2 * s) := by
    have hbound := Interior.ballCutoff_energyForm_le
      (by norm_num : 0 < 1) hs0 hs1 hK hlower hupper t x₀ (ε / 16) (by positivity)
    simp only [Nat.cast_one] at hbound
    have hscale : (ε / 16) ^ ((1 : ℝ) - 2 * s) =
        (1 / 16 : ℝ) ^ ((1 : ℝ) - 2 * s) * ε ^ ((1 : ℝ) - 2 * s) := by
      rw [show ε / 16 = (1 / 16 : ℝ) * ε by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 16) hε.le]
    rw [hscale] at hbound
    change energyForm K t η η ≤ (upper / 2) *
      ((1 / 16 : ℝ) ^ ((1 : ℝ) - 2 * s) * ε ^ ((1 : ℝ) - 2 * s) * F) at hbound
    dsimp only [C]
    nlinarith only [hbound, hεq]
  have hPair : energyForm K t u η ≤ -c * ε ^ ((1 : ℝ) - 2 * s) :=
    bufferedStep_pairing_bound hs0 hK hlower hupper t hε u hu hf
  have hphase : (volume (B ∩ {x | 0 < u x + w x})).toReal -
      (volume (B ∩ {x | 0 < u x})).toReal ≤ (volume B).toReal := by
    have hpos : (volume (B ∩ {x | 0 < u x + w x})).toReal ≤ (volume B).toReal :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_left)
    linarith only [hpos, ENNReal.toReal_nonneg (a := volume (B ∩ {x | 0 < u x}))]
  have hBallReal : (volume B).toReal = ε / 8 * V := by
    simpa only [B, r, V, pow_one, Measure.real_def] using
      ball_volume_real_eq_radius_pow (by norm_num : 0 < 1) x₀ (R := r) hr
  have hphaseCost := mul_le_mul_of_nonneg_left hphase hM
  rw [hBallReal] at hphaseCost
  have hEnergyCost := mul_le_mul_of_nonneg_left hηEnergy
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg a))
  have hPairCost := mul_le_mul_of_nonneg_left hPair
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha.le)
  have hEnergyCost' : 2 * a ^ 2 * energyForm K t η η ≤
      (a * c) * ε ^ ((1 : ℝ) - 2 * s) := by
    calc
      _ ≤ 2 * a ^ 2 * (C * ε ^ ((1 : ℝ) - 2 * s)) := hEnergyCost
      _ = _ := by rw [← mul_assoc, haC']
  have hsmall : P * ε ^ (2 * s) < a * c := by
    have hmul := mul_lt_mul_of_pos_right hεsmall
      (by linarith only [hP] : 0 < P + 1)
    rw [div_mul_cancel₀ _ (ne_of_gt (by linarith only [hP] : 0 < P + 1))] at hmul
    nlinarith only [hmul, hεp]
  have hpowers : ε ^ ((1 : ℝ) - 2 * s) * ε ^ (2 * s) = ε := by
    rw [← Real.rpow_add hε, show (1 : ℝ) - 2 * s + 2 * s = 1 by ring, Real.rpow_one]
  have hpenalty : P * ε < a * c * ε ^ ((1 : ℝ) - 2 * s) := by
    have hm := mul_lt_mul_of_pos_right hsmall hεq
    calc
      _ = (P * ε ^ (2 * s)) * ε ^ ((1 : ℝ) - 2 * s) := by
        rw [mul_assoc, mul_comm (ε ^ (2 * s)), hpowers]
      _ < _ := hm
  have hphaseIdentity : M * (ε / 8 * V) = P * ε := by dsimp only [P]; ring
  rw [hphaseIdentity] at hphaseCost
  have hac : 0 < a * c * ε ^ ((1 : ℝ) - 2 * s) := mul_pos (mul_pos ha hc) hεq
  refine ⟨?_, ?_, ?_⟩
  · simpa only [w, Pi.smul_apply, smul_eq_mul] using hrelative.1
  · simpa only [w, Pi.smul_apply, smul_eq_mul] using hrelative.2.1
  · change (∫ z in (Bᶜ ×ˢ Bᶜ)ᶜ,
        energyIntegrand K t (fun x => u x + a * η x) (fun x => u x + a * η x) z -
          energyIntegrand K t u u z) +
        M * ((volume (B ∩ {x | 0 < u x + w x})).toReal -
          (volume (B ∩ {x | 0 < u x})).toReal) < 0
    rw [hrelative.2.2.2, hrelative.2.2.1]
    nlinarith only [hEnergyCost', hPairCost, hphaseCost, hpenalty, hac]

end MathLeanDirichletHeatKernelBounds.Internal
