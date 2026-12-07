/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerFullCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationWeightedTailUniform
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CenteredTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Terminal-power leaf for Byun2023-main.tex:1326--1345.
It uses the actual signed-difference balance and coercivity producers. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Scalar integration by parts for the actual closed-endpoint balance. -/
private theorem terminal_weighted_closed_balance
    {a b : ℝ} (hab : a ≤ b) (A E : ℝ → ℝ)
    (hAac : AbsolutelyContinuousOnInterval A a b)
    (hEInt : Integrable E (volume.restrict (Ioo a b)))
    (hbalance : ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      A t - A r + (∫ s in r..t, E s) = 0)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζa : ζ a = 0) :
    ∀ t ∈ Icc a b,
      IntervalIntegrable (fun s => ζ s ^ 2 * E s) volume a t ∧
      IntervalIntegrable (fun s => A s * (2 * ζ s * deriv ζ s)) volume a t ∧
      A t * ζ t ^ 2 + (∫ s in a..t, ζ s ^ 2 * E s) =
        ∫ s in a..t, A s * (2 * ζ s * deriv ζ s) := by
  intro t ht
  let rho : ℝ → ℝ := fun s => -E s
  let eta : ℝ → ℝ := fun s => ζ s ^ 2
  have hEta : ContDiff ℝ 1 eta := hζ.pow 2
  have hEOn : IntegrableOn E (Ioo a b) volume := hEInt
  have hsub : Ioo a t ⊆ Ioo a b := by
    intro s hs
    exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hEIntLocal : IntervalIntegrable E volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2 (hEOn.mono_set hsub)
  have hAcontLocal : ContinuousOn A (Icc a t) := by
    apply hAac.continuousOn.mono
    intro s hs
    rw [uIcc_of_le hab]
    exact ⟨hs.1, le_trans hs.2 ht.2⟩
  have hfactorCont : ContinuousOn (fun s => 2 * ζ s * deriv ζ s) (Icc a t) :=
    (continuousOn_const.mul hζ.continuous.continuousOn).mul
      hζ.continuous_deriv_one.continuousOn
  have hleftInt : IntervalIntegrable (fun s => eta s * E s) volume a t :=
    hEIntLocal.continuousOn_mul hEta.continuous.continuousOn
  have hrightInt : IntervalIntegrable
      (fun s => A s * (2 * ζ s * deriv ζ s)) volume a t :=
    (hAcontLocal.mul hfactorCont).intervalIntegrable_of_Icc ht.1
  have hEtaDeriv (s : ℝ) : deriv eta s = 2 * ζ s * deriv ζ s := by
    simpa only [eta, Pi.pow_def, Nat.cast_ofNat,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one] using
      ((hζ.differentiable_one s).hasDerivAt.pow 2).deriv
  have hprimitive : ∀ s ∈ uIcc a t,
      A s = A a + (∫ q in a..s, rho q) := by
    intro s hs
    have hs' : s ∈ Icc a t := by
      simpa only [uIcc_of_le ht.1] using hs
    have hsGlobal : s ∈ Icc a b := ⟨hs'.1, le_trans hs'.2 ht.2⟩
    have hbal := hbalance a s ⟨le_rfl, hab⟩ hsGlobal hs'.1
    have hrho : (∫ q in a..s, rho q) = -(∫ q in a..s, E q) := by
      dsimp [rho]
      rw [intervalIntegral.integral_neg]
    have hvalue : A s = A a - (∫ q in a..s, E q) := by
      linarith only [hbal]
    calc
      A s = A a - (∫ q in a..s, E q) := hvalue
      _ = A a + (∫ q in a..s, rho q) := by rw [hrho]; ring
  have hrhoInt : IntervalIntegrable rho volume a t := hEIntLocal.neg
  have hweighted := energyBalance_weighted_identity A rho hrhoInt hprimitive eta hEta
  have hderivIntegral : (∫ s in a..t, deriv eta s * A s) =
      (∫ s in a..t, A s * (2 * ζ s * deriv ζ s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    change deriv eta s * A s = A s * (2 * ζ s * deriv ζ s)
    rw [hEtaDeriv s]
    ring
  have hrhoIntegral : (∫ s in a..t, eta s * rho s) =
      -(∫ s in a..t, eta s * E s) := by
    calc
      (∫ s in a..t, eta s * rho s) =
          ∫ s in a..t, -(eta s * E s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp [rho]
        ring
      _ = -(∫ s in a..t, eta s * E s) := intervalIntegral.integral_neg
  have hraw := hweighted.2.2
  rw [hderivIntegral, hrhoIntegral] at hraw
  have hstart : eta a * A a = 0 := by simp [eta, hζa]
  have hmain : eta t * A t =
      (∫ s in a..t, A s * (2 * ζ s * deriv ζ s)) -
        (∫ s in a..t, eta s * E s) := by
    linarith only [hraw, hstart]
  have hformula : A t * ζ t ^ 2 + (∫ s in a..t, ζ s ^ 2 * E s) =
      ∫ s in a..t, A s * (2 * ζ s * deriv ζ s) := by
    calc
      A t * ζ t ^ 2 + (∫ s in a..t, ζ s ^ 2 * E s) =
          eta t * A t + (∫ s in a..t, eta s * E s) := by
        dsimp [eta]
        ring
      _ = ∫ s in a..t, A s * (2 * ζ s * deriv ζ s) := by
        rw [hmain]
        dsimp [eta]
        ring
  exact ⟨hleftInt, hrightInt, hformula⟩

private theorem terminal_rpow_succ_le (p a : ℝ) (hp : 2 ≤ p)
    (ha : |a| ≤ 2) : |a| ^ (p + 1) ≤ 2 * |a| ^ p := by
  rw [Real.rpow_add' (abs_nonneg a) (by linarith : p + 1 ≠ 0), Real.rpow_one]
  calc
    |a| ^ p * |a| ≤ |a| ^ p * 2 :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg (abs_nonneg a) p)
    _ = _ := by ring

private theorem terminal_power_mass_integrable {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (w W : SpaceTime d → ℝ) (hW : Measurable W) :
    let I := Ioo (-1 : ℝ) 0
    let N := ball (0 : Space d) (1 / 2)
    let μN := volume.restrict N
    let ν := volume.restrict I
    let M : ℝ → ℝ := fun t => ∫ x in N, |w (t, x)| ^ p
    (∀ᵐ t ∂ν, Integrable (fun x => |w (t, x)| ^ p) μN) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (ball (0 : Space d) 1), |w (t, x)| ≤ 2) →
    (∀ᵐ t ∂ν, (fun x => w (t, x)) =ᵐ[volume] fun x => W (t, x)) →
    Integrable M ν := by
  intro I N μN ν M hmass hwbound hsections
  let : IsFiniteMeasure μN := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hM0 (t : ℝ) : 0 ≤ M t :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hMmeas : AEStronglyMeasurable M ν := by
    have hm : Measurable (fun z : SpaceTime d => |W z| ^ p) :=
      (continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p))).measurable.comp hW
    have hMW : StronglyMeasurable (fun t => ∫ x in N, |W (t, x)| ^ p) :=
      hm.stronglyMeasurable.integral_prod_right'
    apply hMW.aestronglyMeasurable.congr
    filter_upwards [hsections] with t ht
    apply integral_congr_ae
    have ht' : (fun x => w (t, x)) =ᵐ[volume.restrict N]
        (fun x => W (t, x)) := ae_restrict_of_ae ht
    filter_upwards [ht'] with x hx
    exact congrArg (fun a : ℝ => |a| ^ p) hx.symm
  have hMbdd : ∀ᵐ t ∂ν,
      ‖M t‖ ≤ (2 : ℝ) ^ p * (volume : Measure (Space d)).real N := by
    filter_upwards [hmass, hwbound]
      with t ht hb
    have hbN : ∀ᵐ x ∂μN, |w (t, x)| ≤ 2 :=
      ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
    have hle : M t ≤ ∫ _x in N, (2 : ℝ) ^ p := by
      apply integral_mono_ae ht (integrable_const _)
      filter_upwards [hbN] with x hx
      exact Real.rpow_le_rpow (abs_nonneg _) hx (by linarith only [hp])
    have hM0' : 0 ≤ M t := hM0 t
    simpa only [Real.norm_eq_abs, abs_of_nonneg hM0', integral_const,
      Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] using hle
  exact memLp_one_iff_integrable.mp (MemLp.of_bound hMmeas _ hMbdd)

private theorem terminal_power_potential_bound {d : ℕ} {p : ℝ} (hp : 2 ≤ p)
    (w : SpaceTime d → ℝ)
    (H : ℝ → Lp ℝ 2 (volume.restrict (ball (0 : Space d) (1 / 2)))) :
    let I := Ioo (-1 : ℝ) 0
    let N := ball (0 : Space d) (1 / 2)
    let μN := volume.restrict N
    let ν := volume.restrict I
    let q := p + 1
    let M : ℝ → ℝ := fun t => ∫ x in N, |w (t, x)| ^ p
    let eta := ballCutoff (0 : Space d) (1 / 4) (by norm_num)
    let A : ℝ → ℝ := fun t => weightedScalarPotential
      (μ := μN) (fun x : ℝ => |x| ^ q / q) (fun x => eta x ^ 2) (H t)
    (∀ t ∈ Icc (-1 : ℝ) 0,
      Integrable (fun x => eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q)) μN) →
    (∀ᵐ t ∂ν, (H t : Space d → ℝ) =ᵐ[volume.restrict (ball 0 (2 / 7))]
      fun x => w (t, x)) →
    (∀ᵐ t ∂ν, Integrable (fun x => |w (t, x)| ^ p) μN) →
    (∀ᵐ t ∂ν, ∀ᵐ x ∂volume.restrict (ball (0 : Space d) 1), |w (t, x)| ≤ 2) →
    (∀ t, 0 ≤ A t) ∧ (∀ᵐ t ∂ν, A t ≤ 2 / q * M t) := by
  intro I N μN ν q M eta A hApowerInt hinner hmass hwbound
  have hq : 0 < q := by dsimp [q]; linarith only [hp]
  have hAbound : ∀ᵐ t ∂ν, A t ≤ 2 / q * M t := by
    filter_upwards [hinner, hmass, hwbound, ae_restrict_mem measurableSet_Ioo]
      with t htInner htStatic htBound htTime
    have hi : ∀ᵐ x ∂μN, x ∈ ball (0 : Space d) (2 / 7) →
        (H t : Space d → ℝ) x = w (t, x) :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_ball).mp htInner)
    have hEq : (fun x => eta x ^ 2 *
        (|(H t : Space d → ℝ) x| ^ q / q)) =ᵐ[μN]
        (fun x => eta x ^ 2 * (|w (t, x)| ^ q / q)) := by
      filter_upwards [hi] with x hx
      by_cases hz : eta x = 0
      · simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul]
      · have hsupp : x ∈ Function.support (ballCutoff 0 (1 / 4) (by norm_num)) := hz
        rw [ballCutoff_support] at hsupp
        have hin : x ∈ ball (0 : Space d) (2 / 7) :=
          ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 2 / 7) hsupp
        rw [hx hin]
    have hAeq : A t = ∫ x in N,
        eta x ^ 2 * (|w (t, x)| ^ q / q) := integral_congr_ae hEq
    have hactualInt : Integrable (fun x =>
        eta x ^ 2 * (|w (t, x)| ^ q / q)) μN :=
      (hApowerInt t ⟨htTime.1.le, htTime.2.le⟩).congr hEq
    have hbN : ∀ᵐ x ∂μN, |w (t, x)| ≤ 2 :=
      ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) htBound
    have hpoint : ∀ᵐ x ∂μN,
        eta x ^ 2 * (|w (t, x)| ^ q / q) ≤ 2 / q * |w (t, x)| ^ p := by
      filter_upwards [hbN] with x hx
      have he := ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num) x
      have hesq : eta x ^ 2 ≤ 1 := by dsimp [eta]; nlinarith only [he.1, he.2]
      have hpw := terminal_rpow_succ_le p (w (t, x)) hp hx
      calc
        _ ≤ |w (t, x)| ^ q / q := mul_le_of_le_one_left (by positivity) hesq
        _ ≤ (2 * |w (t, x)| ^ p) / q := div_le_div_of_nonneg_right hpw hq.le
        _ = _ := by dsimp [q]; ring
    rw [hAeq]
    have hiM := integral_mono_ae hactualInt (htStatic.const_mul (2 / q)) hpoint
    simpa only [integral_const_mul] using hiM
  have hA0 (t : ℝ) : 0 ≤ A t := by
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hq.le)
  exact ⟨hA0, hAbound⟩

private theorem terminal_power_closed_endpoint {q D S L : ℝ}
    (hq : 0 < q) (hD : 0 < D) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (A E M zeta : ℝ → ℝ) (hA0 : ∀ t, 0 ≤ A t) (hM0 : ∀ t, 0 ≤ M t)
    (hzetaRange : ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ zeta t ∧ zeta t ≤ 1)
    (hzetaDeriv : ∀ t ∈ Icc (-1 : ℝ) 0, |deriv zeta t| ≤ L)
    (hzetaPlateau : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, zeta t = 1) :
    let I := Ioo (-1 : ℝ) 0
    Integrable M (volume.restrict I) →
    (∀ᵐ t ∂volume.restrict I, A t ≤ 2 / q * M t) →
    (∀ᵐ t ∂volume.restrict I, -(D * (1 + S)) * M t ≤ zeta t ^ 2 * E t) →
    (∀ t ∈ Icc (-1 : ℝ) 0,
      IntervalIntegrable (fun s => zeta s ^ 2 * E s) volume (-1) t ∧
      IntervalIntegrable (fun s => A s * (2 * zeta s * deriv zeta s)) volume (-1) t ∧
      A t * zeta t ^ 2 + (∫ s in (-1 : ℝ)..t, zeta s ^ 2 * E s) =
        ∫ s in (-1 : ℝ)..t, A s * (2 * zeta s * deriv zeta s)) →
    ∀ b ∈ Icc (-1 / 2 : ℝ) 0,
      A b ≤ (D * (1 + S) + 4 * L / q) * (∫ t in I, M t) := by
  intro I hMInt hAbound hEnergyLower hBalance b hb
  have hbc : b ∈ Icc (-1 : ℝ) 0 := by
    constructor <;> linarith only [hb.1, hb.2]
  have hζb : zeta b = 1 := hzetaPlateau b hb
  let J : Set ℝ := Ioo (-1 : ℝ) b
  have hJsub : J ⊆ I := by
    intro t ht
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hbc.2⟩
  obtain ⟨hWEIntInterval, hRInterval, hbalance⟩ := hBalance b hbc
  have hWEIntJ : Integrable (fun t => zeta t ^ 2 * E t)
      (volume.restrict J) := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc.1).mp hWEIntInterval
  have hRIntJ : Integrable (fun t => A t * (2 * zeta t * deriv zeta t))
      (volume.restrict J) := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hbc.1).mp hRInterval
  have hMIntJ : Integrable M (volume.restrict J) :=
    hMInt.mono_measure (Measure.restrict_mono hJsub le_rfl)
  have hEnergyLowerJ : ∀ᵐ t ∂(volume.restrict J),
      -(D * (1 + S)) * M t ≤ zeta t ^ 2 * E t :=
    ae_restrict_of_ae_restrict_of_subset hJsub hEnergyLower
  have hEpart := integral_mono_ae
    (hMIntJ.const_mul (-(D * (1 + S)))) hWEIntJ hEnergyLowerJ
  have hMpart : (∫ t in J, M t) ≤ ∫ t in I, M t :=
    integral_mono_measure (Measure.restrict_mono hJsub le_rfl)
      (Eventually.of_forall hM0) hMInt
  have hmassCoeff : 0 ≤ D * (1 + S) :=
    mul_nonneg hD.le (by linarith only [hS])
  have hMcost := mul_le_mul_of_nonneg_left hMpart hmassCoeff
  have hEinterval : (∫ t in (-1 : ℝ)..b, zeta t ^ 2 * E t) =
      ∫ t in J, zeta t ^ 2 * E t := by
    rw [intervalIntegral.integral_of_le hbc.1, integral_Ioc_eq_integral_Ioo]
  have hMinterval : (∫ t in (-1 : ℝ)..b, M t) = ∫ t in J, M t := by
    rw [intervalIntegral.integral_of_le hbc.1, integral_Ioc_eq_integral_Ioo]
  have hElower :
      -(D * (1 + S)) * (∫ t in (-1 : ℝ)..b, M t) ≤
        ∫ t in (-1 : ℝ)..b, zeta t ^ 2 * E t := by
    rw [hMinterval, hEinterval]
    simpa only [integral_const_mul] using hEpart
  have hRpoint : ∀ᵐ t ∂(volume.restrict J),
      A t * (2 * zeta t * deriv zeta t) ≤ (4 * L / q) * M t := by
    have hAbJ : ∀ᵐ t ∂(volume.restrict J), A t ≤ 2 / q * M t :=
      ae_restrict_of_ae_restrict_of_subset hJsub hAbound
    filter_upwards [hAbJ, ae_restrict_mem (measurableSet_Ioo)] with t ht htime
    have hz := hzetaRange t ⟨htime.1.le, htime.2.le.trans hbc.2⟩
    have hdv := (le_abs_self (deriv zeta t)).trans
      (hzetaDeriv t ⟨htime.1.le, htime.2.le.trans hbc.2⟩)
    have hfac : 2 * zeta t * deriv zeta t ≤ 2 * L := by
      calc
        _ ≤ 2 * zeta t * L :=
          mul_le_mul_of_nonneg_left hdv (mul_nonneg (by norm_num) hz.1)
        _ ≤ 2 * L := by
          have hh' := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hz.2 (by norm_num : (0 : ℝ) ≤ 2)) hL
          nlinarith only [hh']
    calc
      _ ≤ A t * (2 * L) := mul_le_mul_of_nonneg_left hfac (hA0 t)
      _ ≤ (2 / q * M t) * (2 * L) :=
        mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by ring
  have hRpart := integral_mono_ae hRIntJ (hMIntJ.const_mul (4 * L / q)) hRpoint
  have hRupper :
      (∫ t in (-1 : ℝ)..b, A t * (2 * zeta t * deriv zeta t)) ≤
        (4 * L / q) * (∫ t in I, M t) := by
    have hRset : (∫ t in (-1 : ℝ)..b,
        A t * (2 * zeta t * deriv zeta t)) =
        ∫ t in J, A t * (2 * zeta t * deriv zeta t) := by
      rw [intervalIntegral.integral_of_le hbc.1, integral_Ioc_eq_integral_Ioo]
    rw [hRset]
    calc
      _ ≤ (4 * L / q) * (∫ t in J, M t) := by
        simpa only [integral_const_mul] using hRpart
      _ ≤ _ := mul_le_mul_of_nonneg_left hMpart (by positivity)
  have hbalance' : A b + (∫ t in (-1 : ℝ)..b, zeta t ^ 2 * E t) =
      ∫ t in (-1 : ℝ)..b, A t * (2 * zeta t * deriv zeta t) := by
    simpa only [hζb, one_pow, mul_one] using hbalance
  rw [hMinterval] at hElower
  nlinarith only [hElower, hRupper, hbalance', hMcost]

private theorem terminal_power_small_ball {d : ℕ} {q D S L : ℝ}
    (hqOne : 1 ≤ q) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (w W : SpaceTime d → ℝ) (hW : Measurable W)
    (H : ℝ → Lp ℝ 2 (volume.restrict (ball (0 : Space d) (1 / 2))))
    (M : ℝ → ℝ) (hM0 : ∀ t, 0 ≤ M t) :
    let I := Ioo (-1 : ℝ) 0
    let N := ball (0 : Space d) (1 / 2)
    let μN := volume.restrict N
    let ν := volume.restrict I
    let eta := ballCutoff (0 : Space d) (1 / 4) (by norm_num)
    let A : ℝ → ℝ := fun t => weightedScalarPotential
      (μ := μN) (fun x : ℝ => |x| ^ q / q) (fun x => eta x ^ 2) (H t)
    let μ8 := volume.restrict (ball (0 : Space d) (1 / 8))
    let Ihalf := Ioo (-1 / 2 : ℝ) 0
    let C := D + 4 * L
    (∀ t ∈ Icc (-1 : ℝ) 0,
      Integrable (fun x => eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q)) μN) →
    (∀ᵐ t ∂ν, (H t : Space d → ℝ) =ᵐ[volume.restrict (ball 0 (2 / 7))]
      fun x => w (t, x)) →
    (∀ᵐ t ∂ν, (fun x => w (t, x)) =ᵐ[volume] fun x => W (t, x)) →
    (∀ t ∈ Icc (-1 : ℝ) 0, ∀ᵐ x ∂μN, |(H t : Space d → ℝ) x| ≤ 2) →
    (∀ b ∈ Icc (-1 / 2 : ℝ) 0,
      A b ≤ (D * (1 + S) + 4 * L / q) * (∫ t in I, M t)) →
    ∀ᵐ t ∂(volume : Measure ℝ).restrict Ihalf,
      MemLp (fun x => w (t, x)) (ENNReal.ofReal q) μ8 ∧
      (eLpNorm (fun x => w (t, x)) (ENNReal.ofReal q) μ8) ^ q ≤
        ENNReal.ofReal (C * q * (1 + S) * (∫ t in I, M t)) := by
  intro I N μN ν eta A μ8 Ihalf C hApowerInt hinner hsections hHbound hAendpoint
  let : IsFiniteMeasure μ8 := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hq : 0 < q := zero_lt_one.trans_le hqOne
  have hBallEq : (1 / 8 : ℝ) = (1 / 4) / 2 := by norm_num
  have hB8sub : ball (0 : Space d) (1 / 8) ⊆ N := ball_subset_ball (by norm_num)
  have hIhalfSub : Ihalf ⊆ I := by
    intro t ht
    exact ⟨by linarith only [ht.1], ht.2⟩
  have hinnerHalf := ae_restrict_of_ae_restrict_of_subset hIhalfSub hinner
  have hsectionsHalf := ae_restrict_of_ae_restrict_of_subset hIhalfSub hsections
  have houtput : ∀ᵐ t ∂(volume : Measure ℝ).restrict Ihalf,
      MemLp (fun x => w (t, x)) (ENNReal.ofReal q) μ8 ∧
      (eLpNorm (fun x => w (t, x)) (ENNReal.ofReal q) μ8) ^ q ≤
        ENNReal.ofReal (C * q * (1 + S) * (∫ t in I, M t)) := by
    filter_upwards [hinnerHalf, hsectionsHalf,
      ae_restrict_mem measurableSet_Ioo] with t htInner htSection htTime
    have htclosed : t ∈ Icc (-1 / 2 : ℝ) 0 := ⟨htTime.1.le, htTime.2.le⟩
    have htOriginal : t ∈ Icc (-1 : ℝ) 0 := by
      constructor <;> linarith only [htclosed.1, htclosed.2]
    have hAend := hAendpoint t htclosed
    have hiInner : ∀ᵐ x ∂μ8,
        (H t : Space d → ℝ) x = w (t, x) := by
      have hsubinner : ball (0 : Space d) (1 / 8) ⊆ ball (0 : Space d) (2 / 7) :=
        ball_subset_ball (by norm_num)
      exact ae_restrict_of_ae_restrict_of_subset hsubinner
        htInner
    have hetaOne : ∀ x ∈ ball (0 : Space d) (1 / 8), eta x = 1 := by
      intro x hx
      apply ballCutoff_one
      have hx' : x ∈ ball (0 : Space d) ((1 / 4 : ℝ) / 2) := by
        simpa only [hBallEq] using hx
      exact Metric.ball_subset_closedBall hx'
    have hpotInt : Integrable
        (fun x => eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q)) μN :=
      hApowerInt t htOriginal
    have hpotInt8 : Integrable
        (fun x => eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q)) μ8 :=
      hpotInt.mono_measure (Measure.restrict_mono hB8sub le_rfl)
    have hHbound8 : ∀ᵐ x ∂μ8, |(H t : Space d → ℝ) x| ≤ 2 :=
      ae_restrict_of_ae_restrict_of_subset hB8sub (hHbound t htOriginal)
    have hb8 : ∀ᵐ x ∂μ8, |w (t, x)| ≤ 2 := by
      filter_upwards [hHbound8, hiInner] with x hxH hxEq
      rw [← hxEq]
      exact hxH
    have hpowEq : (fun x => |w (t, x)| ^ q) =ᵐ[μ8]
        (fun x => q * (eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q))) := by
      filter_upwards [hiInner, ae_restrict_mem measurableSet_ball] with x hxInner hx
      rw [← hxInner, hetaOne x hx]
      field_simp [hq.ne']
    have hpowInt : Integrable (fun x => |w (t, x)| ^ q) μ8 :=
      (hpotInt8.const_mul q).congr hpowEq.symm
    have hpotNonneg : ∀ x, 0 ≤
        eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q) := by
      intro x
      exact mul_nonneg (sq_nonneg _) (div_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) hq.le)
    have hpot8le : (∫ x in ball (0 : Space d) (1 / 8),
        eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q)) ≤ A t := by
      calc
        _ ≤ ∫ x in N, eta x ^ 2 * (|(H t : Space d → ℝ) x| ^ q / q) :=
          integral_mono_measure (Measure.restrict_mono hB8sub le_rfl)
            (Eventually.of_forall hpotNonneg) hpotInt
        _ = A t := by rfl
    have hpowIntegral :
        (∫ x in ball (0 : Space d) (1 / 8), |w (t, x)| ^ q) ≤ q * A t := by
      have heqIntegral := integral_congr_ae hpowEq
      rw [heqIntegral]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hpot8le hq.le
    have hscalar :
        (∫ x in ball (0 : Space d) (1 / 8), |w (t, x)| ^ q) ≤
          C * q * (1 + S) * (∫ t in I, M t) := by
      have hbound := hAend
      dsimp [C] at hbound ⊢
      have hqLower : 1 ≤ q := hqOne
      have hbig : 1 ≤ q * (1 + S) := one_le_mul_of_one_le_of_one_le hqLower
        (by linarith only [hS])
      have hcost : q * D * (1 + S) + 4 * L ≤
          (D + 4 * L) * q * (1 + S) := by
        have h4L : 4 * L ≤ 4 * L * (q * (1 + S)) := by
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hbig (show 0 ≤ 4 * L by positivity))
        calc
          q * D * (1 + S) + 4 * L ≤ q * D * (1 + S) + 4 * L * (q * (1 + S)) :=
            add_le_add le_rfl h4L
          _ = (D + 4 * L) * q * (1 + S) := by ring
      have hAineq : q * A t ≤
          (q * D * (1 + S) + 4 * L) * (∫ t in I, M t) := by
        have hcoeff : q * (D * (1 + S) + 4 * L / q) =
            q * D * (1 + S) + 4 * L := by field_simp [hq.ne']
        calc
          q * A t ≤ q * ((D * (1 + S) + 4 * L / q) * (∫ t in I, M t)) :=
            mul_le_mul_of_nonneg_left hbound hq.le
          _ = (q * D * (1 + S) + 4 * L) * (∫ t in I, M t) := by
            rw [← mul_assoc, hcoeff]
      calc
        _ ≤ q * A t := hpowIntegral
        _ ≤ (q * D * (1 + S) + 4 * L) * (∫ t in I, M t) := hAineq
        _ ≤ (D + 4 * L) * q * (1 + S) * (∫ t in I, M t) := by
          have hm : 0 ≤ ∫ t in I, M t := integral_nonneg (fun t => hM0 t)
          exact mul_le_mul_of_nonneg_right hcost hm
        _ = C * q * (1 + S) * (∫ t in I, M t) := rfl
    have hnonneg : ∀ᵐ x ∂μ8, 0 ≤ |w (t, x)| ^ q :=
      Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _
    have htimeMem : AEStronglyMeasurable (fun x => w (t, x)) μ8 := by
      have hWsection : Measurable (fun x : Space d => W (t, x)) :=
        hW.comp (measurable_const.prodMk measurable_id)
      have hWsectionAE : AEStronglyMeasurable
          (fun x : Space d => W (t, x)) μ8 :=
        hWsection.aestronglyMeasurable.mono_measure Measure.restrict_le_self
      have hsection8 : (fun x => w (t, x)) =ᵐ[μ8]
          (fun x => W (t, x)) := ae_restrict_of_ae htSection
      exact hWsectionAE.congr hsection8.symm
    have hMem : MemLp (fun x => w (t, x)) (ENNReal.ofReal q) μ8 := by
      apply MemLp.of_bound htimeMem 2
      filter_upwards [hb8] with x hx
      simpa only [Real.norm_eq_abs] using hx
    have hqNN : (⟨q, hq.le⟩ : NNReal) ≠ 0 := by
      simp [hq.ne']
    have hnormPower :
        (eLpNorm (fun x => w (t, x)) (ENNReal.ofReal q) μ8) ^ q =
          ∫⁻ x in ball (0 : Space d) (1 / 8),
            ENNReal.ofReal (|w (t, x)| ^ q) := by
      rw [ENNReal.ofReal_eq_coe_nnreal hq.le]
      have h := eLpNorm_nnreal_pow_eq_lintegral
        (p := (⟨q, hq.le⟩ : NNReal)) hqNN htimeMem
      convert h using 1
      · rfl
      · apply lintegral_congr
        intro x
        simp only [Real.eNorm_eq_ofReal_abs]
        change ENNReal.ofReal (|w (t, x)| ^ q) =
          ENNReal.ofReal |w (t, x)| ^ q
        exact (ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le).symm
    have hpowerBound :
        (eLpNorm (fun x => w (t, x)) (ENNReal.ofReal q) μ8) ^ q ≤
          ENNReal.ofReal (C * q * (1 + S) * (∫ t in I, M t)) := by
      rw [hnormPower, ← ofReal_integral_eq_lintegral_ofReal hpowInt hnonneg]
      exact ENNReal.ofReal_le_ofReal hscalar
    exact ⟨hMem, hpowerBound⟩
  exact houtput

/-- The actual AE interior-time terminal signed-power estimate. The constant
is chosen from `(d,s,lambda,Lambda)` before `K`, `u`, `h`, or `p`. -/
theorem publicWeak_translation_signed_power_terminal_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      ∀ (h : Space d), ‖h‖ ≤ (1 : ℝ) / 8 →
      ∀ (p : ℝ), 2 ≤ p →
      let I : Set ℝ := Ioo (-1 : ℝ) 0
      let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 / 2 : ℝ) 0),
        MemLp (fun x => w (t, x)) (ENNReal.ofReal (p + 1))
          (volume.restrict (ball (0 : Space d) (1 / 8))) ∧
        (eLpNorm (fun x => w (t, x)) (ENNReal.ofReal (p + 1))
          (volume.restrict (ball (0 : Space d) (1 / 8))) ^ (p + 1) ≤
          ENNReal.ofReal (C * (p + 1) *
            (1 + (tailTimeNorm ∞ I s 1 0 u).toReal) *
            (∫ t in I, ∫ x in ball (0 : Space d) (1 / 2), |w (t, x)| ^ p))) := by
  obtain ⟨Ccoerc, hCcoerc, hStatic⟩ :=
    publicWeak_translation_signed_power_full_coercivity hd hs0 hs1 hlambda hLambda
  obtain ⟨Ctail, hCtail, hUniform⟩ :=
    publicWeak_translation_weightedTail_uniform_exists hd hs0 hs1
  obtain ⟨Ccut, _hCcut, hCutoff⟩ := exists_centered_time_cutoff
  let L : ℝ := 4 * Ccut
  let D : ℝ := Ccoerc * (1 + Ctail)
  let C : ℝ := D + 4 * L
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal h hh
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  let N : Set (Space d) := ball 0 (1 / 2)
  let μN : Measure (Space d) := volume.restrict N
  let μ8 : Measure (Space d) := volume.restrict (ball 0 (1 / 8))
  let ν : Measure ℝ := volume.restrict I
  let S : ℝ := (tailTimeNorm ∞ I s 1 0 u).toReal
  let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hN : N = ball (0 : Space d) (1 / 2) := rfl
  have hwData := publicWeak_translation_difference_tail hd hs0 hs1
    hu htrans htail hlocal h hh
  have hw : IsWeakSolution s K I (ball 0 (4 / 7)) w 0 := by
    simpa only [I, w] using hwData.1
  have _hwTail : tailTimeNorm ∞ I s (2 / 7) 0 w < ∞ := by
    simpa only [I, w] using hwData.2.1
  have hwbound : ∀ᵐ t ∂ν,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 1), |w (t, x)| ≤ 2 := by
    simpa only [I, w] using hwData.2.2
  obtain ⟨H, _hHcont, _hrep, hHbound, hinner, hFactory⟩ :=
    publicWeak_translation_signed_power_balance hd hs0 hs1 hlambda hLambda
      hK hu htrans htail hlocal h hh
  intro p hp
  have hwm := hw.2.2.2.1.aemeasurable
  let W : SpaceTime d → ℝ := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hsections : ∀ᵐ t ∂ν,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := univ) hwm.ae_eq_mk)
  let : IsFiniteMeasure μN := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let : IsFiniteMeasure μ8 := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (ball (0 : Space d) (1 / 2))) := by
    exact isFiniteMeasure_restrict.mpr measure_ball_ne_top
  obtain ⟨chi, hchi, hchirange, hchiplateau, hchisupport, hchideriv⟩ :=
    hCutoff 0 (1 / 2) (3 / 4) (by norm_num) (by norm_num)
  let zeta : ℝ → ℝ := chi
  have hzeta : ContDiff ℝ 1 zeta := hchi.of_le (by simp)
  have hzetaStart : zeta (-1) = 0 := by
    apply hchisupport
    norm_num
  have hzetaRange : ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ zeta t ∧ zeta t ≤ 1 := by
    intro t ht
    exact hchirange t
  have hzetaDeriv : ∀ t ∈ Icc (-1 : ℝ) 0, |deriv zeta t| ≤ L := by
    intro t ht
    have hgap : (3 / 4 : ℝ) - (1 / 2) = 1 / 4 := by norm_num
    have h := hchideriv t
    rw [hgap] at h
    have hdiv : Ccut / (1 / 4 : ℝ) = 4 * Ccut := by ring
    rw [hdiv] at h
    simpa [zeta, L] using h
  have hzetaPlateau : ∀ t ∈ Icc (-1 / 2 : ℝ) 0, zeta t = 1 := by
    intro t ht
    apply hchiplateau
    constructor <;> norm_num at ht ⊢ <;> linarith
  let q : ℝ := p + 1
  let M : ℝ → ℝ := fun t => ∫ x in N, |w (t, x)| ^ p
  let A : ℝ → ℝ := fun t => weightedScalarPotential
    (μ := μN) (fun x : ℝ => |x| ^ q / q) (fun x => eta x ^ 2) (H t)
  let E : ℝ → ℝ := fun t => energyForm K t (fun x => w (t, x))
    (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))
  have hq : 0 < q := by dsimp [q]; linarith only [hp]
  have hqOne : 1 ≤ q := by dsimp [q]; linarith only [hp]
  have hM0 (t : ℝ) : 0 ≤ M t :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hstatic := hStatic hK hu htrans htail hlocal p hp h hh
  have hmass := hstatic.mono fun _ ht => ht.2.2.1
  have hMInt := terminal_power_mass_integrable hp w W hW hmass hwbound hsections
  have hfactory := hFactory p hp
  rcases hfactory with
    ⟨Φ, g, Lip, B, _hformula, _hprimitive, _hLip, _hB, _hderiv, _hgLip,
      _hgBound, _hzero, _hrange, _htest, hEInt, _hspatialE, _hACclipped,
      hAC, hApowerInt, _hpotentialEq, hclosed⟩
  obtain ⟨hTailBound, _hTailNorm, _hTailNormFinite, _hTailFinite⟩ :=
    hUniform K u hu htrans htail hlocal h hh
  obtain ⟨hA0, hAbound⟩ :=
    terminal_power_potential_bound hp w H hApowerInt hinner hmass hwbound
  have hBalance := terminal_weighted_closed_balance (a := -1) (b := 0)
    (by norm_num) A E hAC hEInt hclosed zeta hzeta hzetaStart
  have hEnergyLower : ∀ᵐ t ∂ν,
      -(D * (1 + S)) * M t ≤ zeta t ^ 2 * E t := by
    filter_upwards [hstatic, hTailBound, ae_restrict_mem measurableSet_Ioo]
      with t htStatic htTail htTime
    have hz := hzetaRange t ⟨htTime.1.le, htTime.2.le⟩
    have htReal : (weightedTailNorm s (fun x => w (t, x))).toReal ≤
        Ctail * (1 + S) := by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top htTail
      rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ Ctail * (1 + S))] at he
    have hraw : -(Ccoerc *
        (1 + (weightedTailNorm s (fun x => w (t, x))).toReal) * M t) ≤ E t := by
      have hs := htStatic.2.2.2.2
      have hFnonneg : 0 ≤ (fractionalEnergy s univ univ
          (fun x => eta x * (|w (t, x)| ^ ((p - 1) / 2) * w (t, x)))).toReal :=
        ENNReal.toReal_nonneg
      have hnonneg := mul_nonneg (by positivity : 0 ≤ lambda / (8 * q)) hFnonneg
      dsimp [E]
      nlinarith only [hs, hnonneg]
    have hcost : Ccoerc *
        (1 + (weightedTailNorm s (fun x => w (t, x))).toReal) ≤ D * (1 + S) := by
      have he := mul_le_mul_of_nonneg_left htReal hCcoerc.le
      dsimp [D]
      nlinarith only [he, mul_nonneg hCcoerc.le hS]
    have hzsq0 : 0 ≤ zeta t ^ 2 := sq_nonneg _
    have hzsq1 : zeta t ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have hcost' : zeta t ^ 2 *
        (Ccoerc * (1 + (weightedTailNorm s (fun x => w (t, x))).toReal) * M t) ≤
        D * (1 + S) * M t := by
      calc
        _ ≤ zeta t ^ 2 * (D * (1 + S) * M t) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost (hM0 t)) hzsq0
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hzsq1
    have hmul := mul_le_mul_of_nonneg_left hraw hzsq0
    nlinarith only [hmul, hcost']
  have hAendpoint := terminal_power_closed_endpoint hq hD hS hL A E M zeta hA0 hM0
    hzetaRange hzetaDeriv hzetaPlateau hMInt hAbound hEnergyLower hBalance
  exact terminal_power_small_ball hqOne hS hL w W hW H M hM0
    hApowerInt hinner hsections hHbound hAendpoint

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
