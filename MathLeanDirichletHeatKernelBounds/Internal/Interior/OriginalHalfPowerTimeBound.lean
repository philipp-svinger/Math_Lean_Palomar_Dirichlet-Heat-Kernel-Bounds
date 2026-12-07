/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPowerTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CenteredTimeCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A time bound for the half-power moment of an unforced symmetric weak solution, for every
positive dimension and `0 < s < 1`. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem original_time_half_power_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {v : X → ℝ} (hv : MemLp v 2 μ) (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => (v x + ε) ^ (1 / 2 : ℝ)) μ := by
  let m : X → ℝ := hv.aestronglyMeasurable.mk v
  let V : X → ℝ := fun x => max (m x) 0 + ε
  have hm : Measurable m := hv.aestronglyMeasurable.measurable_mk
  have hV : Measurable V := (hm.max measurable_const).add measurable_const
  have hVpos (x : X) : 0 < V x :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  have hrep : (fun x => v x + ε) =ᵐ[μ] V := by
    filter_upwards [hv.aestronglyMeasurable.ae_eq_mk, hv0] with x hx hx0
    dsimp only [V, m]
    rw [← hx, max_eq_left hx0]
  have hVlp : MemLp V 2 μ :=
    (memLp_congr_ae hrep).1 (hv.add (memLp_const ε))
  have hVsq : Integrable (fun x => V x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hVlp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hpowmeas : Measurable (fun x => V x ^ (1 / 2 : ℝ)) := by
    have heq : (fun x => V x ^ (1 / 2 : ℝ)) =
        fun x => Real.exp ((1 / 2 : ℝ) * Real.log (V x)) := by
      funext x
      simpa only [mul_comm] using Real.rpow_def_of_pos (hVpos x) (1 / 2 : ℝ)
    rw [heq]
    exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hV))
  have hmodel : Integrable (fun x => V x ^ (1 / 2 : ℝ)) μ := by
    apply Integrable.mono' ((integrable_const (1 : ℝ)).add hVsq)
      hpowmeas.aestronglyMeasurable
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hVpos x).le _)]
    by_cases hx : V x ≤ 1
    · exact (Real.rpow_le_one (hVpos x).le hx (by norm_num)).trans
        (le_add_of_nonneg_right (sq_nonneg _))
    · have hp : V x ^ (1 / 2 : ℝ) ≤ V x ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (by norm_num)
      rw [Real.rpow_two] at hp
      exact hp.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  apply hmodel.congr
  filter_upwards [hrep] with x hx
  exact congrArg (fun q : ℝ => q ^ (1 / 2 : ℝ)) hx.symm

/-- Raw original half-power mass is integrable on the outer cylinder and is
bounded, at almost every middle-half time, on the core ball. Both positive
constants precede all geometry, kernels, solutions, tail exponents and epsilon.
The actual continuous trace is selected internally before regularization.
The tail assumption is the original extended norm, including pTail=infinity. -/
theorem publicWeak_original_half_power_time_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cdata : ℝ, 0 < Cdata ∧ ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ (x₀ : Space d) (rparent : ℝ), 0 < rparent →
      ∀ R : ℝ, 0 < R → R ≤ rparent / 4 →
      ∀ a b : ℝ, a < b → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * rparent / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo a b) s (8 * rparent / 7) x₀ u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∀ ε : ℝ, 0 < ε →
      Integrable (fun t => ∫ x in Metric.ball x₀ (2 * R),
        (u (t, x) + ε) ^ (1 / 2 : ℝ)) (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict
          (Ioo (a + (b - a) / 4) (a + 3 * (b - a) / 4)),
        Integrable (fun x => (u (t, x) + ε) ^ (1 / 2 : ℝ))
          (volume.restrict (Metric.ball x₀ (R / 2))) ∧
        (∫ x in Metric.ball x₀ (R / 2), (u (t, x) + ε) ^ (1 / 2 : ℝ)) ≤
          (Ctime / (b - a) + Cdata * R ^ (-2 * s)) *
            (∫ τ in Ioo a b, ∫ x in Metric.ball x₀ (2 * R),
              (u (τ, x) + ε) ^ (1 / 2 : ℝ))) := by
  obtain ⟨Cchi, hCchi, Cbase, hCbase, hfamily⟩ :=
    publicWeak_nested_power_time_bounds hd hs0 hs1 hlambda hLambda
  obtain ⟨Cplateau, hCplateau, hplateau⟩ := exists_centered_time_cutoff
  let Cs : ℝ := (5 / 2 : ℝ) * Cbase * (1 / 2 : ℝ) ^ (-2 * s)
  have hCs : 0 < Cs := by
    dsimp only [Cs]
    exact mul_pos (mul_pos (by norm_num) hCbase)
      (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨Cs, hCs, 4 * Cplateau, by positivity, ?_⟩
  intro x₀ rparent hrparent R hR hRparent a b hab K hK u hu pTail hpTail hTail hu0
  obtain ⟨eta, hsmooth, hrange, hone, _hcompact, _hsupp, _hlip, hPDE⟩ :=
    hfamily x₀ rparent hrparent R (2 * R) hR.le
      (by linarith only [hR]) (by linarith only [hRparent])
  obtain ⟨h, _hcont, htrace, hh0, hdata⟩ :=
    hPDE a b hab K hK u hu pTail hpTail hTail hu0
  intro ε hε
  obtain ⟨_hMint, _hEint, _hDint, _hHs, _hH0, _hHM, _hHac, _hclosed, htime⟩ :=
    hdata ε (1 / 2) hε (by norm_num) (by norm_num)
  dsimp only at htime
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioo (a + (b - a) / 4) (a + 3 * (b - a) / 4)
  let μ : Measure ℝ := volume.restrict I
  let S : Set (Space d) := Metric.ball x₀ (2 * R)
  let B : Set (Space d) := Metric.ball x₀ (2 * rparent)
  let Q : Set (Space d) := Metric.ball x₀ (R / 2)
  let P : Set (Space d) := Metric.ball x₀ (16 * rparent / 7)
  let ν : Measure (Space d) := volume.restrict S
  let M : ℝ → ℝ := fun t => ∫ x in S, (u (t, x) + ε) ^ (1 / 2 : ℝ)
  let H : ℝ → ℝ := fun t => ∫ x in B,
    eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ))
  let A : ℝ := |(1 / 2 : ℝ)| *
    (Cbase * (1 + 2 / (1 - (1 / 2 : ℝ))) * ((2 * R - R) / 2) ^ (-2 * s))
  have hAeq : A = Cs * R ^ (-2 * s) := by
    dsimp only [A, Cs]
    rw [show (2 * R - R) / 2 = (1 / 2 : ℝ) * R by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hR.le]
    norm_num
    ring
  have hA0 : 0 ≤ A := by
    rw [hAeq]
    exact mul_nonneg hCs.le (Real.rpow_nonneg hR.le _)
  have hSP : S ⊆ P := by
    intro x hx
    have hx' : dist x x₀ < 2 * R := hx
    change dist x x₀ < 16 * rparent / 7
    linarith only [hx', hRparent, hrparent]
  have hQS : Q ⊆ S := Metric.ball_subset_ball (by linarith only [hR])
  have hQB : Q ⊆ B := by
    intro x hx
    have hx' : dist x x₀ < R / 2 := hx
    change dist x x₀ < 2 * rparent
    linarith only [hx', hRparent, hrparent]
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  -- Derive raw product integrability from the original weak mixed-L2 field.
  -- No conversion of an infinite extended norm to a real number is used.
  have hum : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  have humP : AEStronglyMeasurable u (volume.restrict (I ×ˢ P)) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ P)) le_rfl)
  have huL2P : MemLp u 2 (volume.restrict (I ×ˢ P)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      P measure_ball_lt_top u humP hu.2.2.2.2.2.2.1
  have huL2 : MemLp u 2 (μ.prod ν) := by
    rw [← spacetime_restrict_eq_prod I S]
    exact huL2P.mono_measure (Measure.restrict_mono (prod_mono_right hSP) le_rfl)
  have hu0prod : ∀ᵐ z ∂μ.prod ν, 0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod I S]
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono_right (subset_univ S)) hu0
  have hpower : Integrable (fun z : SpaceTime d => (u z + ε) ^ (1 / 2 : ℝ))
      (μ.prod ν) := original_time_half_power_integrable huL2 hu0prod hε
  have hMint : Integrable M μ := hpower.integral_prod_left
  have hMassSlices : ∀ᵐ t ∂μ,
      Integrable (fun x => (u (t, x) + ε) ^ (1 / 2 : ℝ)) ν := hpower.prod_right_ae
  have huNonnegSlices : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume, 0 ≤ u (t, x) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hu0
  have hM0 : ∀ᵐ t ∂μ, 0 ≤ M t := by
    filter_upwards [huNonnegSlices] with t ht
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact Real.rpow_nonneg (add_nonneg hx hε.le) _
  -- Compare the genuine trace mass to the raw core mass at AE times only.
  have hcore : ∀ᵐ t ∂μ,
      Integrable (fun x => (u (t, x) + ε) ^ (1 / 2 : ℝ))
        (volume.restrict Q) ∧
      (∫ x in Q, (u (t, x) + ε) ^ (1 / 2 : ℝ)) ≤ H t := by
    filter_upwards [htrace, hMassSlices, ae_restrict_mem measurableSet_Ioo]
      with t htr hslice htI
    have htcc : t ∈ Icc a b := Ioo_subset_Icc_self htI
    let : IsFiniteMeasure (volume.restrict B) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have htracePower : Integrable
        (fun x => (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ)))
        (volume.restrict B) :=
      original_time_half_power_integrable (Lp.memLp (h t)) (hh0 t htcc) hε
    have hweighted : Integrable
        (fun x => eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ)))
        (volume.restrict B) := by
      refine htracePower.bdd_mul (c := 1)
        (hsmooth.continuous.pow 2).aestronglyMeasurable ?_
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (givenScalarWeight_sq_mem_Icc eta hrange x).2
    have htrQ := ae_restrict_of_ae_restrict_of_subset hQB htr
    have hEq : (fun x => (u (t, x) + ε) ^ (1 / 2 : ℝ))
        =ᵐ[volume.restrict Q]
        (fun x => eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ))) := by
      filter_upwards [htrQ, ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx hxQ
      have hdQ : dist x x₀ < R / 2 := hxQ
      have heta : eta x = 1 := hone x (by
        change dist x x₀ ≤ R
        linarith only [hdQ, hR])
      have hparent : ballCutoff x₀ (16 * rparent / 7) (by positivity) x = 1 := by
        apply ballCutoff_one
        change dist x x₀ ≤ (16 * rparent / 7) / 2
        linarith only [hdQ, hRparent, hrparent]
      rw [heta, hx, hparent, one_mul, one_pow, one_mul]
    refine ⟨hslice.mono_measure (Measure.restrict_mono hQS le_rfl), ?_⟩
    calc
      (∫ x in Q, (u (t, x) + ε) ^ (1 / 2 : ℝ)) =
          ∫ x in Q, eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ (1 / 2 : ℝ)) :=
        integral_congr_ae hEq
      _ ≤ H t := by
        apply integral_mono_measure (Measure.restrict_mono hQB le_rfl) _ hweighted
        filter_upwards [hh0 t htcc] with x hx
        exact mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (add_nonneg hx hε.le) _)
  obtain ⟨chi, hchi, hchiRange, hchiOne, hchiZero, hchiDeriv⟩ :=
    hplateau ((a + b) / 2) ((b - a) / 4) ((b - a) / 2)
      (by linarith only [hab]) (by linarith only [hab])
  have hchiA : chi a = 0 := hchiZero a (by intro ht; linarith only [ht.1])
  have hchiB : chi b = 0 := hchiZero b (by intro ht; linarith only [ht.2])
  have hweightedTime := (htime chi (hchi.of_le (by norm_num))
    (fun t _ => (hchiRange t).1) hchiA hchiB).1
  have hMInt : IntervalIntegrable M volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr hMint
  have hderInt : Integrable (fun t => |deriv chi t| * M t) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hMInt.continuousOn_mul (hchi.of_le (by norm_num)).continuous_deriv_one.continuousOn.abs)
  have hchiMint : Integrable (fun t => chi t * M t) μ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      (hMInt.continuousOn_mul hchi.continuous.continuousOn)
  have hWint : Integrable (fun t => (|deriv chi t| + A * chi t) * M t) μ := by
    apply (hderInt.add (hchiMint.const_mul A)).congr
    exact Filter.Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring
  have hderBound (t : ℝ) : |deriv chi t| ≤ 4 * Cplateau / (b - a) := by
    have heq : Cplateau / ((b - a) / 2 - (b - a) / 4) =
        4 * Cplateau / (b - a) := by
      rw [show (b - a) / 2 - (b - a) / 4 = (b - a) / 4 by ring,
        div_div_eq_mul_div]
      ring
    simpa only [heq] using hchiDeriv t
  have hWbound : (∫ t, (|deriv chi t| + A * chi t) * M t ∂μ) ≤
      (4 * Cplateau / (b - a) + Cs * R ^ (-2 * s)) * (∫ t, M t ∂μ) := by
    rw [← integral_const_mul]
    apply integral_mono_ae hWint (hMint.const_mul _)
    filter_upwards [hM0] with t ht
    apply mul_le_mul_of_nonneg_right _ ht
    have hcoef := add_le_add (hderBound t)
      (mul_le_mul_of_nonneg_left (hchiRange t).2 hA0)
    simpa only [mul_one, hAeq] using hcoef
  have hJI : J ⊆ I := by
    intro t ht
    constructor <;> dsimp only [J] at ht <;> linarith only [ht.1, ht.2, hab]
  refine ⟨hMint, ?_⟩
  have hcoreJ := ae_restrict_of_ae_restrict_of_subset hJI hcore
  filter_upwards [hcoreJ, ae_restrict_mem measurableSet_Ioo] with t ht htJ
  refine ⟨ht.1, ht.2.trans ?_⟩
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self (hJI htJ)
  have hcone : chi t = 1 := hchiOne t (by
    constructor <;> linarith only [htJ.1, htJ.2])
  have hHt : H t ≤ ∫ τ, (|deriv chi τ| + A * chi τ) * M τ ∂μ := by
    simpa only [hcone, one_mul, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] using hweightedTime t htI
  exact hHt.trans hWbound

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
