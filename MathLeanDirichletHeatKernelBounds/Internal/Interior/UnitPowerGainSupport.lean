/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPowerTimeBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The source moments, weighted time bounds and Sobolev transfer shared by
the signed and capped positive unit-cylinder gains. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem unit_power_measurable_rpow {X : Type*} [MeasurableSpace X]
    {v : X → ℝ} (hv : Measurable v) (hv0 : ∀ x, 0 < v x) (a : ℝ) :
    Measurable (fun x => v x ^ a) := by
  have heq : (fun x => v x ^ a) = fun x => Real.exp (a * Real.log (v x)) := by
    funext x
    simpa only [mul_comm] using Real.rpow_def_of_pos (hv0 x) a
  rw [heq]
  exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hv))

private theorem unit_power_memHs_congr {d : ℕ} {s : ℝ}
    {v w : Space d → ℝ} (hv : MemHs s v) (heq : v =ᵐ[volume] w) : MemHs s w := by
  refine ⟨hv.1.ae_eq heq, ?_⟩
  rw [← fractionalEnergy_congr_ae s univ univ heq]
  exact hv.2

/-- This is finiteness from L² and positive regularization, not a supplied
finite source moment. It is applied to the original natural weak L² data. -/
private theorem unit_power_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {v : X → ℝ} (hv : MemLp v 2 μ) (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    {ε θ : ℝ} (hε : 0 < ε) (hθ : θ < 1) :
    Integrable (fun x => (v x + ε) ^ θ) μ := by
  let m := hv.aestronglyMeasurable.mk v
  let V := fun x => max (m x) 0 + ε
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
  have hVsq : Integrable (fun x => V x ^ 2) μ := hVlp.integrable_sq
  have hpowmeas := unit_power_measurable_rpow hV hVpos θ
  have hmodel : Integrable (fun x => V x ^ θ) μ := by
    by_cases hθpos : 0 < θ
    · apply Integrable.mono' ((integrable_const (1 : ℝ)).add hVsq)
        hpowmeas.aestronglyMeasurable
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hVpos x).le _)]
      by_cases hx : V x ≤ 1
      · exact (Real.rpow_le_one (hVpos x).le hx hθpos.le).trans
          (le_add_of_nonneg_right (sq_nonneg _))
      · have hpow : V x ^ θ ≤ V x ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) (by linarith only [hθ])
        rw [Real.rpow_two] at hpow
        exact hpow.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
    · apply Integrable.mono' (integrable_const (ε ^ θ)) hpowmeas.aestronglyMeasurable
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hVpos x).le _)]
      exact Real.rpow_le_rpow_of_nonpos hε
        (le_add_of_nonneg_left (le_max_right _ _)) (le_of_not_gt hθpos)
  apply hmodel.congr
  filter_upwards [hrep] with x hx
  exact congrArg (fun q : ℝ => q ^ θ) hx.symm

theorem unit_power_source_moment {d : ℕ} {s ε θ c R : ℝ}
    (K : Kernel d) (u : SpaceTime d → ℝ)
    (hε : 0 < ε) (hθlt : θ < 1) :
    let I := Ioo (-1 : ℝ) 1
    let J := Ioo (c - R / 2) (c + R / 2)
    let S := Metric.ball (0 : Space d) (R / 2)
    let QR := J ×ˢ S
    let M := fun t => ∫ x in S, (u (t, x) + ε) ^ θ
    let F := ∫ z in QR, (u z + ε) ^ θ
    IsWeakSolution s K I (Metric.ball (0 : Space d) (16 / 7)) u 0 →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
    J ⊆ I → S ⊆ Metric.ball (0 : Space d) (16 / 7) →
    Integrable (fun z => (u z + ε) ^ θ) (volume.restrict QR) ∧
      0 ≤ F ∧ F = ∫ t in J, M t := by
  intro I J S QR M F hu hu0 hJI hSP
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have humP : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    hum.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl)
  have huL2P : MemLp u 2 (volume.restrict (I ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      _ measure_ball_lt_top u humP hu.2.2.2.2.2.2.1
  have hQRparent : QR ⊆ I ×ˢ Metric.ball (0 : Space d) (16 / 7) := prod_mono hJI hSP
  have hQRall : QR ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono hJI (subset_univ _)
  have huL2QR : MemLp u 2 (volume.restrict QR) :=
    huL2P.mono_measure (Measure.restrict_mono hQRparent le_rfl)
  let : IsFiniteMeasure (volume.restrict J) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict QR) := by
    rw [show QR = J ×ˢ S from rfl, spacetime_restrict_eq_prod]
    infer_instance
  have hPowerInt : Integrable (fun z => (u z + ε) ^ θ) (volume.restrict QR) :=
    unit_power_integrable huL2QR
      (ae_restrict_of_ae_restrict_of_subset hQRall hu0) hε hθlt
  have hF0 : 0 ≤ F := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hQRall hu0] with z hz
    exact Real.rpow_nonneg (by linarith only [hz, hε]) θ
  have hFubini : F = ∫ t in J, M t := by
    have hp := hPowerInt
    rw [show QR = J ×ˢ S from rfl, spacetime_restrict_eq_prod] at hp
    dsimp only [F]
    rw [show QR = J ×ˢ S from rfl, spacetime_restrict_eq_prod]
    exact integral_prod _ hp
  exact ⟨hPowerInt, hF0, hFubini⟩

theorem unit_power_weighted_budgets
    {s θ Cd Btheta qtheta delta alpha Ct r R kappa F : ℝ}
    (hCd : 0 < Cd) (hB : 0 ≤ Btheta) (hqtheta : 0 ≤ qtheta) (hdelta : 0 ≤ delta)
    (halpha : 0 < alpha) (hF0 : 0 ≤ F) (chi H M D : ℝ → ℝ)
    (hchiSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) chi) (hchiRange : ∀ t, chi t ∈ Icc (0 : ℝ) 1)
    (hSupCoefficient :
      2 * Ct / (R - r) + |θ| * (Cd * Btheta * delta ^ (-2 * s)) ≤ kappa)
    (hEnergyCoefficient :
      (1 / (|θ| * alpha)) * (2 * Ct / (R - r)) +
        (Cd * (Btheta + qtheta) / alpha) * delta ^ (-2 * s) ≤ kappa) :
    let I := Ioo (-1 : ℝ) 1
    let μ := volume.restrict I
    Integrable (fun t => chi t * M t) μ →
    Integrable (fun t => |deriv chi t| * M t) μ →
    (∫ t in I, chi t * M t) ≤ F →
    (∫ t in I, |deriv chi t| * M t) ≤ (2 * Ct / (R - r)) * F →
    Integrable D μ →
    (∀ t ∈ Icc (-1 : ℝ) 1,
      chi t * H t ≤ ∫ τ in (-1 : ℝ)..1,
        (|deriv chi τ| + |θ| * (Cd * Btheta * delta ^ (-2 * s)) * chi τ) * M τ) →
    (alpha * (∫ τ in (-1 : ℝ)..1, chi τ * D τ) ≤
      (1 / |θ|) * (∫ τ in (-1 : ℝ)..1, |deriv chi τ| * M τ) +
        (Cd * (Btheta + qtheta) * delta ^ (-2 * s)) * (∫ τ in (-1 : ℝ)..1, chi τ * M τ)) →
    (∀ t ∈ Icc (-1 : ℝ) 1, chi t * H t ≤ kappa * F) ∧
    Integrable (fun t => chi t * D t) μ ∧ (∫ t in I, chi t * D t) ≤ kappa * F := by
  intro I μ hchiMInt hdchiMInt hchiMass hdchiMass hDint hSup hEnergy
  have hchiH : ∀ t ∈ Icc (-1 : ℝ) 1, chi t * H t ≤ kappa * F := by
    intro t ht
    have hz := hSup t ht
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at hz
    have hsplit : (∫ τ in I, (|deriv chi τ| + |θ| *
          (Cd * Btheta * delta ^ (-2 * s)) * chi τ) * M τ) =
        (∫ τ in I, |deriv chi τ| * M τ) +
          (|θ| * (Cd * Btheta * delta ^ (-2 * s))) * (∫ τ in I, chi τ * M τ) := by
      let b : ℝ := |θ| * (Cd * Btheta * delta ^ (-2 * s))
      have heq : (fun τ : ℝ => (|deriv chi τ| + |θ| *
          (Cd * Btheta * delta ^ (-2 * s)) * chi τ) * M τ) =
          (fun τ : ℝ => |deriv chi τ| * M τ + b * (chi τ * M τ)) := by
        funext τ
        dsimp only [b]
        ring
      rw [heq]
      calc
        (∫ τ in I, |deriv chi τ| * M τ + b * (chi τ * M τ)) =
            (∫ τ in I, |deriv chi τ| * M τ) +
              ∫ τ in I, b * (chi τ * M τ) :=
          integral_add hdchiMInt (hchiMInt.const_mul b)
        _ = _ := congrArg
          (fun z : ℝ => (∫ τ in I, |deriv chi τ| * M τ) + z)
          (integral_const_mul b (fun τ => chi τ * M τ))
    change chi t * H t ≤ ∫ τ in I,
      (|deriv chi τ| + |θ| * (Cd * Btheta * delta ^ (-2 * s)) * chi τ) * M τ at hz
    rw [hsplit] at hz
    have hc0 : 0 ≤ |θ| * (Cd * Btheta * delta ^ (-2 * s)) := by
      positivity
    calc
      chi t * H t ≤ _ := hz
      _ ≤ (2 * Ct / (R - r)) * F +
          (|θ| * (Cd * Btheta * delta ^ (-2 * s))) * F :=
        add_le_add hdchiMass (mul_le_mul_of_nonneg_left hchiMass hc0)
      _ = (2 * Ct / (R - r) + |θ| * (Cd * Btheta * delta ^ (-2 * s))) * F := by ring
      _ ≤ kappa * F := mul_le_mul_of_nonneg_right hSupCoefficient hF0
  have hchiDInt : Integrable (fun t => chi t * D t) μ :=
    hDint.bdd_mul hchiSmooth.continuous.measurable.aestronglyMeasurable.restrict
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hchiRange t).1]
        exact (hchiRange t).2)
  have hchiD : (∫ t in I, chi t * D t) ≤ kappa * F := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at hEnergy
    change alpha * (∫ t in I, chi t * D t) ≤
      (1 / |θ|) * (∫ t in I, |deriv chi t| * M t) +
        (Cd * (Btheta + qtheta) * delta ^ (-2 * s)) *
          (∫ t in I, chi t * M t) at hEnergy
    have hc0 : 0 ≤ Cd * (Btheta + qtheta) * delta ^ (-2 * s) := by
      positivity
    have hbound := hEnergy.trans (add_le_add
      (mul_le_mul_of_nonneg_left hdchiMass (by positivity : 0 ≤ 1 / |θ|))
      (mul_le_mul_of_nonneg_left hchiMass hc0))
    have hid : ((1 / |θ|) * ((2 * Ct / (R - r)) * F) +
        (Cd * (Btheta + qtheta) * delta ^ (-2 * s)) * F) / alpha =
      ((1 / (|θ| * alpha)) * (2 * Ct / (R - r)) +
        (Cd * (Btheta + qtheta) / alpha) * delta ^ (-2 * s)) * F := by ring_nf
    calc
      _ ≤ _ / alpha := (le_div_iff₀ halpha).2 (by simpa only [mul_comm] using hbound)
      _ = _ := hid
      _ ≤ kappa * F := mul_le_mul_of_nonneg_right hEnergyCoefficient hF0
  exact ⟨hchiH, hchiDInt, hchiD⟩

theorem unit_power_sobolev_inputs {d : ℕ} {s ε θ R F kappa : ℝ}
    (hR : R < 1) (hε : 0 < ε) (chi : ℝ → ℝ) (eta : Space d → ℝ)
    (hchiSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) chi) (hetaSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hchiRange : ∀ t, chi t ∈ Icc (0 : ℝ) 1)
    (u V : SpaceTime d → ℝ) (hVmeas : Measurable V) (hVpos : ∀ z, 0 < V z)
    (h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball (0 : Space d) (2 * 1))))
    (M : ℝ → ℝ) :
    let I := Ioo (-1 : ℝ) 1
    let μ := volume.restrict I
    let B := Metric.ball (0 : Space d) 2
    let S := Metric.ball (0 : Space d) (R / 2)
    let D : ℝ → ℝ := fun t => (fractionalEnergy s univ univ
      (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))).toReal
    let H : ℝ → ℝ := fun t => ∫ x in B,
      eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ)
    let W : SpaceTime d → ℝ := fun z => Real.sqrt (chi z.1) * eta z.2 * V z ^ (θ / 2)
    Function.support eta ⊆ S → S ⊆ B →
    (∀ᵐ t ∂μ, (fun x => u (t, x) + ε) =ᵐ[volume] fun x => V (t, x)) →
    (∀ᵐ t ∂μ, ∀ᵐ x ∂volume, 0 ≤ u (t, x)) →
    (∀ᵐ t ∂μ, (h t : Space d → ℝ) =ᵐ[volume.restrict B]
      (fun x => ballCutoff (0 : Space d) (16 / 7) (by positivity) x * u (t, x))) →
    (∀ᵐ t ∂μ, MemHs s (fun x => eta x * (u (t, x) + ε) ^ (θ / 2))) →
    (∀ᵐ t ∂μ, H t ≤ M t) →
    Integrable (fun t => chi t * M t) μ → (∫ t in I, chi t * M t) ≤ F →
    (∀ t ∈ Icc (-1 : ℝ) 1, chi t * H t ≤ kappa * F) →
    Integrable (fun t => chi t * D t) μ → (∫ t in I, chi t * D t) ≤ kappa * F →
    Measurable W ∧ (∀ᵐ t ∂μ, MemHs s (fun x => W (t, x))) ∧
      (∀ᵐ t ∂μ, (∫ x : Space d, W (t, x) ^ 2) ≤ kappa * F) ∧
      Integrable (fun t => ∫ x : Space d, W (t, x) ^ 2) μ ∧
      (∫ t in I, ∫ x : Space d, W (t, x) ^ 2) ≤ F ∧
      Integrable (fun t => (fractionalEnergy s univ univ (fun x => W (t, x))).toReal) μ ∧
      (∫ t in I, (fractionalEnergy s univ univ (fun x => W (t, x))).toReal) ≤ kappa * F := by
  intro I μ B S D H W hetaS hSB hVslice hu0slice hhTrace hRawHs hHM
    hchiMInt hchiMass hchiH hchiDInt hchiD
  have hWmeas : Measurable W :=
    ((Real.continuous_sqrt.measurable.comp (hchiSmooth.continuous.measurable.comp
      measurable_fst)).mul
      (hetaSmooth.continuous.measurable.comp measurable_snd)).mul
        (unit_power_measurable_rpow hVmeas hVpos (θ / 2))
  have hWraw : ∀ᵐ t ∂μ,
      (fun x => Real.sqrt (chi t) * (eta x * (u (t, x) + ε) ^ (θ / 2))) =ᵐ[volume]
        (fun x => W (t, x)) := by
    filter_upwards [hVslice] with t ht
    filter_upwards [ht] with x hx
    dsimp only [W]
    rw [hx]
    ring
  have hWHs : ∀ᵐ t ∂μ, MemHs s (fun x => W (t, x)) := by
    filter_upwards [hRawHs, hWraw] with t ht heq
    exact unit_power_memHs_congr (MemHs.smul s (Real.sqrt (chi t)) ht) heq
  have hetaB (x : Space d) (hx : x ∉ B) : eta x = 0 := by
    by_contra hne
    exact hx (hSB (hetaS hne))
  have hMassEq : ∀ᵐ t ∂μ, (∫ x : Space d, W (t, x) ^ 2) = chi t * H t := by
    filter_upwards [hWraw, hhTrace, hu0slice] with t hw ht hu0t
    have hrawSq (x : Space d) (hx : 0 ≤ u (t, x)) :
        ((u (t, x) + ε) ^ (θ / 2)) ^ 2 = (u (t, x) + ε) ^ θ := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by linarith only [hx, hε])]
      congr 1
      ring
    have htraceSq : (fun x => (eta x * (u (t, x) + ε) ^ (θ / 2)) ^ 2) =ᵐ[
        volume.restrict B] (fun x => eta x ^ 2 * (((h t : Space d → ℝ) x + ε) ^ θ)) := by
      filter_upwards [ht, ae_restrict_of_ae hu0t] with x hx hx0
      by_cases he : eta x = 0
      · simp only [he, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      · have hparent : ballCutoff (0 : Space d) (16 / 7) (by positivity) x = 1 := by
          apply ballCutoff_one
          have hi : dist x 0 < R / 2 := hetaS he
          change dist x 0 ≤ (16 / 7) / 2
          linarith only [hi, hR]
        rw [hx, hparent, one_mul, mul_pow, hrawSq x hx0]
    calc
      (∫ x : Space d, W (t, x) ^ 2) =
          ∫ x : Space d, chi t * (eta x * (u (t, x) + ε) ^ (θ / 2)) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hw] with x hx
        rw [← hx, mul_pow, Real.sq_sqrt (hchiRange t).1]
      _ = chi t * ∫ x : Space d, (eta x * (u (t, x) + ε) ^ (θ / 2)) ^ 2 := integral_const_mul _ _
      _ = chi t * ∫ x in B, (eta x * (u (t, x) + ε) ^ (θ / 2)) ^ 2 := by
        congr 1
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        rw [hetaB x hx, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      _ = chi t * H t := congrArg (fun z : ℝ => chi t * z) (integral_congr_ae htraceSq)
  have hEnergyEq : ∀ᵐ t ∂μ,
      (fractionalEnergy s univ univ (fun x => W (t, x))).toReal = chi t * D t := by
    filter_upwards [hWraw] with t ht
    rw [← fractionalEnergy_congr_ae s univ univ ht, fractionalEnergy_smul,
      Real.sq_sqrt (hchiRange t).1, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (hchiRange t).1]
  let Mass : ℝ → ℝ := fun t => ∫ x : Space d, W (t, x) ^ 2
  have hMass0 (t : ℝ) : 0 ≤ Mass t := integral_nonneg fun x => sq_nonneg _
  have hMassMeas : AEStronglyMeasurable Mass μ :=
    ((hWmeas.pow_const 2).stronglyMeasurable.integral_prod_right').aestronglyMeasurable.restrict
  have hMassInt : Integrable Mass μ := by
    apply Integrable.mono' hchiMInt hMassMeas
    filter_upwards [hMassEq, hHM] with t ht htM
    rw [Real.norm_eq_abs, abs_of_nonneg (hMass0 t)]
    change (∫ x : Space d, W (t, x) ^ 2) ≤ chi t * M t
    rw [ht]
    exact mul_le_mul_of_nonneg_left htM (hchiRange t).1
  have hMassL : (∫ t in I, Mass t) ≤ F := by
    apply (integral_mono_ae hMassInt hchiMInt ?_).trans hchiMass
    filter_upwards [hMassEq, hHM] with t ht htM
    change (∫ x : Space d, W (t, x) ^ 2) ≤ chi t * M t
    rw [ht]
    exact mul_le_mul_of_nonneg_left htM (hchiRange t).1
  have hMassS : ∀ᵐ t ∂μ, Mass t ≤ kappa * F := by
    filter_upwards [hMassEq, ae_restrict_mem measurableSet_Ioo] with t ht htI
    change (∫ x : Space d, W (t, x) ^ 2) ≤ kappa * F
    rw [ht]
    exact hchiH t ⟨htI.1.le, htI.2.le⟩
  have hWenergyInt : Integrable
      (fun t => (fractionalEnergy s univ univ (fun x => W (t, x))).toReal) μ :=
    hchiDInt.congr (by
      filter_upwards [hEnergyEq] with t ht
      exact ht.symm)
  have hWenergy : (∫ t in I,
      (fractionalEnergy s univ univ (fun x => W (t, x))).toReal) ≤ kappa * F := by
    rw [integral_congr_ae hEnergyEq]
    exact hchiD
  exact ⟨hWmeas, hWHs, hMassS, hMassInt, hMassL, hWenergyInt, hWenergy⟩

/-- Taking the Sobolev root retains the zero-mass case. There is no division
by F or by the norm of the solution. -/
private theorem unit_power_sobolev_root
    {N : ℝ≥0∞} {q Cs B F : ℝ} (hq : 2 < q) (hCs : 0 < Cs)
    (hB : 1 ≤ B) (hF : 0 ≤ F)
    (hN : N ^ q ≤ ENNReal.ofReal
      (Cs * (B * F) ^ ((q - 2) / 2) * (B * F + F))) :
    N ^ (2 : ℕ) ≤
      ENNReal.ofReal ((2 * Cs) ^ (2 / q) * B * F) := by
  have hq0 : 0 < q := lt_trans (by norm_num) hq
  have ha : 0 ≤ (q - 2) / 2 := by linarith only [hq]
  have hBF : 0 ≤ B * F := mul_nonneg (by linarith only [hB]) hF
  have hsum : B * F + F ≤ 2 * (B * F) := by
    have hmul := mul_le_mul_of_nonneg_right hB hF
    nlinarith only [hmul]
  have hexp : (q - 2) / 2 + 1 = q / 2 := by ring
  have hpow : (B * F) ^ ((q - 2) / 2) * (B * F) = (B * F) ^ (q / 2) := by
    rw [← hexp, Real.rpow_add_of_nonneg hBF ha zero_le_one, Real.rpow_one]
  have hbound : N ^ q ≤ ENNReal.ofReal (2 * Cs * (B * F) ^ (q / 2)) := by
    apply hN.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ Cs * (B * F) ^ ((q - 2) / 2) * (2 * (B * F)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 2 * Cs * ((B * F) ^ ((q - 2) / 2) * (B * F)) := by ring
      _ = _ := by rw [hpow]
  have hr := ENNReal.rpow_le_rpow hbound (by positivity : 0 ≤ 2 / q)
  have hexp2 : q * (2 / q) = 2 := by field_simp [hq0.ne']
  have hexp1 : (q / 2) * (2 / q) = 1 := by field_simp [hq0.ne']
  rw [← ENNReal.rpow_mul, hexp2, ENNReal.rpow_two,
    ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 2 * Cs * (B * F) ^ (q / 2))
      (by positivity : 0 ≤ 2 / q)] at hr
  have hreal : (2 * Cs * (B * F) ^ (q / 2)) ^ (2 / q) =
      (2 * Cs) ^ (2 / q) * B * F := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hBF _),
      ← Real.rpow_mul hBF, hexp1, Real.rpow_one]
    ring
  rwa [hreal] at hr

theorem unit_power_norm_gain {d : ℕ} {q Cs A ε θ c r R : ℝ}
    (hq2 : 2 < q) (hCs : 0 < Cs) (hgap : 0 < R - r) (hε : 0 < ε)
    (chi : ℝ → ℝ) (eta : Space d → ℝ) (u V : SpaceTime d → ℝ)
    (hVpos : ∀ z, 0 < V z)
    (hchiOne : ∀ t ∈ Icc (c - r / 2) (c + r / 2), chi t = 1)
    (hetaOne : ∀ x ∈ Metric.closedBall (0 : Space d) (r / 2), eta x = 1) :
    let I := Ioo (-1 : ℝ) 1
    let J := Ioo (c - R / 2) (c + R / 2)
    let S := Metric.ball (0 : Space d) (R / 2)
    let QR := J ×ˢ S
    let Qr := Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2)
    let F := ∫ z in QR, (u z + ε) ^ θ
    let kappa := A * (1 + |θ|) ^ 2 * (R - r) ^ (-2 : ℝ)
    let C := max 1 ((2 * Cs) ^ (2 / q) * A)
    let W : SpaceTime d → ℝ := fun z => Real.sqrt (chi z.1) * eta z.2 * V z ^ (θ / 2)
    Qr ⊆ I ×ˢ univ → QR ⊆ I ×ˢ univ →
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), 0 ≤ u z) →
    (fun z => u z + ε) =ᵐ[volume.restrict (I ×ˢ univ)] V →
    Integrable (fun z => (u z + ε) ^ θ) (volume.restrict QR) →
    0 ≤ F → 1 ≤ kappa → Measurable W →
    (eLpNorm W (ENNReal.ofReal q) (volume.restrict (I ×ˢ univ))) ^ q ≤
      ENNReal.ofReal (Cs * (kappa * F) ^ ((q - 2) / 2) * (kappa * F + F)) →
    eLpNorm (fun z => (u z + ε) ^ θ) (ENNReal.ofReal (q / 2)) (volume.restrict Qr) ≤
      ENNReal.ofReal (C * (1 + |θ|) ^ 2 * (R - r) ^ (-2 : ℝ)) *
        eLpNorm (fun z => (u z + ε) ^ θ) 1 (volume.restrict QR) := by
  intro I J S QR Qr F kappa C W hQrI hQRall hu0 hVrep hPowerInt hF0 hk1 hWmeas hWgain
  have hC0 : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hWroot := unit_power_sobolev_root hq2 hCs hk1 hF0 hWgain
  have hWone : ∀ z ∈ Qr, W z = V z ^ (θ / 2) := by
    intro z hz
    have ht : chi z.1 = 1 := hchiOne z.1 ⟨hz.1.1.le, hz.1.2.le⟩
    have hx : eta z.2 = 1 := hetaOne z.2 (Metric.ball_subset_closedBall hz.2)
    dsimp only [W]
    rw [ht, Real.sqrt_one, hx, one_mul, one_mul]
  have hQrMeas : MeasurableSet Qr := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hWnorm : eLpNorm (fun z => (u z + ε) ^ θ) (ENNReal.ofReal (q / 2))
      (volume.restrict Qr) =
        eLpNorm W (ENNReal.ofReal q) (volume.restrict Qr) ^ (2 : ℕ) := by
    have heq : (fun z => (u z + ε) ^ θ) =ᵐ[volume.restrict Qr]
        (fun z => ‖W z‖ ^ (2 : ℝ)) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQrI hVrep,
        ae_restrict_mem hQrMeas] with z hz hzQ
      rw [hz, hWone z hzQ, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (hVpos z).le _),
        ← Real.rpow_mul (hVpos z).le]
      congr 1
      ring
    rw [eLpNorm_congr_ae heq,
      eLpNorm_norm_rpow W hWmeas.aestronglyMeasurable.restrict (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by linarith only [hq2] : 0 ≤ q / 2),
      show q / 2 * 2 = q by ring, ENNReal.rpow_two]
  have hSourceNorm : eLpNorm (fun z => (u z + ε) ^ θ) 1 (volume.restrict QR) =
      ENNReal.ofReal F := by
    rw [eLpNorm_one_eq_lintegral_eNorm hPowerInt.aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal hPowerInt]
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hQRall hu0] with z hz
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg
        (Real.rpow_nonneg (by linarith only [hz, hε]) _)]
    · filter_upwards [ae_restrict_of_ae_restrict_of_subset hQRall hu0] with z hz
      exact Real.rpow_nonneg (by linarith only [hz, hε]) _
  rw [hWnorm, hSourceNorm]
  have hWrestrict : eLpNorm W (ENNReal.ofReal q) (volume.restrict Qr) ≤
      eLpNorm W (ENNReal.ofReal q) (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hQrI le_rfl)
  calc
    _ ≤ eLpNorm W (ENNReal.ofReal q)
        (volume.restrict (I ×ˢ (univ : Set (Space d)))) ^ (2 : ℕ) :=
      ENNReal.pow_le_pow_left hWrestrict
    _ ≤ ENNReal.ofReal ((2 * Cs) ^ (2 / q) * kappa * F) := hWroot
    _ ≤ ENNReal.ofReal (C * (1 + |θ|) ^ 2 * (R - r) ^ (-2 : ℝ)) * ENNReal.ofReal F := by
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (1 + |θ|) ^ 2 * (R - r) ^ (-2 : ℝ))]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [kappa]
      have hCA : (2 * Cs) ^ (2 / q) * A ≤ C := le_max_right _ _
      have hmult : 0 ≤ (1 + |θ|) ^ 2 * (R - r) ^ (-2 : ℝ) * F := by positivity
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hCA hmult

end MathLeanDirichletHeatKernelBounds.Internal.Interior
