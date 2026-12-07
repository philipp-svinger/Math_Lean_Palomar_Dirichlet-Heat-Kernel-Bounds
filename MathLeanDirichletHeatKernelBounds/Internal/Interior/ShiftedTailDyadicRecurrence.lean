/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ShiftedTailDeGiorgiStep
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedIterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dyadic recurrence at tail-shifted levels increasing from `M` to `2M` as the radii shrink from
three quarters to one half. See `Kassmann2024-v2-main.tex`, lines 779–793, and
`Kassmann2023-main.tex`, lines 508–531. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

-- Scalar algebra is deliberately outside the PDE context. These are new
-- private proofs: the analogous helpers in NestedPositiveCoupledRecurrences
-- are private and are not an accessible API.
private theorem shifted_dyadic_core (D delta : ℝ) (n : ℕ) :
    ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) *
        ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ delta *
        ((1 / 2 : ℝ) ^ (n + 1))⁻¹ =
      2 ^ (4 * D + 2 * delta + 1) * (2 ^ (D + 2 * delta + 1)) ^ n := by
  have hp (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp only [one_div, inv_pow]
  have hi : ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ delta =
      (2 : ℝ) ^ (2 * ((n : ℝ) + 1) * delta) := by
    rw [hp (n + 1), ← Real.rpow_natCast ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hj : ((1 / 2 : ℝ) ^ (n + 1))⁻¹ = (2 : ℝ) ^ ((n : ℝ) + 1) := by
    rw [hp (n + 1), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [hp (n + 4), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hi, hj,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ (D + 2 * delta + 1)) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

private theorem shifted_dyadic_mass_factor (M q Y delta : ℝ)
    (hM : 0 < M) (hY : 0 ≤ Y) (hdelta : 0 ≤ delta) :
    (Y / (M * q) ^ 2) ^ delta * Y =
      M ^ (-2 * delta) * ((q ^ 2)⁻¹) ^ delta * Y ^ (1 + delta) := by
  have heq : Y / (M * q) ^ 2 = Y * ((M ^ 2)⁻¹ * (q ^ 2)⁻¹) := by
    rw [mul_pow, div_eq_mul_inv, mul_inv_rev]
    ring
  have hMp : ((M ^ 2)⁻¹) ^ delta = M ^ (-2 * delta) := by
    calc
      _ = (M ^ 2) ^ (-delta) := (Real.rpow_neg_eq_inv_rpow (M ^ 2) delta).symm
      _ = M ^ ((2 : ℝ) * (-delta)) :=
        (Real.rpow_natCast_mul hM.le 2 (-delta)).symm
      _ = _ := by congr 1; ring
  rw [heq,
    Real.mul_rpow hY (mul_nonneg (inv_nonneg.mpr (sq_nonneg M))
      (inv_nonneg.mpr (sq_nonneg q))),
    Real.mul_rpow (inv_nonneg.mpr (sq_nonneg M)) (inv_nonneg.mpr (sq_nonneg q)),
    hMp, Real.rpow_add_of_nonneg hY zero_le_one hdelta, Real.rpow_one]
  ring

private theorem shifted_dyadic_bracket (N M q : ℝ)
    (hM : 0 < M) (hq : 0 < q) (hq1 : q ≤ 1) :
    1 + N / (M * q) ≤ q⁻¹ * (1 + N / M) := by
  have hinv : 1 ≤ q⁻¹ := (one_le_inv₀ hq).2 hq1
  have heq : q⁻¹ * (1 + N / M) = q⁻¹ + N / (M * q) := by
    field_simp [hM.ne', hq.ne']
  rw [heq]
  exact add_le_add hinv le_rfl

private theorem shifted_dyadic_coefficient (C D delta N M Y : ℝ)
    (hC : 0 ≤ C) (hM : 0 < M) (hY : 0 ≤ Y) (hdelta : 0 ≤ delta) (n : ℕ) :
    C * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) *
        (1 + N / (M * (1 / 2 : ℝ) ^ (n + 1))) *
        (Y / (M * (1 / 2 : ℝ) ^ (n + 1)) ^ 2) ^ delta * Y ≤
      (C * 2 ^ (4 * D + 2 * delta + 1)) * M ^ (-2 * delta) *
        (1 + N / M) * (2 ^ (D + 2 * delta + 1)) ^ n * Y ^ (1 + delta) := by
  let q : ℝ := (1 / 2 : ℝ) ^ (n + 1)
  have hq : 0 < q := pow_pos (by norm_num) _
  have hq1 : q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hb := shifted_dyadic_bracket N M q hM hq hq1
  have hscale := shifted_dyadic_mass_factor M q Y delta hM hY hdelta
  calc
    _ ≤ C * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) *
        (q⁻¹ * (1 + N / M)) * (Y / (M * q) ^ 2) ^ delta * Y := by
      apply mul_le_mul_of_nonneg_right _ hY
      apply mul_le_mul_of_nonneg_right _
        (Real.rpow_nonneg (div_nonneg hY (sq_nonneg (M * q))) delta)
      exact mul_le_mul_of_nonneg_left hb
        (mul_nonneg hC (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _))
    _ = C * M ^ (-2 * delta) * (1 + N / M) *
        (((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) * ((q ^ 2)⁻¹) ^ delta * q⁻¹) *
          Y ^ (1 + delta) := by
      calc
        _ = C * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) *
            (q⁻¹ * (1 + N / M)) * ((Y / (M * q) ^ 2) ^ delta * Y) := by ring
        _ = _ := by rw [hscale]; ring
    _ = _ := by
      rw [show ((1 / 2 : ℝ) ^ (n + 4)) ^ (-D) * ((q ^ 2)⁻¹) ^ delta * q⁻¹ =
        2 ^ (4 * D + 2 * delta + 1) * (2 ^ (D + 2 * delta + 1)) ^ n from
          shifted_dyadic_core D delta n]
      ring

/-- The actual shifted-tail PDE gives one raw dyadic mass recurrence for every
positive iteration level M. A single data-only Cstatic fixes the primitive H
before every n, level, and radius. All norms and square integrals below are
the actual original/shifted functions, with finiteness derived internally. -/
theorem publicWeak_original_shiftedTail_dyadic_recurrence_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cstatic : ℝ, 0 < Cstatic ∧ ∃ Cstep : ℝ, 0 < Cstep ∧
    ∃ delta : ℝ, delta = 2 * s / ((d : ℝ) + 2 * s) ∧ 0 < delta ∧ delta < 1 ∧
    ∃ kappa : ℝ, kappa = (d : ℝ) + 2 ∧ 0 ≤ kappa ∧
    ∃ Citer : ℝ, Citer = Cstep * 2 ^ (4 * kappa + 2 * delta + 1) ∧ 0 < Citer ∧
    ∃ b : ℝ, b = 2 ^ (kappa + 2 * delta + 1) ∧ 1 < b ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 0) (Metric.ball 0 (16 / 7)) u (fun _ => 0) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
    ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) 0 u < ∞ →
    let H : ℝ → ℝ := fun t => Cstatic *
      ∫ τ in (-1 : ℝ)..t, (tail s 1 0 u τ).toReal
    let v : SpaceTime d → ℝ := fun z => u z - H z.1
    let N : ℝ := (mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u).toReal
    let Qouter : Set (SpaceTime d) :=
      Ioo (-(3 / 4 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (3 / 4)
    let A : ℝ := ∫ z in Qouter, u z ^ 2
    ContinuousOn H (Icc (-1) 0) ∧
    (∀ t ∈ Icc (-1) 0, 0 ≤ H t) ∧
    mixedLpNorm ∞ 2 (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u < ∞ ∧
    0 ≤ N ∧ Integrable (fun z => u z ^ 2) (volume.restrict Qouter) ∧ 0 ≤ A ∧
    ∀ M : ℝ, 0 < M →
    let radius : ℕ → ℝ := fun n => 1 / 2 + (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)
    let level : ℕ → ℝ := fun n => M + M * (1 - (1 / 2 : ℝ) ^ n)
    let Q : ℕ → Set (SpaceTime d) := fun n =>
      Ioo (-(radius n) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (radius n)
    let Y : ℕ → ℝ := fun n => ∫ z in Q n, levelPositivePart (level n) (v z) ^ 2
    radius 0 = 5 / 8 ∧ level 0 = M ∧
    Tendsto radius atTop (nhds (1 / 2)) ∧ Tendsto level atTop (nhds (2 * M)) ∧
    Y 0 ≤ A ∧
    ∀ n,
      1 / 2 < radius (n + 1) ∧ radius (n + 1) < radius n ∧ radius n < 3 / 4 ∧
      radius n - radius (n + 1) = (1 / 2 : ℝ) ^ (n + 4) ∧
      M ≤ level n ∧ level n < level (n + 1) ∧ level (n + 1) < 2 * M ∧
      level (n + 1) - level n = M * (1 / 2 : ℝ) ^ (n + 1) ∧
      (Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ
        Metric.ball (0 : Space d) (1 / 2)) ⊆ Q n ∧
      MemLp (fun z => levelPositivePart (level n) (v z)) 2 (volume.restrict (Q n)) ∧
      Integrable (fun z => levelPositivePart (level n) (v z) ^ 2)
        (volume.restrict (Q n)) ∧
      0 ≤ Y n ∧
      Y (n + 1) ≤ Citer * M ^ (-2 * delta) * (1 + N / M) * b ^ n *
        (Y n) ^ (1 + delta) := by
  -- Select the genuine PDE factory ONCE, before K,u,pTail,M and all indices.
  obtain ⟨Cstatic, hCstatic, Cstep, hCstep, delta, hdeltaEq, hdelta, hdelta1,
    kappa, hkappaEq, hkappa, hfactory⟩ :=
    publicWeak_original_shiftedTail_deGiorgi_mass_step_exists
      hd hs0 hs1 hds hlambda hLambda
  let Citer : ℝ := Cstep * 2 ^ (4 * kappa + 2 * delta + 1)
  let b : ℝ := 2 ^ (kappa + 2 * delta + 1)
  have hCiter : 0 < Citer := mul_pos hCstep (Real.rpow_pos_of_pos (by norm_num) _)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num)
    (by linarith only [hkappa, hdelta])
  refine ⟨Cstatic, hCstatic, Cstep, hCstep, delta, hdeltaEq, hdelta, hdelta1,
    kappa, hkappaEq, hkappa, Citer, rfl, hCiter, b, rfl, hb, ?_⟩
  intro K hK u hu hu0 pTail hpTail htail H v N Qouter A
  -- One fixed specialization also records H's properties and the actual
  -- EXTENDED infinity-two finiteness before any real-norm arithmetic.
  obtain ⟨hHcont, hH0, hNfin, _, _, _, _, hN0, _, _, _⟩ :=
    hfactory K hK u hu hu0 pTail hpTail htail
      (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
      0 1 le_rfl (by norm_num)
  have hum : AEStronglyMeasurable u
      (volume.restrict (Ioo (-1) 0 ×ˢ (univ : Set (Space d)))) := hu.2.2.2.1
  have humParent : AEStronglyMeasurable u
      (volume.restrict (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    hum.mono_measure (Measure.restrict_mono
      (prod_mono Subset.rfl (subset_univ _)) le_rfl)
  have huL2Parent : MemLp u 2
      (volume.restrict (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) (16 / 7))) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl
      (Ioo (-1) 0) measure_Ioo_lt_top
      (Metric.ball (0 : Space d) (16 / 7)) measure_ball_lt_top u humParent
      hu.2.2.2.2.2.2.1
  have houterTime : Ioo (-(3 / 4 : ℝ) ^ (2 * s)) 0 ⊆ Ioo (-1 : ℝ) 0 := by
    have hp : (3 / 4 : ℝ) ^ (2 * s) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3 / 4)
          (by norm_num : (3 / 4 : ℝ) ≤ 1) (mul_nonneg zero_le_two hs0.le)
    exact Ioo_subset_Ioo (neg_le_neg hp) le_rfl
  have houterParent : Qouter ⊆
      Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) (16 / 7) :=
    prod_mono houterTime (Metric.ball_subset_ball (by norm_num))
  have huL2outer : MemLp u 2 (volume.restrict Qouter) :=
    huL2Parent.mono_measure (Measure.restrict_mono houterParent le_rfl)
  have hAint : Integrable (fun z => u z ^ 2) (volume.restrict Qouter) :=
    huL2outer.integrable_sq
  have hA0 : 0 ≤ A := integral_nonneg fun z => sq_nonneg _
  refine ⟨hHcont, hH0, hNfin, hN0, hAint, hA0, ?_⟩
  intro M hM radius level Q Y
  have geom := unit_nested_iteration_geometry (1 / 2) (3 / 4) M
    (by norm_num) (by norm_num) (by norm_num) hM
  -- Normalize the API's literal g=sigma-rho before comparing its radii
  -- with our displayed 1/4 formula; these real expressions are not defeq.
  dsimp only at geom
  simp only [show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 from by norm_num] at geom
  have hn := geom.2.2.2.1
  have ht := geom.2.2.2.2.1 s hs0
  have hrnext (n : ℕ) : 1 / 2 < radius (n + 1) := (hn n).1
  have hrdec (n : ℕ) : radius (n + 1) < radius n :=
    (hn n).2.1.trans (hn n).2.2.1
  have hrupper (n : ℕ) : radius n < 3 / 4 := (hn n).2.2.2.1
  have hlevel (n : ℕ) : M ≤ level n := (hn n).2.2.2.2.2.2.2.1
  have hlevelNext (n : ℕ) : level n < level (n + 1) :=
    (hn n).2.2.2.2.2.2.2.2.1
  have hlevelUpper (n : ℕ) : level (n + 1) < 2 * M :=
    (hn n).2.2.2.2.2.2.2.2.2.1
  have hlevelgap (n : ℕ) : level (n + 1) - level n =
      M * (1 / 2 : ℝ) ^ (n + 1) := (hn n).2.2.2.2.2.2.2.2.2.2
  have hradiusgap (n : ℕ) : radius n - radius (n + 1) =
      (1 / 2 : ℝ) ^ (n + 4) := by
    calc
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 2) := (hn n).2.2.2.2.2.1
      _ = _ := by
        rw [show n + 4 = (n + 2) + 2 from (Nat.add_assoc n 2 2).symm, pow_add]
        norm_num
        ring
  have hsteps (n : ℕ) := hfactory K hK u hu hu0 pTail hpTail htail
    (radius (n + 1)) (radius n) (hrnext n).le (hrdec n) (hrupper n).le
    (level n) (level (n + 1)) (hM.le.trans (hlevel n)) (hlevelNext n)
  have hQouter (n : ℕ) : Q n ⊆ Qouter :=
    prod_mono (ht n).2.2.2.1 (Metric.ball_subset_ball (hrupper n).le)
  have hQunit (n : ℕ) : Q n ⊆ Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)) :=
    prod_mono ((ht n).2.2.2.1.trans houterTime) (subset_univ _)
  have hQhalf (n : ℕ) :
      (Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ
        Metric.ball (0 : Space d) (1 / 2)) ⊆ Q n := by
    have hr : 1 / 2 ≤ radius n := by
      dsimp only [radius]
      exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
    exact prod_mono (ht n).1 (Metric.ball_subset_ball hr)
  have hY0A : Y 0 ≤ A := by
    have hsq0 := (hsteps 0).2.2.2.2.2.1
    have huSq0 : Integrable (fun z => u z ^ 2) (volume.restrict (Q 0)) :=
      hAint.mono_measure (Measure.restrict_mono (hQouter 0) le_rfl)
    have hnonneg0 : ∀ᵐ z ∂volume.restrict (Q 0), 0 ≤ u z :=
      ae_restrict_of_ae_restrict_of_subset (hQunit 0) hu0
    have hQ0meas : MeasurableSet (Q 0) := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
    have hpoint : ∀ᵐ z ∂volume.restrict (Q 0),
        levelPositivePart (level 0) (v z) ^ 2 ≤ u z ^ 2 := by
      filter_upwards [hnonneg0, ae_restrict_mem hQ0meas] with z huz hz
      have hzt := (hQunit 0 hz).1
      have hHz : 0 ≤ H z.1 := hH0 z.1 ⟨hzt.1.le, hzt.2.le⟩
      have hlz : 0 ≤ level 0 := hM.le.trans (hlevel 0)
      have htrunc : levelPositivePart (level 0) (v z) ≤ u z := by
        change max (u z - H z.1 - level 0) 0 ≤ u z
        exact max_le (by linarith only [hHz, hlz]) huz
      exact pow_le_pow_left₀ (le_max_right _ _) htrunc 2
    calc
      Y 0 ≤ ∫ z in Q 0, u z ^ 2 := integral_mono_ae hsq0 huSq0 hpoint
      _ ≤ A := setIntegral_mono_set hAint
        (Eventually.of_forall fun z => sq_nonneg (u z))
        (Eventually.of_forall fun z hz => hQouter 0 hz)
  refine ⟨?_, ?_, geom.2.2.2.2.2.1, geom.2.2.2.2.2.2, hY0A, ?_⟩
  · norm_num [radius]
  · simp only [level, pow_zero, sub_self, mul_zero, add_zero]
  intro n
  obtain ⟨_, _, _, hv2, _, hvsq, _, _, hY, _, hrec⟩ := hsteps n
  have hrecDyadic : Y (n + 1) ≤
      Cstep * ((1 / 2 : ℝ) ^ (n + 4)) ^ (-kappa) *
        (1 + N / (M * (1 / 2 : ℝ) ^ (n + 1))) *
        (Y n / (M * (1 / 2 : ℝ) ^ (n + 1)) ^ 2) ^ delta * Y n := by
    change Y (n + 1) ≤ Cstep * (radius n - radius (n + 1)) ^ (-kappa) *
      (1 + N / (level (n + 1) - level n)) *
      (Y n / (level (n + 1) - level n) ^ 2) ^ delta * Y n at hrec
    simpa only [hradiusgap n, hlevelgap n] using hrec
  refine ⟨hrnext n, hrdec n, hrupper n, hradiusgap n,
    hlevel n, hlevelNext n, hlevelUpper n, hlevelgap n,
    hQhalf n, hv2, hvsq, hY, ?_⟩
  exact hrecDyadic.trans
    (shifted_dyadic_coefficient Cstep kappa delta N M (Y n)
      hCstep.le hM hY hdelta.le n)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
