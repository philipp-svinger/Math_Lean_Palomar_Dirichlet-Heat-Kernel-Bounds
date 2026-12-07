/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.HalflineKatoCutoffHsZero
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactSupportLocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactSmoothLocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.KatoCutoffPairUpperBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A weak half-line Kato extension to global nonnegative smooth tests.
Only actual integrable full pairs are integrated. The small-pair indicator
is an L1 majorant and is never asserted to be a Sobolev test. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology

/-- A continuous nonnegative half-line weak solution, with actual regional
energy and finite weighted tail, is a global smooth-test weak subsolution.
No viscosity interpretation, global Sobolev membership or kernel translation
invariance is assumed. -/
theorem nonnegative_halfline_weak_harmonic_smooth_subsolution
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space 1 → ℝ) (hucont : Continuous u)
    (hunonneg : ∀ x, 0 ≤ u x)
    (huzero : ∀ x, x 0 ≤ 0 → u x = 0)
    (huLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space 1) R) (ball (0 : Space 1) R) u)
    (hutail : weightedTailNorm s u < ⊤)
    (hharmonic : ∀ (a : Space 1) (r : ℝ), 0 < r →
      (∀ x ∈ ball a r, 0 < x 0) → ∀ p : HsZero 1 s (ball a r),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) = 0) :
    ∀ (φ : Space 1 → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) → energyForm (fun _ : ℝ => K0) 0 u φ ≤ 0 := by
  classical
  intro φ hφ hcompact hφnonneg
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hεpos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεlimit : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let w : ℕ → Space 1 → ℝ := fun n x => φ x * min (u x / ε n) 1
  have hw (n : ℕ) : MemHs s (w n) ∧ HasCompactSupport (w n) ∧
      energyForm (fun _ : ℝ => K0) 0 u (w n) = 0 := by
    obtain ⟨a, r, hr, hpositive, p, hp⟩ :=
      exists_halfline_kato_cutoff_hsZero hs0 hs1 u hucont huLocal huzero
        (ε n) (hεpos n) φ hφ hcompact
    have hpw : (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume] w n := hp
    have hmem : MemHs s (w n) :=
      (Hs.memHs_iff_exists_graph s (w n)).2 ⟨(p : Hs 1 s), hpw⟩
    have hcomp : HasCompactSupport (w n) := hcompact.mul_right
    have hrep : energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) =
        energyForm (fun _ : ℝ => K0) 0 u (w n) :=
      energyForm_congr_ae (fun _ : ℝ => K0) 0
        (Eventually.of_forall (fun _ : Space 1 => rfl)) hpw
    exact ⟨hmem, hcomp, hrep.symm.trans (hharmonic a r hr hpositive p)⟩
  let F : Space 1 × Space 1 → ℝ := energyIntegrand (fun _ : ℝ => K0) 0 u φ
  let Fw : ℕ → Space 1 × Space 1 → ℝ := fun n =>
    energyIntegrand (fun _ : ℝ => K0) 0 u (w n)
  have hF : Integrable F (volume : Measure (Space 1 × Space 1)) :=
    compact_smooth_local_energy_pairing_integrable (by norm_num : 0 < 1)
      hs0 hs1 hK hlower hupper 0 u φ hucont huLocal hutail hφ hcompact
  have hFw (n : ℕ) : Integrable (Fw n) (volume : Measure (Space 1 × Space 1)) :=
    compact_support_local_energy_pairing_integrable (by norm_num : 0 < 1)
      hs0 hK hlower hupper 0 u (w n) hucont huLocal hutail (hw n).1 (hw n).2.1
  have hformPhi : energyForm (fun _ : ℝ => K0) 0 u φ =
      (1 / 2 : ℝ) * ∫ z : Space 1 × Space 1, F z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated F hF]
    rfl
  have hFwIntegral (n : ℕ) : (∫ z : Space 1 × Space 1, Fw n z) = 0 := by
    have hform : energyForm (fun _ : ℝ => K0) 0 u (w n) =
        (1 / 2 : ℝ) * ∫ z : Space 1 × Space 1, Fw n z := by
      unfold energyForm
      rw [integral_space_pair_eq_iterated (Fw n) (hFw n)]
      rfl
    have hprod : (1 / 2 : ℝ) * (∫ z : Space 1 × Space 1, Fw n z) = 0 :=
      hform.symm.trans (hw n).2.2
    exact (mul_eq_zero.mp hprod).resolve_left (by norm_num)
  let A : ℕ → Set (Space 1 × Space 1) := fun n =>
    {z | u z.1 < ε n ∧ u z.2 < ε n}
  let g : ℕ → Space 1 × Space 1 → ℝ := fun n => (A n).indicator (fun z => |F z|)
  have hAmeas (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_lt (hucont.measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (hucont.measurable.comp measurable_snd) measurable_const)
  have hg (n : ℕ) : Integrable (g n) (volume : Measure (Space 1 × Space 1)) :=
    hF.abs.indicator (hAmeas n)
  have hgformula (n : ℕ) (z : Space 1 × Space 1) : g n z =
      |(u z.1 - u z.2) * (φ z.1 - φ z.2)| *
        (if u z.1 < ε n ∧ u z.2 < ε n then (1 : ℝ) else 0) * (K0 z.1 z.2).toReal := by
    by_cases hz : z ∈ A n
    · dsimp only [g]
      rw [indicator_of_mem hz]
      change u z.1 < ε n ∧ u z.2 < ε n at hz
      dsimp only [F, energyIntegrand]
      rw [ite_eq_left hz, mul_one, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    · dsimp only [g]
      rw [indicator_of_notMem hz]
      change ¬(u z.1 < ε n ∧ u z.2 < ε n) at hz
      rw [ite_eq_right hz, mul_zero, zero_mul]
  have hgBound (n : ℕ) (z : Space 1 × Space 1) : ‖g n z‖ ≤ |F z| := by
    by_cases hz : z ∈ A n
    · simp only [g, indicator_of_mem hz, Real.norm_eq_abs, abs_abs, le_refl]
    · simp only [g, indicator_of_notMem hz, norm_zero]
      exact abs_nonneg _
  have hdifference (n : ℕ) (z : Space 1 × Space 1) : F z - Fw n z =
      (u z.1 - u z.2) *
        (φ z.1 * (1 - min (u z.1 / ε n) 1) - φ z.2 * (1 - min (u z.2 / ε n) 1)) *
          (K0 z.1 z.2).toReal := by
    dsimp only [F, Fw, energyIntegrand, w]
    ring
  have hpairBound (n : ℕ) (z : Space 1 × Space 1) : F z - Fw n z ≤ g n z := by
    have hcut := kato_cutoff_pair_upper_bound (ε n) (u z.1) (u z.2) (φ z.1) (φ z.2)
      (hεpos n) (hunonneg z.1) (hunonneg z.2) (hφnonneg z.1) (hφnonneg z.2)
    rw [hdifference, hgformula]
    calc
      _ ≤ (if u z.1 < ε n ∧ u z.2 < ε n then
          |(u z.1 - u z.2) * (φ z.1 - φ z.2)| else 0) * (K0 z.1 z.2).toReal :=
        mul_le_mul_of_nonneg_right hcut ENNReal.toReal_nonneg
      _ = _ := by
        by_cases hz : u z.1 < ε n ∧ u z.2 < ε n
        · simp only [ite_eq_left hz, mul_one]
        · simp only [ite_eq_right hz, mul_zero, zero_mul]
  have hIntegralBound (n : ℕ) : (∫ z : Space 1 × Space 1, F z) ≤
      ∫ z : Space 1 × Space 1, g n z := by
    have h := integral_mono_ae (hF.sub (hFw n)) (hg n)
      (Eventually.of_forall (hpairBound n))
    simp only [Pi.sub_apply] at h
    rw [integral_sub hF (hFw n), hFwIntegral n, sub_zero] at h
    exact h
  have hgLimit (z : Space 1 × Space 1) : Tendsto (fun n => g n z) atTop (𝓝 0) := by
    have h := (tendsto_kato_small_pair_bound_zero (u z.1) (u z.2) (φ z.1) (φ z.2)
      (hunonneg z.1) (hunonneg z.2) ε hεlimit).mul_const (K0 z.1 z.2).toReal
    simpa only [← hgformula, zero_mul] using h
  have hIntegralLimit : Tendsto (fun n => ∫ z : Space 1 × Space 1, g n z) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence (f := fun _ : Space 1 × Space 1 => (0 : ℝ))
        (fun z => |F z|) (fun n => (hg n).aestronglyMeasurable) hF.abs
        (fun n => Eventually.of_forall (hgBound n)) (Eventually.of_forall hgLimit))
  have hIntegralNonpos : (∫ z : Space 1 × Space 1, F z) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hIntegralLimit (Eventually.of_forall hIntegralBound)
  rw [hformPhi]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hIntegralNonpos

end MathLeanDirichletHeatKernelBounds.Internal
