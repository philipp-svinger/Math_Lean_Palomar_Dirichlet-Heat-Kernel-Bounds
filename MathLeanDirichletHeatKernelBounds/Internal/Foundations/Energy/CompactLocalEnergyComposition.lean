/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Compactly supported smooth products of local Lipschitz truncations. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

private theorem gagliardoDifference_smooth_mul (s : ℝ)
    (f φ : Space d → ℝ) (z : Space d × Space d) :
    gagliardoDifference s (fun x => φ x * f x) z =
      φ z.1 * gagliardoDifference s f z +
        f z.2 * gagliardoDifference s φ z := by
  simp only [gagliardoDifference]
  rw [show φ z.1 * f z.1 - φ z.2 * f z.2 =
      φ z.1 * (f z.1 - f z.2) + f z.2 * (φ z.1 - φ z.2) by ring]
  ring

private theorem memLocalEnergy_smooth_mul_of_memHs
    {s R : ℝ} (hR : 0 < R) (f φ : Space d → ℝ)
    (hf : Continuous f) (hφ : Continuous φ)
    (hfLocal : MemLocalEnergy s (Metric.ball (0 : Space d) R)
      (Metric.ball (0 : Space d) R) f)
    (hφHs : MemHs s φ) :
    MemLocalEnergy s (Metric.ball (0 : Space d) R)
      (Metric.ball (0 : Space d) R) (fun x => φ x * f x) := by
  let B : Set (Space d) := Metric.ball (0 : Space d) R
  let P : Set (Space d × Space d) := B ×ˢ B
  let w : Space d → ℝ := fun x => φ x * f x
  let Gf : Space d × Space d → ℝ := gagliardoDifference s f
  let Gφ : Space d × Space d → ℝ := gagliardoDifference s φ
  let Gw : Space d × Space d → ℝ := gagliardoDifference s w
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hB.prod hB
  obtain ⟨Mf₀, hMf₀⟩ :=
    (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Mφ₀, hMφ₀⟩ :=
    (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn hφ.continuousOn
  let Mf : ℝ := max Mf₀ 0
  let Mφ : ℝ := max Mφ₀ 0
  have hMf : 0 ≤ Mf := le_max_right _ _
  have hMφ : 0 ≤ Mφ := le_max_right _ _
  have hfBound (x : Space d) (hx : x ∈ B) : |f x| ≤ Mf := by
    have h := hMf₀ x (Metric.ball_subset_closedBall hx)
    have h' : |f x| ≤ Mf₀ := by simpa only [Real.norm_eq_abs] using h
    exact h'.trans (le_max_left _ _)
  have hφBound (x : Space d) (hx : x ∈ B) : |φ x| ≤ Mφ := by
    have h := hMφ₀ x (Metric.ball_subset_closedBall hx)
    have h' : |φ x| ≤ Mφ₀ := by simpa only [Real.norm_eq_abs] using h
    exact h'.trans (le_max_left _ _)
  have hGf : IntegrableOn (fun z => (Gf z) ^ 2) P volume := by
    exact integrableOn_ball_gagliardo_sq hR hfLocal
  have hGφLp : MemLp Gφ 2 (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s φ).1 hφHs).2
  have hGφ : Integrable (fun z => (Gφ z) ^ 2)
      (volume : Measure (Space d × Space d)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hGφLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hGφP : IntegrableOn (fun z => (Gφ z) ^ 2) P volume :=
    hGφ.mono_measure Measure.restrict_le_self
  have hmajor : IntegrableOn
      (fun z : Space d × Space d =>
        2 * Mφ ^ 2 * (Gf z) ^ 2 + 2 * Mf ^ 2 * (Gφ z) ^ 2) P volume := by
    have hsum := (hGf.const_mul (2 * Mφ ^ 2)).add (hGφP.const_mul (2 * Mf ^ 2))
    refine hsum.congr'_eNorm ?_ ?_
    · exact hsum.aestronglyMeasurable.congr (Filter.Eventually.of_forall (fun _ => rfl))
    · filter_upwards [] with z
      simp only [Pi.add_apply, Real.eNorm_eq_ofReal_abs]
  have hGmeas : AEStronglyMeasurable (fun z : Space d × Space d => (Gw z) ^ 2)
      (volume.restrict P) := by
    have hm : Measurable Gw := measurable_gagliardoDifference s
      ((hφ.mul hf).measurable)
    exact (hm.pow_const 2).aestronglyMeasurable.restrict
  have hGw : IntegrableOn (fun z => (Gw z) ^ 2) P volume := by
    change Integrable (fun z => (Gw z) ^ 2) (volume.restrict P)
    apply Integrable.mono' hmajor hGmeas
    filter_upwards [ae_restrict_mem hP] with z hz
    rcases hz with ⟨hz₁, hz₂⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Gw z))]
    have hφsq : (φ z.1) ^ 2 ≤ Mφ ^ 2 := by
      have h := hφBound z.1 hz₁
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (φ z.1)) hMφ).2 h
    have hfsq : (f z.2) ^ 2 ≤ Mf ^ 2 := by
      have h := hfBound z.2 hz₂
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (f z.2)) hMf).2 h
    have hcross := sq_nonneg
      (φ z.1 * Gf z - f z.2 * Gφ z)
    have hφterm := mul_nonneg
      (sub_nonneg.mpr hφsq) (sq_nonneg (Gf z))
    have hfterm := mul_nonneg
      (sub_nonneg.mpr hfsq) (sq_nonneg (Gφ z))
    rw [show Gw z = φ z.1 * Gf z + f z.2 * Gφ z by
      exact gagliardoDifference_smooth_mul s f φ z]
    dsimp [Gf, Gφ]
    nlinarith
  have henergyInt :
      (∫⁻ z in P, ENNReal.ofReal ((Gw z) ^ 2)) < ∞ := by
    have hfi : HasFiniteIntegral (fun z : Space d × Space d => (Gw z) ^ 2)
        ((volume : Measure (Space d × Space d)).restrict P) := hGw.hasFiniteIntegral
    exact (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall (fun z => sq_nonneg (Gw z)))).1 hfi
  have hset : energyInteraction B B = P := by
    ext z
    constructor
    · exact fun hz => hz.1
    · intro hz
      exact ⟨hz, fun hcomp => hcomp.1 hz.1⟩
  have hpoint (z : Space d × Space d) :
      ENNReal.ofReal ((Gw z) ^ 2) = fractionalEnergyIntegrand s w z := by
    rw [fractionalEnergyIntegrand_eq_gagliardo,
      Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have henergy : fractionalEnergy s B B w < ∞ := by
    have heq : fractionalEnergy s B B w =
        ∫⁻ z in P, ENNReal.ofReal ((Gw z) ^ 2) := by
      change (∫⁻ z in energyInteraction B B, fractionalEnergyIntegrand s w z) = _
      rw [hset]
      apply lintegral_congr
      intro z
      exact (hpoint z).symm
    rw [heq]
    exact henergyInt
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (measure_ball_lt_top : (volume : Measure (Space d)) B < ⊤)⟩
  obtain ⟨Mw, hMw⟩ :=
    (isCompact_closedBall (0 : Space d) R).exists_bound_of_continuousOn (hφ.mul hf).continuousOn
  have hwLp : MemLp w 2 ((volume : Measure (Space d)).restrict B) := by
    apply MemLp.of_bound (hφ.mul hf).aemeasurable.aestronglyMeasurable.restrict Mw
    filter_upwards [ae_restrict_mem hB] with x hx
    exact hMw x (Metric.ball_subset_closedBall hx)
  exact ⟨(hφ.mul hf).aemeasurable.restrict, hwLp, henergy⟩

private theorem compact_local_energy_lipschitz_comp_mul_memHs_raw
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : Space d → ℝ) (hu : Continuous u)
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (Metric.ball (0 : Space d) R)
        (Metric.ball (0 : Space d) R) u)
    {L : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith L F) (hF0 : F 0 = 0)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφcompact : HasCompactSupport φ) :
    MemHs s (fun x => φ x * F (u x)) := by
  let f : Space d → ℝ := F ∘ u
  let w : Space d → ℝ := fun x => φ x * f x
  have hf : Continuous f := hF.continuous.comp hu
  have hfLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (Metric.ball (0 : Space d) R)
        (Metric.ball (0 : Space d) R) f := by
    intro R hR
    have huR := hlocal R hR
    refine ⟨hf.aemeasurable.restrict, hF.comp_memLp hF0 huR.2.1, ?_⟩
    exact lt_of_le_of_lt
      (fractionalEnergy_comp_lipschitz s (Metric.ball 0 R) (Metric.ball 0 R)
        u hF)
      (ENNReal.mul_lt_top
        (lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top) huR.2.2)
  have hφHs : MemHs s φ := memHs_of_contDiff_compact hd hs0 hs1 φ hφ hφcompact
  obtain ⟨S, hS, hsupp⟩ := hφcompact.isBounded.subset_ball_lt 1 (0 : Space d)
  let R : ℝ := 2 * S
  have hR : 0 < R := by
    dsimp [R]
    linarith
  have hsupport : Function.support φ ⊆ Metric.closedBall (0 : Space d) (R / 2) := by
    intro x hx
    have hxball := hsupp (subset_tsupport φ hx)
    have hxnorm : dist x (0 : Space d) < S := Metric.mem_ball.mp hxball
    apply Metric.mem_closedBall.mpr
    dsimp [R]
    linarith
  have hwLocal := memLocalEnergy_smooth_mul_of_memHs hR f φ hf hφ.continuous
    (hfLocal R hR) hφHs
  have hwcut : MemHs s
      (fun x => ballCutoff (0 : Space d) R hR x * w x) :=
    Variational.MemLocalEnergy.mul_cutoff_memHs_exactRadius
      hd hs0 hs1 (0 : Space d) R hR hwLocal
  have heq : (fun x => ballCutoff (0 : Space d) R hR x * w x) = w := by
    funext x
    by_cases hx : x ∈ Function.support φ
    · rw [ballCutoff_one (0 : Space d) R hR (hsupport hx)]
      simp only [one_mul]
    · have hφx : φ x = 0 := Function.notMem_support.mp hx
      simp [w, f, hφx]
  rw [heq] at hwcut
  simpa [w, f, Function.comp_def] using hwcut

/-- A locally finite-energy function composed with a zero-preserving Lipschitz
map, then multiplied by a smooth compactly supported function, has a genuine
global `Hˢ` representative. No global energy, `L²`, or tail assumption on the
input is required. -/
theorem exists_compact_local_energy_lipschitz_comp_mul_memHs
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : Space d → ℝ) (hu : Continuous u)
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (Metric.ball (0 : Space d) R)
        (Metric.ball (0 : Space d) R) u)
    {L : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith L F) (hF0 : F 0 = 0)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφcompact : HasCompactSupport φ) :
    ∃ v : Hs d s,
      (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume]
        (fun x => φ x * F (u x)) := by
  let w : Space d → ℝ := fun x => φ x * F (u x)
  have hw : MemHs s w :=
    compact_local_energy_lipschitz_comp_mul_memHs_raw
      hd hs0 hs1 u hu hlocal hF hF0 φ hφ hφcompact
  refine ⟨Hs.ofMemHs s w hw, ?_⟩
  simpa [w] using Hs.ofMemHs_ae s w hw

/-- The same construction gives an actual zero-exterior graph element whenever
the literal product vanishes almost everywhere outside the chosen domain. -/
theorem exists_compact_local_energy_lipschitz_comp_mul_hsZero
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (u : Space d → ℝ) (hu : Continuous u)
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (Metric.ball (0 : Space d) R)
        (Metric.ball (0 : Space d) R) u)
    {L : NNReal} {F : ℝ → ℝ} (hF : LipschitzWith L F) (hF0 : F 0 = 0)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hφcompact : HasCompactSupport φ) (D : Set (Space d))
    (hzero : (fun x => φ x * F (u x)) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    ∃ v : HsZero d s D,
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => φ x * F (u x)) := by
  let w : Space d → ℝ := fun x => φ x * F (u x)
  have hw : MemHs s w :=
    compact_local_energy_lipschitz_comp_mul_memHs_raw
      hd hs0 hs1 u hu hlocal hF hF0 φ hφ hφcompact
  refine ⟨HsZero.ofMemHs s D w hw hzero, ?_⟩
  simpa only [HsZero.ofMemHs, w] using Hs.ofMemHs_ae s w hw

end MathLeanDirichletHeatKernelBounds.Internal
