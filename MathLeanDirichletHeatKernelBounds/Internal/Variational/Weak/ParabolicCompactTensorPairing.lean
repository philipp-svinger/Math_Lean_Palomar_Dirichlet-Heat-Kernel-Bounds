/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Compact time-space testing for the local time-derivative and forcing
terms in the parabolic stability argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- An eventual uniform bound on the spatial support and almost-everywhere
convergence suffice for convergence of the compact tensor pairing. -/
theorem parabolic_compact_tensor_pairing_tendsto
    {d : ℕ} (I : Set ℝ) (v : ℕ → SpaceTime d → ℝ) (u : SpaceTime d → ℝ)
    (η : ℝ → ℝ) (hη : Integrable η (volume.restrict I))
    (φ : Space d → ℝ) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (R : ℝ) (hφR : Function.support φ ⊆ ball (0 : Space d) R)
    (M : ℝ) (_hM : 0 ≤ M)
    (hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (v n)
      (volume.restrict (I ×ˢ ball (0 : Space d) R)))
    (huMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ ball (0 : Space d) R)))
    (hConv : ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) R),
      Tendsto (fun n => v n z) atTop (𝓝 (u z)))
    (hBound : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) R), |v n z| ≤ M) :
    Tendsto (fun n => ∫ t in I, η t * ∫ x : Space d, v n (t, x) * φ x)
      atTop (𝓝 (∫ t in I, η t * ∫ x : Space d, u (t, x) * φ x)) := by
  let B := ball (0 : Space d) R
  let μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ B)
  have hμ : μ = ((volume : Measure ℝ).restrict I).prod (volume.restrict B) :=
    spacetime_restrict_eq_prod I B
  let w (z : SpaceTime d) := η z.1 * φ z.2
  let F (n : ℕ) (z : SpaceTime d) := v n z * w z
  let f (z : SpaceTime d) := u z * w z
  let G (z : SpaceTime d) := M * |w z|
  have hW : Integrable w μ := by
    rw [hμ]
    exact hη.mul_prod (hφ.integrable_of_hasCompactSupport hφc).restrict
  have hG : Integrable G μ := hW.abs.const_mul M
  have hFN : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ :=
    hMeas.mono fun _ h => h.mul hW.aestronglyMeasurable
  have hFB : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖F n z‖ ≤ G z := by
    filter_upwards [hBound] with n hn
    filter_upwards [hn] with z hz
    change ‖v n z * w z‖ ≤ M * |w z|
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hFC : ∀ᵐ z ∂μ, Tendsto (fun n => F n z) atTop (𝓝 (f z)) :=
    hConv.mono fun _ hz => hz.mul tendsto_const_nhds
  have hFNInt : ∀ᶠ n in atTop, Integrable (F n) μ := by
    filter_upwards [hFN, hFB] with n hn hbn
    exact hG.mono' hn hbn
  have hFInt : Integrable f μ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hFB
    have hAll : ∀ᵐ z ∂μ, ∀ n : ℕ, N ≤ n → ‖F n z‖ ≤ G z := ae_all_iff.mpr fun n => by
      by_cases hn : N ≤ n
      · filter_upwards [hN n hn] with z hz _
        exact hz
      · exact Eventually.of_forall fun _ h => (hn h).elim
    apply hG.mono' (huMeas.mul hW.aestronglyMeasurable)
    filter_upwards [hAll, hFC] with z hz hc
    exact le_of_tendsto hc.norm ((eventually_ge_atTop N).mono fun n hn => hz n hn)
  have hTC : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence G hFN hFB hG hFC
  have hProduct (g : SpaceTime d → ℝ) (hg : Integrable (fun z => g z * w z) μ) :
      (∫ z, g z * w z ∂μ) = ∫ t in I, η t * ∫ x : Space d, g (t, x) * φ x := by
    rw [hμ] at hg ⊢
    rw [integral_prod _ hg]
    apply integral_congr_ae
    filter_upwards [] with t
    calc
      (∫ x in B, g (t, x) * w (t, x)) = ∫ x in B, η t * (g (t, x) * φ x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [w]
        ring
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have hφx : φ x = 0 := by
          by_contra hn
          exact hx (hφR hn)
        rw [hφx, mul_zero]
  rw [show (∫ z, f z ∂μ) = _ from hProduct u hFInt] at hTC
  exact hTC.congr' (hFNInt.mono fun n hn => hProduct (v n) hn)

/-- Vanishing essential forcing bounds on moving spatial domains make the
tested forcing tend to zero. The norm of the fixed tensor is computed on
the full time-space strip. -/
theorem parabolic_forcing_tensor_pairing_tendsto_zero
    {d : ℕ} (I : Set ℝ) (D : ℕ → Set (Space d)) (f : ℕ → SpaceTime d → ℝ)
    (η : ℝ → ℝ) (hη : Integrable η (volume.restrict I))
    (φ : Space d → ℝ) (hφ : Integrable φ volume)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (haLim : Tendsto a atTop (𝓝 0))
    (hMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (volume.restrict (I ×ˢ D n)))
    (hBound : ∀ᶠ n in atTop, ∀ᵐ z ∂volume.restrict (I ×ˢ D n), |f n z| ≤ a n) :
    Tendsto (fun n => ∫ t in I, η t * ∫ x in D n, f n (t, x) * φ x) atTop (𝓝 0) := by
  let ρ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d)))
  let μ (n : ℕ) := (volume : Measure (SpaceTime d)).restrict (I ×ˢ D n)
  let w (z : SpaceTime d) := η z.1 * φ z.2
  let C := ∫ z, |w z| ∂ρ
  have hW : Integrable w ρ := by
    change Integrable w (volume.restrict (I ×ˢ (univ : Set (Space d))))
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact hη.mul_prod hφ
  have hMu (n : ℕ) : μ n ≤ ρ := Measure.restrict_mono
    (prod_mono_right (subset_univ (D n))) le_rfl
  have hEst : ∀ᶠ n in atTop, |∫ t in I, η t * ∫ x in D n, f n (t, x) * φ x| ≤ a n * C := by
    filter_upwards [hMeas, hBound] with n hn hfn
    have hAbs : Integrable (fun z => a n * |w z|) (μ n) :=
      (hW.abs.const_mul _).mono_measure (hMu n)
    have hDom : ∀ᵐ z ∂μ n, ‖f n z * w z‖ ≤ a n * |w z| := by
      filter_upwards [hfn] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
    have hInt : Integrable (fun z => f n z * w z) (μ n) :=
      hAbs.mono' (hn.mul (hW.mono_measure (hMu n)).aestronglyMeasurable) hDom
    have hIter : (∫ z, f n z * w z ∂μ n) = ∫ t in I, η t * ∫ x in D n, f n (t, x) * φ x := by
      have hProd : μ n = ((volume : Measure ℝ).restrict I).prod (volume.restrict (D n)) :=
        spacetime_restrict_eq_prod I (D n)
      rw [hProd] at hInt ⊢
      rw [integral_prod _ hInt]
      apply integral_congr_ae
      filter_upwards [] with t
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp only [w]
      ring
    calc
      _ = ‖∫ z, f n z * w z ∂μ n‖ := by rw [Real.norm_eq_abs, hIter]
      _ ≤ ∫ z, a n * |w z| ∂μ n := norm_integral_le_of_norm_le hAbs hDom
      _ ≤ ∫ z, a n * |w z| ∂ρ := integral_mono_measure (hMu n)
        (Eventually.of_forall fun _ => mul_nonneg (ha n) (abs_nonneg _)) (hW.abs.const_mul _)
      _ = a n * C := integral_const_mul _ _
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using haLim.mul_const C)
    (Eventually.of_forall fun _ => abs_nonneg _) hEst

end MathLeanDirichletHeatKernelBounds.Internal.Variational
