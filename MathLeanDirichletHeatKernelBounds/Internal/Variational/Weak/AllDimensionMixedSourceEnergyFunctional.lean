/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AllDimensionMixedSourceApproximation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AllDimensionMixedEnergyFunctional

/-! Strict mixed-source approximation and whole-interval energy-dual absorption
in every positive dimension. These estimates require no time derivative of
the represented energy path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Bounded source approximations converge in the continuous dual of the
parabolic energy intersection in every positive dimension. Both the
approximations and their limit retain the original scaled mixed-norm bound.
At infinite endpoints convergence is proved using finite lower exponents,
not density in the original mixed norm. The functional identities hold for
every energy representative, without any time-derivative hypothesis. -/
theorem all_dimension_mixedSource_energyFunctional_approximation
    {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R → ∀ f : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      ∀ hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)),
      mixedLpNorm q r I D f < ∞ →
      ∃ (F : ParabolicEnergy d s D I →L[ℝ] ℝ)
        (Fₙ : ℕ → ParabolicEnergy d s D I →L[ℝ] ℝ),
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I D f).toReal ∧
        (∀ n, ‖Fₙ n‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I D f).toReal) ∧
        (∀ (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents u w →
          Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
          F u = ∫ z in I ×ˢ D, f z * w z) ∧
        (∀ n (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents u w →
          Integrable (fun z => boundedSourceApprox (hf.mk f) n z * w z)
            (volume.restrict (I ×ˢ D)) ∧
          Fₙ n u = ∫ z in I ×ˢ D, boundedSourceApprox (hf.mk f) n z * w z) ∧
        Tendsto Fₙ atTop (𝓝 F) := by
  let : ENNReal.HolderConjugate q q.conjExponent :=
    ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r.conjExponent :=
    ENNReal.HolderConjugate.conjExponent hr
  obtain ⟨C, hC, hb⟩ :=
    all_dimension_mixedForcing_energyFunctional hs hdNat q q.conjExponent
      r r.conjExponent hgap
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hDB f I hf hN
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hNm : mixedLpNorm q r I D (hf.mk f) < ∞ :=
    (mixedLpNorm_congr_ae q r I D hf.ae_eq_mk) ▸ hN
  obtain ⟨Q, P, hQ1, _, _, hP1, _, _, hQP, hlow, ha, ht, _⟩ :=
    all_dimension_mixedSource_bounded_approximation hs.1 hdNat q r hq hr hgap
      (t₀ - R ^ (2 * s)) t₀ D (Metric.isBounded_ball.subset hDB)
      (hf.mk f) hf.measurable_mk hNm
  obtain ⟨F, hF, hvF⟩ := hb R hR t₀ x₀ D hDB f hf hN
  have hn (n : ℕ) := hb R hR t₀ x₀ D hDB (boundedSourceApprox (hf.mk f) n)
    (ha n).1.aestronglyMeasurable ((ha n).2.2.2.trans_lt hNm)
  choose Fₙ hFn hvFn using hn
  refine ⟨F, Fₙ, hF, ?_, hvF, hvFn, ?_⟩
  · intro n
    apply (hFn n).trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_pos_of_pos hR _).le)
    exact ENNReal.toReal_mono hN.ne ((ha n).2.2.2.trans_eq
      (mixedLpNorm_congr_ae q r I D hf.ae_eq_mk).symm)
  · let : ENNReal.HolderConjugate Q Q.conjExponent :=
      ENNReal.HolderConjugate.conjExponent hQ1
    let : ENNReal.HolderConjugate P P.conjExponent :=
      ENNReal.HolderConjugate.conjExponent hP1
    obtain ⟨B, _, he⟩ :=
      all_dimension_mixedForcing_energyFunctional hs hdNat Q Q.conjExponent
        P P.conjExponent hQP
    have herr (n : ℕ) := he R hR t₀ x₀ D hDB
      (fun z => boundedSourceApprox (hf.mk f) n z - hf.mk f z)
      ((ha n).1.sub hf.measurable_mk).aestronglyMeasurable
      ((mixedSource_boundedApprox_uniform Q P I D (hf.mk f) hf.measurable_mk n).2.trans_lt hlow)
    choose E hE hvE using herr
    have heq (n : ℕ) : Fₙ n - F = E n := by
      ext u
      obtain ⟨w, hw⟩ := EnergyIntersection.exists_representative
        (parabolicEnergyInclusion d s D) u
      obtain ⟨hi, hval⟩ := hvF u w hw
      obtain ⟨hin, hvaln⟩ := hvFn n u w hw
      obtain ⟨_, hvale⟩ := hvE n u w hw
      rw [_root_.sub_apply, hvaln, hval, hvale, ← integral_sub hin hi]
      apply integral_congr_ae
      filter_upwards [hf.ae_eq_mk] with z hz
      rw [hz, sub_mul]
    have ht' : Tendsto (fun n =>
        (mixedLpNorm Q P I D (fun z => boundedSourceApprox (hf.mk f) n z - hf.mk f z)).toReal)
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞)).comp ht
    have hnorm : Tendsto (fun n => ‖Fₙ n - F‖) atTop (𝓝 0) := by
      have hlim := ht'.const_mul (B * R ^ ((d : ℝ) / 2 + 2 * s -
        (d : ℝ) * invExponent P - 2 * s * invExponent Q))
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using hlim)
        (fun _ => norm_nonneg _) (fun n => ?_)
      rw [heq n]
      exact hE n
    exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Uniform ε absorption of two-index truncation errors on the whole energy
intersection in every positive dimension. The remainder tends to zero
independently of the energy path; no prior uniform bound for approximating
solutions is needed to apply this estimate to their differences. -/
theorem all_dimension_mixedSource_energyFunctional_cauchy_absorption
    {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (ε : ℝ) (hε : 0 < ε) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    ∃ e : ℕ × ℕ → ℝ, (∀ k, 0 ≤ e k) ∧
      Tendsto e (atTop ×ˢ atTop) (𝓝 0) ∧
      ∀ (n m : ℕ) (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
        ParabolicEnergy.Represents u w →
        Integrable (fun z =>
          (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z)
          (volume.restrict (I ×ˢ D)) ∧
        |∫ z in I ×ˢ D,
          (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z| ≤
          ε * ‖u‖ ^ 2 + e (n, m) := by
  intro I
  obtain ⟨_, _, hC⟩ := all_dimension_mixedSource_energyFunctional_approximation
    hs hdNat q r hq hr hgap
  obtain ⟨F, Fₙ, _, _, _, hv, ht⟩ := hC R hR t₀ x₀ D hDB f hf hN
  let e : ℕ × ℕ → ℝ := fun k => ‖Fₙ k.1 - Fₙ k.2‖ ^ 2 / (4 * ε)
  refine ⟨e, fun k => div_nonneg (sq_nonneg _) (by positivity), ?_, ?_⟩
  · have hdif := (ht.comp tendsto_fst).sub (ht.comp tendsto_snd)
    have he := (hdif.norm.pow 2).div_const (4 * ε)
    simpa only [Function.comp_def, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_div, e] using he
  · intro n m u w hw
    obtain ⟨hin, hn⟩ := hv n u w hw
    obtain ⟨him, hm⟩ := hv m u w hw
    have hi : Integrable (fun z =>
        (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z)
        (volume.restrict (I ×ˢ D)) := by
      exact (hin.sub him).congr (Eventually.of_forall fun z => (sub_mul _ _ _).symm)
    refine ⟨hi, ?_⟩
    have heq : (Fₙ n - Fₙ m) u = ∫ z in I ×ˢ D,
        (boundedSourceApprox (hf.mk f) n z - boundedSourceApprox (hf.mk f) m z) * w z := by
      rw [_root_.sub_apply, hn, hm, ← integral_sub hin him]
      simp only [sub_mul, I]
    rw [← heq, ← Real.norm_eq_abs]
    apply ((Fₙ n - Fₙ m).le_opNorm u).trans
    dsimp only [e]
    have hden : 0 < 4 * ε := by positivity
    have he := div_mul_cancel₀ (‖Fₙ n - Fₙ m‖ ^ 2) hden.ne'
    nlinarith [sq_nonneg (2 * ε * ‖u‖ - ‖Fₙ n - Fₙ m‖)]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
