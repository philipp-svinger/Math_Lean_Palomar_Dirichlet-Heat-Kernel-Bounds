/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliConsequences

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison

/-! Finite-interval time-exponent versions of the original-data ball-cutoff
Caccioppoli estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

private theorem ordinaryTail_time_L2_control (s R : ℝ) (hR : 0 < R)
    (p : ℝ≥0∞) (hp : 2 ≤ p) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (t₀ : ℝ) :
    ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
        eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
          (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
        tailTimeNorm p (Ioo (t₀ - R ^ (2 * s)) t₀) s (R / 2) x₀ u := by
  let I : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let tailReal : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let μ : Measure ℝ := volume.restrict I
  let tailNorm : ℝ≥0∞ := tailTimeNorm p I s (R / 2) x₀ u
  have hcompare : eLpNorm tailReal p μ ≤ tailNorm := by
    dsimp [tailReal, μ, tailNorm]
    exact tailTimeNorm_toReal_le p I s (R / 2) x₀ u
  by_cases htailFinite : tailNorm < ∞
  · have htailRealFinite : eLpNorm tailReal p μ < ∞ :=
      lt_of_le_of_lt hcompare htailFinite
    have htailMem : MemLp tailReal p μ :=
      (memLp_iff_eLpNorm_of_ne_zero
        (((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne')).2 htailRealFinite
    have h2p := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 2) (q := p) hp htailMem.aestronglyMeasurable
    have hIvolume : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
      dsimp [I]
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hμvolume : μ Set.univ = ENNReal.ofReal (R ^ (2 * s)) := by
      dsimp [μ]
      rw [Measure.restrict_apply_univ, hIvolume]
    have hinv : invExponent p ≤ 1 / 2 := by
      have hinvENN : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp
      have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
      have hinvReal := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞) hinvENN
      simpa [invExponent, ENNReal.toReal_inv] using hinvReal
    have hbeta : 0 ≤ (1 / 2 : ℝ) - invExponent p := by
      linarith
    have hexponent :
        1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal = (1 / 2 : ℝ) - invExponent p := by
      simp [invExponent, ENNReal.toReal_inv]
    have hfactor :
        μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) =
          ENNReal.ofReal (R ^ (s - 2 * s * invExponent p)) := by
      rw [hexponent, hμvolume,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos hR _).le hbeta]
      apply congrArg ENNReal.ofReal
      calc
        (R ^ (2 * s)) ^ ((1 / 2 : ℝ) - invExponent p) =
            R ^ ((2 * s) * ((1 / 2 : ℝ) - invExponent p)) :=
          (Real.rpow_mul hR.le (2 * s) ((1 / 2 : ℝ) - invExponent p)).symm
        _ = R ^ (s - 2 * s * invExponent p) := by congr 1; ring
    have htailL2 : eLpNorm tailReal 2 μ ≤
        tailNorm * ENNReal.ofReal (R ^ (s - 2 * s * invExponent p)) := by
      calc
        eLpNorm tailReal 2 μ ≤
            eLpNorm tailReal p μ * μ Set.univ ^
              (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) := h2p
        _ ≤ tailNorm * μ Set.univ ^
              (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          mul_le_mul_of_nonneg_right hcompare (by positivity)
        _ = _ := by rw [hfactor]
    have hcoefficient :
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
            ENNReal.ofReal (R ^ (s - 2 * s * invExponent p)) =
          ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le]
      congr 1
      rw [← Real.rpow_add hR]
      congr 1
      ring
    calc
      _ ≤ ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
            (tailNorm * ENNReal.ofReal (R ^ (s - 2 * s * invExponent p))) :=
        mul_le_mul_of_nonneg_left htailL2 zero_le
      _ = ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
            tailNorm := by rw [← hcoefficient]; ac_rfl
  · have htailTop : tailNorm = ∞ := ENNReal.not_lt_top.mp htailFinite
    have htailTermTop :
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) * tailNorm = ∞ := by
      rw [htailTop]
      exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hR _)))
    rw [htailTermTop]
    exact le_top

/-- The square-root exact-radius Caccioppoli estimate with an arbitrary
time-tail exponent `p ≥ 2`. The actual extended-valued ordinary-tail norm is
used, including when it is infinite. The constant is independent of `p`. -/
theorem publicWeak_mixed_ballCutoff_caccioppoli_timeTail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
        ∀ (p : ℝ≥0∞), 2 ≤ p →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u f : SpaceTime d → ℝ),
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Ih : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          mixedLpNorm ∞ 2 Ih Bh u +
              ENNReal.rpow
                (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                  (fun x => u (t, x))) (1 / 2 : ℝ) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-s)) *
                  eLpNorm u 2 (volume.restrict (I ×ˢ B)) +
                ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
                  tailTimeNorm p I s (R / 2) x₀ u) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
                    2 * s * invExponent q)) *
                  mixedLpNorm q r I D f) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let baseData := publicWeak_mixed_ballCutoff_caccioppoli
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let C : ℝ := Classical.choose baseData
  have hC : 0 < C := (Classical.choose_spec baseData).1
  have hbaseBound := (Classical.choose_spec baseData).2
  refine ⟨C, hC, ?_⟩
  intro p hp t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero
  have hbase := hbaseBound t₀ x₀ R hR Ω hΩ K hK u f hu hzero
  have htail :
      ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
          eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict I) ≤
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
          tailTimeNorm p I s (R / 2) x₀ u := by
    simpa only [I, a] using
      ordinaryTail_time_L2_control (d := d) s R hR p hp x₀ u t₀
  have hinside :
      (ENNReal.ofReal (R ^ (-s)) * eLpNorm u 2
          (volume.restrict (I ×ˢ B)) +
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
          eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict I)) +
        ENNReal.ofReal
          (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
            2 * s * invExponent q)) * mixedLpNorm q r I D f ≤
      (ENNReal.ofReal (R ^ (-s)) * eLpNorm u 2
          (volume.restrict (I ×ˢ B)) +
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
          tailTimeNorm p I s (R / 2) x₀ u) +
        ENNReal.ofReal
          (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
            2 * s * invExponent q)) * mixedLpNorm q r I D f := by
    exact add_le_add (add_le_add le_rfl htail) le_rfl
  exact hbase.trans (mul_le_mul_of_nonneg_left hinside zero_le)

/-- The `p = ∞` case of the time-tail estimate, expressed with the actual
essential-supremum norm of the ordinary tail. -/
theorem publicWeak_mixed_ballCutoff_caccioppoli_inftyTail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u f : SpaceTime d → ℝ),
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Ih : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          mixedLpNorm ∞ 2 Ih Bh u +
              ENNReal.rpow
                (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                  (fun x => u (t, x))) (1 / 2 : ℝ) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-s)) *
                  eLpNorm u 2 (volume.restrict (I ×ˢ B)) +
                ENNReal.ofReal (R ^ ((d : ℝ) / 2)) *
                  tailTimeNorm ⊤ I s (R / 2) x₀ u) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
                    2 * s * invExponent q)) *
                  mixedLpNorm q r I D f) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  obtain ⟨C, hC, hbound⟩ := publicWeak_mixed_ballCutoff_caccioppoli_timeTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero
  simpa only [invExponent_top, mul_zero, sub_zero] using
    hbound ⊤ le_top t₀ x₀ R hR Ω hΩ K hK u f hu hzero

end MathLeanDirichletHeatKernelBounds.Internal.Variational
