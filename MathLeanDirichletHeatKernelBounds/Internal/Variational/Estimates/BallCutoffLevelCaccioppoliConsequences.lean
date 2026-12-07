/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoli
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation

/-! Extended positive and negative levels, retaining original tail and source norms. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- Negation preserves every extended mixed norm, including infinite exponents. -/
theorem mixedLpNorm_neg (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d))
    (f : SpaceTime d → ℝ) :
    mixedLpNorm q r I D (fun z => -f z) = mixedLpNorm q r I D f := by
  unfold mixedLpNorm
  have hsections :
      (fun t => eLpNorm (fun x => -f (t, x)) r (volume.restrict D)) =
        (fun t => eLpNorm (fun x => f (t, x)) r (volume.restrict D)) := by
    funext t
    exact eLpNorm_neg (fun x => f (t, x)) r (volume.restrict D)
  exact congrArg (fun g : ℝ → ℝ≥0∞ => eLpNorm g q (volume.restrict I)) hsections

/-- The actual ordinary tail is invariant under negation, at every time. -/
theorem tail_neg (s R : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s R x₀ (fun z => -u z) t = tail s R x₀ u t := by
  unfold tail
  simp only [abs_neg]

namespace Variational

private theorem caccioppoli_ofReal_pos_mul_top {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * (∞ : ℝ≥0∞) = ∞ := by
  exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))

private theorem caccioppoli_ofReal_pos_mul_sq_top {c : ℝ} (hc : 0 < c)
    {x : ℝ≥0∞} (hx : x = ∞) :
    ENNReal.ofReal c * x ^ 2 = ∞ := by
  rw [hx, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0)]
  exact caccioppoli_ofReal_pos_mul_top hc

/-- The squared positive-level Caccioppoli estimate with an extended right
side. The constant is independent of the level. The finite producer is used
only when the original source and ordinary tail norms are finite. -/
theorem publicWeak_mixed_ballCutoff_positiveLevel_caccioppoli_sq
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
          (κ : ℝ) → 0 ≤ κ →
          let v : SpaceTime d → ℝ := fun z => levelPositivePart κ (u z)
          (mixedLpNorm ∞ 2 Ih Bh v) ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => v (t, x))) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm v 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let finiteTailData := publicWeak_mixed_ballCutoff_positiveLevel_caccioppoli_sq_finiteTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let C : ℝ := Classical.choose finiteTailData
  have hC : 0 < C := (Classical.choose_spec finiteTailData).1
  have hfiniteTailBound := (Classical.choose_spec finiteTailData).2
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero κ hκ v
  let tailFunction : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let tailNorm : ℝ≥0∞ := eLpNorm tailFunction 2 (volume.restrict I)
  let sourceNorm : ℝ≥0∞ := mixedLpNorm q r I D f
  let tailCoefficient : ℝ := R ^ ((d : ℝ) - 2 * s)
  let sourceCoefficient : ℝ :=
    R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
      4 * s * invExponent q)
  have htailCoefficient : 0 < tailCoefficient := by
    dsimp [tailCoefficient]
    exact Real.rpow_pos_of_pos hR _
  have hsourceCoefficient : 0 < sourceCoefficient := by
    dsimp [sourceCoefficient]
    exact Real.rpow_pos_of_pos hR _
  by_cases hsourceFinite : sourceNorm < ∞
  · by_cases htailFinite : tailNorm < ∞
    · have htail : MemLp tailFunction 2 (volume.restrict I) :=
        (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 htailFinite
      exact hfiniteTailBound t₀ x₀ R hR Ω hΩ K hK u f
        hu hzero hsourceFinite htail κ hκ
    · have htailTop : tailNorm = ∞ := ENNReal.not_lt_top.mp htailFinite
      have htailTermTop :
          ENNReal.ofReal tailCoefficient * tailNorm ^ 2 = ∞ :=
        caccioppoli_ofReal_pos_mul_sq_top htailCoefficient htailTop
      have hrightTop :
          ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                    (eLpNorm v 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                  ENNReal.ofReal tailCoefficient * tailNorm ^ 2) +
                ENNReal.ofReal sourceCoefficient * sourceNorm ^ 2) = ∞ := by
        rw [htailTermTop]
        calc
          _ = ENNReal.ofReal C * ∞ := by simp
          _ = ∞ := caccioppoli_ofReal_pos_mul_top hC
      rw [hrightTop]
      exact le_top
  · have hsourceTop : sourceNorm = ∞ := ENNReal.not_lt_top.mp hsourceFinite
    have hsourceTermTop :
        ENNReal.ofReal sourceCoefficient * sourceNorm ^ 2 = ∞ :=
      caccioppoli_ofReal_pos_mul_sq_top hsourceCoefficient hsourceTop
    have hrightTop :
        ENNReal.ofReal C *
            ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm v 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal tailCoefficient * tailNorm ^ 2) +
              ENNReal.ofReal sourceCoefficient * sourceNorm ^ 2) = ∞ := by
      rw [hsourceTermTop]
      calc
        _ = ENNReal.ofReal C * ∞ := by simp
        _ = ∞ := caccioppoli_ofReal_pos_mul_top hC
    rw [hrightTop]
    exact le_top

/-- The extended negative-level estimate follows from actual public negation.
The tail and source norms remain those of the original solution and source. -/
theorem publicWeak_mixed_ballCutoff_negativeLevel_caccioppoli_sq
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
          (κ : ℝ) → 0 ≤ κ →
          let v : SpaceTime d → ℝ := fun z => levelPositivePart κ (-u z)
          (mixedLpNorm ∞ 2 Ih Bh v) ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => v (t, x))) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm v 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let positiveData := publicWeak_mixed_ballCutoff_positiveLevel_caccioppoli_sq
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let C : ℝ := Classical.choose positiveData
  have hC : 0 < C := (Classical.choose_spec positiveData).1
  have hbound := (Classical.choose_spec positiveData).2
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero κ hκ v
  have hneg := publicWeak_neg s K I D u f hu
  have hzeroNeg : (fun z => -u z) =ᵐ[volume.restrict (I ×ˢ (B \ Ω))]
      (0 : SpaceTime d → ℝ) := by
    filter_upwards [hzero] with z hz
    change -u z = 0
    rw [show u z = 0 from hz, neg_zero]
  have hestimate := hbound t₀ x₀ R hR Ω hΩ K hK
    (fun z => -u z) (fun z => -f z) hneg hzeroNeg κ hκ
  simpa only [tail_neg, mixedLpNorm_neg] using hestimate

end Variational
end MathLeanDirichletHeatKernelBounds.Internal

end
