/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL1LocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The physical local L¹ estimate with the actual temporal L-infinity tail norm. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The physical L¹ local bound in extended-norm form. An infinite tail norm
makes the right side infinite; when it is finite, its essential supremum
supplies the height for the established physical estimate. -/
theorem publicWeak_physical_L1_local_bound_tail_norm
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (backwardInterval s t₀ R)
              (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict
              (backwardInterval s t₀ R ×ˢ (Metric.ball x₀ R \ Ω))] 0 →
            mixedLpNorm q r (backwardInterval s t₀ R)
              (Ω ∩ Metric.ball x₀ R) f < ∞ →
            eLpNorm u ∞ (volume.restrict
              (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2))) ≤
              ENNReal.ofReal C *
                (ENNReal.ofReal (R ^ (-(d : ℝ) - 2 * s)) *
                    eLpNorm u 1 (volume.restrict
                      (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R)) +
                  tailTimeNorm ∞ (backwardInterval s t₀ R) s (R / 2) x₀ u +
                  ENNReal.ofReal
                    (R ^ (2 * s - 2 * s * invExponent q -
                      (d : ℝ) * invExponent r)) *
                    mixedLpNorm q r (backwardInterval s t₀ R)
                      (Ω ∩ Metric.ball x₀ R) f) := by
  obtain ⟨C, hC, hparent⟩ := publicWeak_physical_L1_local_bound hd hs0 hs1
    hds q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK t₀ x₀ R hR u f hweak hzero hsource
  let I : Set ℝ := backwardInterval s t₀ R
  let D : Set (Space d) := Ω ∩ Metric.ball x₀ R
  let A : ℝ≥0∞ := eLpNorm u 1
    (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))
  let V : ℝ≥0∞ := tailTimeNorm ∞ I s (R / 2) x₀ u
  let F : ℝ≥0∞ := mixedLpNorm q r I D f
  let c₁ : ℝ := R ^ (-(d : ℝ) - 2 * s)
  let c₂ : ℝ := R ^ (2 * s - 2 * s * invExponent q -
    (d : ℝ) * invExponent r)
  change eLpNorm u ∞
      (volume.restrict
        (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2))) ≤
    ENNReal.ofReal C * (ENNReal.ofReal c₁ * A + V + ENNReal.ofReal c₂ * F)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hc₁pos : 0 < c₁ := Real.rpow_pos_of_pos hR _
  have hc₂pos : 0 < c₂ := Real.rpow_pos_of_pos hR _
  have hCne : ENNReal.ofReal C ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hCpos
  have hc₁ne : ENNReal.ofReal c₁ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hc₁pos
  by_cases hVtop : V = ∞
  · have hRHS : ENNReal.ofReal C *
        (ENNReal.ofReal c₁ * A + V + ENNReal.ofReal c₂ * F) = ∞ := by
      simp [hVtop, hCne]
    rw [hRHS]
    exact le_top
  · by_cases hAtop : A = ∞
    · have hRHS : ENNReal.ofReal C *
          (ENNReal.ofReal c₁ * A + V + ENNReal.ofReal c₂ * F) = ∞ := by
        simp [hAtop, hCne, hc₁ne]
      rw [hRHS]
      exact le_top
    · have hVfinite : V < ∞ := lt_top_iff_ne_top.mpr hVtop
      have hVne : V ≠ ∞ := hVtop
      have hAne : A ≠ ∞ := hAtop
      have hFne : F ≠ ∞ := ne_of_lt (by simpa [F, I, D] using hsource)
      let T : ℝ := V.toReal
      have hT : 0 ≤ T := ENNReal.toReal_nonneg
      have hVmem : MemLp (fun t => tail s (R / 2) x₀ u t) ∞
          (volume.restrict I) := by
        apply (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2
        simpa [V, I, tailTimeNorm] using hVfinite
      have hVess : eLpNormEssSup (fun t => tail s (R / 2) x₀ u t)
          (volume.restrict I) = V := by
        rw [← eLpNorm_exponent_top hVmem.aestronglyMeasurable]
        rfl
      have htailRaw : ∀ᵐ t ∂volume.restrict I,
          tail s (R / 2) x₀ u t ≤ V := by
        simpa only [eNorm_eq_self, hVess] using
          (ae_le_eLpNormEssSup
            (f := fun t => tail s (R / 2) x₀ u t)
            (μ := volume.restrict I))
      have htailHeight : ∀ᵐ t ∂volume.restrict I,
          tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T := by
        change ∀ᵐ t ∂volume.restrict I,
          tail s (R / 2) x₀ u t ≤ ENNReal.ofReal (V.toReal)
        filter_upwards [htailRaw] with t ht
        rw [ENNReal.ofReal_toReal hVne]
        exact ht
      have hparentBound := hparent Ω hΩ K hK t₀ x₀ R hR u f hweak hzero
        T hT (by simpa [F, I, D] using hsource) htailHeight
      have hparentBound' : eLpNorm u ∞
          (volume.restrict
            (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2))) ≤
          ENNReal.ofReal (C * (c₁ * A.toReal + V.toReal + c₂ * F.toReal)) := by
        simpa [A, F, I, D, c₁, c₂, T] using hparentBound
      have hc₁A0 : 0 ≤ c₁ * A.toReal := mul_nonneg hc₁pos.le ENNReal.toReal_nonneg
      have hV0 : 0 ≤ V.toReal := ENNReal.toReal_nonneg
      have hc₂F0 : 0 ≤ c₂ * F.toReal := mul_nonneg hc₂pos.le ENNReal.toReal_nonneg
      have hsum0 : 0 ≤ c₁ * A.toReal + V.toReal := add_nonneg hc₁A0 hV0
      have hparentRhsEq :
          ENNReal.ofReal (C * (c₁ * A.toReal + V.toReal + c₂ * F.toReal)) =
            ENNReal.ofReal C *
              (ENNReal.ofReal c₁ * A + V + ENNReal.ofReal c₂ * F) := by
        calc
          _ = ENNReal.ofReal C *
              ENNReal.ofReal (c₁ * A.toReal + V.toReal + c₂ * F.toReal) :=
            ENNReal.ofReal_mul (le_of_lt hCpos)
          _ = ENNReal.ofReal C *
              (ENNReal.ofReal (c₁ * A.toReal + V.toReal) +
                ENNReal.ofReal (c₂ * F.toReal)) := by
            rw [ENNReal.ofReal_add hsum0 hc₂F0]
          _ = ENNReal.ofReal C *
              ((ENNReal.ofReal (c₁ * A.toReal) + ENNReal.ofReal (V.toReal)) +
                ENNReal.ofReal (c₂ * F.toReal)) := by
            rw [ENNReal.ofReal_add hc₁A0 hV0]
          _ = _ := by
            rw [ENNReal.ofReal_mul hc₁pos.le, ENNReal.ofReal_mul hc₂pos.le,
              ENNReal.ofReal_toReal hAne, ENNReal.ofReal_toReal hVne,
              ENNReal.ofReal_toReal hFne]
      rw [hparentRhsEq] at hparentBound'
      exact hparentBound'

end MathLeanDirichletHeatKernelBounds.Internal.Interior
