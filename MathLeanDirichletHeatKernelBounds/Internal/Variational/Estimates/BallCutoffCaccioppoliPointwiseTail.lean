/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliTimeTail

/-! The original-data ball-cutoff Caccioppoli estimate with a pointwise
supremum of the ordinary tail over the stated time interval. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

private theorem aemeasurable_tail_time_restrict (I : Set ℝ)
    (hI : MeasurableSet I) (s R : ℝ) (x₀ : Space d)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d))))) :
    AEMeasurable (fun t => tail s R x₀ u t)
      ((volume : Measure ℝ).restrict I) := by
  let uI : SpaceTime d → ℝ := (I ×ˢ (Set.univ : Set (Space d))).indicator u
  have huI : AEStronglyMeasurable uI (volume : Measure (SpaceTime d)) := by
    rw [aestronglyMeasurable_indicator_iff (hI.prod MeasurableSet.univ)]
    rw [spacetime_restrict_eq_prod I (Set.univ : Set (Space d)), Measure.restrict_univ]
    simpa only [spacetime_restrict_eq_prod I (Set.univ : Set (Space d)),
      Measure.restrict_univ] using hu
  have htailGlobal : AEMeasurable (fun t => tail s R x₀ uI t) volume :=
    aemeasurable_tail_time s R x₀ huI.aemeasurable
  have htailEq : ∀ t ∈ I, tail s R x₀ u t = tail s R x₀ uI t := by
    intro t ht
    apply tail_congr_ae s R x₀ t
    filter_upwards [] with y
    change u (t, y) = (I ×ˢ (Set.univ : Set (Space d))).indicator u (t, y)
    have hz : (t, y) ∈ I ×ˢ (Set.univ : Set (Space d)) :=
      ⟨ht, Set.mem_univ y⟩
    simp only [Set.indicator_of_mem hz]
  have htailRestrictEq :
      (fun t => tail s R x₀ u t) =ᵐ[(volume : Measure ℝ).restrict I]
        (fun t => tail s R x₀ uI t) := by
    filter_upwards [ae_restrict_mem hI] with t ht
    exact htailEq t ht
  exact (htailGlobal.mono_measure Measure.restrict_le_self).congr htailRestrictEq.symm

/-- The exact-radius square-root Caccioppoli estimate with the pointwise
supremum of the actual ordinary tail over the original time interval. No
measurability or finiteness assumption on that supremum is added: its
comparison with the essential-supremum tail norm follows from the original
weak solution's restricted space-time measurability. -/
theorem publicWeak_mixed_ballCutoff_caccioppoli_supTail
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
                  (⨆ t ∈ I, tail s (R / 2) x₀ u t)) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
                    2 * s * invExponent q)) *
                  mixedLpNorm q r I D f) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  obtain ⟨C, hC, hbound⟩ := publicWeak_mixed_ballCutoff_caccioppoli_inftyTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero
  let tailSup : ℝ≥0∞ := ⨆ t ∈ I, tail s (R / 2) x₀ u t
  have htailMeas := aemeasurable_tail_time_restrict I hu.1.measurableSet s
    (R / 2) x₀ u hu.2.2.2.1
  have htailNorm : tailTimeNorm ⊤ I s (R / 2) x₀ u ≤ tailSup := by
    change eLpNorm (fun t => tail s (R / 2) x₀ u t) ∞
      (volume.restrict I) ≤ tailSup
    rw [eLpNorm_exponent_top htailMeas.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [ae_restrict_mem hu.1.measurableSet] with t ht
    rw [eNorm_eq_self]
    exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  have hbase := hbound t₀ x₀ R hR Ω hΩ K hK u f hu hzero
  have htailContribution :
      ENNReal.ofReal (R ^ ((d : ℝ) / 2)) *
          tailTimeNorm ⊤ I s (R / 2) x₀ u ≤
        ENNReal.ofReal (R ^ ((d : ℝ) / 2)) * tailSup :=
    mul_le_mul_of_nonneg_left htailNorm zero_le
  have hRHS :
      (ENNReal.ofReal (R ^ (-s)) *
          eLpNorm u 2 (volume.restrict (I ×ˢ B)) +
        ENNReal.ofReal (R ^ ((d : ℝ) / 2)) *
          tailTimeNorm ⊤ I s (R / 2) x₀ u) +
        ENNReal.ofReal
          (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
            2 * s * invExponent q)) *
          mixedLpNorm q r I D f ≤
      (ENNReal.ofReal (R ^ (-s)) *
          eLpNorm u 2 (volume.restrict (I ×ˢ B)) +
        ENNReal.ofReal (R ^ ((d : ℝ) / 2)) * tailSup) +
        ENNReal.ofReal
          (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
            2 * s * invExponent q)) *
          mixedLpNorm q r I D f := by
    exact add_le_add (add_le_add le_rfl htailContribution) le_rfl
  exact hbase.trans (mul_le_mul_of_nonneg_left hRHS zero_le)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
