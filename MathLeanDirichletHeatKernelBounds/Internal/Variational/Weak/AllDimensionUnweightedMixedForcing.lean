/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AllDimensionTraceWeightedMixedForcing

/-! The unweighted specialization of the actual trace-weighted mixed-forcing
estimate for a represented parabolic-energy path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The strict mixed-forcing estimate for the actual unweighted test of a
represented path, with finite full fractional energy and its continuous trace
supremum retained in the bound. -/
theorem all_dimension_mixedForcing_unweightedTraceWeightedTestRepresentative_scaled_bound
    {d : ℕ} {s : ℝ}
    (hs01 : 0 < s ∧ s < 1) (hdNat : 0 < d)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (strictgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), MeasurableSet D → D ⊆ Metric.ball x₀ R →
      let a : ℝ := t₀ - R ^ (2 * s)
      let I : Set ℝ := Ioo a t₀
      ∀ (f : SpaceTime d → ℝ),
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ →
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (U : ParabolicEnergy d s D I) (v : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U v →
      (h : ℝ → Lp ℝ 2 (volume.restrict D)) →
      ContinuousOn h (Icc a t₀) →
      (∀ᵐ t ∂volume.restrict I,
        HsZero.toL2Domain s D (U.val.1 t) = h t) →
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ ∧
      ∀ e : ℝ, e ∈ Icc a t₀ →
      Integrable (fun z => f z * v z) (volume.restrict (Ioo a e ×ˢ D)) ∧
      |∫ z in Ioo a e ×ˢ D, f z * v z| ≤
        ε * (2 * traceWeightedSup a t₀ (fun _ => 1) h +
          (∫⁻ t in I, fractionalEnergy s univ univ
            (fun x => v (t, x))).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  have hdata := all_dimension_mixedForcing_traceWeightedTestRepresentative_scaled_bound
    hs01 hdNat q q' r r' strictgap ε hε
  rcases hdata with ⟨C, hC, hdata⟩
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hD hDB a I f hf hfN
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U v hv h hh htrace
  have hfullEnergy :
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ :=
    parabolicEnergy_fractionalEnergy_lintegral_lt_top U v hv
  refine ⟨hfullEnergy, ?_⟩
  intro e he
  have hχ0 : ∀ t : ℝ, 0 ≤ (fun _ : ℝ => (1 : ℝ)) t := by
    intro t
    norm_num
  have hχ1 : ∀ t : ℝ, (fun _ : ℝ => (1 : ℝ)) t ≤ 1 := by
    intro t
    norm_num
  have hresult := hdata R hR t₀ x₀ D hD hDB f hf hfN U v hv h hh htrace
    (fun _ : ℝ => (1 : ℝ)) continuous_const hχ0 hχ1 e he
  have hphysical :
      Integrable (fun z => f z * v z) (volume.restrict (Ioo a e ×ˢ D)) := by
    simpa only [one_pow, one_mul] using hresult.2.1
  have hintegral :
      (∫ z in I ×ˢ D,
        f z * traceWeightedTestRepresentative a e (fun _ : ℝ => (1 : ℝ)) v z) =
        ∫ z in Ioo a e ×ˢ D, f z * v z := by
    simpa only [one_pow, one_mul] using hresult.2.2.1
  have henergy :
      traceWeightedEnergy s a t₀ (fun _ : ℝ => (1 : ℝ)) v =
        ∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x)) := by
    simp only [traceWeightedEnergy, I, one_pow, ENNReal.ofReal_one, one_mul]
  have hbound := hresult.2.2.2
  rw [hintegral, henergy] at hbound
  exact ⟨hphysical, hbound⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
