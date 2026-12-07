/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CriticalParabolicForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SupercriticalParabolicForcing

/-! Analytic forcing estimates in every positive dimension for actual
zero-exterior energy data. The dimensional branches are proved separately. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal
open MeasureTheory Set
open scoped ENNReal

theorem all_dimension_parabolic_forcing_cylinder_bound {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 0 < d)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R → ∀ (w : SpaceTime d → ℝ),
      let I := Set.Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable w → mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 →
      mixedLpNorm q' r' I D w < ∞ ∧
      mixedLpNorm q' r' I D w ≤
        ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
          (mixedLpNorm ∞ 2 I Set.univ w + (∫⁻ t in I,
            fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ^ (1 / 2 : ℝ)) := by
  rcases lt_trichotomy (2 * s) (d : ℝ) with hsub | heq | hsuper
  · obtain ⟨C, hC, h⟩ := parabolic_forcing_cylinder_bound s hs hsub q q' r r' hforcing
    refine ⟨C, hC, ?_⟩
    intro R hR t₀ x₀ D hD w I hw hA hE _hzero
    exact h R hR t₀ x₀ D hD w hw hA hE
  · exact critical_parabolic_forcing_cylinder_bound s hs hd heq.symm q q' r r' hforcing
  · exact supercritical_parabolic_forcing_cylinder_bound s hd hs.1 hs.2 hsuper
      q q' r r' hforcing

theorem all_dimension_parabolic_forcing_pairing {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 0 < d)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (R : ℝ), 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R →
      ∀ (f w : SpaceTime d → ℝ),
      let I := Set.Ioo (t₀ - R ^ (2 * s)) t₀
      Measurable f → Measurable w → mixedLpNorm q r I D f < ∞ →
      mixedLpNorm ∞ 2 I Set.univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))) < ∞ →
      w =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 →
      IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume ∧
      |∫ z in I ×ˢ D, f z * w z| ≤
        ε * ((mixedLpNorm ∞ 2 I Set.univ w).toReal ^ 2 +
          (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
            (fun x => w (t, x))).toReal) +
        K * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := all_dimension_parabolic_forcing_cylinder_bound s hs hd q q' r r'
    hforcing
  refine ⟨C ^ 2 / ε, div_pos (sq_pos_of_pos hC) hε, ?_⟩
  intro R hR t₀ x₀ D hD f w I hf hw hfN hA hE hzero
  obtain ⟨hwN, hT⟩ := hbound R hR t₀ x₀ D hD w hw hA hE hzero
  refine ⟨integrableOn_mul_of_mixedLpNorm q q' r r' I D f w hf hw hfN hwN, ?_⟩
  have hpairENN := (eNorm_integral_le_lintegral_eNorm
    (μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ D))
    (fun z => f z * w z)).trans
      (mixedLpNorm_holder q q' r r' I D f w hf hw hfN hwN)
  have hpair := ENNReal.toReal_mono (ENNReal.mul_lt_top hfN hwN).ne hpairENN
  simp only [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul] at hpair
  have hRHSfin : ENNReal.ofReal (C * R ^ ((d : ℝ) / 2 + 2 * s -
      (d : ℝ) * invExponent r - 2 * s * invExponent q)) *
      (mixedLpNorm ∞ 2 I Set.univ w + (∫⁻ t in I,
        fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) ^ (1 / 2 : ℝ)) ≠ ∞ := by
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.mpr ⟨hA, ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne⟩)).ne
  have hTreal := ENNReal.toReal_mono hRHSfin hT
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hA.ne
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne).ne,
    ← ENNReal.toReal_rpow] at hTreal
  have hfinal := parabolic_forcing_absorb (d := d) (s := s)
    (α := invExponent q) (β := invExponent r) hR hε
    ENNReal.toReal_nonneg hforcing hpair hTreal
  have hsquare : ((∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
      (fun x => w (t, x))).toReal ^ (1 / 2 : ℝ)) ^ 2 =
      (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  simpa only [hsquare] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal
