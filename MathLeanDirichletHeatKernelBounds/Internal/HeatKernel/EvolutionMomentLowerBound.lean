/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionInitialMoments

/-! A one-sided lower bound for a fixed moment of the homogeneous evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped InnerProductSpace

/-- The fixed-vector moment lower bound is the quadratic-energy solution
specialization of the cutoff-test strategy in LiWe24, Lemma 7.2
(`Lm:inf-L1`). -/
theorem homogeneous_evolution_moment_lower_bound
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (hSymm : ∀ r x y, A.form r x y = A.form r y x)
    (hNonneg : ∀ r x, 0 ≤ A.form r x x)
    (v : V) (B : ℝ)
    (hDiag : ∀ r ∈ Ioo a b, A.form r v v ≤ B)
    (θ : ℝ) (hθ : 0 < θ) (f : H) :
    ⟪f, T.inclusion v⟫_ℝ -
        ((θ / 4) * ‖f‖ ^ 2 + (b - a) * B / (2 * θ)) ≤
      ⟪evolution T A a b hab.le f, T.inclusion v⟫_ℝ := by
  let u := evolution T A a b hab.le f
  obtain ⟨p, hMoment, hEnergyInt, hEnergy⟩ :=
    homogeneous_evolution_moments_and_energy T A hab f
  have hYoungPoint (r : ℝ) (x : V) :
      2 * θ * A.form r x v ≤ θ ^ 2 * A.form r x x + A.form r v v := by
    have hExpand :
        A.form r (θ • x - v) (θ • x - v) =
          θ ^ 2 * A.form r x x - 2 * θ * A.form r x v + A.form r v v := by
      simp only [map_sub, map_smul, _root_.sub_apply,
        _root_.smul_apply, smul_eq_mul]
      rw [hSymm r v x]
      ring
    have hPos := hNonneg r (θ • x - v)
    rw [hExpand] at hPos
    nlinarith only [hPos]
  have hFixedInt : IntegrableOn (fun r => A.form r v v) (Ioo a b) := by
    exact Integrable.of_bound (A.measurable v v).aestronglyMeasurable
      (A.M * ‖v‖ * ‖v‖) (ae_of_all _ fun r => by
        simpa only [Real.norm_eq_abs] using A.bound r v v)
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  have hFixedIntegral : (∫ r in Ioo a b, A.form r v v) ≤ (b - a) * B := by
    have hInt : (∫ r, A.form r v v ∂μ) ≤ ∫ _r, B ∂μ := by
      apply integral_mono_ae hFixedInt (integrable_const B)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hDiag r hr
    simpa only [μ, integral_const, smul_eq_mul, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] using hInt
  let C : ℝ := ∫ r in Ioo a b, A.form r (p.val.1 r) v
  have hCrossInt : IntegrableOn (fun r => A.form r (p.val.1 r) v) (Ioo a b) :=
    (hMoment v).1
  have hYoungIntOn :
      (∫ r in Ioo a b,
        (2 * θ) * A.form r (p.val.1 r) v) ≤
        ∫ r in Ioo a b,
          θ ^ 2 * A.form r (p.val.1 r) (p.val.1 r) + A.form r v v := by
    apply integral_mono_ae (hCrossInt.const_mul (2 * θ))
      ((hEnergyInt.const_mul (θ ^ 2)).add hFixedInt)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r _
    exact hYoungPoint r (p.val.1 r)
  have hYoungInt :
      2 * θ * C ≤ θ ^ 2 * (∫ r in Ioo a b,
        A.form r (p.val.1 r) (p.val.1 r)) +
          ∫ r in Ioo a b, A.form r v v := by
    have hAdd :
        (∫ r in Ioo a b, θ ^ 2 * A.form r (p.val.1 r) (p.val.1 r) + A.form r v v) =
          (∫ r in Ioo a b, θ ^ 2 * A.form r (p.val.1 r) (p.val.1 r)) +
            ∫ r in Ioo a b, A.form r v v :=
      integral_add (hEnergyInt.const_mul (θ ^ 2)) hFixedInt
    rw [hAdd, integral_const_mul, integral_const_mul] at hYoungIntOn
    exact hYoungIntOn
  have hEnergyLe : (∫ r in Ioo a b,
      A.form r (p.val.1 r) (p.val.1 r)) ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
    rw [hEnergy]
    nlinarith only [sq_nonneg ‖u‖]
  have hNumerator :
      2 * θ * C ≤ θ ^ 2 * ((1 / 2 : ℝ) * ‖f‖ ^ 2) + (b - a) * B := by
    calc
      2 * θ * C ≤ θ ^ 2 * (∫ r in Ioo a b,
          A.form r (p.val.1 r) (p.val.1 r)) +
            ∫ r in Ioo a b, A.form r v v := hYoungInt
      _ ≤ θ ^ 2 * ((1 / 2 : ℝ) * ‖f‖ ^ 2) + (b - a) * B :=
        add_le_add
          (mul_le_mul_of_nonneg_left hEnergyLe (sq_nonneg θ)) hFixedIntegral
  have hDen : 0 < 2 * θ := by positivity
  have hDenNe : 2 * θ ≠ 0 := ne_of_gt hDen
  have hFraction :
      (θ ^ 2 * ((1 / 2 : ℝ) * ‖f‖ ^ 2) + (b - a) * B) / (2 * θ) =
        (θ / 4) * ‖f‖ ^ 2 + (b - a) * B / (2 * θ) := by
    field_simp [hθ.ne', hDenNe]
    ring
  have hCrossUpper :
      C ≤ (θ / 4) * ‖f‖ ^ 2 + (b - a) * B / (2 * θ) := by
    calc
      C ≤ (θ ^ 2 * ((1 / 2 : ℝ) * ‖f‖ ^ 2) + (b - a) * B) / (2 * θ) :=
        (le_div_iff₀ hDen).2 (by nlinarith only [hNumerator])
      _ = _ := hFraction
  have hMoment' :
      ⟪u, T.inclusion v⟫_ℝ - ⟪f, T.inclusion v⟫_ℝ = -C := by
    simpa only [C] using (hMoment v).2
  linarith only [hMoment', hCrossUpper]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
