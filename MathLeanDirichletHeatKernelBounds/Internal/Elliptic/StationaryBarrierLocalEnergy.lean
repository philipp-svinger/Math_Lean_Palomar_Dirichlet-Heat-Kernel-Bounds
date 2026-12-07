/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBarrierEnergyDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergyDensity

/-! Local barrier interaction energy from the pointwise density and the
physical domain's negative distance moment. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- A uniform estimate for the negative distance moment on the cap gives
the interaction-energy estimate at scale `R^(d-ε)`. The distance is measured
to the original domain, since the density is computed there. -/
theorem stationary_harmonic_barrier_local_energy_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (D : Set (Space d)), IsOpen D → Dᶜ.Nonempty →
      ∀ (u : Space d → ℝ), MemHs s u → Continuous u →
        (∀ z ∈ frontier D, u z = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ H M : ℝ, 0 ≤ H → 0 ≤ M →
        (∀ x, |u x| ≤ M) → (∀ x y, |u x - u y| ≤ H * ‖x - y‖ ^ s) →
      ∀ (x : Space d) (R A : ℝ), 0 < R → R ≤ 1 →
        IntegrableOn (fun y => boundaryDistance D y ^ (-ε)) (D ∩ ball x R) volume →
        (∫ y in D ∩ ball x R, boundaryDistance D y ^ (-ε)) ≤ A * R ^ ((d : ℝ) - ε) →
        (fractionalEnergy s (D ∩ ball x R) univ u).toReal ≤
          C * ((volume : Measure (Space d)).real (ball 0 1) + A) *
            (H + M) ^ 2 * R ^ ((d : ℝ) - ε) := by
  obtain ⟨P, hP, hDensity⟩ := stationary_harmonic_barrier_energy_density_bound_exists
    hd hs hs₁ hlower hupper hε hεs
  refine ⟨2 * P, by positivity, ?_⟩
  intro K₀ hK htrans D hD hne u hu huCont hZero hForm H M hH hM hBound hGlobal x R A hR hR₁ hInt hI
  let U := D ∩ ball x R
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let w : Space d → ℝ := fun y => boundaryDistance D y ^ (-ε)
  let F : Space d → ℝ := fun y => P * (H + M) ^ 2 * (1 + w y)
  have hU : MeasurableSet U := hD.measurableSet.inter measurableSet_ball
  have hUV : U ⊆ ball x R := inter_subset_right
  have hVolFinite : (volume : Measure (Space d)) U < ⊤ :=
    (measure_mono hUV).trans_lt measure_ball_lt_top
  have hVol : (volume : Measure (Space d)).real U ≤ V * R ^ ((d : ℝ) - ε) := by
    have hVolB := ENNReal.toReal_mono measure_ball_lt_top.ne
      (measure_mono (μ := (volume : Measure (Space d))) hUV)
    rw [← Measure.real_def, ← Measure.real_def, ball_volume_real_eq_radius_pow hd x hR] at hVolB
    have hpow : R ^ (d : ℝ) ≤ R ^ ((d : ℝ) - ε) :=
      Real.rpow_le_rpow_of_exponent_ge hR hR₁ (sub_le_self _ hε.le)
    rw [← Real.rpow_natCast, mul_comm] at hVolB
    exact hVolB.trans (mul_le_mul_of_nonneg_left hpow ENNReal.toReal_nonneg)
  have hOne : IntegrableOn (fun _ : Space d => (1 : ℝ)) U volume := integrableOn_const hVolFinite.ne
  have hW : IntegrableOn w U volume := hInt
  have hFI : IntegrableOn F U volume := (hOne.add hW).const_mul (P * (H + M) ^ 2)
  have hF₀ (y : Space d) (_hy : y ∈ U) : 0 ≤ F y := by
    have hw : 0 ≤ w y := Real.rpow_nonneg (boundaryDistance_nonneg D y) _
    dsimp only [F]
    positivity
  have hE := fractionalEnergy_le_twice_integral_density s U hU u F huCont.measurable hFI hF₀
    (fun y hy =>
      hDensity K₀ hK htrans D hD hne u hu huCont hZero hForm H M hH hM hBound hGlobal y hy.1)
  have hFReal : (∫ y in U, F y) ≤ P * (H + M) ^ 2 * ((V + A) * R ^ ((d : ℝ) - ε)) := by
    have hconst : (∫ _ : Space d in U, (1 : ℝ)) = (volume : Measure (Space d)).real U := by
      simp [Measure.real_def]
    have hSum : (∫ _ : Space d in U, (1 : ℝ)) + ∫ y in U, w y ≤
        (V + A) * R ^ ((d : ℝ) - ε) := by
      rw [hconst, add_mul]
      exact add_le_add hVol hI
    dsimp only [F]
    rw [integral_const_mul, integral_add hOne hW]
    exact mul_le_mul_of_nonneg_left hSum (mul_nonneg hP.le (sq_nonneg _))
  calc
    _ ≤ 2 * ∫ y in U, F y := by
      have hPos : 0 ≤ ∫ y in U, F y := integral_nonneg_of_ae (ae_restrict_of_forall_mem hU hF₀)
      simpa only [ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hPos)] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
    _ ≤ 2 * (P * (H + M) ^ 2 * ((V + A) * R ^ ((d : ℝ) - ε))) :=
      mul_le_mul_of_nonneg_left hFReal (by norm_num)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
