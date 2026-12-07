/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionScaleBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DyadicCoefficientLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover a fixed coefficient from scalar projections on shrinking parabolic cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem parabolic_projection_base_abs_le
    {d : ℕ} {s ε R N M m : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hR : 0 < R) (hR₁ : R ≤ 1)
    (hM : 0 ≤ M) (hm : 0 < m)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (q : ℝ)
    (A : Set (Space d)) (hA : A ⊆ ball (0 : Space d) R)
    (hApos : 0 < (volume : Measure (Space d)) A)
    (hψ : ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * R ^ s ≤ ψ x)
    (hU : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
      (Ioo (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R)), |u z| ≤ N)
    (hRes : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
      (Ioo (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R)),
      |u z - q * ψ z.2| ≤ M * R ^ (s + ε)) :
    |q| ≤ (N + M) / (m * R ^ s) := by
  let I := Ioo (-(R ^ (2 * s))) (0 : ℝ)
  let Q := I ×ˢ A
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  have hI : 0 < (volume : Measure ℝ) I := by
    dsimp only [I]
    rw [Real.volume_Ioo, sub_neg_eq_add, zero_add]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)
  have hQ : 0 < (volume : Measure (SpaceTime d)) Q := by
    dsimp only [Q]
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hI.ne' hApos.ne'
  have hNe : (ae μ).NeBot := ae_restrict_neBot.mpr hQ.ne'
  have hSub : Q ⊆ I ×ˢ ball (0 : Space d) R := prod_mono_right hA
  have hPsi : ∀ᵐ z ∂μ, m * R ^ s ≤ ψ z.2 := by
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ A), m * R ^ s ≤ ψ z.2
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hψ
  obtain ⟨z, hzψ, hzU, hzRes⟩ := (hPsi.and
    ((ae_restrict_of_ae_restrict_of_subset hSub hU).and
      (ae_restrict_of_ae_restrict_of_subset hSub hRes))).exists
  have hmR : 0 < m * R ^ s := mul_pos hm (Real.rpow_pos_of_pos hR _)
  have hProd : |q| * (m * R ^ s) ≤ N + M := by
    calc
      _ ≤ |q| * |ψ z.2| := mul_le_mul_of_nonneg_left (hzψ.trans (le_abs_self _)) (abs_nonneg _)
      _ = |u z - (u z - q * ψ z.2)| := by rw [sub_sub_cancel, abs_mul]
      _ ≤ |u z| + |u z - q * ψ z.2| := abs_sub _ _
      _ ≤ N + M * R ^ (s + ε) := add_le_add hzU hzRes
      _ ≤ N + M := add_le_add_right (mul_le_of_le_one_right hM
        (Real.rpow_le_one hR.le hR₁ (add_nonneg hs.le hε.le))) _
  exact (le_div_iff₀ hmR).mpr hProd

/-- A structural bound for the literal least-squares residuals yields a
single scalar coefficient. The mass set is supplied by the spatial
barrier's lower comparison and the interior geometry. -/
theorem parabolic_fixed_projection_coefficient_exists
    {d : ℕ} (hd : 0 < d) {s ε r₀ P m a : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ 1)
    (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      let Q (r : ℝ) := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
      ∀ (u : SpaceTime d → ℝ) (ψ : Space d → ℝ),
      MemLp u 2 (volume.restrict (Q r₀)) →
      MemLp ψ 2 (volume.restrict (ball (0 : Space d) r₀)) →
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) r ∧
          a * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x) →
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
          |ψ x| ≤ P * r ^ s) →
      ∀ N M : ℝ, 0 ≤ N → 0 ≤ M →
      (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q r₀)), |u z| ≤ N) →
      let q (r : ℝ) :=
        (∫ t in Ioo (-(r ^ (2 * s))) 0, ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
          (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)
      (∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q r)),
          |u z - q r * ψ z.2| ≤ M * r ^ (s + ε)) →
      ∃ q₀ : ℝ, |q₀| ≤ C * (N + M) ∧
        Tendsto (fun n : ℕ => q (r₀ * (1 / 2 : ℝ) ^ n)) atTop (𝓝 q₀) ∧
        (∀ r : ℝ, 0 < r → r ≤ r₀ → |q r - q₀| ≤ C * M * r ^ ε) ∧
        ∀ r : ℝ, 0 < r → r ≤ r₀ →
          ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q r)),
            |u z - q₀ * ψ z.2| ≤ C * M * r ^ (s + ε) := by
  obtain ⟨D, hD, hTwoScale⟩ := parabolic_scalar_projection_two_scale_power_bound_exists
    hd hs hP hm ha
  let B := D * (2 : ℝ) ^ (s + ε)
  let E := (2 : ℝ) ^ ε - 1
  have hE : 0 < E := by
    change 0 < (2 : ℝ) ^ ε - 1
    apply sub_pos.mpr
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 2) hε
  let L := B + B / E * (2 : ℝ) ^ ε
  let U := 1 / (m * r₀ ^ s)
  let C := U + L + (1 + L * P)
  have hB : 0 < B := mul_pos hD (Real.rpow_pos_of_pos (by norm_num) _)
  have hL : 0 ≤ L := add_nonneg hB.le (by positivity)
  have hU : 0 < U := one_div_pos.mpr (mul_pos hm (Real.rpow_pos_of_pos hr₀ _))
  have hRemainder : 0 < 1 + L * P := by positivity
  have hC : 0 < C := add_pos (add_pos_of_pos_of_nonneg hU hL) hRemainder
  refine ⟨C, hC, ?_⟩
  intro Q u ψ hu hψ hMass hUpper N M hN hM hOrig q hResidual
  have hCompare (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hR : R ≤ r₀)
      (hClose : R ≤ 2 * r) : |q r - q R| ≤ (B * M) * r ^ ε := by
    have hRpos := hr.trans_le hrR
    have hBall := ball_subset_ball (x := (0 : Space d)) hR
    have hT : R ^ (2 * s) ≤ r₀ ^ (2 * s) := Real.rpow_le_rpow hRpos.le hR (by positivity)
    have hSub : Q R ⊆ Q r₀ :=
      prod_mono (Ioo_subset_Ioo_left (neg_le_neg hT)) hBall
    have huR := hu.mono_measure (Measure.restrict_mono_set _ hSub)
    have hψR := hψ.mono_measure (Measure.restrict_mono_set _ hBall)
    obtain ⟨A, hA, hAr, hVol, hLow⟩ := hMass r hr (hrR.trans hR)
    have hBound : |q r - q R| ≤ D * (M * R ^ (s + ε)) * r ^ (-s) :=
      hTwoScale hr hrR u huR ψ hψR A hA hAr hVol hLow (hUpper r hr (hrR.trans hR))
        (M * R ^ (s + ε)) (by positivity) (hResidual R hRpos hR)
    have hPow := Real.rpow_le_rpow hRpos.le hClose (add_nonneg hs.le hε.le)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le] at hPow
    have hPowerCancel : r ^ (s + ε) * r ^ (-s) = r ^ ε := by
      rw [← Real.rpow_add hr, show s + ε + -s = ε by ring]
    calc
      _ ≤ D * (M * R ^ (s + ε)) * r ^ (-s) := hBound
      _ ≤ D * (M * ((2 : ℝ) ^ (s + ε) * r ^ (s + ε))) * r ^ (-s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hPow hM) hD.le) (by positivity)
      _ = (B * M) * r ^ ε := by
        calc
          _ = (B * M) * (r ^ (s + ε) * r ^ (-s)) := by dsimp only [B]; ring
          _ = _ := congrArg ((B * M) * ·) hPowerCancel
  obtain ⟨q₀, hLim, hRate⟩ :=
    exists_dyadic_coefficient_limit_of_comparable_scales hε hr₀
      (mul_nonneg hB.le hM) q hCompare
  have hCoef : B * M + B * M / ((2 : ℝ) ^ ε - 1) * (2 : ℝ) ^ ε = L * M := by
    dsimp only [L, E]
    ring
  have hSmall (r : ℝ) (hr : 0 < r) (hle : r ≤ r₀) :
      |q r - q₀| ≤ L * M * r ^ ε := by
    have h := hRate r hr hle
    rwa [hCoef] at h
  obtain ⟨A, _, hA, hVol, hLower⟩ := hMass r₀ hr₀ le_rfl
  have hApos : 0 < (volume : Measure (Space d)) A := by
    have hReal := (mul_pos ha (Real.rpow_pos_of_pos hr₀ (d : ℝ))).trans_le hVol
    exact (ENNReal.toReal_pos_iff.mp hReal).1
  have hBase := parabolic_projection_base_abs_le hs hε hr₀ hr₀₁ hM hm u ψ
    (q r₀) A hA hApos hLower hOrig (hResidual r₀ hr₀ le_rfl)
  have hNM : 0 ≤ N + M := add_nonneg hN hM
  have hCcoef : U + L ≤ C := le_add_of_nonneg_right hRemainder.le
  have hLC : L ≤ C := (le_add_of_nonneg_left hU.le).trans hCcoef
  have hRC : 1 + L * P ≤ C := le_add_of_nonneg_left (add_nonneg hU.le hL)
  refine ⟨q₀, ?_, hLim, ?_, ?_⟩
  · have hBase' : |q r₀| ≤ U * (N + M) := by
      calc
        _ ≤ (N + M) / (m * r₀ ^ s) := hBase
        _ = _ := by dsimp only [U]; ring
    have hAtBase : |q₀ - q r₀| ≤ L * M := by
      rw [abs_sub_comm]
      exact (hSmall r₀ hr₀ le_rfl).trans (mul_le_of_le_one_right
        (mul_nonneg hL hM) (Real.rpow_le_one hr₀.le hr₀₁ hε.le))
    calc
      |q₀| ≤ |q r₀| + |q₀ - q r₀| := by
        simpa only [add_sub_cancel] using abs_add_le (q r₀) (q₀ - q r₀)
      _ ≤ U * (N + M) + L * (N + M) := add_le_add hBase'
        (hAtBase.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hN) hL))
      _ = (U + L) * (N + M) := (add_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hCcoef hNM
  · intro r hr hle
    exact (hSmall r hr hle).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLC hM) (by positivity))
  · intro r hr hle
    have hΨ : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q r)),
        |ψ z.2| ≤ P * r ^ s := by
      change ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        (Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r)), |ψ z.2| ≤ _
      rw [spacetime_restrict_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae (hUpper r hr hle)
    filter_upwards [hResidual r hr hle, hΨ] with z hz hzψ
    have hprod : |q r - q₀| * |ψ z.2| ≤ (L * M * r ^ ε) * (P * r ^ s) :=
      mul_le_mul (hSmall r hr hle) hzψ (abs_nonneg _) (by positivity)
    calc
      |u z - q₀ * ψ z.2| ≤ |u z - q r * ψ z.2| + |q r - q₀| * |ψ z.2| := by
        rw [← abs_mul]
        convert abs_add_le (u z - q r * ψ z.2) ((q r - q₀) * ψ z.2) using 1
        congr 1
        ring
      _ ≤ M * r ^ (s + ε) + (L * M * r ^ ε) * (P * r ^ s) := add_le_add hz hprod
      _ = (1 + L * P) * M * r ^ (s + ε) := by
        rw [Real.rpow_add hr]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hRC hM)
        (Real.rpow_nonneg hr.le _)

end MathLeanDirichletHeatKernelBounds.Internal
