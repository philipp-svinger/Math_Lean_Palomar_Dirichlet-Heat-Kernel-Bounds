/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TruncatedWeightedEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.TruncatedExponentialWeight
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedLipschitzMultiplier

/-! The exact weighted short-jump form bound for the truncated exponential. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory
open scoped ENNReal NNReal
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

/-- Testing the short-jump form by `u` and the squared truncated-exponential
multiple of `u` costs exactly the truncated carré-du-champ constant. The
short-jump energy and weighted carré-du-champ integrands are both proved
integrable from the actual `Hˢ` multiplier and the Gamma estimate. -/
theorem truncated_exponential_weighted_short_jump_form_le
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (ρ κ : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ)
    (φ : Space d → ℝ) (hφ : LipschitzWith 1 φ)
    {M : ℝ} {L : ℝ≥0}
    (hM : ∀ x, |truncatedExponentialWeight κ φ x ^ 2| ≤ M)
    (hLip : LipschitzWith L (fun x => truncatedExponentialWeight κ φ x ^ 2))
    (t : ℝ) (u : Hs d s) :
    -2 * energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s u)
        (fun x => truncatedExponentialWeight κ φ x ^ 2 * Hs.toL2 s u x) ≤
      (truncatedExponentialWeightConstant d s upper * κ ^ 2 *
        Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)) *
        ∫ x : Space d, (Hs.toL2 s u x) ^ 2 *
          truncatedExponentialWeight κ φ x ^ 2 := by
  let f : Space d → ℝ := Hs.toL2 s u
  let w : Space d → ℝ := truncatedExponentialWeight κ φ
  let m : Space d → ℝ := fun x => w x ^ 2
  let c : ℝ := truncatedExponentialWeightConstant d s upper * κ ^ 2 *
    Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)
  have hmBound : ∀ x, |m x| ≤ M := by
    intro x
    simpa only [m, w] using hM x
  have hmLip : LipschitzWith L m := by
    simpa only [m, w] using hLip
  have hmNonneg (x : Space d) : 0 ≤ m x := by
    change 0 ≤ truncatedExponentialWeight κ φ x ^ 2
    exact sq_nonneg _
  have hmLe (x : Space d) : m x ≤ M :=
    (le_abs_self (m x)).trans (hmBound x)
  have hfHs : MemHs s f := Hs.memHs_rep s u
  have hfLp : MemLp f 2 (volume : Measure (Space d)) := hfHs.1
  have hfSq : Integrable (fun x : Space d => f x ^ 2)
      (volume : Measure (Space d)) := by
    have h := hfLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hmMeas : Measurable m := hmLip.continuous.measurable
  have hfmSq : AEStronglyMeasurable (fun x : Space d => f x ^ 2 * m x)
      (volume : Measure (Space d)) :=
    (hfLp.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable.mul hmMeas.aestronglyMeasurable
  have hfmSqInt : Integrable (fun x : Space d => f x ^ 2 * m x)
      (volume : Measure (Space d)) := by
    apply Integrable.mono' (hfSq.const_mul M) hfmSq
    filter_upwards [] with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (sq_nonneg (f x)) (hmNonneg x))]
    calc
      f x ^ 2 * m x ≤ f x ^ 2 * M :=
        mul_le_mul_of_nonneg_left (hmLe x) (sq_nonneg (f x))
      _ = M * f x ^ 2 := by ring
  have hGamma (x : Space d) :=
    truncatedExponentialWeightGamma_integrable_and_le
      hd hs hs1 hK hlower hupper ρ κ hρ hκ φ hφ t x
  have hMulHs := MemHs.mul_boundedLipschitz hd hs hs1 hmBound hmLip hfHs
  let v : Hs d s := Hs.ofMemHs s (fun x => m x * f x) hMulHs.1
  have hvRep : (fun x : Space d => m x * f x) =ᵐ[volume] Hs.toL2 s v := by
    change (fun x : Space d => m x * f x) =ᵐ[volume]
      Hs.toL2 s (Hs.ofMemHs s (fun x => m x * f x) hMulHs.1)
    exact (Hs.ofMemHs_ae s (fun x => m x * f x) hMulHs.1).symm
  have hEnergyPair :
      energyIntegrand (jumpTruncatedKernel K ρ) t f (fun x => m x * f x) =ᵐ[volume]
        energyIntegrand (jumpTruncatedKernel K ρ) t f (Hs.toL2 s v) := by
    have hpair := ae_pair_of_ae hvRep hvRep
    rw [space_pair_volume_eq_prod]
    filter_upwards [hpair] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hEnergy : Integrable
      (energyIntegrand (jumpTruncatedKernel K ρ) t f (fun x => m x * f x))
      (volume : Measure (Space d × Space d)) := by
    have hbase := jumpTruncated_integrand_integrable
      hd hK hlower hupper ρ t u v
    exact hbase.congr hEnergyPair.symm
  let F : Space d × Space d → ℝ := fun z =>
    f z.1 ^ 2 * (w z.1 - w z.2) ^ 2 *
      (jumpTruncatedKernel K ρ t z.1 z.2).toReal
  have hwCont : Continuous w := by
    change Continuous (fun x : Space d => Real.exp (κ * φ x))
    exact Real.continuous_exp.comp (continuous_const.mul hφ.continuous)
  have hKernelMeas : Measurable
      (fun z : Space d × Space d =>
        (jumpTruncatedKernel K ρ t z.1 z.2).toReal) := by
    have hpair : Measurable
        (fun z : Space d × Space d => jumpTruncatedKernel K ρ t z.1 z.2) :=
      Measurable.of_uncurry_left
        (f := fun (τ : ℝ) (z : Space d × Space d) =>
          jumpTruncatedKernel K ρ τ z.1 z.2)
        (jumpTruncatedKernel_measurable hK ρ) (x := t)
    exact ENNReal.measurable_toReal.comp hpair
  have hwDiffMeas : Measurable
      (fun z : Space d × Space d => w z.1 - w z.2) :=
    (hwCont.measurable.comp measurable_fst).sub
      (hwCont.measurable.comp measurable_snd)
  have hFMeas : AEStronglyMeasurable F
      ((volume : Measure (Space d)).prod (volume : Measure (Space d))) := by
    dsimp only [F]
    have hfFst : AEStronglyMeasurable (fun z : Space d × Space d => f z.1)
        ((volume : Measure (Space d)).prod (volume : Measure (Space d))) :=
      hfLp.aestronglyMeasurable.comp_fst
    exact ((hfFst.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable.mul
      (hwDiffMeas.pow_const (2 : ℕ)).aestronglyMeasurable).mul
        hKernelMeas.aestronglyMeasurable
  have hFSection (x : Space d) : Integrable (fun y : Space d => F (x, y))
      (volume : Measure (Space d)) := by
    simpa only [F, w, mul_assoc] using (hGamma x).1.const_mul (f x ^ 2)
  have hFRowEq (x : Space d) :
      (∫ y : Space d, ‖F (x, y)‖) =
        f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x := by
    calc
      _ = ∫ y : Space d, f x ^ 2 *
          ((truncatedExponentialWeight κ φ x -
            truncatedExponentialWeight κ φ y) ^ 2 *
            (jumpTruncatedKernel K ρ t x y).toReal) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [Real.norm_eq_abs,
          abs_of_nonneg (by dsimp [F, w]; positivity)]
        dsimp [F, w]
        ring
      _ = f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x := by
        rw [integral_const_mul]
        rfl
  have hFRowLe (x : Space d) :
      (∫ y : Space d, ‖F (x, y)‖) ≤ c * (f x ^ 2 * m x) := by
    calc
      _ = f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x := hFRowEq x
      _ ≤ f x ^ 2 *
          (truncatedExponentialWeightConstant d s upper *
            ((κ ^ 2 * Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)) * w x ^ 2)) :=
        mul_le_mul_of_nonneg_left (hGamma x).2 (sq_nonneg (f x))
      _ = c * (f x ^ 2 * m x) := by dsimp [c, m, w]; ring
  have hFRow : Integrable (fun x : Space d => ∫ y : Space d, ‖F (x, y)‖)
      (volume : Measure (Space d)) := by
    apply (hfmSqInt.const_mul c).mono' hFMeas.norm.integral_prod_right'
    filter_upwards [] with x
    have hn : 0 ≤ ∫ y : Space d, ‖F (x, y)‖ :=
      integral_nonneg fun y => norm_nonneg (F (x, y))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hFRowLe x
  have hFProd : Integrable F
      ((volume : Measure (Space d)).prod (volume : Measure (Space d))) :=
    (integrable_prod_iff hFMeas).2
      ⟨Eventually.of_forall hFSection, hFRow⟩
  have hWeight : Integrable
      (fun z : Space d × Space d =>
        f z.1 ^ 2 * (w z.1 - w z.2) ^ 2 *
          (jumpTruncatedKernel K ρ t z.1 z.2).toReal)
      (volume : Measure (Space d × Space d)) := by
    change Integrable F (volume : Measure (Space d × Space d))
    rw [space_pair_volume_eq_prod]
    exact hFProd
  have hGammaMoment : Integrable
      (fun x : Space d => f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x)
      (volume : Measure (Space d)) :=
    hFRow.congr (Eventually.of_forall hFRowEq)
  have hLower := truncated_weighted_energy_lower_bound
    hK ρ t f w hEnergy hWeight
  have hFormBound :
      -2 * energyForm (jumpTruncatedKernel K ρ) t f (fun x => w x ^ 2 * f x) ≤
        ∫ x : Space d, f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x := by
    calc
      _ ≤ (-2) * (-(1 / 2 : ℝ) *
          ∫ x : Space d, f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x) :=
        mul_le_mul_of_nonpos_left hLower (by norm_num)
      _ = _ := by ring
  have hIntegralBound :
      (∫ x : Space d, f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x) ≤
        c * ∫ x : Space d, f x ^ 2 * m x := by
    calc
      _ ≤ ∫ x : Space d, c * (f x ^ 2 * m x) :=
        integral_mono hGammaMoment (hfmSqInt.const_mul c) (fun x => by
          calc
            f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x ≤
                f x ^ 2 *
                  (truncatedExponentialWeightConstant d s upper *
                    ((κ ^ 2 * Real.exp (2 * κ * ρ) * ρ ^ (2 - 2 * s)) * w x ^ 2)) :=
              mul_le_mul_of_nonneg_left (hGamma x).2 (sq_nonneg (f x))
            _ = c * (f x ^ 2 * m x) := by dsimp [c, m, w]; ring)
      _ = c * ∫ x : Space d, f x ^ 2 * m x := by rw [integral_const_mul]
  calc
    _ ≤ ∫ x : Space d, f x ^ 2 * truncatedExponentialWeightGamma K ρ t κ φ x :=
      hFormBound
    _ ≤ c * ∫ x : Space d, f x ^ 2 * m x := hIntegralBound

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
