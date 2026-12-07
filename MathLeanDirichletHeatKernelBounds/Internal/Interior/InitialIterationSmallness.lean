/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SuperlevelInitialNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Interior.SliceMassNorms
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform initial smallness of the actual level mass and mixed superlevel
indicator from the original cylinder L² norm and a supplied height datum. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem exists_initial_iteration_scale (C epsilon theta : ℝ)
    (hepsilon : 0 < epsilon) (htheta : 0 < theta) :
    ∃ M : ℝ, 1 < M ∧ M ^ (-(2 : ℝ)) < epsilon ∧
      C ^ 2 * M ^ (-theta) < epsilon := by
  have hdecay2 : Tendsto (fun x : ℝ => x ^ (-(2 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num : 0 < (2 : ℝ))
  have hdecayTheta : Tendsto (fun x : ℝ => C ^ 2 * x ^ (-theta)) atTop
      (nhds 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_rpow_neg_atTop htheta)
  have hsmall2 : ∀ᶠ x : ℝ in atTop, x ^ (-(2 : ℝ)) < epsilon :=
    hdecay2.eventually (Iio_mem_nhds hepsilon)
  have hsmallTheta : ∀ᶠ x : ℝ in atTop, C ^ 2 * x ^ (-theta) < epsilon :=
    hdecayTheta.eventually (Iio_mem_nhds hepsilon)
  obtain ⟨M, hM, hrest⟩ :=
    ((eventually_gt_atTop (1 : ℝ)).and (hsmall2.and hsmallTheta)).exists
  obtain ⟨hsmall2M, hsmallThetaM⟩ := hrest
  exact ⟨M, hM, hsmall2M, hsmallThetaM⟩

private theorem initial_iteration_scaled_level_mass_le
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ} (hu : MemLp u 2 μ)
    {N : ℝ} (hN : 0 < N) {k : ℝ} (hk : 0 ≤ k) :
    (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * (∫⁻ z, ENNReal.ofReal (levelPositivePart k (u z) ^ 2) ∂μ)
      ≤ ENNReal.ofReal ((eLpNorm u 2 μ).toReal ^ 2 / N ^ 2) := by
  have hnorm := (squared_eLpNorm_two_eq_ofReal_integral_sq hu).trans
    (ofReal_integral_eq_lintegral_ofReal hu.integrable_sq (ae_of_all _ fun z => sq_nonneg (u z)))
  have hmass : (∫⁻ z, ENNReal.ofReal (levelPositivePart k (u z) ^ 2) ∂μ) ≤ eLpNorm u 2 μ ^ 2 := by
    rw [hnorm]
    apply lintegral_mono
    intro z
    have hpart : 0 ≤ levelPositivePart k (u z) := le_max_right _ _
    have habs := levelPositivePart_abs_le_abs k (u z) hk
    rw [abs_of_nonneg hpart] at habs
    exact ENNReal.ofReal_le_ofReal (by
      simpa only [sq_abs] using pow_le_pow_left₀ hpart habs 2)
  refine (mul_le_mul_right hmass _).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (sq_pos_of_pos hN), ENNReal.div_eq_inv_mul,
    ENNReal.ofReal_pow hN.le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hu.eLpNorm_ne_top]

/-- A single height factor, chosen from the exponents, finite cylinder volumes,
and tolerance alone, makes both actual initial quantities small. The zero-data
case is left to the separate almost-everywhere zero argument. -/
theorem exists_uniform_initial_iteration_height {d : ℕ}
    (Q P m : ℝ≥0∞)
    (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P)
    (hmTop : m < ∞) (hQm : Q ≤ m) (hPm : P ≤ m)
    (I : Set ℝ) (D : Set (Space d))
    (hI : volume I < ∞) (hD : volume D < ∞)
    (epsilon : ℝ) (hepsilon : 0 < epsilon) :
    ∃ M : ℝ, 1 < M ∧
      ∀ (u : SpaceTime d → ℝ)
        (_hu : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
        (H : ℝ) (_hH : 0 ≤ H),
        0 < (eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal + H →
        let A : ℝ :=
          (eLpNorm u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal
        let N : ℝ := M * (A + H)
        0 < N ∧ H ≤ N ∧
        (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
            (∫⁻ z in I ×ˢ D,
              ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) ≤ ENNReal.ofReal epsilon ∧
        (mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0)) ^ (2 : ℕ) ≤
          ENNReal.ofReal epsilon := by
  have hmOne : 1 ≤ m := hQ1.trans hQm
  have hmZero : m ≠ 0 := ne_of_gt (zero_lt_one.trans_le hmOne)
  have hmNeTop : m ≠ ∞ := ne_top_of_lt hmTop
  have hmRealPos : 0 < m.toReal := ENNReal.toReal_pos hmZero hmNeTop
  have hQZero : Q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hQ1)
  have hPZero : P ≠ 0 := ne_of_gt (zero_lt_one.trans_le hP1)
  have hQNeTop : Q ≠ ∞ := ne_top_of_le_ne_top hmNeTop hQm
  have hPNeTop : P ≠ ∞ := ne_top_of_le_ne_top hmNeTop hPm
  have hQRealPos : 0 < Q.toReal := ENNReal.toReal_pos hQZero hQNeTop
  have hPRealPos : 0 < P.toReal := ENNReal.toReal_pos hPZero hPNeTop
  have hQRealLe : Q.toReal ≤ m.toReal := ENNReal.toReal_mono hmNeTop hQm
  have hPRealLe : P.toReal ≤ m.toReal := ENNReal.toReal_mono hmNeTop hPm
  have hQExponent : 0 ≤ 1 / Q.toReal - 1 / m.toReal := by
    have h := one_div_le_one_div_of_le hQRealPos hQRealLe
    linarith
  have hPExponent : 0 ≤ 1 / P.toReal - 1 / m.toReal := by
    have h := one_div_le_one_div_of_le hPRealPos hPRealLe
    linarith
  let Cvol : ℝ≥0∞ :=
    volume D ^ (1 / P.toReal - 1 / m.toReal) *
      volume I ^ (1 / Q.toReal - 1 / m.toReal)
  have hDpower : volume D ^ (1 / P.toReal - 1 / m.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hPExponent hD.ne
  have hIpow : volume I ^ (1 / Q.toReal - 1 / m.toReal) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hQExponent hI.ne
  have hCvol : Cvol < ∞ := by
    dsimp [Cvol]
    exact ENNReal.mul_lt_top hDpower hIpow
  let C : ℝ := Cvol.toReal
  have hCnonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hCvolEq : Cvol = ENNReal.ofReal C :=
    (ENNReal.ofReal_toReal hCvol.ne).symm
  let theta : ℝ := 4 / m.toReal
  have htheta : 0 < theta := by
    dsimp [theta]
    exact div_pos (by norm_num) hmRealPos
  obtain ⟨M, hM, hMsmall, hCMsmall⟩ :=
    exists_initial_iteration_scale C epsilon theta hepsilon htheta
  have hMpos : 0 < M := zero_lt_one.trans hM
  refine ⟨M, hM, ?_⟩
  intro u hu H hH hdata
  let μ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let A : ℝ := (eLpNorm u 2 μ).toReal
  let N : ℝ := M * (A + H)
  change 0 < N ∧ H ≤ N ∧
    (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
        (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) ≤
          ENNReal.ofReal epsilon ∧
    (mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0)) ^ (2 : ℕ) ≤
      ENNReal.ofReal epsilon
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hsum : 0 < A + H := by
    simpa [A, μ] using hdata
  have hN : 0 < N := by
    dsimp [N]
    exact mul_pos hMpos hsum
  have hAplus : A ≤ A + H := by linarith
  have hMA : M * A ≤ N := by
    calc
      M * A ≤ M * (A + H) := mul_le_mul_of_nonneg_left hAplus hMpos.le
      _ = N := rfl
  have hHle : H ≤ N := by
    calc
      H ≤ A + H := by linarith
      _ ≤ M * (A + H) := by
        have h := mul_le_mul_of_nonneg_right hM.le hsum.le
        simpa using h
      _ = N := rfl
  have hAdiv : A / N ≤ 1 / M :=
    (div_le_div_iff₀ hN hMpos).2 (by simpa [mul_comm] using hMA)
  have hratio : A ^ 2 / N ^ 2 ≤ M ^ (-(2 : ℝ)) := by
    rw [← div_pow, Real.rpow_neg hMpos.le, Real.rpow_two, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (div_nonneg hA hN.le) hAdiv 2
  have hscaled (k : ℝ) (hk : 0 ≤ k) :
      (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
        (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) ≤
        ENNReal.ofReal (M ^ (-(2 : ℝ))) :=
    (initial_iteration_scaled_level_mass_le hu hN hk).trans (ENNReal.ofReal_le_ofReal hratio)
  have hfirstSmall := (hscaled N hN.le).trans (ENNReal.ofReal_le_ofReal hMsmall.le)
  have hscaledBase := hscaled 0 le_rfl
  have hsuper := mixedLpNorm_superlevel_indicator_le_level_mass
    Q P m hQ1 hP1 hmTop hQm hPm I D hI hD u 0 N (by linarith) hu.aestronglyMeasurable
  have hnormBound :
      mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) ≤
        ENNReal.ofReal (C * ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal))) := by
    let massFactor : ℝ≥0∞ :=
      (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
        (∫⁻ z in I ×ˢ D,
          ENNReal.ofReal (levelPositivePart 0 (u z) ^ 2))
    have hmassPower : massFactor ^ (1 / m.toReal) ≤
        ENNReal.ofReal (M ^ (-(2 : ℝ))) ^ (1 / m.toReal) :=
      ENNReal.rpow_le_rpow hscaledBase (div_nonneg zero_le_one ENNReal.toReal_nonneg)
    have hMnegative : 0 < M ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hMpos _
    calc
      mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) ≤
          Cvol * massFactor ^ (1 / m.toReal) := by
        simpa [Cvol, massFactor, sub_zero] using hsuper
      _ ≤ Cvol * (ENNReal.ofReal (M ^ (-(2 : ℝ))) ^ (1 / m.toReal)) :=
        mul_le_mul_right hmassPower Cvol
      _ = Cvol * ENNReal.ofReal ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal)) := by
        rw [ENNReal.ofReal_rpow_of_pos hMnegative]
      _ = ENNReal.ofReal (C * ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal))) := by
        rw [hCvolEq, ← ENNReal.ofReal_mul hCnonneg]
  have hpowerSquare :
      ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal)) ^ 2 = M ^ (-theta) := by
    calc
      _ = ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal)) ^ (2 : ℝ) := by
        simp only [Real.rpow_two]
      _ = (M ^ (-(2 : ℝ))) ^ ((1 / m.toReal) * 2) := by
        rw [← Real.rpow_mul (Real.rpow_nonneg hMpos.le _)]
      _ = M ^ ((-(2 : ℝ)) * ((1 / m.toReal) * 2)) := by
        rw [← Real.rpow_mul hMpos.le]
      _ = M ^ (-theta) := by
        congr 1
        dsimp [theta]
        ring
  have hrealSquare :
      (C * ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal))) ^ 2 = C ^ 2 * M ^ (-theta) := by
    rw [mul_pow, hpowerSquare]
  have hrealSmall :
      (C * ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal))) ^ 2 ≤ epsilon := by
    rw [hrealSquare]
    exact hCMsmall.le
  have hfinalSmall :
      (mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0)) ^ (2 : ℕ) ≤
        ENNReal.ofReal epsilon := by
    let B : ℝ := C * ((M ^ (-(2 : ℝ))) ^ (1 / m.toReal))
    have hBnonneg : 0 ≤ B := by
      dsimp [B]
      positivity
    calc
      _ = mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) *
          mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) := by
            simp [pow_two]
      _ ≤ mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) *
          ENNReal.ofReal B := mul_le_mul_right hnormBound _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal B := by
        calc
          _ = ENNReal.ofReal B *
              mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) :=
            mul_comm _ _
          _ ≤ ENNReal.ofReal B * ENNReal.ofReal B :=
            mul_le_mul_right hnormBound _
      _ = ENNReal.ofReal (B ^ 2) := by
        simpa only [pow_two] using (ENNReal.ofReal_pow hBnonneg 2).symm
      _ ≤ ENNReal.ofReal epsilon := ENNReal.ofReal_le_ofReal hrealSmall
  exact ⟨hN, hHle, hfirstSmall, hfinalSmall⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
