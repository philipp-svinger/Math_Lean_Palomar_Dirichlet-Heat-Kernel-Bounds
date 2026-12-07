/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SuperlevelInitialNorm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform initial smallness with the radius-gap loss explicit in the height. -/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem exists_uniform_gap_iteration_scale (C epsilon theta : ℝ)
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

private theorem uniformGap_scaled_level_mass {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (u : SpaceTime d → ℝ) (hu : MemLp u 2 (volume.restrict (I ×ˢ D)))
    {N B k : ℝ} (hN : 0 < N) (hk : 0 ≤ k) :
    let μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
    let A := (eLpNorm u 2 μ).toReal
    A ^ 2 / N ^ 2 ≤ B →
    (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
      (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) ≤
        ENNReal.ofReal B := by
  intro μ A hratioReal
  have hnormSq : A ^ 2 = ∫ z, u z ^ 2 ∂μ := by
    have hIu : 0 ≤ ∫ z, u z ^ 2 ∂μ :=
      integral_nonneg (fun z => sq_nonneg (u z))
    have hformula := hu.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    norm_num at hformula
    dsimp [A]
    rw [hformula, ENNReal.toReal_ofReal]
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hIu]
      norm_num
    · exact Real.rpow_nonneg hIu _
  have huSqIntegrable : Integrable (fun z => u z ^ 2) μ := hu.integrable_sq
  have huSqNonneg : 0 ≤ᵐ[μ] (fun z => u z ^ 2) :=
    ae_of_all _ (fun z => sq_nonneg (u z))
  have huSqLintegral :
      ENNReal.ofReal (∫ z, u z ^ 2 ∂μ) =
        ∫⁻ z, ENNReal.ofReal (u z ^ 2) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal huSqIntegrable huSqNonneg
  have hmassL2 :
      (∫⁻ z in I ×ˢ D, ENNReal.ofReal (u z ^ 2)) = ENNReal.ofReal (A ^ 2) := by
    calc
      _ = ENNReal.ofReal (∫ z, u z ^ 2 ∂μ) := by simpa [μ] using huSqLintegral.symm
      _ = ENNReal.ofReal (A ^ 2) := by rw [← hnormSq]
  have hmassN :
      (∫⁻ z in I ×ˢ D,
        ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) ≤ ENNReal.ofReal (A ^ 2) := by
    calc
      _ ≤ ∫⁻ z in I ×ˢ D, ENNReal.ofReal (u z ^ 2) := by
        apply lintegral_mono
        intro z
        have hp0 : 0 ≤ levelPositivePart k (u z) := by
          unfold levelPositivePart
          exact le_max_right _ _
        have hpabs := levelPositivePart_abs_le_abs k (u z) hk
        have hple : levelPositivePart k (u z) ≤ |u z| := by
          simpa [abs_of_nonneg hp0] using hpabs
        have hsqAbs : (levelPositivePart k (u z)) ^ 2 ≤ |u z| ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (u z)]) hple
        have hsq : (levelPositivePart k (u z)) ^ 2 ≤ (u z) ^ 2 := by
          simpa only [sq_abs] using hsqAbs
        exact ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal (A ^ 2) := hmassL2
  have hratioEq :
      (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * ENNReal.ofReal (A ^ 2) =
        ENNReal.ofReal (A ^ 2 / N ^ 2) := by
    rw [← ENNReal.ofReal_pow hN.le 2, ← ENNReal.div_eq_inv_mul,
      ENNReal.ofReal_div_of_pos (sq_pos_of_pos hN)]
  have hscaledN :
      (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
          (∫⁻ z in I ×ˢ D,
            ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) ≤
        ENNReal.ofReal B := by
    calc
      _ ≤ (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * ENNReal.ofReal (A ^ 2) :=
        mul_le_mul_right hmassN _
      _ = ENNReal.ofReal (A ^ 2 / N ^ 2) := hratioEq
      _ ≤ ENNReal.ofReal B :=
        ENNReal.ofReal_le_ofReal hratioReal
  exact hscaledN

private theorem uniformGap_indicator_norm {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    {P Q m : ℝ≥0∞} (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P) (hmTop : m < ∞)
    (hQm : Q ≤ m) (hPm : P ≤ m)
    (hQexp : 0 ≤ 1 / Q.toReal - 1 / m.toReal) (hPexp : 0 ≤ 1 / P.toReal - 1 / m.toReal)
    (hPexpLe : 1 / P.toReal - 1 / m.toReal ≤ 1)
    (hIvol : volume I ≤ 1) (hDvol : volume D ≤ volume (Metric.ball (0 : Space d) 1))
    (u : SpaceTime d → ℝ) (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)))
    {M g nu N : ℝ} (hMpos : 0 < M) (hg : 0 < g) (hN : 0 < N)
    (hscaledZero : (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
        (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart 0 (u z) ^ 2)) ≤
      ENNReal.ofReal (M ^ (-(2 : ℝ)) * g ^ (2 * nu))) :
    let W : ℝ≥0∞ := volume (Metric.ball (0 : Space d) 1)
    let V : ℝ≥0∞ := max 1 W
    let C := V.toReal
    mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) ≤
      ENNReal.ofReal (C * ((M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (1 / m.toReal))) := by
  intro W V C
  have hWtop : W < ∞ := measure_ball_lt_top
  have hVtop : V < ∞ := max_lt ENNReal.one_lt_top hWtop
  have hVeq : V = ENNReal.ofReal C := (ENNReal.ofReal_toReal hVtop.ne).symm
  have hCnonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hItop : volume I < ∞ := lt_of_le_of_lt hIvol ENNReal.one_lt_top
  have hDtop : volume D < ∞ := lt_of_le_of_lt hDvol hWtop
  let Cvol : ℝ≥0∞ :=
    volume D ^ (1 / P.toReal - 1 / m.toReal) *
      volume I ^ (1 / Q.toReal - 1 / m.toReal)
  have hCvolLe : Cvol ≤ V := by
    have hDpow : volume D ^ (1 / P.toReal - 1 / m.toReal) ≤
        W ^ (1 / P.toReal - 1 / m.toReal) :=
      ENNReal.rpow_le_rpow hDvol hPexp
    have hIpow : volume I ^ (1 / Q.toReal - 1 / m.toReal) ≤ 1 :=
      ENNReal.rpow_le_one (le_trans hIvol (by norm_num)) hQexp
    have hWpow : W ^ (1 / P.toReal - 1 / m.toReal) ≤ V := by
      calc
        _ ≤ V ^ (1 / P.toReal - 1 / m.toReal) :=
          ENNReal.rpow_le_rpow (le_max_right (1 : ℝ≥0∞) W) hPexp
        _ ≤ V := by
          simpa only [ENNReal.rpow_one] using
            ENNReal.rpow_le_rpow_of_exponent_le (le_max_left (1 : ℝ≥0∞) W) hPexpLe
    dsimp [Cvol]
    calc
      _ = volume I ^ (1 / Q.toReal - 1 / m.toReal) *
          volume D ^ (1 / P.toReal - 1 / m.toReal) := mul_comm _ _
      _ ≤ volume I ^ (1 / Q.toReal - 1 / m.toReal) *
          W ^ (1 / P.toReal - 1 / m.toReal) := mul_le_mul_right hDpow _
      _ = W ^ (1 / P.toReal - 1 / m.toReal) *
          volume I ^ (1 / Q.toReal - 1 / m.toReal) := mul_comm _ _
      _ ≤ W ^ (1 / P.toReal - 1 / m.toReal) * 1 := mul_le_mul_right hIpow _
      _ = W ^ (1 / P.toReal - 1 / m.toReal) := mul_one _
      _ ≤ V := hWpow
  let Cpower : ℝ≥0∞ :=
    (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
      (∫⁻ z in I ×ˢ D,
        ENNReal.ofReal (levelPositivePart 0 (u z) ^ 2))
  have hCpower : Cpower ≤ ENNReal.ofReal
      (M ^ (-(2 : ℝ)) * g ^ (2 * nu)) := hscaledZero
  have hCpowerRpow : Cpower ^ (1 / m.toReal) ≤
      (ENNReal.ofReal (M ^ (-(2 : ℝ)) * g ^ (2 * nu))) ^ (1 / m.toReal) :=
    ENNReal.rpow_le_rpow hCpower (div_nonneg zero_le_one ENNReal.toReal_nonneg)
  have hpositiveScale : 0 < M ^ (-(2 : ℝ)) * g ^ (2 * nu) :=
    mul_pos (Real.rpow_pos_of_pos hMpos _) (Real.rpow_pos_of_pos hg _)
  have hnormBound :
      mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0) ≤
        ENNReal.ofReal (C *
          ((M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (1 / m.toReal))) := by
    have hsuper := mixedLpNorm_superlevel_indicator_le_level_mass
      Q P m hQ1 hP1 hmTop hQm hPm I D hItop hDtop u 0 N (by linarith) hu
    calc
      _ ≤ Cvol * Cpower ^ (1 / m.toReal) := by
        simpa [Cvol, Cpower, sub_zero] using hsuper
      _ ≤ V * Cpower ^ (1 / m.toReal) := by
        calc
          _ = Cpower ^ (1 / m.toReal) * Cvol := mul_comm _ _
          _ ≤ Cpower ^ (1 / m.toReal) * V := mul_le_mul_right hCvolLe _
          _ = V * Cpower ^ (1 / m.toReal) := mul_comm _ _
      _ ≤ V * (ENNReal.ofReal (M ^ (-(2 : ℝ)) * g ^ (2 * nu))) ^
          (1 / m.toReal) := mul_le_mul_right hCpowerRpow _
      _ = ENNReal.ofReal (C *
          ((M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (1 / m.toReal))) := by
        rw [hVeq, ENNReal.ofReal_rpow_of_pos hpositiveScale,
          ← ENNReal.ofReal_mul hCnonneg]
  exact hnormBound

private theorem uniformGap_indicator_small {m : ℝ≥0∞}
    {C M g nu alpha epsilon : ℝ} {norm : ℝ≥0∞}
    (hCnonneg : 0 ≤ C) (hMpos : 0 < M) (hg : 0 < g) (hg1 : g ≤ 1)
    (hepsilon : 0 < epsilon) (hmRealPos : 0 < m.toReal) :
    let theta := 4 / m.toReal
    let B := C * ((M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (1 / m.toReal))
    alpha ≤ theta * nu → C ^ 2 * M ^ (-theta) < epsilon →
    norm ≤ ENNReal.ofReal B → norm ^ (2 : ℕ) ≤ ENNReal.ofReal (epsilon * g ^ alpha) := by
  intro theta B hthetaNu hCMsmall hnormBound
  have hpositiveScale : 0 < M ^ (-(2 : ℝ)) * g ^ (2 * nu) :=
    mul_pos (Real.rpow_pos_of_pos hMpos _) (Real.rpow_pos_of_pos hg _)
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hthetaNuEq : (-(2 : ℝ)) * (2 / m.toReal) = -theta := by
    dsimp [theta]
    field_simp [hmRealPos.ne']
    ring
  have hthetaNuExp : (2 * nu) * (2 / m.toReal) = theta * nu := by
    dsimp [theta]
    ring
  have hpowerCombo :
      (M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (2 / m.toReal) =
        M ^ (-theta) * g ^ (theta * nu) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hMpos.le _) (Real.rpow_nonneg hg.le _)]
    rw [← Real.rpow_mul hMpos.le, ← Real.rpow_mul hg.le]
    rw [hthetaNuEq, hthetaNuExp]
  have hpowerSquare :
      ((M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (1 / m.toReal)) ^ 2 =
        M ^ (-theta) * g ^ (theta * nu) := by
    calc
      _ = ((M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (1 / m.toReal)) ^ (2 : ℝ) := by
        simp only [Real.rpow_two]
      _ = (M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ ((1 / m.toReal) * 2) := by
        rw [← Real.rpow_mul hpositiveScale.le]
      _ = (M ^ (-(2 : ℝ)) * g ^ (2 * nu)) ^ (2 / m.toReal) := by
        congr 1
        ring
      _ = M ^ (-theta) * g ^ (theta * nu) := hpowerCombo
  have hpowZ : g ^ (theta * nu) ≤ g ^ alpha :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 hthetaNu
  have hrealSmall : B ^ 2 ≤ epsilon * g ^ alpha := by
    dsimp [B]
    rw [mul_pow, hpowerSquare]
    calc
      C ^ 2 * (M ^ (-theta) * g ^ (theta * nu)) =
          (C ^ 2 * M ^ (-theta)) * g ^ (theta * nu) := by ring
      _ ≤ epsilon * g ^ (theta * nu) :=
        mul_le_mul_of_nonneg_right hCMsmall.le (Real.rpow_nonneg hg.le _)
      _ ≤ epsilon * g ^ alpha :=
        mul_le_mul_of_nonneg_left hpowZ hepsilon.le
  have hfinalSmall :
      (norm) ^
          (2 : ℕ) ≤ ENNReal.ofReal (epsilon * g ^ alpha) := by
    calc
      _ = norm *
          norm := by
            simp [pow_two]
      _ ≤ norm *
          ENNReal.ofReal B := mul_le_mul_right hnormBound _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal B := by
        calc
          _ = ENNReal.ofReal B *
              norm :=
            mul_comm _ _
          _ ≤ ENNReal.ofReal B * ENNReal.ofReal B := mul_le_mul_right hnormBound _
      _ = ENNReal.ofReal (B ^ 2) := by
        simpa only [pow_two] using (ENNReal.ofReal_pow hBnonneg 2).symm
      _ ≤ ENNReal.ofReal (epsilon * g ^ alpha) :=
        ENNReal.ofReal_le_ofReal hrealSmall
  exact hfinalSmall

/-- A single height scale works uniformly over cylinders with bounded time and
spatial volumes. The radius-gap loss is the explicit factor
`g ^ (-(alpha * (m.toReal + 1)))`; no smallness is assumed of the actual data. -/
theorem exists_uniform_gap_initial_iteration_height {d : ℕ}
    (Q P m : ℝ≥0∞)
    (hQ1 : 1 ≤ Q) (hP1 : 1 ≤ P)
    (hmTop : m < ∞) (hQm : Q ≤ m) (hPm : P ≤ m)
    (epsilon alpha : ℝ) (hepsilon : 0 < epsilon) (halpha : 0 < alpha) :
    let nu : ℝ := alpha * (m.toReal + 1)
    ∃ M : ℝ, 1 < M ∧
      ∀ (I : Set ℝ) (D : Set (Space d)),
        volume I ≤ 1 →
        volume D ≤ volume (Metric.ball (0 : Space d) 1) →
        ∀ g : ℝ, 0 < g → g ≤ 1 →
        ∀ (u : SpaceTime d → ℝ),
          MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) →
          ∀ H : ℝ, 0 ≤ H →
            0 < (eLpNorm u 2
              ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal + H →
            let A : ℝ := (eLpNorm u 2
              ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))).toReal
            let N : ℝ := M * g ^ (-nu) * (A + H)
            0 < N ∧ H ≤ N ∧
              (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
                (∫⁻ z in I ×ˢ D,
                  ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) ≤
                    ENNReal.ofReal (epsilon * g ^ alpha) ∧
              (mixedLpNorm Q P I D
                (fun z => if N < u z then (1 : ℝ) else 0)) ^ (2 : ℕ) ≤
                  ENNReal.ofReal (epsilon * g ^ alpha) := by
  let nu : ℝ := alpha * (m.toReal + 1)
  change ∃ M : ℝ, 1 < M ∧ _
  have hmOne : 1 ≤ m := hQ1.trans hQm
  have hmNeTop : m ≠ ∞ := ne_of_lt hmTop
  have hmNeZero : m ≠ 0 := ne_of_gt (zero_lt_one.trans_le hmOne)
  have hmRealOne : 1 ≤ m.toReal := ENNReal.toReal_mono hmNeTop hmOne
  have hmRealPos : 0 < m.toReal := lt_of_lt_of_le (by norm_num) hmRealOne
  have hnuPos : 0 < nu := by
    dsimp [nu]
    exact mul_pos halpha (by linarith)
  have htheta : 0 < 4 / m.toReal := div_pos (by norm_num) hmRealPos
  let theta : ℝ := 4 / m.toReal
  let W : ℝ≥0∞ := volume (Metric.ball (0 : Space d) 1)
  let V : ℝ≥0∞ := max 1 W
  let C : ℝ := V.toReal
  have hCnonneg : 0 ≤ C := ENNReal.toReal_nonneg
  have hQneTop : Q ≠ ∞ := ne_of_lt (lt_of_le_of_lt hQm hmTop)
  have hPneTop : P ≠ ∞ := ne_of_lt (lt_of_le_of_lt hPm hmTop)
  have hQrealOne : 1 ≤ Q.toReal := ENNReal.toReal_mono hQneTop hQ1
  have hPrealOne : 1 ≤ P.toReal := ENNReal.toReal_mono hPneTop hP1
  have hQrealLe : Q.toReal ≤ m.toReal := ENNReal.toReal_mono hmNeTop hQm
  have hPrealLe : P.toReal ≤ m.toReal := ENNReal.toReal_mono hmNeTop hPm
  have hQexp : 0 ≤ 1 / Q.toReal - 1 / m.toReal := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < Q.toReal) hQrealLe
    linarith
  have hPexp : 0 ≤ 1 / P.toReal - 1 / m.toReal := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < P.toReal) hPrealLe
    linarith
  have hPexpLe : 1 / P.toReal - 1 / m.toReal ≤ 1 := by
    have hrecip : 1 / P.toReal ≤ 1 := by
      have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hPrealOne
      simpa using h
    have hminv : 0 ≤ 1 / m.toReal := (one_div_pos.mpr hmRealPos).le
    linarith only [hrecip, hminv]
  have hnuTwice : alpha ≤ 2 * nu := by
    dsimp [nu]
    nlinarith [halpha, hmRealOne]
  have hthetaNu : alpha ≤ theta * nu := by
    dsimp [theta, nu]
    field_simp
    nlinarith [halpha, hmRealOne]
  obtain ⟨M, hM, hMsmall, hCMsmall⟩ :=
    exists_uniform_gap_iteration_scale C epsilon theta hepsilon htheta
  have hMpos : 0 < M := zero_lt_one.trans hM
  refine ⟨M, hM, ?_⟩
  intro I D hIvol hDvol g hg hg1 u hu H hH hdata
  let μ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let A : ℝ := (eLpNorm u 2 μ).toReal
  let scale : ℝ := M * g ^ (-nu)
  let N : ℝ := scale * (A + H)
  change 0 < N ∧ H ≤ N ∧
    (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
      (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) ≤
        ENNReal.ofReal (epsilon * g ^ alpha) ∧
    (mixedLpNorm Q P I D (fun z => if N < u z then (1 : ℝ) else 0)) ^ (2 : ℕ) ≤
      ENNReal.ofReal (epsilon * g ^ alpha)
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hsum : 0 < A + H := by simpa [A, μ] using hdata
  have hginvOne : 1 ≤ g ^ (-nu) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (neg_nonpos.mpr hnuPos.le)
  have hscalePos : 0 < scale := by
    dsimp [scale]
    exact mul_pos hMpos (Real.rpow_pos_of_pos hg _)
  have hscaleOne : 1 ≤ scale := by
    dsimp [scale]
    calc
      1 ≤ M := hM.le
      _ = M * 1 := (mul_one M).symm
      _ ≤ M * g ^ (-nu) := mul_le_mul_of_nonneg_left hginvOne hMpos.le
  have hN : 0 < N := by
    dsimp [N]
    exact mul_pos hscalePos hsum
  have hAplus : A ≤ A + H := by linarith
  have hAcoef : scale * A ≤ N := by
    calc
      scale * A ≤ scale * (A + H) := mul_le_mul_of_nonneg_left hAplus hscalePos.le
      _ = N := rfl
  have hHle : H ≤ N := by
    calc
      H ≤ A + H := by linarith
      _ ≤ scale * (A + H) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hscaleOne hsum.le
      _ = N := rfl
  have hscaleInv : scale⁻¹ = M⁻¹ * g ^ nu := by
    dsimp [scale]
    have hgneg : g ^ (-nu) = (g ^ nu)⁻¹ := by
      rw [Real.rpow_neg hg.le]
    rw [mul_inv_rev, hgneg, inv_inv, mul_comm]
  have hAdiv : A / N ≤ M⁻¹ * g ^ nu := by
    calc
      A / N ≤ 1 / scale := (div_le_div_iff₀ hN hscalePos).2 (by
        simpa [mul_comm] using hAcoef)
      _ = M⁻¹ * g ^ nu := by simpa [one_div] using hscaleInv
  have hratioSq : (A / N) ^ 2 ≤ (M⁻¹ * g ^ nu) ^ 2 :=
    sq_le_sq' (by
      have hleft : 0 ≤ A / N := div_nonneg hA hN.le
      have hright : 0 ≤ M⁻¹ * g ^ nu := by positivity
      linarith) hAdiv
  have hMneg : M ^ (-(2 : ℝ)) = (M⁻¹) ^ 2 := by
    simp only [Real.rpow_neg hMpos.le, Real.rpow_two, inv_pow]
  have hscaleSq : (M⁻¹ * g ^ nu) ^ 2 =
      M ^ (-(2 : ℝ)) * g ^ (2 * nu) := by
    calc
      _ = (M⁻¹) ^ 2 * (g ^ nu) ^ 2 := by rw [mul_pow]
      _ = M ^ (-(2 : ℝ)) * (g ^ nu) ^ 2 := by
        rw [← hMneg]
      _ = M ^ (-(2 : ℝ)) * g ^ (2 * nu) := by
        congr 1
        rw [← Real.rpow_two, ← Real.rpow_mul hg.le]
        congr 1
        ring
  have hratioReal : A ^ 2 / N ^ 2 ≤
      M ^ (-(2 : ℝ)) * g ^ (2 * nu) := by
    have hdivSq : A ^ 2 / N ^ 2 = (A / N) ^ 2 := by
      field_simp [ne_of_gt hN]
    calc
      A ^ 2 / N ^ 2 = (A / N) ^ 2 := hdivSq
      _ ≤ (M⁻¹ * g ^ nu) ^ 2 := hratioSq
      _ = M ^ (-(2 : ℝ)) * g ^ (2 * nu) := hscaleSq
  have hscaledN := uniformGap_scaled_level_mass u hu hN hN.le hratioReal
  have hscaledZero := uniformGap_scaled_level_mass u hu hN (le_refl (0 : ℝ)) hratioReal
  have hpowY : g ^ (2 * nu) ≤ g ^ alpha :=
    Real.rpow_le_rpow_of_exponent_ge hg hg1 hnuTwice
  have hYreal : M ^ (-(2 : ℝ)) * g ^ (2 * nu) ≤ epsilon * g ^ alpha := by
    calc
      _ ≤ M ^ (-(2 : ℝ)) * g ^ alpha :=
        mul_le_mul_of_nonneg_left hpowY (Real.rpow_nonneg hMpos.le _)
      _ ≤ epsilon * g ^ alpha :=
        mul_le_mul_of_nonneg_right hMsmall.le (Real.rpow_nonneg hg.le _)
  have hfirstSmall :
      (ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
          (∫⁻ z in I ×ˢ D,
            ENNReal.ofReal (levelPositivePart N (u z) ^ 2)) ≤
        ENNReal.ofReal (epsilon * g ^ alpha) :=
    hscaledN.trans (ENNReal.ofReal_le_ofReal hYreal)
  have hnormBound := uniformGap_indicator_norm hQ1 hP1 hmTop hQm hPm
    hQexp hPexp hPexpLe hIvol hDvol u hu.aestronglyMeasurable hMpos hg hN hscaledZero
  have hfinalSmall := uniformGap_indicator_small (m := m) hCnonneg hMpos hg hg1 hepsilon hmRealPos
    hthetaNu hCMsmall hnormBound
  exact ⟨hN, hHle, hfirstSmall, hfinalSmall⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
