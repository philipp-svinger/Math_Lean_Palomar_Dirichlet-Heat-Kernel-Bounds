/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailSplit
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local height and shifted-tail data for the interior Hölder estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem ae_ball_mass_le_of_ae_height
    {d : ℕ} {s : ℝ} (u : SpaceTime d → ℝ) (A : ℝ)
    (hheight : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
        Metric.ball (0 : Space d) (3 / 4)), |u z| ≤ A) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict
        (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0),
      (∫⁻ y in Metric.ball (0 : Space d) (3 / 4),
        ENNReal.ofReal |u (t, y)|) ≤
        ENNReal.ofReal A * volume (Metric.ball (0 : Space d) (3 / 4)) := by
  let I : Set ℝ := Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0
  let B : Set (Space d) := Metric.ball (0 : Space d) (3 / 4)
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hprod :
      ∀ᵐ z ∂((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict B), |u z| ≤ A := by
    rw [← spacetime_restrict_eq_prod I B]
    exact hheight
  have hslices := Measure.ae_ae_of_ae_prod hprod
  filter_upwards [hslices] with t ht
  calc
    (∫⁻ y in B, ENNReal.ofReal |u (t, y)|) ≤
        ∫⁻ y in B, ENNReal.ofReal A := by
      apply lintegral_mono_ae
      filter_upwards [ht] with y hy
      exact ENNReal.ofReal_le_ofReal hy
    _ = ENNReal.ofReal A * volume B := by
      rw [lintegral_const, Measure.restrict_apply_univ]

private def unitInteriorTailCoefficient {d : ℕ} (s a M : ℝ) : ℝ :=
  (a / 2) ^ (-(d : ℝ)) * M *
      ((volume : Measure (Space d))
        (Metric.ball (0 : Space d) (3 / 4))).toReal +
    (a / 2) ^ (2 * s) *
      (((3 / 4 : ℝ) - 5 / 8) / (3 / 4)) ^ (-((d : ℝ) + 2 * s)) *
      (1 / 2) ^ (-2 * s)

private theorem unitInteriorTailCoefficient_pos
    {d : ℕ} {s a M : ℝ} (ha : 0 < a) (hM : 0 < M) :
    0 < unitInteriorTailCoefficient (d := d) s a M := by
  unfold unitInteriorTailCoefficient
  have hdelta :
      0 < ((3 / 4 : ℝ) - 5 / 8) / (3 / 4) := by norm_num
  have hvol :
      0 ≤ ((volume : Measure (Space d))
        (Metric.ball (0 : Space d) (3 / 4))).toReal := ENNReal.toReal_nonneg
  have har : 0 < a / 2 := by linarith
  positivity

private theorem unitInterior_tail_le_of_ae_height
    {d : ℕ} {s : ℝ} (hs : 0 < s) (a M N T : ℝ)
    (u : SpaceTime d → ℝ)
    (ha : 0 < a) (hM : 0 < M) (hN : 0 ≤ N) (hT : 0 ≤ T) (hTN : T ≤ N)
    (hheight : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
        Metric.ball (0 : Space d) (3 / 4)), |u z| ≤ M * N)
    (htail : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1) 0),
      tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal T) :
    ∀ x : Space d, ‖x‖ ≤ 5 / 8 →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict
          (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0),
        tail s (a / 2) x u t ≤
          ENNReal.ofReal (unitInteriorTailCoefficient (d := d) s a M * N) := by
  let Iunit : Set ℝ := Ioo (-1) 0
  let Iparent : Set ℝ := Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0
  let Bparent : Set (Space d) := Metric.ball (0 : Space d) (3 / 4)
  have hparentPow : (3 / 4 : ℝ) ^ (2 * s) ≤ 1 := by
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hIparent : Iparent ⊆ Iunit := by
    intro t ht
    exact ⟨(neg_le_neg hparentPow).trans_lt ht.1, ht.2⟩
  have htailParent :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict Iparent,
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal T :=
    ae_restrict_of_ae_restrict_of_subset hIparent htail
  have hmass0 := ae_ball_mass_le_of_ae_height u (M * N) hheight
  have hmass :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict Iparent,
        (∫⁻ y in Bparent, ENNReal.ofReal |u (t, y)|) ≤
          ENNReal.ofReal (M * N) * volume Bparent := by
    simpa only [Iparent, Bparent] using hmass0
  have hballFinite : (volume : Measure (Space d)) Bparent < ∞ := by
    exact measure_ball_lt_top
  let V : ℝ := ((volume : Measure (Space d)) Bparent).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hballReal :
      (volume : Measure (Space d)) Bparent = ENNReal.ofReal V := by
    dsimp [V]
    exact (ENNReal.ofReal_toReal hballFinite.ne).symm
  have hMN : 0 ≤ M * N := mul_nonneg hM.le hN
  have hmassBound :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict Iparent,
        (∫⁻ y in Bparent, ENNReal.ofReal |u (t, y)|) ≤
          ENNReal.ofReal (M * N * V) := by
    filter_upwards [hmass] with t ht
    rw [hballReal, ← ENNReal.ofReal_mul hMN] at ht
    exact ht
  let cNear : ℝ := (a / 2) ^ (-(d : ℝ))
  let cFar : ℝ :=
    (a / 2) ^ (2 * s) *
      (((3 / 4 : ℝ) - 5 / 8) / (3 / 4)) ^ (-((d : ℝ) + 2 * s)) *
      (1 / 2) ^ (-2 * s)
  have hdelta : 0 < ((3 / 4 : ℝ) - 5 / 8) / (3 / 4) := by norm_num
  have har : 0 < a / 2 := by linarith
  have hcNear : 0 < cNear := by
    dsimp [cNear]
    exact Real.rpow_pos_of_pos har _
  have hcFar : 0 < cFar := by
    dsimp [cFar]
    positivity
  have hreal :
      cNear * (M * N * V) + cFar * T ≤
        (cNear * M * V + cFar) * N := by
    have hfar := mul_le_mul_of_nonneg_left hTN hcFar.le
    calc
      cNear * (M * N * V) + cFar * T = (cNear * M * V) * N + cFar * T := by ring
      _ ≤ (cNear * M * V) * N + cFar * N := add_le_add le_rfl hfar
      _ = (cNear * M * V + cFar) * N := by ring
  intro x hx
  have hx0 : ‖x - (0 : Space d)‖ ≤ 5 / 8 := by simpa using hx
  filter_upwards [hmassBound, htailParent] with t hmassT htailT
  have hsplit :
      tail s (a / 2) x u t ≤
        ENNReal.ofReal cNear *
            (∫⁻ y in Bparent, ENNReal.ofReal |u (t, y)|) +
          ENNReal.ofReal cFar * tail s (1 / 2) (0 : Space d) u t := by
    simpa only [cNear, cFar] using
      (tail_le_buffered_center_split_add_ball_mass
        s (a / 2) (1 / 2) (5 / 8) (3 / 4) hs
        (by positivity : 0 < a / 2)
        (by norm_num : 0 < (1 / 2 : ℝ))
        (by norm_num : 0 ≤ (5 / 8 : ℝ))
        (by norm_num : 0 < (3 / 4 : ℝ))
        (by norm_num : (5 / 8 : ℝ) < 3 / 4)
        (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
        (0 : Space d) x hx0 u t)
  calc
    tail s (a / 2) x u t ≤
        ENNReal.ofReal cNear *
            (∫⁻ y in Bparent, ENNReal.ofReal |u (t, y)|) +
          ENNReal.ofReal cFar * tail s (1 / 2) (0 : Space d) u t := hsplit
    _ ≤ ENNReal.ofReal cNear * ENNReal.ofReal (M * N * V) +
          ENNReal.ofReal cFar * ENNReal.ofReal T := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hmassT (by simp))
        (mul_le_mul_of_nonneg_left htailT (by simp))
    _ = ENNReal.ofReal (cNear * (M * N * V) + cFar * T) := by
      rw [ENNReal.ofReal_add
          (mul_nonneg hcNear.le (mul_nonneg hMN hV))
          (mul_nonneg hcFar.le hT), ENNReal.ofReal_mul hcNear.le, ENNReal.ofReal_mul hcFar.le]
    _ ≤ ENNReal.ofReal ((cNear * M * V + cFar) * N) :=
      ENNReal.ofReal_le_ofReal hreal

/-- The unit weak problem controls the height on the three-quarter cylinder and
the tails at all centers of the five-eighths ball, using the original L² mass,
half-radius tail and mixed source. -/
theorem publicWeak_unit_interior_buffer_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ M : ℝ, 0 < M ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 / 8 →
        ∃ Ca : ℝ, 0 < Ca ∧
          ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
          ∀ u f : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo (-1) 0) (Metric.ball (0 : Space d) 1) u f →
            ∀ T : ℝ, 0 ≤ T →
              (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1) 0),
                tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal T) →
              mixedLpNorm q r (Ioo (-1) 0)
                (Metric.ball (0 : Space d) 1) f < ∞ →
              let F : ℝ≥0∞ := mixedLpNorm q r (Ioo (-1) 0)
                (Metric.ball (0 : Space d) 1) f
              let N : ℝ :=
                (eLpNorm u 2 (volume.restrict
                  (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal +
                  T + F.toReal
              (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
                  Metric.ball (0 : Space d) (3 / 4)), |u z| ≤ M * N) ∧
              ∀ x : Space d, ‖x‖ ≤ 5 / 8 →
                ∀ᵐ t ∂(volume : Measure ℝ).restrict
                  (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0),
                  tail s (a / 2) x u t ≤ ENNReal.ofReal (Ca * N) := by
  obtain ⟨C0, hC0, nu, hnu, hNested⟩ :=
    publicWeak_nested_signed_local_bound hd hs0 hs1 hds
      q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  let M : ℝ := C0 * (1 / 8 : ℝ) ^ (-nu)
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos (lt_of_lt_of_le zero_lt_one hC0)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 8) _)
  refine ⟨M, hM, ?_⟩
  intro a ha ha8
  let Ca : ℝ := unitInteriorTailCoefficient (d := d) s a M
  have hCa : 0 < Ca := by
    dsimp [Ca]
    exact unitInteriorTailCoefficient_pos (d := d) (s := s) ha hM
  refine ⟨Ca, hCa, ?_⟩
  intro K hK u f hu T hT htail hFfinite
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
  let F : ℝ≥0∞ := mixedLpNorm q r Iunit Bunit f
  let L2 : ℝ :=
    (eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit))).toReal
  let N : ℝ := L2 + T + F.toReal
  change
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
        Metric.ball (0 : Space d) (3 / 4)), |u z| ≤ M * N) ∧
    ∀ x : Space d, ‖x‖ ≤ 5 / 8 →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict
        (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0),
        tail s (a / 2) x u t ≤ ENNReal.ofReal (Ca * N)
  have hFfin : F < ∞ := by
    simpa [F, Iunit, Bunit] using hFfinite
  have hFrealEq : F = ENNReal.ofReal F.toReal :=
    (ENNReal.ofReal_toReal hFfin.ne).symm
  have hFreal : 0 ≤ F.toReal := ENNReal.toReal_nonneg
  have hL2nonneg : 0 ≤ L2 := ENNReal.toReal_nonneg
  have hNnonneg : 0 ≤ N := by
    dsimp [N]
    positivity
  have hTN : T ≤ N := by
    dsimp [N]
    linarith only [hL2nonneg, hFreal]
  have hzeroBall :
      u =ᵐ[volume.restrict (Iunit ×ˢ (Bunit \ Bunit))] 0 := by
    simp only [sdiff_self, prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hregional := publicWeak_localZero_regionalData
    hd hs0 (-1) 0 K Bunit Bunit u f hu
    Metric.isOpen_ball.measurableSet hzeroBall
  have hL2finite :
      eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit)) < ∞ :=
    hregional.1.eLpNorm_lt_top
  let Qsigma : Set (SpaceTime d) :=
    Ioo (-((7 / 8 : ℝ) ^ (2 * s))) 0 ×ˢ
      Metric.ball (0 : Space d) (7 / 8)
  have hpowSigma : (7 / 8 : ℝ) ^ (2 * s) ≤ 1 := by
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hQtime :
      Ioo (-((7 / 8 : ℝ) ^ (2 * s))) 0 ⊆ Ioo (-1) 0 := by
    intro t ht
    exact ⟨(neg_le_neg hpowSigma).trans_lt ht.1, ht.2⟩
  have hQsubset : Qsigma ⊆ Iunit ×ˢ Bunit := by
    dsimp [Qsigma, Iunit, Bunit]
    exact Set.prod_mono hQtime
      (Metric.ball_subset_ball (by norm_num : (7 / 8 : ℝ) ≤ 1))
  have hSigmaNorm :
      eLpNorm u 2 (volume.restrict Qsigma) ≤
        eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit)) :=
    eLpNorm_mono_measure u (Measure.restrict_mono hQsubset le_rfl)
  have hSigmaReal :
      (eLpNorm u 2 (volume.restrict Qsigma)).toReal ≤ L2 :=
    ENNReal.toReal_mono hL2finite.ne hSigmaNorm
  let H : ℝ := T + F.toReal
  have hH : 0 ≤ H := by
    dsimp [H]
    exact add_nonneg hT hFreal
  have hSourceH :
      mixedLpNorm q r (Ioo (-1) 0)
        ((Set.univ : Set (Space d)) ∩ Metric.ball (0 : Space d) 1) f ≤
          ENNReal.ofReal H := by
    calc
      _ = F := by simp [F, Iunit, Bunit]
      _ = ENNReal.ofReal F.toReal := hFrealEq
      _ ≤ ENNReal.ofReal H :=
        ENNReal.ofReal_le_ofReal (by dsimp [H]; linarith only [hFreal, hT])
  have htailH :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H := by
    filter_upwards [htail] with t ht
    exact ht.trans (ENNReal.ofReal_le_ofReal
      (by dsimp [H]; linarith only [hFreal, hT]))
  have huUniv :
      IsWeakSolution s K Iunit
        ((Set.univ : Set (Space d)) ∩ Bunit) u f := by
    simpa [Iunit, Bunit] using hu
  have hzeroUniv :
      u =ᵐ[volume.restrict
        (Iunit ×ˢ (Bunit \ (Set.univ : Set (Space d))))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
    exact Filter.eventually_bot
  have hNestedBound := hNested
    (3 / 4) (7 / 8)
    (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 7 / 8)
    (by norm_num : (7 / 8 : ℝ) ≤ 7 / 8)
    (Set.univ : Set (Space d)) isOpen_univ K hK u f huUniv hzeroUniv
    H hH hSourceH htailH
  have hSigmaPlus :
      (eLpNorm u 2 (volume.restrict Qsigma)).toReal + H ≤ N := by
    dsimp [N, L2, H]
    linarith only [hSigmaReal]
  have hheight :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
          Metric.ball (0 : Space d) (3 / 4)), |u z| ≤ M * N := by
    have hgapRadius : (7 / 8 : ℝ) - 3 / 4 = 1 / 8 := by norm_num
    rw [hgapRadius] at hNestedBound
    filter_upwards [hNestedBound] with z hz
    calc
      |u z| ≤ C0 * (1 / 8 : ℝ) ^ (-nu) *
          ((eLpNorm u 2 (volume.restrict Qsigma)).toReal + H) := hz
      _ = M * ((eLpNorm u 2 (volume.restrict Qsigma)).toReal + H) := by
        rfl
      _ ≤ M * N := mul_le_mul_of_nonneg_left hSigmaPlus hM.le
  have htailBuffer := unitInterior_tail_le_of_ae_height
    hs0 a M N T u ha hM hNnonneg hT hTN hheight htail
  refine ⟨hheight, ?_⟩
  intro x hx
  simpa only [Ca] using htailBuffer x hx

end MathLeanDirichletHeatKernelBounds.Internal.Interior
