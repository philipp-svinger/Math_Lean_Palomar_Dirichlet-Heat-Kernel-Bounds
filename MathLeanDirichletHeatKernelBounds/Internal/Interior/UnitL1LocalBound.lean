/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.InterpolationIteration
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual public unit-cylinder L¹ upgrade. The finite outer supremum is
constructed from the two-radius public L² bound before radius interpolation. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

private theorem unitL1_top_le_of_abs_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEStronglyMeasurable u μ) (T : ℝ)
    (hbound : ∀ᵐ z ∂μ, |u z| ≤ T) :
    eLpNorm u ∞ μ ≤ ENNReal.ofReal T := by
  rw [eLpNorm_exponent_top hu]
  exact eLpNormEssSup_le_of_ae_bound
    (hbound.mono fun _ hz => by simpa only [Real.norm_eq_abs] using hz)

/-- Unit L¹ local boundedness for the original public representative, with
original mixed source and ordinary-tail heights. No outer supremum is supplied. -/
theorem publicWeak_unit_L1_local_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ H : ℝ, 0 ≤ H →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal H →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
      eLpNorm u ∞ (volume.restrict
        (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2))) ≤
        ENNReal.ofReal (C * ((eLpNorm u 1 (volume.restrict
          (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal + H)) := by
  have nested := publicWeak_nested_signed_local_bound hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine nested.elim ?_
  intro C0 hC0
  refine hC0.2.elim ?_
  intro nu hnu
  have hnuPos : 0 < nu := hnu.1
  have hC00 : 0 ≤ C0 := zero_le_one.trans hC0.1
  let kappa : ℝ := 2 * nu
  let eta : ℝ := 1 / (2 * (2 : ℝ) ^ kappa)
  let scale : ℝ := (1 / 8 : ℝ) ^ (-kappa)
  let C : ℝ := max 1 (2 * (C0 ^ 2 / (4 * eta) + C0) * scale)
  have hkappa : 0 ≤ kappa := by dsimp [kappa]; positivity
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hscale : 0 ≤ scale := Real.rpow_nonneg (by norm_num) _
  refine ⟨C, le_max_left _ _, ?_⟩
  intro Ω hΩ K hK u f hu hzero H hH hfheight htailheight
  let I1 : Set ℝ := Ioo (-1) 0
  let B1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let Q : ℝ → Set (SpaceTime d) := fun t =>
    Ioo (-(t ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) t
  let μ : ℝ → Measure (SpaceTime d) := fun t => volume.restrict (Q t)
  let μ1 : Measure (SpaceTime d) := volume.restrict (I1 ×ˢ B1)
  have hQmono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → Q x ⊆ Q y := by
    intro x y hx hxy
    exact Set.prod_mono
      (Set.Ioo_subset_Ioo (neg_le_neg (Real.rpow_le_rpow hx hxy (by positivity))) le_rfl)
      (Metric.ball_subset_ball hxy)
  have hQunit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Q t ⊆ I1 ×ˢ B1 := by
    intro t ht ht1
    have hp : t ^ (2 * s) ≤ 1 := Real.rpow_le_one ht ht1 (by positivity)
    exact Set.prod_mono
      (fun z hz => ⟨(neg_le_neg hp).trans_lt hz.1, hz.2⟩)
      (Metric.ball_subset_ball ht1)
  have hzeroFull : u =ᵐ[volume.restrict (I1 ×ˢ (B1 \ (Ω ∩ B1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    (Ω ∩ B1) B1 u f hu Metric.isOpen_ball.measurableSet hzeroFull
  have hu2 : MemLp u 2 μ1 := regional.1
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I1) :=
    isFiniteMeasure_restrict.mpr (by simp [I1, Real.volume_Ioo])
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict B1) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure μ1 := by
    dsimp [μ1]
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hu1 : MemLp u 1 μ1 := hu2.mono_exponent (by norm_num)
  have hu2r : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → MemLp u 2 (μ t) := by
    intro t ht ht1
    exact hu2.mono_measure (Measure.restrict_mono (hQunit t ht ht1) le_rfl)
  have hu1r : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → MemLp u 1 (μ t) := by
    intro t ht ht1
    exact hu1.mono_measure (Measure.restrict_mono (hQunit t ht ht1) le_rfl)
  let F : ℝ → ℝ := fun t => (eLpNorm u ∞ (μ t)).toReal
  let G : ℝ → ℝ := fun t => (eLpNorm u 2 (μ t)).toReal
  let L : ℝ := (eLpNorm u 1 μ1).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hG : ∀ t, 0 ≤ G t := fun _ => ENNReal.toReal_nonneg
  have hF : ∀ t, 0 ≤ F t := fun _ => ENNReal.toReal_nonneg
  let B0 : ℝ := C0 * (1 / 8 : ℝ) ^ (-nu) * (G (7 / 8) + H)
  have hB0 : 0 ≤ B0 := mul_nonneg
    (mul_nonneg hC00 (Real.rpow_nonneg (by norm_num) _)) (add_nonneg (hG _) hH)
  have houterAE : ∀ᵐ z ∂μ (3 / 4), |u z| ≤ B0 := by
    have hh := hnu.2 (3 / 4) (7 / 8) (by norm_num) (by norm_num) le_rfl
      Ω hΩ K hK u f hu hzero H hH hfheight htailheight
    rw [show (7 / 8 : ℝ) - 3 / 4 = 1 / 8 by norm_num] at hh
    exact hh
  have houter : eLpNorm u ∞ (μ (3 / 4)) ≤ ENNReal.ofReal B0 :=
    unitL1_top_le_of_abs_bound _ u
      (hu2r _ (by norm_num) (by norm_num)).aestronglyMeasurable B0 houterAE
  have houterFinite : eLpNorm u ∞ (μ (3 / 4)) < ∞ := houter.trans_lt ENNReal.ofReal_lt_top
  have hfinite : ∀ t : ℝ, 1 / 2 ≤ t → t < 3 / 4 → eLpNorm u ∞ (μ t) < ∞ := by
    intro t ht htR
    exact (eLpNorm_mono_measure u (Measure.restrict_mono
      (hQmono t (3 / 4) (by linarith only [ht]) htR.le) le_rfl)).trans_lt houterFinite
  have hbounded : ∀ t : ℝ, 1 / 2 ≤ t → t < 3 / 4 → F t ≤ B0 := by
    intro t ht htR
    have hh := (eLpNorm_mono_measure u (Measure.restrict_mono
      (hQmono t (3 / 4) (by linarith only [ht]) htR.le) le_rfl)).trans houter
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hB0)
  have hGsq : ∀ t : ℝ, 1 / 2 ≤ t → t < 3 / 4 → G t ^ 2 ≤ F t * L := by
    intro t ht htR
    have ht0 : 0 ≤ t := by linarith only [ht]
    have ht1 : t ≤ 1 := by linarith only [htR]
    have habs := ae_abs_le_eLpNorm_top_toReal (μ t) u (hfinite t ht htR)
    have hinterp := eLpNorm_two_toReal_sq_le_bound_mul_one
      (μ t) u (hu1r t ht0 ht1) (F t) (hF t) habs
    have hLr : (eLpNorm u 1 (μ t)).toReal ≤ L :=
      ENNReal.toReal_mono hu1.eLpNorm_lt_top.ne (eLpNorm_mono_measure u
        (Measure.restrict_mono (hQunit t ht0 ht1) le_rfl))
    exact hinterp.2.trans (mul_le_mul_of_nonneg_left hLr (hF t))
  let A : ℝ := C0 ^ 2 * L / (4 * eta) + C0 * H
  have hA : 0 ≤ A := add_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hL) (by positivity))
    (mul_nonneg hC00 hH)
  have hstep : ∀ x y : ℝ, 1 / 2 ≤ x → x < y → y < 3 / 4 →
      F x ≤ eta * F y + A * (y - x) ^ (-kappa) + 0 := by
    intro x y hx hxy hy
    have hyhalf : 1 / 2 ≤ y := hx.trans hxy.le
    have hgap0 : 0 < y - x := sub_pos.mpr hxy
    have hgap1 : y - x ≤ 1 := by linarith only [hx, hy]
    have hp : 0 ≤ (y - x) ^ (-nu) := Real.rpow_nonneg hgap0.le _
    have hh := hnu.2 x y hx hxy (by linarith only [hy])
      Ω hΩ K hK u f hu hzero H hH hfheight htailheight
    have hnorm := unitL1_top_le_of_abs_bound (μ x) u
      (hu2r x (by linarith only [hx]) (by linarith only [hxy, hy])).aestronglyMeasurable
      (C0 * (y - x) ^ (-nu) * (G y + H)) hh
    have hRhs0 : 0 ≤ C0 * (y - x) ^ (-nu) * (G y + H) :=
      mul_nonneg (mul_nonneg hC00 hp) (add_nonneg (hG y) hH)
    have hreal : F x ≤ C0 * (y - x) ^ (-nu) * (G y + H) :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm).trans_eq (ENNReal.toReal_ofReal hRhs0)
    have hGsqrt : G y ≤ Real.sqrt (F y * L) :=
      (Real.le_sqrt (hG y) (mul_nonneg (hF y) hL)).2 (hGsq y hyhalf hy)
    have hpre : F x ≤ (C0 * (y - x) ^ (-nu)) * (Real.sqrt (F y * L) + H) :=
      hreal.trans (mul_le_mul_of_nonneg_left (add_le_add hGsqrt le_rfl) (mul_nonneg hC00 hp))
    have young := sqrt_interpolation_absorb (F x) (F y) L H
      (C0 * (y - x) ^ (-nu)) eta (hF x) (hF y) hL hH
      (mul_nonneg hC00 hp) heta hpre
    have hpow : ((y - x) ^ (-nu)) ^ 2 = (y - x) ^ (-kappa) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgap0.le]
      congr 1
      dsimp [kappa]
      ring
    have hpmono : (y - x) ^ (-nu) ≤ (y - x) ^ (-kappa) :=
      Real.rpow_le_rpow_of_exponent_ge hgap0 hgap1 (by dsimp [kappa]; linarith only [hnuPos])
    have htail := mul_le_mul_of_nonneg_left hpmono (mul_nonneg hC00 hH)
    have hquad : (C0 * (y - x) ^ (-nu)) ^ 2 * L / (4 * eta) =
        (C0 ^ 2 * L / (4 * eta)) * (y - x) ^ (-kappa) := by
      rw [mul_pow, hpow]
      ring
    rw [hquad] at young
    dsimp [A]
    nlinarith only [young, htail]
  have hit := radius_interpolation_iteration kappa A 0 B0 (1 / 2) (3 / 4) eta F
    hkappa hA le_rfl hB0 (by norm_num) (by norm_num) heta.le le_rfl
    (fun t _ _ => hF t) hbounded hstep
  have hFhalf : F (1 / 2) ≤ C * (L + H) := by
    have hCmajor : 2 * (C0 ^ 2 / (4 * eta) + C0) * scale ≤ C := le_max_right _ _
    have hLH : 0 ≤ L + H := add_nonneg hL hH
    have hcoef : 0 ≤ C0 ^ 2 / (4 * eta) := div_nonneg (sq_nonneg _) (by positivity)
    have hdata : C0 ^ 2 * L / (4 * eta) + C0 * H ≤
        (C0 ^ 2 / (4 * eta) + C0) * (L + H) := by
      have hh1 := mul_nonneg hcoef hH
      have hh2 := mul_nonneg hC00 hL
      calc
        _ = (C0 ^ 2 / (4 * eta)) * L + C0 * H := by ring
        _ ≤ (C0 ^ 2 / (4 * eta)) * L + C0 * H +
            ((C0 ^ 2 / (4 * eta)) * H + C0 * L) :=
          le_add_of_nonneg_right (add_nonneg hh1 hh2)
        _ = _ := by ring
    have hit' : F (1 / 2) ≤ 2 * A * scale := by
      simpa only [show ((3 / 4 : ℝ) - 1 / 2) / 2 = 1 / 8 by norm_num,
        add_zero, mul_assoc] using hit
    calc
      F (1 / 2) ≤ 2 * A * scale := hit'
      _ ≤ (2 * (C0 ^ 2 / (4 * eta) + C0) * scale) * (L + H) := by
        have hh := mul_le_mul_of_nonneg_right hdata hscale
        dsimp [A]
        nlinarith only [hh]
      _ ≤ C * (L + H) := mul_le_mul_of_nonneg_right hCmajor hLH
  have hfiniteHalf := hfinite (1 / 2) le_rfl (by norm_num)
  calc
    eLpNorm u ∞ (μ (1 / 2)) = ENNReal.ofReal (F (1 / 2)) :=
      (ENNReal.ofReal_toReal hfiniteHalf.ne).symm
    _ ≤ ENNReal.ofReal (C * (L + H)) := ENNReal.ofReal_le_ofReal hFhalf

end MathLeanDirichletHeatKernelBounds.Internal.Interior
