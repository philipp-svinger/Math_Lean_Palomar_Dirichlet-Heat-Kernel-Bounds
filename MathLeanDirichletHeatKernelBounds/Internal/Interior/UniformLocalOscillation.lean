/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PowerOscillationBound
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local actual-PDE power oscillation estimate at every vertex in a fixed
buffered subcylinder of the normalized parent. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Data-only local power oscillation on every standard cylinder centered in
the buffered quarter-cylinder. The ordinary infinity-tail input is measured
only at the original center and radius one half; all local-center tail bounds
are derived internally. -/
theorem publicWeak_uniform_local_power_oscillation_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ beta C r0 : ℝ,
      0 < beta ∧
      beta < min 1 (2 * s) ∧
      0 < C ∧
      0 < r0 ∧
      r0 ≤ 1 / 4 ∧
      r0 ^ (2 * s) ≤ 1 / 4 ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (ball (0 : Space d) 1) u (fun _ => 0) →
        tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2) (0 : Space d) u < ∞ →
        ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ A) →
        ∀ t0 : ℝ, t0 ∈ Ioo (-(1 / 4)) 0 →
        ∀ x0 : Space d, x0 ∈ ball (0 : Space d) (1 / 4) →
        ∀ r : ℝ, 0 < r → r ≤ r0 →
          ∃ ell : ℝ,
            ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo (t0 - r ^ (2 * s)) t0 ×ˢ ball x0 r),
              ell ≤ u z ∧
                u z ≤ ell + C * (r / r0) ^ beta *
                  (A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2)
                    (0 : Space d) u).toReal) := by
  obtain ⟨beta, Cpower, hbeta, hbetaCap, hCpower, hPower⟩ :=
    publicWeak_bounded_oscillation_power_bound_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  let root : ℝ := (1 / 4) ^ (1 / (2 * s))
  let r0 : ℝ := min (1 / 4) root
  have hs2 : 0 < 2 * s := by positivity
  have hrootpos : 0 < root := by
    dsimp [root]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hr0pos : 0 < r0 := lt_min (by norm_num) hrootpos
  have hr0quarter : r0 ≤ 1 / 4 := min_le_left _ _
  have hr0root : r0 ≤ root := min_le_right _ _
  have hrootpower : root ^ (2 * s) = 1 / 4 := by
    dsimp only [root]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    have hexp : (1 / (2 * s)) * (2 * s) = 1 := by
      field_simp [ne_of_gt hs2]
    rw [hexp, Real.rpow_one]
  have hr0power : r0 ^ (2 * s) ≤ 1 / 4 := by
    calc
      r0 ^ (2 * s) ≤ root ^ (2 * s) :=
        Real.rpow_le_rpow hr0pos.le hr0root (by linarith)
      _ = 1 / 4 := hrootpower
  let I : Set ℝ := Ioo (-1) 0
  let Crad : ℝ :=
    (d : ℝ) * (volume : Measure (Space d)).real (ball (0 : Space d) 1) /
      (2 * s)
  let farCoeff : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let scaleCoeff : ℝ := 2 + Crad + farCoeff
  let C : ℝ := Cpower * scaleCoeff
  have hCrad : 0 < Crad := by
    dsimp [Crad]
    exact div_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (mul_pos (by norm_num) hs0)
  have hFarCoeff : 0 < farCoeff := by
    dsimp [farCoeff]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hScaleCoeff : 0 < scaleCoeff := by
    dsimp [scaleCoeff]
    linarith [hCrad, hFarCoeff]
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hCpower hScaleCoeff
  refine ⟨beta, C, r0, hbeta, hbetaCap, hC, hr0pos, hr0quarter,
    hr0power, ?_⟩
  intro K hK u hWeak hTail A hA hLocal t0 ht0 x0 hx0 r hr hr0r
  let J : Set ℝ := Ioo (t0 - r0 ^ (2 * s)) t0
  have hJopen : IsOpen J := by
    dsimp only [J]
    exact isOpen_Ioo
  have hJsubI : J ⊆ I := by
    intro t ht
    rcases ht with ⟨htlo, hthi⟩
    rcases ht0 with ⟨ht0lo, ht0hi⟩
    refine ⟨?_, hthi.trans ht0hi⟩
    have hleft : -1 / 2 < t0 - r0 ^ (2 * s) := by
      linarith [ht0lo, hr0power]
    linarith
  have hx0dist : dist x0 (0 : Space d) < 1 / 4 := Metric.mem_ball.mp hx0
  have hcenter : dist x0 (0 : Space d) ≤ (1 : ℝ) / 4 := le_of_lt hx0dist
  have hBall : ball x0 r0 ⊆ ball (0 : Space d) 1 := by
    intro z hz
    apply Metric.mem_ball.mpr
    calc
      dist z 0 ≤ dist z x0 + dist x0 0 := dist_triangle z x0 0
      _ < r0 + 1 / 4 := add_lt_add (Metric.mem_ball.mp hz) hx0dist
      _ ≤ 1 := by linarith [hr0quarter]
  have hCylinder : J ×ˢ ball x0 r0 ⊆ I ×ˢ ball (0 : Space d) 1 :=
    Set.prod_mono hJsubI hBall
  have hWeakLocal :
      IsWeakSolution s K J (ball x0 r0) u (fun _ => 0) :=
    IsWeakSolution.restrict s K I J (ball (0 : Space d) 1) (ball x0 r0)
      u (fun _ => 0) hWeak hJopen hJsubI isOpen_ball hBall
  have hLocalLocal :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (J ×ˢ ball x0 r0), |u z| ≤ A :=
    hLocal.filter_mono (ae_mono (Measure.restrict_mono hCylinder le_rfl))
  have hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d)))) :=
    hWeak.2.2.2.1
  have hbufferR := ordinaryTailTimeNorm_top_buffered_center_bound
    hd hs0 (R := (1 : ℝ)) (by norm_num) (0 : Space d) x0 hcenter
    (r := r0) hr0pos (by linarith [hr0quarter]) I A hA u hu hLocal hTail
  have hbufferHalf := ordinaryTailTimeNorm_top_buffered_center_bound
    hd hs0 (R := (1 : ℝ)) (by norm_num) (0 : Space d) x0 hcenter
    (r := r0 / 2) (half_pos hr0pos) (by linarith [hr0quarter])
    I A hA u hu hLocal hTail
  let S : ℝ := (tailTimeNorm ∞ I s (1 / 2) (0 : Space d) u).toReal
  have hbufferR' :
      tailTimeNorm ∞ I s r0 x0 u < ∞ ∧
        (tailTimeNorm ∞ I s r0 x0 u).toReal ≤ Crad * A + farCoeff * S := by
    simpa only [Crad, farCoeff, S] using hbufferR
  have hhalfLocalFinite : tailTimeNorm ∞ J s (r0 / 2) x0 u < ∞ := by
    change eLpNorm (fun t => tail s (r0 / 2) x0 u t) ∞
      ((volume : Measure ℝ).restrict J) < ∞
    calc
      eLpNorm (fun t => tail s (r0 / 2) x0 u t) ∞
          ((volume : Measure ℝ).restrict J) ≤
        eLpNorm (fun t => tail s (r0 / 2) x0 u t) ∞
          ((volume : Measure ℝ).restrict I) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hJsubI le_rfl)
      _ < ∞ := by
        simpa only [tailTimeNorm] using hbufferHalf.1
  have hparentTailLe :
      tailTimeNorm ∞ J s r0 x0 u ≤ tailTimeNorm ∞ I s r0 x0 u := by
    change eLpNorm (fun t => tail s r0 x0 u t) ∞
      ((volume : Measure ℝ).restrict J) ≤
        eLpNorm (fun t => tail s r0 x0 u t) ∞
          ((volume : Measure ℝ).restrict I)
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hJsubI le_rfl)
  have hparentTailReal :
      (tailTimeNorm ∞ J s r0 x0 u).toReal ≤ Crad * A + farCoeff * S := by
    calc
      _ ≤ (tailTimeNorm ∞ I s r0 x0 u).toReal :=
        ENNReal.toReal_mono hbufferR'.1.ne hparentTailLe
      _ ≤ Crad * A + farCoeff * S := hbufferR'.2
  obtain ⟨ell, hOsc⟩ :=
    hPower t0 x0 r0 hr0pos K hK u hWeakLocal hhalfLocalFinite
      A hA hLocalLocal r hr hr0r
  let ratio : ℝ := r / r0
  have hratio : 0 ≤ ratio ^ beta := by
    apply Real.rpow_nonneg
    dsimp [ratio]
    positivity
  have hS : 0 ≤ S := by
    dsimp [S]
    exact ENNReal.toReal_nonneg
  have hscaleBound :
      2 * A + (tailTimeNorm ∞ J s r0 x0 u).toReal ≤
        scaleCoeff * (A + S) := by
    have hleftCoeff : 0 ≤ 2 + Crad := by linarith [hCrad]
    calc
      _ ≤ 2 * A + (Crad * A + farCoeff * S) :=
        add_le_add le_rfl hparentTailReal
      _ = (2 + Crad) * A + farCoeff * S := by ring
      _ ≤ scaleCoeff * (A + S) := by
        dsimp only [scaleCoeff]
        nlinarith [mul_nonneg hFarCoeff.le hA,
          mul_nonneg hleftCoeff hS]
  have hwidth :
      Cpower * ratio ^ beta *
          (2 * A + (tailTimeNorm ∞ J s r0 x0 u).toReal) ≤
        C * ratio ^ beta * (A + S) := by
    calc
      _ ≤ Cpower * ratio ^ beta * (scaleCoeff * (A + S)) :=
        mul_le_mul_of_nonneg_left hscaleBound (mul_nonneg hCpower.le hratio)
      _ = C * ratio ^ beta * (A + S) := by
        dsimp [C]
        ring
  refine ⟨ell, ?_⟩
  filter_upwards [hOsc] with z hz
  refine ⟨hz.1, ?_⟩
  calc
    u z ≤ ell + Cpower * ratio ^ beta *
        (2 * A + (tailTimeNorm ∞ J s r0 x0 u).toReal) := hz.2
    _ ≤ ell + C * ratio ^ beta * (A + S) :=
      add_le_add le_rfl hwidth

end MathLeanDirichletHeatKernelBounds.Internal.Interior
