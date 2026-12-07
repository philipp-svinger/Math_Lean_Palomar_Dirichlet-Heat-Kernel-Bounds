/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A nonnegative smooth bump with a unit plateau has strictly negative
literal symmetric-kernel forcing outside its support. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal ContDiff

/-- A nonnegative smooth bump with a unit plateau has a uniformly negative
symmetric second-difference forcing at every exterior point in the unit ball.
The constant is fixed before the center, bump, kernel, and evaluation point. -/
theorem smooth_nonnegative_bump_forcing_negative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hlowerupper : lower ≤ upper) (rho : ℝ) (hrho : 0 < rho)
    (hrhoQuarter : rho ≤ 1 / 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ center : Space d, ‖center‖ ≤ 1 / 2 →
        ∀ eta : Space d → ℝ, ContDiff ℝ ∞ eta → HasCompactSupport eta →
          (∀ y, 0 ≤ eta y) →
          (∀ y ∈ ball center rho, 1 ≤ eta y) →
            ∀ K0 : Space d → Space d → ℝ≥0∞,
              IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
              ∀ x : Space d, ‖x‖ ≤ 1 → eta x = 0 →
                (1 / 2 : ℝ) *
                    (∫ h : Space d,
                      (2 * eta x - eta (x + h) - eta (x - h)) *
                        (K0 0 h).toReal) ≤ -c := by
  let N : ℝ := (d : ℝ) + 2 * s
  let q : ℝ := lower / (2 : ℝ) ^ N
  let c : ℝ := (1 / 2 : ℝ) * q *
    (volume : Measure (Space d)).real (ball (0 : Space d) rho)
  have hN : 0 < N := by
    dsimp [N]
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hNnonneg : 0 ≤ N := hN.le
  have hTwoPow : 0 < (2 : ℝ) ^ N := Real.rpow_pos_of_pos (by norm_num) _
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hlower hTwoPow
  have hballVolume :
      0 < (volume : Measure (Space d)).real (ball (0 : Space d) rho) := by
    rw [ball_volume_real_eq_radius_pow hd (0 : Space d) hrho]
    exact mul_pos (pow_pos hrho d) (unit_ball_volume_real_pos hd)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro center hcenter eta heta hetaCompact hetaNonneg hetaPlateau K0 hK x hx hetaX
  obtain ⟨_, _, hdecay⟩ :=
    smooth_compact_kernel_operator_decay hd hs0 hs1
      (lt_of_lt_of_le hlower hlowerupper) eta heta hetaCompact
  have hdecayK := hdecay lower hlower hlowerupper K0 hK
  let S : Set (Space d) := ball (center - x) rho
  have hSchar (h : Space d) : h ∈ S ↔ x + h ∈ ball center rho := by
    change dist h (center - x) < rho ↔ dist (x + h) center < rho
    rw [dist_eq_norm, dist_eq_norm]
    rw [show h - (center - x) = x + h - center by abel]
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_ball
  have hSfinite : (volume : Measure (Space d)) S < ⊤ := by
    dsimp [S]
    exact measure_ball_lt_top
  have hSreal :
      (volume : Measure (Space d)).real S =
        (volume : Measure (Space d)).real (ball (0 : Space d) rho) := by
    dsimp [S]
    rw [ball_volume_real_eq_radius_pow hd (center - x) hrho,
      ball_volume_real_eq_radius_pow hd (0 : Space d) hrho]
  let Q : Space d → ℝ := fun h =>
    (2 * eta x - eta (x + h) - eta (x - h)) * (K0 0 h).toReal
  let G : Space d → ℝ := fun h =>
    (eta (x + h) + eta (x - h)) * (K0 0 h).toReal
  have hQInt : Integrable (Q) volume := by
    simpa only [Q] using (hdecayK.2 x).1
  have hQneg (h : Space d) : Q h = -G h := by
    dsimp [Q, G]
    rw [hetaX]
    ring
  have hGInt : Integrable G volume := by
    apply hQInt.neg.congr
    filter_upwards [] with h
    change -(Q h) = G h
    rw [hQneg h, neg_neg]
  have hGnonneg (h : Space d) : 0 ≤ G h := by
    dsimp [G]
    exact mul_nonneg (add_nonneg (hetaNonneg _) (hetaNonneg _))
      ENNReal.toReal_nonneg
  have hQintegral :
      (∫ h : Space d, Q h) = -(∫ h : Space d, G h) := by
    calc
      _ = ∫ h : Space d, -(G h) :=
        integral_congr_ae (Filter.Eventually.of_forall hQneg)
      _ = _ := by rw [integral_neg]
  have hSlower (h : Space d) (hh : h ∈ S) : q ≤ G h := by
    have hxPlusBall : x + h ∈ ball center rho := (hSchar h).mp hh
    have hEtaPlus : 1 ≤ eta (x + h) := hetaPlateau (x + h) hxPlusBall
    have hEtaMinus : 0 ≤ eta (x - h) := hetaNonneg (x - h)
    have hyNorm : ‖x + h‖ ≤ 3 / 4 := by
      have hdist : ‖(x + h) - center‖ < rho := by
        simpa only [Metric.mem_ball, dist_eq_norm] using hxPlusBall
      have htriangle : ‖x + h‖ ≤ ‖(x + h) - center‖ + ‖center‖ := by
        simpa only [sub_add_cancel] using norm_add_le ((x + h) - center) center
      linarith
    have hhNorm : ‖h‖ ≤ 2 := by
      have htriangle : ‖h‖ ≤ ‖x + h‖ + ‖x‖ := by
        have hc : x + h - x = h := by abel
        simpa only [hc] using norm_sub_le (x + h) x
      linarith
    have hne : h ≠ 0 := by
      intro hzero
      have hEtaOne := hetaPlateau (x + h) hxPlusBall
      rw [hzero, add_zero, hetaX] at hEtaOne
      norm_num at hEtaOne
    have hnormPos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    have hpowPos : 0 < ‖h‖ ^ N := Real.rpow_pos_of_pos hnormPos _
    have hpowBound : ‖h‖ ^ N ≤ (2 : ℝ) ^ N :=
      Real.rpow_le_rpow (norm_nonneg h) hhNorm hNnonneg
    have hkernelData := hK.2.2 0 0 h (Ne.symm hne)
    have hkernelLower : ENNReal.ofReal (lower / ‖h‖ ^ N) ≤ K0 0 h := by
      simpa only [zero_sub, norm_neg, N] using hkernelData.1
    have hkernelUpper : K0 0 h ≤ ENNReal.ofReal (upper / ‖h‖ ^ N) := by
      simpa only [zero_sub, norm_neg, N] using hkernelData.2
    have hkernelFinite : K0 0 h ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkernelUpper
    have hratioNonneg : 0 ≤ lower / ‖h‖ ^ N :=
      div_nonneg hlower.le (Real.rpow_nonneg (norm_nonneg h) _)
    have hkernelRealLower :
        lower / ‖h‖ ^ N ≤ (K0 0 h).toReal := by
      calc
        lower / ‖h‖ ^ N = (ENNReal.ofReal (lower / ‖h‖ ^ N)).toReal :=
          (ENNReal.toReal_ofReal hratioNonneg).symm
        _ ≤ (K0 0 h).toReal := ENNReal.toReal_mono hkernelFinite hkernelLower
    have hprod : lower ≤ (K0 0 h).toReal * (2 : ℝ) ^ N := by
      calc
        lower = (lower / ‖h‖ ^ N) * ‖h‖ ^ N := by
          rw [div_mul_cancel₀ _ hpowPos.ne']
        _ ≤ (K0 0 h).toReal * ‖h‖ ^ N :=
          mul_le_mul_of_nonneg_right hkernelRealLower hpowPos.le
        _ ≤ (K0 0 h).toReal * (2 : ℝ) ^ N :=
          mul_le_mul_of_nonneg_left hpowBound ENNReal.toReal_nonneg
    have hkernelCoarse : q ≤ (K0 0 h).toReal := by
      change lower / (2 : ℝ) ^ N ≤ (K0 0 h).toReal
      exact (div_le_iff₀ hTwoPow).2 hprod
    have hEtaSum : 1 ≤ eta (x + h) + eta (x - h) := by linarith
    dsimp [G]
    calc
      q ≤ (1 : ℝ) * (K0 0 h).toReal := by simpa using hkernelCoarse
      _ ≤ (eta (x + h) + eta (x - h)) * (K0 0 h).toReal :=
        mul_le_mul_of_nonneg_right hEtaSum
          (le_trans hq.le hkernelCoarse)
  have hconstantInt : IntegrableOn (fun _ : Space d => q) S volume :=
    integrableOn_const (C := q) hSfinite.ne
  have hSmono := setIntegral_mono_on hconstantInt
    (hGInt.integrableOn (s := S)) hSmeas hSlower
  have hconstantIntegral : (∫ h in S, q) =
      q * (volume : Measure (Space d)).real S := by
    simp only [integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply_univ, mul_comm]
  have hGsplit := integral_add_compl hSmeas hGInt
  have hGoutsideNonneg : 0 ≤ ∫ h in Sᶜ, G h :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall hGnonneg)
  have hSglobal : (∫ h in S, G h) ≤ ∫ h : Space d, G h := by
    linarith
  have hGglobalLower : q * (volume : Measure (Space d)).real
      (ball (0 : Space d) rho) ≤ ∫ h : Space d, G h := by
    calc
      _ = q * (volume : Measure (Space d)).real S := by rw [← hSreal]
      _ = ∫ h in S, q := hconstantIntegral.symm
      _ ≤ ∫ h in S, G h := hSmono
      _ ≤ ∫ h : Space d, G h := hSglobal
  have hnegativeScale := mul_le_mul_of_nonpos_left hGglobalLower
    (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  change (1 / 2 : ℝ) * (∫ h : Space d, Q h) ≤ -c
  calc
    _ = -(1 / 2 : ℝ) * (∫ h : Space d, G h) := by
      rw [hQintegral]
      ring
    _ = (-(1 / 2 : ℝ)) * (∫ h : Space d, G h) := rfl
    _ ≤ (-(1 / 2 : ℝ)) *
        (q * (volume : Measure (Space d)).real (ball (0 : Space d) rho)) :=
      hnegativeScale
    _ = -c := by
      dsimp [c]
      ring

end MathLeanDirichletHeatKernelBounds.Internal
