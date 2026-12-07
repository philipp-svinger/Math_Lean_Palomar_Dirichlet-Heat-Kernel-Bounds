/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionScaleBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DyadicCoefficientTelescoping
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DyadicScaleSelection

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A larger-scale residual bound transfers to smaller cylinders through the scalar projections
and lower bounds on profile mass. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric

private theorem projectionLocalGrowth_power_scale {x s ε : ℝ} (hx : 0 < x) :
    (2 * x) ^ (s + ε) * x ^ (-s) = 2 ^ (s + ε) * x ^ ε := by
  have hcancel : x ^ (s + ε) * x ^ (-s) = x ^ ε := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  calc
    (2 * x) ^ (s + ε) * x ^ (-s) =
        2 ^ (s + ε) * (x ^ (s + ε) * x ^ (-s)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      ring
    _ = 2 ^ (s + ε) * x ^ ε := by rw [hcancel]

private theorem projectionLocalGrowth_power_sum {x s ε : ℝ} (hx : 0 < x) :
    x ^ ε * x ^ s = x ^ (s + ε) := by
  rw [← Real.rpow_add hx]
  congr 1
  ring

private theorem projectionLocalGrowth_change_coefficient
    {d : ℕ} {I : Set ℝ} {B : Set (Space d)} {s ε ρ T P L c₁ c₂ : ℝ}
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (hI : volume I ≠ ⊤)
    (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hApprox : ∀ᵐ z ∂volume.restrict (I ×ˢ B), |u z - c₂ * ψ z.2| ≤ T * ρ ^ (s + ε))
    (hProfile : ∀ᵐ x ∂volume.restrict B, |ψ x| ≤ P * ρ ^ s)
    (hCoeff : |c₂ - c₁| ≤ L * ρ ^ ε) :
    ∀ᵐ z ∂volume.restrict (I ×ˢ B), |u z - c₁ * ψ z.2| ≤ (T + L * P) * ρ ^ (s + ε) := by
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hI
  have hProfileProduct : ∀ᵐ z ∂volume.restrict (I ×ˢ B), |ψ z.2| ≤ P * ρ ^ s := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hProfile
  filter_upwards [hApprox, hProfileProduct] with z hz hψ
  rw [show u z - c₁ * ψ z.2 = (u z - c₂ * ψ z.2) + (c₂ - c₁) * ψ z.2 by ring]
  calc
    _ ≤ |u z - c₂ * ψ z.2| + |c₂ - c₁| * |ψ z.2| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ T * ρ ^ (s + ε) + (L * ρ ^ ε) * (P * ρ ^ s) :=
      add_le_add hz (mul_le_mul hCoeff hψ (abs_nonneg _) (mul_nonneg hL (Real.rpow_nonneg hρ.le _)))
    _ = _ := by
      rw [show L * ρ ^ ε * (P * ρ ^ s) = L * P * (ρ ^ ε * ρ ^ s) by ring,
        projectionLocalGrowth_power_sum hρ]
      ring

theorem parabolic_projection_strict_envelope_local_growth_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1)) →
      ∀ (ψ : Space d → ℝ),
        MemLp ψ 2 ((volume : Measure (Space d)).restrict
          (ball (0 : Space d) 1)) →
      (∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        (∀ᵐ x ∂((volume : Measure (Space d)).restrict
          (ball (0 : Space d) ρ)), |ψ x| ≤ P * ρ ^ s) ∧
        ∃ A : Set (Space d), MeasurableSet A ∧
          A ⊆ ball (0 : Space d) ρ ∧
          a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict A),
            m * ρ ^ s ≤ ψ x)) →
      ∀ {r R : ℝ}, 0 < r → 1 ≤ R → r * R ≤ 1 / 8 →
      ∀ T : ℝ, 0 ≤ T →
      (∀ ρ : ℝ, r < ρ → ρ < 1 →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
          |u z -
            ((∫ t in Ioo (-(ρ ^ (2 * s))) 0,
                ∫ x in ball (0 : Space d) ρ, u (t, x) * ψ x) /
              (ρ ^ (2 * s) *
                ∫ x in ball (0 : Space d) ρ, ψ x ^ 2)) * ψ z.2| ≤
            T * ρ ^ (s + ε)) →
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        (Ioo (-((r * R) ^ (2 * s))) 0 ×ˢ ball (0 : Space d) (r * R))),
        |u z -
            ((∫ t in Ioo (-(r ^ (2 * s))) 0,
                ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
              (r ^ (2 * s) *
                ∫ x in ball (0 : Space d) r, ψ x ^ 2)) * ψ z.2| ≤
          C * T * (r * R) ^ (s + ε) := by
  obtain ⟨Cproj, hCproj, hprojection⟩ :=
    parabolic_scalar_projection_two_scale_power_bound_exists hd hs hP hm ha
  have htwoε : 1 < (2 : ℝ) ^ ε := by
    simpa only [Real.one_rpow] using
      (Real.rpow_lt_rpow (show (0 : ℝ) ≤ 1 by norm_num)
        (show (1 : ℝ) < 2 by norm_num) hε)
  have hden : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr htwoε
  let Bexp : ℝ := (2 : ℝ) ^ (s + ε)
  let Dproj : ℝ := Cproj * Bexp * P / ((2 : ℝ) ^ ε - 1)
  let C : ℝ := Bexp * (1 + Dproj)
  have hBexp : 0 < Bexp := by
    dsimp [Bexp]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hDproj : 0 ≤ Dproj := by
    dsimp [Dproj]
    exact div_nonneg
      (mul_nonneg (mul_nonneg hCproj.le hBexp.le) hP.le) hden.le
  have hK : 0 < 1 + Dproj := by linarith
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hBexp hK
  refine ⟨C, hC, ?_⟩
  intro u hu ψ hψ hgeom r R hr hR hsmall T hT hEnvelope
  let Q : ℝ → Set (SpaceTime d) := fun ρ =>
    Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ
  let q : ℝ → ℝ := fun ρ =>
    (∫ t in Ioo (-(ρ ^ (2 * s))) 0,
      ∫ x in ball (0 : Space d) ρ, u (t, x) * ψ x) /
      (ρ ^ (2 * s) * ∫ x in ball (0 : Space d) ρ, ψ x ^ 2)
  have hEnvelopeQ : ∀ ρ : ℝ, r < ρ → ρ < 1 →
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q ρ)),
        |u z - q ρ * ψ z.2| ≤ T * ρ ^ (s + ε) := by
    intro ρ hrρ hρ1
    simpa only [Q, q] using hEnvelope ρ hrρ hρ1
  have hQmono {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) : Q ρ ⊆ Q σ := by
    have hpow : ρ ^ (2 * s) ≤ σ ^ (2 * s) :=
      Real.rpow_le_rpow hρ hρσ (by positivity)
    intro z hz
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg hpow) hz.1.1, hz.1.2⟩,
      Metric.ball_subset_ball hρσ hz.2⟩
  have huQ1 : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (Q 1)) := by
    simpa [Q] using hu
  have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
  have htargetPos : 0 < r * R := mul_pos hr hRpos
  have hrTarget : r ≤ r * R := by
    calc
      r = r * 1 := by ring
      _ ≤ r * R := mul_le_mul_of_nonneg_left hR hr.le
  obtain ⟨N, _hN, hcoverLt, hcoverLe⟩ :=
    exists_dyadic_scale_strict_cover hr hrTarget
  let ρ : ℝ := (2 : ℝ) ^ N * r
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    positivity
  have hρgtTarget : r * R < ρ := by
    simpa [ρ] using hcoverLt
  have hρleTwotarget : ρ ≤ 2 * (r * R) := by
    simpa [ρ] using hcoverLe
  have hρleQuarter : ρ ≤ 1 / 4 := by
    calc
      ρ ≤ 2 * (r * R) := hρleTwotarget
      _ ≤ 2 * (1 / 8) := mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = 1 / 4 := by norm_num
  have hρ1 : ρ < 1 := lt_of_le_of_lt hρleQuarter (by norm_num)
  have hrρ : r < ρ := lt_of_le_of_lt hrTarget hρgtTarget
  have hEnvelopeρ := hEnvelopeQ ρ hrρ hρ1
  obtain ⟨hψupperρ, _hprofileMassρ⟩ := hgeom ρ hρpos hρ1
  let Ainc : ℝ := Cproj * T * (2 : ℝ) ^ (s + ε)
  have hAinc : 0 ≤ Ainc := by
    dsimp [Ainc]
    exact mul_nonneg (mul_nonneg hCproj.le hT)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  have hstep : ∀ j : ℕ, j < N →
      |q ((2 : ℝ) ^ j * r) - q ((2 : ℝ) ^ (j + 1) * r)| ≤
        Ainc * ((2 : ℝ) ^ j * r) ^ ε := by
    intro j hj
    let σ : ℝ := (2 : ℝ) ^ j * r
    have hσpos : 0 < σ := by
      dsimp [σ]
      positivity
    have hσle : r ≤ σ := by
      dsimp only [σ]
      have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right hp hr.le)
    have hjpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (Nat.succ_le_of_lt hj)
    have h2σeq : 2 * σ = (2 : ℝ) ^ (j + 1) * r := by
      dsimp [σ]
      rw [pow_succ]
      ring
    have h2σpos : 0 < 2 * σ := mul_pos (by norm_num) hσpos
    have h2σleρ : 2 * σ ≤ ρ := by
      dsimp only [ρ]
      rw [h2σeq]
      exact mul_le_mul_of_nonneg_right hjpow hr.le
    have h2σ1 : 2 * σ < 1 := lt_of_le_of_lt h2σleρ hρ1
    have hrσ : r < 2 * σ := by linarith only [hσle, hσpos]
    have hσ1 : σ < 1 := by
      have : σ ≤ 2 * σ := by linarith only [hσpos]
      exact lt_of_le_of_lt this h2σ1
    obtain ⟨hψupperσ, hprofileMassσ⟩ := hgeom σ hσpos hσ1
    obtain ⟨Aσ, hAσmeas, hAσsub, hAσreal, hψlowerσ⟩ := hprofileMassσ
    have hQ2σ : Q (2 * σ) ⊆ Q 1 := hQmono h2σpos.le (le_of_lt h2σ1)
    have hu2σ : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (Q (2 * σ))) :=
      huQ1.mono_measure (Measure.restrict_mono_set _ hQ2σ)
    have hB2σ : ball (0 : Space d) (2 * σ) ⊆ ball 0 1 :=
      Metric.ball_subset_ball (le_of_lt h2σ1)
    have hψ2σ : MemLp ψ 2
        ((volume : Measure (Space d)).restrict (ball (0 : Space d) (2 * σ))) :=
      hψ.mono_measure (Measure.restrict_mono_set _ hB2σ)
    have henv2σ := hEnvelopeQ (2 * σ) hrσ h2σ1
    have hproj := hprojection (r := σ) (R := 2 * σ) hσpos
      (by linarith only [hσpos])
      u hu2σ ψ hψ2σ Aσ hAσmeas hAσsub hAσreal hψlowerσ hψupperσ
    dsimp only at hproj
    have hprojStep := hproj (T * (2 * σ) ^ (s + ε))
      (mul_nonneg hT (Real.rpow_nonneg h2σpos.le _)) henv2σ
    have hprojStep' :
        |q σ - q (2 * σ)| ≤
          Cproj * (T * (2 * σ) ^ (s + ε)) * σ ^ (-s) := by
      simpa only [q] using hprojStep
    have hscale := projectionLocalGrowth_power_scale (s := s) (ε := ε) hσpos
    have hinc : |q σ - q (2 * σ)| ≤ Ainc * σ ^ ε := by
      calc
        _ ≤ Cproj * (T * (2 * σ) ^ (s + ε)) * σ ^ (-s) := hprojStep'
        _ = Ainc * σ ^ ε := by
          calc
            _ = Cproj * T * ((2 * σ) ^ (s + ε) * σ ^ (-s)) := by ring
            _ = Ainc * σ ^ ε := by
              rw [hscale]
              dsimp [Ainc]
              ring
    simpa only [h2σeq] using hinc
  have htel := dyadic_coefficient_telescoping_bound hε hr hAinc N q hstep
  have htelρ : |q ρ - q r| ≤ (Ainc / ((2 : ℝ) ^ ε - 1)) * ρ ^ ε := by
    rw [abs_sub_comm]
    exact htel
  have hres := ae_restrict_of_ae_restrict_of_subset
    (hQmono htargetPos.le hρgtTarget.le) hEnvelopeρ
  have hψbounds := ae_restrict_of_ae_restrict_of_subset
    (ball_subset_ball hρgtTarget.le) hψupperρ
  have hchange := projectionLocalGrowth_change_coefficient u ψ measure_Ioo_lt_top.ne hρpos
    (div_nonneg hAinc hden.le) hres hψbounds htelρ
  have hcoeff : T + Ainc / ((2 : ℝ) ^ ε - 1) * P = T * (1 + Dproj) := by
    dsimp only [Ainc, Dproj, Bexp]
    ring
  rw [hcoeff] at hchange
  have hρpowBound : ρ ^ (s + ε) ≤ Bexp * (r * R) ^ (s + ε) := by
    dsimp only [Bexp]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) htargetPos.le]
    exact Real.rpow_le_rpow hρpos.le hρleTwotarget (by positivity)
  have hscaled := mul_le_mul_of_nonneg_left hρpowBound (mul_nonneg hT hK.le)
  exact hchange.mono fun _ hz => (hz.trans hscaled).trans_eq (by dsimp only [C]; ring)

end MathLeanDirichletHeatKernelBounds.Internal

end
