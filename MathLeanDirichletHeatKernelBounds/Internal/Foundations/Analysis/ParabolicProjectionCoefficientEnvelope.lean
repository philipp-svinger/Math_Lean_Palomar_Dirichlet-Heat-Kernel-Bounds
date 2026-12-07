/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionDyadicLocalGrowth

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed-radius lower-profile point converts a strict residual envelope
into a bound for the literal base-scale coefficient. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

theorem parabolic_projection_base_coefficient_bound_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ),
        MemLp u 2 ((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1)) →
        (∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1)), |u z| ≤ 1) →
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
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / 8 →
      ∀ T : ℝ, 1 ≤ T →
      (∀ ρ : ℝ, r < ρ → ρ < 1 →
        ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
          (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
          |u z -
            ((∫ t in Ioo (-(ρ ^ (2 * s))) 0,
                ∫ x in ball (0 : Space d) ρ, u (t, x) * ψ x) /
              (ρ ^ (2 * s) *
                ∫ x in ball (0 : Space d) ρ, ψ x ^ 2)) * ψ z.2| ≤
            T * ρ ^ (s + ε)) →
      |(∫ t in Ioo (-(r ^ (2 * s))) 0,
          ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
        (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)| ≤ C * T := by
  obtain ⟨Cnear, hCnear, hnear⟩ :=
    parabolic_projection_strict_envelope_local_growth_exists hd hs hε hP hm ha
  let b : ℝ := 1 / 8
  let bpow : ℝ := b ^ (s + ε)
  let den : ℝ := m * b ^ s
  let C : ℝ := (Cnear * bpow + 1) / den
  have hb : 0 < b := by norm_num [b]
  have hb1 : b < 1 := by norm_num [b]
  have hbpow : 0 < bpow := by
    dsimp [bpow]
    exact Real.rpow_pos_of_pos hb _
  have hden : 0 < den := by
    dsimp [den]
    exact mul_pos hm (Real.rpow_pos_of_pos hb s)
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (add_pos (mul_pos hCnear hbpow) zero_lt_one) hden
  refine ⟨C, hC, ?_⟩
  intro u hu huBound ψ hψ hgeom r hr hrle T hT hEnvelope
  have hTnonneg : 0 ≤ T := le_trans (by norm_num) hT
  let q : ℝ :=
    (∫ t in Ioo (-(r ^ (2 * s))) 0,
      ∫ x in ball (0 : Space d) r, u (t, x) * ψ x) /
      (r ^ (2 * s) * ∫ x in ball (0 : Space d) r, ψ x ^ 2)
  let Q : ℝ → Set (SpaceTime d) := fun ρ =>
    Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ
  have hQmono {ρ σ : ℝ} (hρ : 0 ≤ ρ) (hρσ : ρ ≤ σ) : Q ρ ⊆ Q σ := by
    have hpow : ρ ^ (2 * s) ≤ σ ^ (2 * s) :=
      Real.rpow_le_rpow hρ hρσ (by positivity)
    intro z hz
    exact ⟨⟨lt_of_le_of_lt (neg_le_neg hpow) hz.1.1, hz.1.2⟩,
      Metric.ball_subset_ball hρσ hz.2⟩
  let R : ℝ := b / r
  have hR1 : 1 ≤ R := by
    dsimp [R]
    apply (le_div_iff₀ hr).2
    simpa [b] using hrle
  have hrR : r * R = b := by
    dsimp [R]
    field_simp [ne_of_gt hr]
  have hlocal := hnear u hu ψ hψ hgeom hr hR1
    (show r * R ≤ 1 / 8 from hrR.le) T hTnonneg hEnvelope
  have hlocalB : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q b)),
      |u z - q * ψ z.2| ≤ Cnear * T * bpow := by
    simpa only [Q, q, hrR, bpow] using hlocal
  obtain ⟨hψupperB, hprofileB⟩ := hgeom b hb hb1
  obtain ⟨A, hAmeas, hAB, hAreal, hψlowerA⟩ := hprofileB
  have hBfinite : (volume : Measure (Space d)) (ball (0 : Space d) b) < ∞ :=
    (ball_volume_pos_finite (0 : Space d) hb).2
  have hAfinite : (volume : Measure (Space d)) A < ∞ :=
    (measure_mono hAB).trans_lt hBfinite
  have hArealpos : 0 < (volume : Measure (Space d)).real A :=
    lt_of_lt_of_le (mul_pos ha (Real.rpow_pos_of_pos hb (d : ℝ))) hAreal
  have hApos : 0 < (volume : Measure (Space d)) A := by
    by_contra h
    have hzero : (volume : Measure (Space d)) A = 0 :=
      le_antisymm (le_of_not_gt h) bot_le
    have hrealzero : (volume : Measure (Space d)).real A = 0 := by
      rw [Measure.real_def, hzero]
      simp
    rw [hrealzero] at hArealpos
    exact (lt_irrefl _) hArealpos
  let I : Set ℝ := Ioo (-(b ^ (2 * s))) 0
  let S : Set (SpaceTime d) := I ×ˢ A
  have hb2s : 0 < b ^ (2 * s) := Real.rpow_pos_of_pos hb _
  have hIpos : 0 < (volume : Measure ℝ) I := by
    dsimp [I]
    exact (Measure.measure_Ioo_pos (volume : Measure ℝ)).2
      (neg_lt_zero.mpr hb2s)
  have hIfinite : (volume : Measure ℝ) I < ∞ := by
    dsimp [I]
    exact measure_Ioo_lt_top
  have hSmeasurepos : 0 < (volume : Measure (SpaceTime d)) S := by
    change 0 < (volume : Measure (SpaceTime d)) (I ×ˢ A)
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hIpos.ne' hApos.ne'
  have hSpos : (volume : Measure (SpaceTime d)) S ≠ 0 := hSmeasurepos.ne'
  have hSb : S ⊆ Q b := by
    intro z hz
    exact ⟨hz.1, hAB hz.2⟩
  have hQb1 : Q b ⊆ Q 1 := hQmono hb.le (le_of_lt hb1)
  have hS1 : S ⊆ Q 1 := hSb.trans hQb1
  have hresS : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict S),
      |u z - q * ψ z.2| ≤ Cnear * T * bpow :=
    ae_restrict_of_ae_restrict_of_subset hSb hlocalB
  have huBoundQ1 : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Q 1)),
      |u z| ≤ 1 := by
    simpa [Q] using huBound
  have huBoundS : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict S),
      |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset hS1 huBoundQ1
  have hψlowerS : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict S),
      m * b ^ s ≤ ψ z.2 := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hψlowerA
  have hthree : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict S),
      |u z| ≤ 1 ∧
        (|u z - q * ψ z.2| ≤ Cnear * T * bpow ∧ m * b ^ s ≤ ψ z.2) := by
    filter_upwards [huBoundS, hresS, hψlowerS] with z huz hres hψz
    exact ⟨huz, hres, hψz⟩
  obtain ⟨z, hzS, ⟨huz, ⟨hres, hψz⟩⟩⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hSpos hthree
  have hdenpos : 0 < m * b ^ s := mul_pos hm (Real.rpow_pos_of_pos hb s)
  have hqψlower : |q| * (m * b ^ s) ≤ |q * ψ z.2| := by
    calc
      _ ≤ |q| * |ψ z.2| :=
        mul_le_mul_of_nonneg_left (le_trans hψz (le_abs_self _)) (abs_nonneg _)
      _ = |q * ψ z.2| := by rw [abs_mul]
  have htriangle : |q * ψ z.2| ≤ |u z - q * ψ z.2| + |u z| := by
    have heq : q * ψ z.2 = (q * ψ z.2 - u z) + u z := by ring
    calc
      |q * ψ z.2| = |(q * ψ z.2 - u z) + u z| := congrArg abs heq
      _ ≤ |q * ψ z.2 - u z| + |u z| := abs_add_le _ _
      _ = |u z - q * ψ z.2| + |u z| := by rw [abs_sub_comm]
  have hnumer : |q| * (m * b ^ s) ≤ Cnear * T * bpow + 1 := by
    calc
      _ ≤ |q * ψ z.2| := hqψlower
      _ ≤ |u z - q * ψ z.2| + |u z| := htriangle
      _ ≤ Cnear * T * bpow + 1 := add_le_add hres huz
  have hcoarse : Cnear * T * bpow + 1 ≤ (Cnear * bpow + 1) * T := by
    calc
      _ = Cnear * bpow * T + 1 := by ring
      _ ≤ Cnear * bpow * T + T := add_le_add le_rfl hT
      _ = (Cnear * bpow + 1) * T := by ring
  have hqbound : |q| ≤ ((Cnear * bpow + 1) * T) / (m * b ^ s) :=
    (le_div_iff₀ hdenpos).2 (le_trans hnumer hcoarse)
  calc
    _ = |q| := by simp [q]
    _ ≤ ((Cnear * bpow + 1) * T) / (m * b ^ s) := hqbound
    _ = C * T := by dsimp [C, den]; ring

end MathLeanDirichletHeatKernelBounds.Internal

end
