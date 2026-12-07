/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local pointwise power bound controls the actual centered physical tail
at nearby centers, using a radial near-field integral and the literal global
weighted-tail norm for the far field. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

private lemma lpph_near_distance_bound {d : ℕ} {R : ℝ}
    (x₀ y : Space d) (hcenter : ‖x₀‖ ≤ 8 * R)
    (hdist : R ≤ ‖y - x₀‖) :
    ‖y‖ ≤ 9 * ‖y - x₀‖ := by
  have htriangle : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y - x₀) x₀
  calc
    ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := htriangle
    _ ≤ ‖y - x₀‖ + 8 * ‖y - x₀‖ :=
      add_le_add le_rfl (hcenter.trans
        (mul_le_mul_of_nonneg_left hdist (by norm_num : (0 : ℝ) ≤ 8)))
    _ = 9 * ‖y - x₀‖ := by ring

private lemma lpph_far_distance_bound {d : ℕ} {R : ℝ}
    (x₀ y : Space d) (_hR : 0 < R) (hRsmall : R ≤ 1 / 64)
    (hcenter : ‖x₀‖ ≤ 8 * R) (hy : 1 / 4 ≤ ‖y‖)
    (_hdist : R ≤ ‖y - x₀‖) :
    1 + ‖y‖ ≤ 10 * ‖y - x₀‖ := by
  have hxsmall : ‖x₀‖ ≤ 1 / 8 := by nlinarith
  have hxhalf : ‖x₀‖ ≤ ‖y‖ / 2 := by nlinarith
  have htriangle : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y - x₀) x₀
  have hdistLower : ‖y‖ / 2 ≤ ‖y - x₀‖ := by nlinarith
  have hyone : 1 ≤ 4 * ‖y‖ := by nlinarith
  have hfive : 1 + ‖y‖ ≤ 5 * ‖y‖ := by nlinarith
  nlinarith

private lemma lpph_near_power_bound {β r w : ℝ}
    (hβ : 0 ≤ β) (hr : 0 ≤ r) (hw : 0 ≤ w) (hbound : r ≤ 9 * w) :
    r ^ β ≤ 9 ^ β * w ^ β := by
  calc
    r ^ β ≤ (9 * w) ^ β := Real.rpow_le_rpow hr hbound hβ
    _ = 9 ^ β * w ^ β := Real.mul_rpow (by norm_num) hw

private lemma lpph_far_power_bound {N r w : ℝ}
    (hN : 0 ≤ N) (hr : 0 ≤ r) (hw : 0 ≤ w) (hbound : r ≤ 10 * w) :
    r ^ N ≤ 10 ^ N * w ^ N := by
  calc
    r ^ N ≤ (10 * w) ^ N := Real.rpow_le_rpow hr hbound hN
    _ = 10 ^ N * w ^ N := Real.mul_rpow (by norm_num) hw

private theorem local_power_tail_integrand_le
    {d : ℕ} {N β A R : ℝ} (hNnonneg : 0 ≤ N) (hβ0 : 0 ≤ β) (hA : 0 ≤ A)
    (u : Space d → ℝ) (hlocal : ∀ y ∈ ball (0 : Space d) (1 / 4), |u y| ≤ A * ‖y‖ ^ β)
    (hR : 0 < R) (hRsmall : R ≤ 1 / 64) (x₀ : Space d) (hcenter : ‖x₀‖ ≤ 8 * R) :
    ∀ y ∈ (ball x₀ R)ᶜ,
      ENNReal.ofReal (|u y| / ‖y - x₀‖ ^ N) ≤
        ENNReal.ofReal ((A * 9 ^ β) * ‖y - x₀‖ ^ (β - N)) +
          ENNReal.ofReal (10 ^ N * (|u y| / (1 + ‖y‖) ^ N)) := by
  let α : ℝ := 9 ^ β
  let γ : ℝ := 10 ^ N
  let a : ℝ := β - N
  let cNear : ℝ := A * α
  have hcNear : 0 ≤ cNear := by dsimp [cNear, α]; positivity
  have hγ : 0 < γ := by dsimp [γ]; positivity
  intro y hy
  change y ∉ ball x₀ R at hy
  have hdist : R ≤ ‖y - x₀‖ := by
    have hnot : ¬ ‖y - x₀‖ < R := by
      simpa only [mem_ball, dist_eq_norm] using hy
    exact le_of_not_gt hnot
  have hwpos : 0 < ‖y - x₀‖ := lt_of_lt_of_le hR hdist
  by_cases hyNear : y ∈ ball (0 : Space d) (1 / 4)
  · have hnorm := lpph_near_distance_bound x₀ y hcenter hdist
    have hpow := lpph_near_power_bound hβ0 (norm_nonneg y) hwpos.le hnorm
    have hnum : |u y| ≤ cNear * ‖y - x₀‖ ^ β := by
      calc
        |u y| ≤ A * ‖y‖ ^ β := hlocal y hyNear
        _ ≤ A * (α * ‖y - x₀‖ ^ β) :=
          mul_le_mul_of_nonneg_left hpow hA
        _ = cNear * ‖y - x₀‖ ^ β := by dsimp [cNear, α]; ring
    have hden : 0 < ‖y - x₀‖ ^ N := Real.rpow_pos_of_pos hwpos _
    have hquot : |u y| / ‖y - x₀‖ ^ N ≤
        cNear * ‖y - x₀‖ ^ a := by
      calc
        _ ≤ (cNear * ‖y - x₀‖ ^ β) / ‖y - x₀‖ ^ N :=
          div_le_div_of_nonneg_right hnum hden.le
        _ = cNear * (‖y - x₀‖ ^ β / ‖y - x₀‖ ^ N) := by rw [mul_div_assoc]
        _ = cNear * ‖y - x₀‖ ^ a := by
          rw [← Real.rpow_sub hwpos]
    have hsum : |u y| / ‖y - x₀‖ ^ N ≤
        cNear * ‖y - x₀‖ ^ a + γ * (|u y| / (1 + ‖y‖) ^ N) :=
      hquot.trans (le_add_of_nonneg_right (by positivity))
    calc
      _ ≤ ENNReal.ofReal
          (cNear * ‖y - x₀‖ ^ a + γ * (|u y| / (1 + ‖y‖) ^ N)) :=
        ENNReal.ofReal_le_ofReal hsum
      _ = _ := ENNReal.ofReal_add (by positivity) (by positivity)
  · have hybig : 1 / 4 ≤ ‖y‖ := by
      have hnot : ¬ ‖y‖ < 1 / 4 := by
        simpa only [mem_ball, dist_zero_right] using hyNear
      exact le_of_not_gt hnot
    have hfar := lpph_far_distance_bound x₀ y hR hRsmall hcenter hybig hdist
    have hpow := lpph_far_power_bound hNnonneg (by positivity)
      hwpos.le hfar
    have hweight : |u y| / ‖y - x₀‖ ^ N ≤
        γ * (|u y| / (1 + ‖y‖) ^ N) := by
      have hq1 : 0 < (1 + ‖y‖) ^ N := Real.rpow_pos_of_pos (by positivity) _
      have hq2 : 0 < ‖y - x₀‖ ^ N := Real.rpow_pos_of_pos hwpos _
      calc
        |u y| / ‖y - x₀‖ ^ N ≤
            (γ * |u y|) / (1 + ‖y‖) ^ N :=
          (div_le_div_iff₀ hq2 hq1).2 (by
            calc
              |u y| * (1 + ‖y‖) ^ N ≤
                  |u y| * (10 ^ N * ‖y - x₀‖ ^ N) :=
                mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
              _ = (γ * |u y|) * ‖y - x₀‖ ^ N := by dsimp [γ]; ring)
        _ = γ * (|u y| / (1 + ‖y‖) ^ N) := by ring
    have hsum : |u y| / ‖y - x₀‖ ^ N ≤
        cNear * ‖y - x₀‖ ^ a + γ * (|u y| / (1 + ‖y‖) ^ N) :=
      hweight.trans (le_add_of_nonneg_left (by positivity))
    calc
      _ ≤ ENNReal.ofReal
          (cNear * ‖y - x₀‖ ^ a + γ * (|u y| / (1 + ‖y‖) ^ N)) :=
        ENNReal.ofReal_le_ofReal hsum
      _ = _ := ENNReal.ofReal_add (by positivity) (by positivity)

/-- Uniformly control a physical tail from a pointwise power bound in the
unit quarter-ball and the existing weighted tail norm. The constant depends
only on dimension and the exponents, and is chosen before the profile. -/
theorem local_power_growth_physical_tail_bound_exists
    {d : ℕ} (hd : 0 < d) {s β : ℝ}
    (hs : 0 < s) (hβ0 : 0 ≤ β) (hβ2s : β < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Space d → ℝ) (A : ℝ), 0 ≤ A →
        weightedTailNorm s u < ⊤ →
        (∀ y ∈ ball (0 : Space d) (1 / 4), |u y| ≤ A * ‖y‖ ^ β) →
        ∀ R : ℝ, 0 < R → R ≤ 1 / 64 →
        ∀ x₀ : Space d, ‖x₀‖ ≤ 8 * R →
          tail s R x₀ (fun z : SpaceTime d => u z.2) 0 < ⊤ ∧
          (tail s R x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤
            C * (A + (weightedTailNorm s u).toReal) * R ^ β := by
  let N : ℝ := (d : ℝ) + 2 * s
  let α : ℝ := 9 ^ β
  let γ : ℝ := 10 ^ N
  let κ : ℝ :=
    (d : ℝ) * (volume : Measure (Space d)).real (ball (0 : Space d) 1) /
      (2 * s - β)
  let C : ℝ := α * κ + γ
  have hN : 0 < N := by
    dsimp [N]
    have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    linarith
  have hNnonneg : 0 ≤ N := hN.le
  have hden : 0 < 2 * s - β := by linarith
  have hα : 0 < α := by dsimp [α]; exact Real.rpow_pos_of_pos (by norm_num) β
  have hγ : 0 < γ := by dsimp [γ]; exact Real.rpow_pos_of_pos (by norm_num) N
  have hκ : 0 < κ := by
    dsimp [κ]
    exact div_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)) hden
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos (mul_pos hα hκ) hγ
  refine ⟨C, hC, ?_⟩
  intro u A hA htail hlocal R hR hRsmall x₀ hcenter
  have htailFinite :
      tail s R x₀ (fun z : SpaceTime d => u z.2) 0 < ⊤ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs htail x₀ R hR
  let Nreal : ℝ := (weightedTailNorm s u).toReal
  have hNreal : 0 ≤ Nreal := ENNReal.toReal_nonneg
  have hNrepr : weightedTailNorm s u = ENNReal.ofReal Nreal := by
    dsimp [Nreal]
    exact (ENNReal.ofReal_toReal htail.ne).symm
  have hRpowerNonneg : 0 ≤ R ^ (2 * s) := Real.rpow_nonneg hR.le _
  have hRbetaNonneg : 0 ≤ R ^ β := Real.rpow_nonneg hR.le _
  have hRpowerLe : R ^ (2 * s) ≤ R ^ β :=
    Real.rpow_le_rpow_of_exponent_ge hR (by linarith [hRsmall]) hβ2s.le
  have hscalePower : R ^ (2 * s) * R ^ (β - 2 * s) = R ^ β := by
    calc
      R ^ (2 * s) * R ^ (β - 2 * s) =
          R ^ ((2 * s) + (β - 2 * s)) := by rw [← Real.rpow_add hR]
      _ = R ^ β := by congr 1; ring
  let a : ℝ := β - N
  let cNear : ℝ := A * α
  have ha : a < -(d : ℝ) := by dsimp [a, N]; linarith
  have hcNear : 0 ≤ cNear := by dsimp [cNear]; positivity
  have hbaseMeas : Measurable (fun y : Space d =>
      ENNReal.ofReal (‖y - x₀‖ ^ a)) := by fun_prop
  have hmodelMeas : Measurable (fun y : Space d =>
      ENNReal.ofReal (cNear * ‖y - x₀‖ ^ a)) := by fun_prop
  have hradial :
      (∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ a)) =
        ENNReal.ofReal
          ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
            (R ^ (β - 2 * s) / (2 * s - β))) := by
    rw [lintegral_norm_rpow_compl_ball hd ha x₀ hR]
    congr 1
    have hexp : (d : ℝ) + a = β - 2 * s := by dsimp [a, N]; ring
    have hdenom : -(d : ℝ) - a = 2 * s - β := by dsimp [a, N]; ring
    rw [hexp, hdenom]
  have hmodelIntegral :
      (∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (cNear * ‖y - x₀‖ ^ a)) =
        ENNReal.ofReal (cNear * κ * R ^ (β - 2 * s)) := by
    calc
      _ = ∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal cNear * ENNReal.ofReal (‖y - x₀‖ ^ a) := by
        apply lintegral_congr_ae
        filter_upwards [] with y
        exact ENNReal.ofReal_mul hcNear
      _ = ENNReal.ofReal cNear *
          (∫⁻ y in (ball x₀ R)ᶜ, ENNReal.ofReal (‖y - x₀‖ ^ a)) :=
        lintegral_const_mul _ hbaseMeas
      _ = ENNReal.ofReal
          (cNear * ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
            (R ^ (β - 2 * s) / (2 * s - β)))) := by
        rw [hradial, ← ENNReal.ofReal_mul hcNear]
      _ = ENNReal.ofReal (cNear * κ * R ^ (β - 2 * s)) := by
        congr 1
        dsimp [κ]
        field_simp [hden.ne']
  let Cext : Set (Space d) := (ball x₀ R)ᶜ
  have hfarIntegral :
      (∫⁻ y in Cext, ENNReal.ofReal
        (γ * (|u y| / (1 + ‖y‖) ^ N))) ≤
        ENNReal.ofReal γ * weightedTailNorm s u := by
    calc
      _ = ENNReal.ofReal γ *
          (∫⁻ y in Cext, ENNReal.ofReal
            (|u y| / (1 + ‖y‖) ^ N)) := by
        simp_rw [ENNReal.ofReal_mul hγ.le]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal γ * weightedTailNorm s u := by
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        unfold weightedTailNorm
        simpa only [N, Measure.restrict_univ] using
          (lintegral_mono_set (μ := (volume : Measure (Space d)))
            (f := fun y => ENNReal.ofReal (|u y| / (1 + ‖y‖) ^ N))
            (Set.subset_univ Cext))
  have hpointwise := local_power_tail_integrand_le hNnonneg hβ0 hA u hlocal hR hRsmall x₀ hcenter
  have hintegral :
      (∫⁻ y in Cext, ENNReal.ofReal (|u y| / ‖y - x₀‖ ^ N)) ≤
        ENNReal.ofReal (cNear * κ * R ^ (β - 2 * s)) +
          ENNReal.ofReal γ * weightedTailNorm s u := by
    have hpointAE : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Cext,
        ENNReal.ofReal (|u y| / ‖y - x₀‖ ^ N) ≤
          ENNReal.ofReal (cNear * ‖y - x₀‖ ^ a) +
            ENNReal.ofReal (γ * (|u y| / (1 + ‖y‖) ^ N)) := by
      filter_upwards [ae_restrict_mem (show MeasurableSet Cext by
        dsimp [Cext]; exact measurableSet_ball.compl)] with y hy
      exact hpointwise y hy
    calc
      _ ≤ ∫⁻ y in Cext,
          (ENNReal.ofReal (cNear * ‖y - x₀‖ ^ a) +
            ENNReal.ofReal (γ * (|u y| / (1 + ‖y‖) ^ N))) :=
        lintegral_mono_ae hpointAE
      _ = (∫⁻ y in Cext, ENNReal.ofReal (cNear * ‖y - x₀‖ ^ a)) +
          (∫⁻ y in Cext,
            ENNReal.ofReal (γ * (|u y| / (1 + ‖y‖) ^ N))) := by
        rw [lintegral_add_left hmodelMeas]
      _ ≤ ENNReal.ofReal (cNear * κ * R ^ (β - 2 * s)) +
          ENNReal.ofReal γ * weightedTailNorm s u :=
        add_le_add (le_of_eq hmodelIntegral) hfarIntegral
  have htotalNonneg :
      0 ≤ cNear * κ * R ^ β + γ * Nreal * R ^ (2 * s) := by positivity
  have hscaleRadial :
      R ^ (2 * s) * (cNear * κ * R ^ (β - 2 * s)) =
        cNear * κ * R ^ β := by
    calc
      _ = cNear * κ * (R ^ (2 * s) * R ^ (β - 2 * s)) := by ring
      _ = cNear * κ * R ^ ((2 * s) + (β - 2 * s)) := by
        rw [← Real.rpow_add hR]
      _ = _ := by congr 1; ring_nf
  have hrealCoefficient :
      cNear * κ + γ * Nreal ≤ (α * κ + γ) * (A + Nreal) := by
    have hcross₁ : 0 ≤ (α * κ) * Nreal := mul_nonneg (mul_nonneg hα.le hκ.le) hNreal
    have hcross₂ : 0 ≤ γ * A := mul_nonneg hγ.le hA
    dsimp [cNear]
    nlinarith [hcross₁, hcross₂]
  have hrealBound :
      cNear * κ * R ^ β + γ * Nreal * R ^ (2 * s) ≤
        C * (A + Nreal) * R ^ β := by
    have hgammaN : 0 ≤ γ * Nreal := mul_nonneg hγ.le hNreal
    calc
      _ ≤ cNear * κ * R ^ β + γ * Nreal * R ^ β :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hRpowerLe hgammaN)
      _ = (cNear * κ + γ * Nreal) * R ^ β := by ring
      _ ≤ C * (A + Nreal) * R ^ β := by
        dsimp [C]
        exact mul_le_mul_of_nonneg_right hrealCoefficient hRbetaNonneg
  have htailENN :
      tail s R x₀ (fun z : SpaceTime d => u z.2) 0 ≤
        ENNReal.ofReal
          (cNear * κ * R ^ β + γ * Nreal * R ^ (2 * s)) := by
    unfold tail
    calc
      _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
          (ENNReal.ofReal (cNear * κ * R ^ (β - 2 * s)) +
            ENNReal.ofReal γ * weightedTailNorm s u) :=
        mul_le_mul_of_nonneg_left hintegral bot_le
      _ = ENNReal.ofReal
          (cNear * κ * R ^ β + γ * Nreal * R ^ (2 * s)) := by
        rw [hNrepr, ← ENNReal.ofReal_mul hγ.le,
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg hγ.le hNreal),
          ← ENNReal.ofReal_mul hRpowerNonneg]
        congr 1
        rw [mul_add, hscaleRadial]
        ring
  have hfinalENN :
      tail s R x₀ (fun z : SpaceTime d => u z.2) 0 ≤
        ENNReal.ofReal (C * (A + Nreal) * R ^ β) :=
    htailENN.trans (ENNReal.ofReal_le_ofReal hrealBound)
  have hfinalReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinalENN
  have htailReal :
      (tail s R x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤
        C * (A + Nreal) * R ^ β := by
    have hNN : 0 ≤ C * (A + Nreal) * R ^ β :=
      mul_nonneg (mul_nonneg hC.le (add_nonneg hA hNreal)) hRbetaNonneg
    rw [ENNReal.toReal_ofReal hNN] at hfinalReal
    exact hfinalReal
  exact ⟨htailFinite, by simpa only [Nreal] using htailReal⟩

end MathLeanDirichletHeatKernelBounds.Internal
