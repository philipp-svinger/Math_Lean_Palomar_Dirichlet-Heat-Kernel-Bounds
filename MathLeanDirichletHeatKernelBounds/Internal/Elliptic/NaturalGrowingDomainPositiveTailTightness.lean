/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryPhysicalTailBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Eventual weighted-tail tightness from positivity, physical harmonicity,
and one common subcritical growth estimate on each fixed ball. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology InnerProductSpace

private theorem ngptt_ratio_bound (a A b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hcb : c ≤ A * b) :
    a / b ≤ A * (a / c) := by
  calc
    a / b ≤ (A * a) / c := by
      apply (div_le_div_iff₀ hb hc).2
      calc
        a * c ≤ a * (A * b) := mul_le_mul_of_nonneg_left hcb ha
        _ = (A * a) * b := by ring
    _ = A * (a / c) := by ring

private theorem ngptt_exterior_weight_le_tail
    {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (r : ℝ) (hr : 0 < r) (center : Space d) (hcenter : ‖center‖ ≤ 32 * r)
    (u : Space d → ℝ) :
    weightedTailNorm s ((ball (0 : Space d) (64 * r))ᶜ.indicator u) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s) / r ^ (2 * s)) *
        tail s r center (fun z : SpaceTime d => u z.2) 0 := by
  classical
  let N : ℝ := (d : ℝ) + 2 * s
  let A : ℝ := (2 : ℝ) ^ N
  let E : Set (Space d) := (ball 0 (64 * r))ᶜ
  let G : Set (Space d) := (ball center r)ᶜ
  let F : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal (|u y| / ‖y - center‖ ^ N)
  have hN : 0 ≤ N := add_nonneg (Nat.cast_nonneg d)
    (mul_nonneg (by norm_num) hs0.le)
  have hA : 0 ≤ A := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) N).le
  have hp : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hpoint (y : Space d) :
      ENNReal.ofReal (|(E.indicator u) y| / (1 + ‖y‖) ^ N) ≤
        ENNReal.ofReal A * (G.indicator F) y := by
    by_cases hy : y ∈ E
    · have hyNorm : 64 * r ≤ ‖y‖ := by
        apply le_of_not_gt
        intro hh
        exact hy (mem_ball.mpr (by simpa only [dist_zero_right] using hh))
      have htri : ‖y‖ ≤ ‖y - center‖ + ‖center‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - center) center
      have hdist : r ≤ ‖y - center‖ := by
        linarith only [hyNorm, htri, hcenter, hr]
      have hyG : y ∈ G := by
        intro hh
        have hlt : ‖y - center‖ < r := by simpa only [mem_ball, dist_eq_norm] using hh
        exact (not_lt_of_ge hdist) hlt
      have hupper : ‖y - center‖ ≤ 2 * (1 + ‖y‖) := by
        have hh := norm_sub_le y center
        linarith only [hh, hcenter, hyNorm, hr]
      have hpow : ‖y - center‖ ^ N ≤ A * (1 + ‖y‖) ^ N := by
        have hh := Real.rpow_le_rpow (norm_nonneg (y - center)) hupper hN
        simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
          (by positivity : 0 ≤ 1 + ‖y‖), A] using hh
      have hratio : |u y| / (1 + ‖y‖) ^ N ≤ A * (|u y| / ‖y - center‖ ^ N) :=
        ngptt_ratio_bound _ _ _ _ (abs_nonneg _) (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_pos_of_pos (lt_of_lt_of_le hr hdist) _) hpow
      rw [Set.indicator_of_mem hy, Set.indicator_of_mem hyG]
      exact (ENNReal.ofReal_le_ofReal hratio).trans_eq (ENNReal.ofReal_mul hA)
    · rw [Set.indicator_of_notMem hy]
      simp only [abs_zero, zero_div, ENNReal.ofReal_zero]
      exact bot_le
  have hcancel : (A / r ^ (2 * s)) * r ^ (2 * s) = A := div_mul_cancel₀ A hp.ne'
  have hcoeff : ENNReal.ofReal (A / r ^ (2 * s)) * ENNReal.ofReal (r ^ (2 * s)) =
      ENNReal.ofReal A := by
    rw [← ENNReal.ofReal_mul (div_nonneg hA hp.le), hcancel]
  calc
    weightedTailNorm s (E.indicator u) =
        ∫⁻ y, ENNReal.ofReal (|(E.indicator u) y| / (1 + ‖y‖) ^ N) := rfl
    _ ≤ ∫⁻ y, ENNReal.ofReal A * (G.indicator F) y := lintegral_mono hpoint
    _ = ENNReal.ofReal A * ∫⁻ y, (G.indicator F) y :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal A * ∫⁻ y in G, F y := by
      rw [lintegral_indicator (measurableSet_ball.compl : MeasurableSet G)]
    _ = ENNReal.ofReal (A / r ^ (2 * s)) *
        tail s r center (fun z : SpaceTime d => u z.2) 0 := by
      change ENNReal.ofReal A * (∫⁻ y in G, F y) =
        ENNReal.ofReal (A / r ^ (2 * s)) *
          (ENNReal.ofReal (r ^ (2 * s)) * ∫⁻ y in G, F y)
      rw [← hcoeff, mul_assoc]

private theorem ngptt_scale_identity (A Ct Cg β s r : ℝ) (hr : 0 < r) :
    (A / r ^ (2 * s)) * (Ct * (Cg * (34 * r) ^ β)) =
      (A * Ct * Cg * (34 : ℝ) ^ β) * r ^ (β - 2 * s) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 34) hr.le, Real.rpow_sub hr]
  ring

/-- Positive physical harmonicity on growing domains converts eventual local
subcritical growth into tightness for the literal weighted-tail norm. No
uniform tail budget or global prelimit growth bound is assumed. -/
theorem natural_growing_domain_positive_weighted_tail_tightness
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (Omega : ℕ → Set (Space d)) (_hOmega : ∀ n, IsOpen (Omega n))
    (rn : ℕ → ℝ) (hrn : Tendsto rn atTop atTop)
    (hcapture : ∀ Q : Set (Space d), IsCompact Q →
      Q ⊆ {x | 0 < inner ℝ x nu} → ∀ᶠ n : ℕ in atTop, Q ⊆ Omega n)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (un : ℕ → Space d → ℝ)
    (hcont : ∀ n, Continuous (un n))
    (hnonneg : ∀ n x, 0 ≤ un n x)
    (hlocal : ∀ n L, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (un n))
    (htail : ∀ n, weightedTailNorm s (un n) < ⊤)
    (heq : ∀ n, ∀ p : HsZero d s (Omega n ∩ ball (0 : Space d) (rn n)),
      energyForm (fun _ : ℝ => Kn n) 0 (un n) (Hs.toL2 s (p : Hs d s)) = 0)
    (β Cg : ℝ) (_hβ0 : 0 ≤ β) (hβ : β < 2 * s) (_hCg : 0 ≤ Cg)
    (hgrowth : ∀ R : ℝ, 1 ≤ R → ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ ball (0 : Space d) R, |un n x| ≤ Cg * R ^ β) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ᶠ n : ℕ in atTop,
        weightedTailNorm s ((ball (0 : Space d) R)ᶜ.indicator (un n)) ≤
          ENNReal.ofReal ε := by
  classical
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨Ct, hCt, hphysical⟩ :=
    elliptic_natural_stationary_physical_positive_tail_bound_exists hd hs0 hs1 hlower hupper
  let A : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let D : ℝ := A * Ct * Cg * (34 : ℝ) ^ β
  have hquant (r : ℝ) (hr1 : 1 ≤ r) : ∀ᶠ n : ℕ in atTop,
      weightedTailNorm s ((ball (0 : Space d) (64 * r))ᶜ.indicator (un n)) ≤
        ENNReal.ofReal (D * r ^ (β - 2 * s)) := by
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one hr1
    let center : Space d := (32 * r) • nu
    have hcnorm : ‖center‖ = 32 * r := by
      simp only [center, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 32) hr), hnu, mul_one]
    have hcinner : inner ℝ center nu = 32 * r := by
      simp only [center, real_inner_smul_left, real_inner_self_eq_norm_sq, hnu, one_pow, mul_one]
    have hclosedH : closedBall center (20 * r) ⊆ {x | 0 < inner ℝ x nu} := by
      intro y hy
      have hydist : ‖y - center‖ ≤ 20 * r := by
        simpa only [mem_closedBall, dist_eq_norm] using hy
      have habs := abs_real_inner_le_norm (y - center) nu
      rw [hnu, mul_one, inner_sub_left, hcinner] at habs
      have hlow := neg_le_of_abs_le habs
      change 0 < inner ℝ y nu
      linarith only [hlow, hydist, hr]
    have hcap := hcapture (closedBall center (20 * r)) (isCompact_closedBall _ _) hclosedH
    have hrad : ∀ᶠ n : ℕ in atTop, 53 * r ≤ rn n :=
      hrn.eventually (eventually_ge_atTop (53 * r))
    have hgrow := hgrowth (34 * r) (by linarith only [hr1])
    filter_upwards [hcap, hrad, hgrow] with n hncap hnrad hngrow
    have hsub : ball center (16 * (8 * r) / 7) ⊆
        Omega n ∩ ball (0 : Space d) (rn n) := by
      intro y hy
      have hydist : ‖y - center‖ < 16 * (8 * r) / 7 := by
        simpa only [mem_ball, dist_eq_norm] using hy
      have htriangle : ‖y‖ ≤ ‖y - center‖ + ‖center‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - center) center
      refine ⟨hncap ?_, ?_⟩
      · apply mem_closedBall.mpr
        rw [dist_eq_norm]
        linarith only [hydist, hr]
      · apply mem_ball.mpr
        rw [dist_zero_right]
        rw [hcnorm] at htriangle
        linarith only [hydist, htriangle, hnrad, hr]
    have hform : ∀ p : HsZero d s (ball center (16 * (8 * r) / 7)),
        energyForm (fun _ : ℝ => Kn n) 0 (un n) (Hs.toL2 s (p : Hs d s)) = 0 := by
      intro p
      have hcoe : (HsZero.mono s hsub p : Hs d s) = (p : Hs d s) := by
        unfold HsZero.mono
        exact Submodule.coe_inclusion _ p
      have hh := heq n (HsZero.mono s hsub p)
      rw [hcoe] at hh
      exact hh
    have hphysicalN := hphysical center (8 * r) (mul_pos (by norm_num) hr)
      (Kn n) (hK n) (un n) (hcont n) (hlocal n) (htail n) hform
      (Filter.Eventually.of_forall (hnonneg n))
    have hdivide : (8 * r) / 8 = r := by ring
    rw [hdivide] at hphysicalN
    have hballpos : 0 < (volume : Measure (Space d)) (ball center r) :=
      Metric.measure_ball_pos volume center hr
    obtain ⟨y, hy, hyTail⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hballpos.ne' hphysicalN.2
    have hyNorm : ‖y‖ < 34 * r := by
      have hydist : ‖y - center‖ < r := by simpa only [mem_ball, dist_eq_norm] using hy
      have hh : ‖y‖ ≤ ‖y - center‖ + ‖center‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - center) center
      rw [hcnorm] at hh
      linarith only [hydist, hh, hr]
    have hyGrow : un n y ≤ Cg * (34 * r) ^ β :=
      (le_abs_self _).trans (hngrow y (mem_ball.mpr (by simpa only [dist_zero_right] using hyNorm)))
    have htailReal : (tail s r center (fun z : SpaceTime d => un n z.2) 0).toReal ≤
        Ct * (Cg * (34 * r) ^ β) :=
      hyTail.trans (mul_le_mul_of_nonneg_left hyGrow hCt.le)
    have htailENN : tail s r center (fun z : SpaceTime d => un n z.2) 0 ≤
        ENNReal.ofReal (Ct * (Cg * (34 * r) ^ β)) := by
      calc
        _ = ENNReal.ofReal (tail s r center (fun z : SpaceTime d => un n z.2) 0).toReal :=
          (ENNReal.ofReal_toReal hphysicalN.1.ne).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal htailReal
    have hA : 0 ≤ A := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hcoef : 0 ≤ A / r ^ (2 * s) :=
      div_nonneg hA (Real.rpow_nonneg hr.le _)
    calc
      _ ≤ ENNReal.ofReal (A / r ^ (2 * s)) *
          tail s r center (fun z : SpaceTime d => un n z.2) 0 :=
        ngptt_exterior_weight_le_tail hs0 r hr center hcnorm.le (un n)
      _ ≤ ENNReal.ofReal (A / r ^ (2 * s)) *
          ENNReal.ofReal (Ct * (Cg * (34 * r) ^ β)) :=
        mul_le_mul_of_nonneg_left htailENN (show (0 : ℝ≥0∞) ≤ _ from bot_le)
      _ = ENNReal.ofReal ((A / r ^ (2 * s)) * (Ct * (Cg * (34 * r) ^ β))) :=
        (ENNReal.ofReal_mul hcoef).symm
      _ = ENNReal.ofReal (D * r ^ (β - 2 * s)) := by
        rw [ngptt_scale_identity A Ct Cg β s r hr]
  have hdecayPower : Tendsto (fun r : ℝ => r ^ (β - 2 * s)) atTop (𝓝 0) := by
    have hh := tendsto_rpow_neg_atTop (sub_pos.mpr hβ)
    simpa only [neg_sub] using hh
  have hdecay : Tendsto (fun r : ℝ => D * r ^ (β - 2 * s)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hdecayPower.const_mul D
  intro ε hε
  have hsmall : ∀ᶠ r : ℝ in atTop, D * r ^ (β - 2 * s) < ε :=
    hdecay.eventually (gt_mem_nhds hε)
  obtain ⟨r, hr1, hrsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and hsmall).exists
  refine ⟨64 * r, mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one hr1), ?_⟩
  filter_upwards [hquant r hr1] with n hn
  exact hn.trans (ENNReal.ofReal_le_ofReal hrsmall.le)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
