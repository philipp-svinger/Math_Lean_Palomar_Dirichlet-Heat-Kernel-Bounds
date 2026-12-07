/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedBlowupScaleNontrivial
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedOptimalHolder
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Global order-s bounds for an already chosen locally uniform bounded-minimum
blow-up limit with local prelimit monotonicity and zero-left geometry. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

private theorem monotoneBlowup_norm (x : Space 1) : ‖x‖ = |x 0| := by
  have hx : x = (PiLp.single 2 (0 : Fin 1) (x 0) : Space 1) := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  calc
    ‖x‖ = ‖(PiLp.single 2 (0 : Fin 1) (x 0) : Space 1)‖ := congrArg norm hx
    _ = |x 0| := by rw [PiLp.norm_single, Real.norm_eq_abs]

/-- Every already chosen locally uniform normalized limit of the stated
actual bounded minimum family is globally nonnegative, zero on the left,
coordinate-monotone and uniformly C^s, with structural two-sided x^s bounds
on the positive half-line. No further subsequence or kernel is selected. -/
theorem onePhase_bounded_monotone_blowup_limit_bounds_exists
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (M : ℝ) (hM : 0 < M) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ K : ℕ → Space 1 → Space 1 → ℝ≥0∞,
        (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
      ∀ D : ℕ → Set (Space 1), (∀ n, IsOpen (D n)) →
        (∀ n, Bornology.IsBounded (D n)) →
        (∀ n, closedBall (0 : Space 1) 1 ⊆ D n) →
      ∀ u : ∀ n, InteractionLift 1 s (D n),
        (∀ n, ∀ z : InteractionLift 1 s (D n),
          (z : Space 1 → ℝ) =ᵐ[volume.restrict (D n)ᶜ] (u n : Space 1 → ℝ) →
          (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => K n) 0 (u n) (u n) q) +
              M * (volume (D n ∩ {x | 0 < u n x})).toReal ≤
            (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K n) 0 z z q) +
              M * (volume (D n ∩ {x | 0 < z x})).toReal) →
        (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
        (∀ n, ContinuousOn (u n : Space 1 → ℝ) (D n)) →
        (∀ n, u n 0 = 0) →
        (∀ n, (0 : Space 1) ∈ closure {x | 0 < u n x}) →
        (∀ n x, x ∈ D n → x 0 ≤ 0 → u n x = 0) →
        (∀ n x, x ∈ D n → ∀ y, y ∈ D n → x 0 ≤ y 0 → u n x ≤ u n y) →
      ∀ (R : ℕ → ℝ), (∀ n, 0 < R n) → Tendsto R atTop (𝓝 0) →
      ∀ v : Space 1 → ℝ,
        TendstoLocallyUniformly (fun n x => (R n ^ s)⁻¹ * u n (R n • x)) v atTop →
        (∀ x, 0 ≤ v x) ∧
        (∀ x, x 0 ≤ 0 → v x = 0) ∧
        (∀ x y, x 0 ≤ y 0 → v x ≤ v y) ∧
        (∀ x y, |v x - v y| ≤ C * ‖x - y‖ ^ s) ∧
        ∀ x, 0 < x 0 → c * (x 0) ^ s ≤ v x ∧ v x ≤ C * (x 0) ^ s := by
  classical
  obtain ⟨C, hC, hcsFactory⟩ := onePhase_bounded_minimizer_raw_cs_exists
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper M hM.le
  obtain ⟨c, hc, hheightFactory⟩ := onePhase_bounded_blowup_limit_scale_positive_point_exists
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper M hM
  refine ⟨c, C, hc, hC, ?_⟩
  intro K hK htrans D hDopen hDbounded hDunit u hminimum hrange hcont hzero
    hfree hleft hmono R hR hRzero v hlocal
  let f : ℕ → Space 1 → ℝ := fun n x => (R n ^ s)⁻¹ * u n (R n • x)
  have hpoint (x : Space 1) : Tendsto (fun n => f n x) atTop (𝓝 (v x)) :=
    (hlocal.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hnonneg : ∀ x, 0 ≤ v x := by
    intro x
    apply ge_of_tendsto (hpoint x)
    exact Filter.Eventually.of_forall fun n =>
      mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos (hR n) s).le) (hrange n _).1
  have hhalf (x : Space 1) : ∀ᶠ n : ℕ in atTop, R n • x ∈ ball (0 : Space 1) (1 / 2 : ℝ) := by
    have hscale : Tendsto (fun n => R n * ‖x‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRzero.mul_const ‖x‖
    filter_upwards [hscale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn
    simpa only [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hR n)] using hn
  have hinside (x : Space 1) : ∀ᶠ n : ℕ in atTop, R n • x ∈ D n := by
    filter_upwards [hhalf x] with n hn
    apply hDunit n
    have hnorm : ‖R n • x‖ < (1 / 2 : ℝ) := by
      simpa only [mem_ball, dist_zero_right] using hn
    change dist (R n • x) 0 ≤ 1
    rw [dist_zero_right]
    linarith only [hnorm]
  have hvleft : ∀ x, x 0 ≤ 0 → v x = 0 := by
    intro x hx
    have heventual : ∀ᶠ n : ℕ in atTop, f n x = 0 := by
      filter_upwards [hinside x] with n hn
      have hcoord : (R n • x) 0 ≤ 0 := by
        simpa only [PiLp.smul_apply, smul_eq_mul] using
          mul_nonpos_of_nonneg_of_nonpos (hR n).le hx
      change (R n ^ s)⁻¹ * u n (R n • x) = 0
      rw [hleft n (R n • x) hn hcoord, mul_zero]
    exact le_antisymm (le_of_tendsto (hpoint x) (heventual.mono fun n hn => hn.le)) (hnonneg x)
  have hvmono : ∀ x y, x 0 ≤ y 0 → v x ≤ v y := by
    intro x y hxy
    apply le_of_tendsto_of_tendsto (hpoint x) (hpoint y)
    filter_upwards [hinside x, hinside y] with n hx hy
    have hcoord : (R n • x) 0 ≤ (R n • y) 0 := by
      simpa only [PiLp.smul_apply, smul_eq_mul] using
        mul_le_mul_of_nonneg_left hxy (hR n).le
    exact mul_le_mul_of_nonneg_left (hmono n (R n • x) hx (R n • y) hy hcoord)
      (inv_nonneg.mpr (Real.rpow_pos_of_pos (hR n) s).le)
  have hvcs : ∀ x y, |v x - v y| ≤ C * ‖x - y‖ ^ s := by
    intro x y
    have heventual : ∀ᶠ n : ℕ in atTop, |f n x - f n y| ≤ C * ‖x - y‖ ^ s := by
      filter_upwards [hhalf x, hhalf y] with n hx hy
      have hpre := hcsFactory (K n) (hK n) (htrans n) (D n) (hDopen n)
        (hDbounded n) (hDunit n) (u n) (hminimum n) (hrange n) (hcont n)
        (R n • x) hx (R n • y) hy
      have hp : 0 < R n ^ s := Real.rpow_pos_of_pos (hR n) s
      calc
        |f n x - f n y| = (R n ^ s)⁻¹ * |u n (R n • x) - u n (R n • y)| := by
          change |(R n ^ s)⁻¹ * u n (R n • x) - (R n ^ s)⁻¹ * u n (R n • y)| = _
          rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hp)]
        _ ≤ (R n ^ s)⁻¹ * (C * ‖R n • x - R n • y‖ ^ s) :=
          mul_le_mul_of_nonneg_left hpre (inv_nonneg.mpr hp.le)
        _ = C * ‖x - y‖ ^ s := by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hR n),
            Real.mul_rpow (hR n).le (norm_nonneg (x - y))]
          calc
            (R n ^ s)⁻¹ * (C * (R n ^ s * ‖x - y‖ ^ s)) =
                ((R n ^ s)⁻¹ * R n ^ s) * (C * ‖x - y‖ ^ s) := by ring
            _ = _ := by rw [inv_mul_cancel₀ hp.ne', one_mul]
    exact le_of_tendsto ((hpoint x).sub (hpoint y)).abs heventual
  have hvzero : v 0 = 0 := hvleft 0 (by simp)
  have hheight := hheightFactory K hK htrans D hDopen hDbounded hDunit u hminimum
    hrange hcont hzero hfree R hR hRzero v hlocal
  refine ⟨hnonneg, hvleft, hvmono, hvcs, ?_⟩
  intro x hx
  obtain ⟨q, hq, hqheight⟩ := hheight (x 0) hx
  have hqvpos : 0 < v q := (mul_pos hc (Real.rpow_pos_of_pos hx s)).trans_le hqheight
  have hqpos : 0 < q 0 := by
    by_contra hnot
    have hqzero := hvleft q (le_of_not_gt hnot)
    rw [hqzero] at hqvpos
    exact (lt_irrefl (0 : ℝ)) hqvpos
  have hqcoord : q 0 < x 0 := by
    have hqn : ‖q‖ < x 0 := by simpa only [mem_ball, dist_zero_right] using hq
    simpa only [monotoneBlowup_norm, abs_of_pos hqpos] using hqn
  refine ⟨hqheight.trans (hvmono q x hqcoord.le), ?_⟩
  calc
    v x = |v x - v 0| := by rw [hvzero, sub_zero, abs_of_nonneg (hnonneg x)]
    _ ≤ C * ‖x - 0‖ ^ s := hvcs x 0
    _ = C * (x 0) ^ s := by rw [sub_zero, monotoneBlowup_norm, abs_of_pos hx]

end MathLeanDirichletHeatKernelBounds.Internal
