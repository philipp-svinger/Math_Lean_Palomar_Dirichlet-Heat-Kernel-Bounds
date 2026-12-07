/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalFirstDifferenceGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedBaseTranslationGain
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! A finite first-difference Besov iteration for globally translation-invariant kernels. The
joint spacetime bounds are uniform in spatial shifts. See the exponent iteration in
`Byun2023-main.tex`, lines 1390–1490. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A geometric scale chosen using s alone, before any PDE data. -/
private theorem finiteJoint_scale {s : ℝ} (hs : 0 < s) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ (1 : ℝ) / 2048 ∧
      κ ^ (2 * s) ≤ (1 : ℝ) / 4 := by
  let a : ℝ := (1 : ℝ) / 4096
  let κ : ℝ := min a (a ^ (1 / (2 * s)))
  have ha : 0 < a := by norm_num [a]
  have hs2 : 0 < 2 * s := by positivity
  have hκ : 0 < κ := lt_min ha (Real.rpow_pos_of_pos ha _)
  have hκa : κ ≤ a := min_le_left _ _
  have hpow : κ ^ (2 * s) ≤ a := by
    calc
      κ ^ (2 * s) ≤ (a ^ (1 / (2 * s))) ^ (2 * s) :=
        Real.rpow_le_rpow hκ.le (min_le_right _ _) hs2.le
      _ = a := by
        rw [← Real.rpow_mul ha.le, one_div, inv_mul_cancel₀ hs2.ne', Real.rpow_one]
  refine ⟨κ, hκ, ?_, ?_⟩
  · exact hκa.trans (by norm_num [a])
  · exact hpow.trans (by norm_num [a])

/-- Numerical facts for the prescribed cap, rather than an existentially
chosen alternative cap. -/
private theorem finiteJoint_exponents {s cap : ℝ}
    (hs : 0 < s) (hc : 0 < cap) (hcmax : cap < min (2 * s) 1) :
    let q : ℕ → ℝ := fun n => (n : ℝ) + 2
    let β : ℕ → ℝ := fun n => min cap (2 * s * ((n : ℝ) + 1) / ((n : ℝ) + 2))
    β 0 ≤ s ∧ ∀ n, 2 ≤ q n ∧ 0 < β n ∧ β n < 1 ∧
      β (n + 1) ≤ (2 * s + q n * β n) / (q n + 1) := by
  let q : ℕ → ℝ := fun n => (n : ℝ) + 2
  let raw : ℕ → ℝ := fun n => 2 * s * ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hc2 : cap < 2 * s := hcmax.trans_le (min_le_left _ _)
  have hc1 : cap < 1 := hcmax.trans_le (min_le_right _ _)
  have hq (n : ℕ) : 0 < q n + 1 := by dsimp [q]; positivity
  have hraw (n : ℕ) : 0 < raw n := by dsimp [raw]; positivity
  have hstep (n : ℕ) : raw (n + 1) = (2 * s + q n * raw n) / (q n + 1) := by
    dsimp [raw, q]
    push_cast
    have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (n : ℝ) + 3 ≠ 0 := by positivity
    have h12 : ((n : ℝ) + 1) + 2 ≠ 0 := by positivity
    have h21 : ((n : ℝ) + 2) + 1 ≠ 0 := by positivity
    field_simp [h2, h3, h12, h21]
    ring
  constructor
  · simpa only [Nat.cast_zero, zero_add, mul_one, mul_div_cancel_left₀ s (by norm_num : (2 : ℝ) ≠
      0)]
      using (min_le_right cap (2 * s * ((0 : ℝ) + 1) / ((0 : ℝ) + 2)))
  · intro n
    refine ⟨?_, lt_min hc (hraw n), (min_le_left _ _).trans_lt hc1, ?_⟩
    · dsimp [q]
      linarith only [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    · change min cap (raw (n + 1)) ≤ (2 * s + q n * min cap (raw n)) / (q n + 1)
      rcases le_total cap (raw n) with hcap | hr
      · rw [min_eq_left hcap]
        apply (min_le_left _ _).trans
        apply (le_div_iff₀ (hq n)).2
        nlinarith only [hc2]
      · rw [min_eq_right hr]
        exact (min_le_right _ _).trans_eq (hstep n)

/-- The induction input is derived from an actual finite joint norm, with
integrability established before the real integral or Fubini is used. -/
private theorem finiteJoint_nested_moment
    {d : ℕ} (I : Set ℝ) (B : Set (Space d)) (p A : ℝ)
    (hp : 0 < p) (hA : 0 ≤ A) (v : SpaceTime d → ℝ)
    (hv : MemLp v (ENNReal.ofReal p) (volume.restrict (I ×ˢ B)))
    (hb : eLpNorm v (ENNReal.ofReal p) (volume.restrict (I ×ˢ B)) ^ p ≤
      ENNReal.ofReal A) :
    (∫ t in I, ∫ x in B, |v (t, x)| ^ p) ≤ A := by
  obtain ⟨hi, heq⟩ := memLp_real_moment_integrable
    (volume.restrict (I ×ˢ B)) p hp v hv
  have hreal : (∫ z in I ×ˢ B, |v z| ^ p) ≤ A := by
    exact (ENNReal.ofReal_le_ofReal_iff hA).mp (heq.trans_le hb)
  rw [spacetime_restrict_eq_prod] at hi hreal
  rw [integral_prod _ hi] at hreal
  exact hreal

/-- Actual finite joint Besov bootstrap for every finite N. The scale and
constant precede the kernel and solution. Original extended tail ≤ 1 is the
only tail input; neither a moment recurrence nor any regularity is assumed. -/
theorem publicWeak_finite_joint_besov_bootstrap
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (capBeta : ℝ)
    (hcap : 0 < capBeta) (hcapmax : capBeta < min (2 * s) 1) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ (1 : ℝ) / 2048 ∧
      κ ^ (2 * s) ≤ (1 : ℝ) / 4 ∧
    let R : ℕ → ℝ := fun n => κ ^ (n + 1)
    let q : ℕ → ℝ := fun n => (n : ℝ) + 2
    let β : ℕ → ℝ := fun n =>
      min capBeta (2 * s * ((n : ℝ) + 1) / ((n : ℝ) + 2))
    ∀ N : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u ≤ 1 →
      ∀ h : Space d, ‖h‖ ≤ R N / 256 →
      let v : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
      MemLp v (ENNReal.ofReal (q N))
        (volume.restrict (Ioo (-(R N ^ (2 * s))) 0 ×ˢ ball 0 (R N / 2))) ∧
      eLpNorm v (ENNReal.ofReal (q N))
        (volume.restrict (Ioo (-(R N ^ (2 * s))) 0 ×ˢ ball 0 (R N / 2))) ^ q N ≤
          ENNReal.ofReal (C * ‖h‖ ^ (q N * β N)) := by
  obtain ⟨κ, hκ, hκsmall, hκtime⟩ := finiteJoint_scale hs0
  let R : ℕ → ℝ := fun n => κ ^ (n + 1)
  let q : ℕ → ℝ := fun n => (n : ℝ) + 2
  let β : ℕ → ℝ := fun n =>
    min capBeta (2 * s * ((n : ℝ) + 1) / ((n : ℝ) + 2))
  have hκ1 : κ ≤ 1 := hκsmall.trans (by norm_num)
  have hRpos (n : ℕ) : 0 < R n := pow_pos hκ _
  have hRκ (n : ℕ) : R n ≤ κ := by
    dsimp [R]
    rw [pow_succ]
    exact mul_le_of_le_one_left hκ.le (pow_le_one₀ hκ.le hκ1)
  have hRsmall (n : ℕ) : R n ≤ (1 : ℝ) / 8 :=
    (hRκ n).trans (hκsmall.trans (by norm_num))
  have hRtime (n : ℕ) : R n ^ (2 * s) ≤ (1 : ℝ) / 4 :=
    (Real.rpow_le_rpow (hRpos n).le (hRκ n) (by positivity)).trans hκtime
  have hRstep (n : ℕ) : R (n + 1) = R n * κ := by
    dsimp [R]; rw [pow_succ]
  have hRmono (n : ℕ) : R (n + 1) ≤ R n := by
    rw [hRstep]
    exact mul_le_of_le_one_right (hRpos n).le hκ1
  have hspace (n : ℕ) : R (n + 1) / 2 ≤ R n / 128 := by
    rw [hRstep]
    have h := mul_le_mul_of_nonneg_left hκsmall (hRpos n).le
    linarith only [h, (hRpos n)]
  have htime (n : ℕ) : R (n + 1) ^ (2 * s) ≤ R n ^ (2 * s) / 2 := by
    rw [hRstep, Real.mul_rpow (hRpos n).le hκ.le]
    have h := mul_le_mul_of_nonneg_left hκtime
      (Real.rpow_nonneg (hRpos n).le (2 * s))
    linarith only [h, Real.rpow_nonneg (hRpos n).le (2 * s)]
  have hqstep (n : ℕ) : q (n + 1) = q n + 1 := by
    dsimp [q]; push_cast; ring
  obtain ⟨hβ0, hβ⟩ := finiteJoint_exponents hs0 hcap hcapmax
  change β 0 ≤ s at hβ0
  change ∀ n, 2 ≤ q n ∧ 0 < β n ∧ β n < 1 ∧
    β (n + 1) ≤ (2 * s + q n * β n) / (q n + 1) at hβ
  refine ⟨κ, hκ, hκsmall, hκtime, ?_⟩
  dsimp only
  intro N
  change ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u ≤ 1 →
      ∀ h : Space d, ‖h‖ ≤ R N / 256 →
      MemLp (fun z : SpaceTime d => u (z.1, z.2 + h) - u z)
        (ENNReal.ofReal (q N))
        (volume.restrict (Ioo (-(R N ^ (2 * s))) 0 ×ˢ ball 0 (R N / 2))) ∧
      eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + h) - u z)
        (ENNReal.ofReal (q N))
        (volume.restrict (Ioo (-(R N ^ (2 * s))) 0 ×ˢ ball 0 (R N / 2))) ^ q N ≤
        ENNReal.ofReal (C * ‖h‖ ^ (q N * β N))
  induction N with
  | zero =>
    obtain ⟨Cbase, hCbase, hbase⟩ := publicWeak_normalized_base_translation_gain
      hd hs0 hs1 hlambda hLambda
    refine ⟨4 * Cbase, by positivity, ?_⟩
    intro K hK u hu htrans hlocal htail h hh
    have hfinite : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ :=
      htail.trans_lt (by norm_num)
    have hS : (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num) htail
    have hh1 : ‖h‖ ≤ (1 : ℝ) / 16 := by
      have hr := hRsmall 0
      linarith only [hh, hr]
    have hhunit : ‖h‖ ≤ 1 := hh1.trans (by norm_num)
    obtain ⟨hm, hb⟩ := hbase hK hu hlocal hfinite h hh1
    have hsub : Ioo (-(R 0 ^ (2 * s))) (0 : ℝ) ×ˢ ball (0 : Space d) (R 0 / 2) ⊆
        Ioo (-(1 : ℝ) / 4) 0 ×ˢ ball (0 : Space d) (1 / 16) := by
      apply Set.prod_mono
      · intro t ht
        exact ⟨by linarith only [ht.1, hRtime 0], ht.2⟩
      · exact ball_subset_ball (by linarith only [hRsmall 0])
    have hμ := Measure.restrict_mono hsub (le_rfl :
      (volume : Measure (SpaceTime d)) ≤ volume)
    have hm' := hm.mono_measure hμ
    have hb' : eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + h) - u z) 2
        (volume.restrict (Ioo (-(R 0 ^ (2 * s))) 0 ×ˢ ball 0 (R 0 / 2))) ^ (2 : ℝ) ≤
        ENNReal.ofReal (Cbase * ‖h‖ ^ (2 * s) *
          (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) ^ 2) := by
      calc
        _ ≤ eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + h) - u z) 2
            (volume.restrict (Ioo (-(1 : ℝ) / 4) 0 ×ˢ ball 0 (1 / 16))) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow (eLpNorm_mono_measure _ hμ) (by norm_num)
        _ ≤ _ := by simpa only [ENNReal.rpow_two] using hb
    have hpow : ‖h‖ ^ (2 * s) ≤ ‖h‖ ^ (2 * β 0) :=
      Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg h) hhunit
        (mul_nonneg (by norm_num) (hβ 0).2.1.le) (by linarith only [hβ0])
    have hS0 : 0 ≤ (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal :=
      ENNReal.toReal_nonneg
    have hSsq : (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) ^ 2 ≤ 4 := by
      have h01 : 0 ≤ 1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal := by
        linarith only [hS0]
      have h12 : 1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal ≤ 2 := by
        linarith only [hS]
      simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ h01 h12 2
    have hbudget : Cbase * ‖h‖ ^ (2 * s) *
        (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) ^ 2 ≤
          (4 * Cbase) * ‖h‖ ^ (2 * β 0) := by
      calc
        _ ≤ Cbase * ‖h‖ ^ (2 * s) * 4 :=
          mul_le_mul_of_nonneg_left hSsq (by positivity)
        _ ≤ Cbase * ‖h‖ ^ (2 * β 0) * 4 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hCbase.le) (by norm_num)
        _ = _ := by ring
    constructor
    · simpa only [q, Nat.cast_zero, zero_add, ENNReal.ofReal_ofNat] using hm'
    · simpa only [q, Nat.cast_zero, zero_add, ENNReal.ofReal_ofNat] using
        hb'.trans (ENNReal.ofReal_le_ofReal hbudget)
  | succ n ih =>
    obtain ⟨Cn, hCn, hind⟩ := ih
    obtain ⟨Cstep, hCstep, hgain⟩ := publicWeak_physical_first_difference_gain
      hd hs0 hs1 hlambda hLambda (q n) (β n) (β (n + 1))
      (hβ n).1 (hβ n).2.1 (hβ (n + 1)).2.1 (hβ (n + 1)).2.2.1
      (hβ n).2.2.2 (R n) (hRpos n) (hRsmall n)
      ((hRtime n).trans (by norm_num))
    refine ⟨2 * Cstep * (Cn + 1), by positivity, ?_⟩
    intro K hK u hu htrans hlocal htail h hh
    have hfinite : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ :=
      htail.trans_lt (by norm_num)
    have hS : (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal ≤ 1 := by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by norm_num) htail
    have hmoment : ∀ a : Space d, ‖a‖ ≤ R n / 256 →
        (∫ t in Ioo (0 - R n ^ (2 * s)) 0,
          ∫ x in ball (0 : Space d) (R n / 2), |u (t, x + a) - u (t, x)| ^ q n) ≤
            Cn * ‖a‖ ^ (q n * β n) := by
      intro a ha
      obtain ⟨hm, hb⟩ := hind hK hu htrans hlocal htail a ha
      simpa only [zero_sub] using finiteJoint_nested_moment
        (Ioo (-(R n ^ (2 * s))) 0) (ball (0 : Space d) (R n / 2))
        (q n) (Cn * ‖a‖ ^ (q n * β n))
        (by have hp := (hβ n).1; linarith only [hp]) (by positivity)
        (fun z : SpaceTime d => u (z.1, z.2 + a) - u z) hm hb
    have hhparent : ‖h‖ ≤ R n / 256 := by
      have hr := hRmono n
      linarith only [hh, hr]
    obtain ⟨hm, hb⟩ := hgain hK hu htrans hfinite hlocal
      0 (by norm_num) 0 (by norm_num) Cn hCn.le hmoment h hhparent
    have hsub : Ioo (-(R (n + 1) ^ (2 * s))) (0 : ℝ) ×ˢ
        ball (0 : Space d) (R (n + 1) / 2) ⊆
        Ioo (0 - R n ^ (2 * s) / 2) 0 ×ˢ ball (0 : Space d) (R n / 128) := by
      apply Set.prod_mono
      · intro t ht
        exact ⟨by linarith only [ht.1, htime n], ht.2⟩
      · exact ball_subset_ball (hspace n)
    have hμ := Measure.restrict_mono hsub (le_rfl :
      (volume : Measure (SpaceTime d)) ≤ volume)
    have hmem := hm.mono_measure hμ
    have hpower : eLpNorm (fun z : SpaceTime d => u (z.1, z.2 + h) - u z)
        (ENNReal.ofReal (q n + 1))
        (volume.restrict (Ioo (-(R (n + 1) ^ (2 * s))) 0 ×ˢ
          ball 0 (R (n + 1) / 2))) ^ (q n + 1) ≤
        ENNReal.ofReal (Cstep *
          (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) * (Cn + 1) *
          ‖h‖ ^ ((q n + 1) * β (n + 1))) := by
      exact (ENNReal.rpow_le_rpow (eLpNorm_mono_measure _ hμ)
        (by have hp := (hβ n).1; linarith only [hp] : 0 ≤ q n + 1)).trans hb
    have hbudget : Cstep *
        (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) * (Cn + 1) *
          ‖h‖ ^ ((q n + 1) * β (n + 1)) ≤
        (2 * Cstep * (Cn + 1)) * ‖h‖ ^ ((q n + 1) * β (n + 1)) := by
      have hc : Cstep * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) ≤
          2 * Cstep := by
        calc
          _ ≤ Cstep * 2 := mul_le_mul_of_nonneg_left
            (by linarith only [hS]) hCstep.le
          _ = _ := mul_comm _ _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    rw [hqstep]
    exact ⟨hmem, hpower.trans (ENNReal.ofReal_le_ofReal hbudget)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
