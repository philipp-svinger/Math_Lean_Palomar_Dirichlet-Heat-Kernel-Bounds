/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Hölder extension for the literal smooth patched kernel.

Only the unshifted points are restricted in `IsHolderKernelOn`. The global
Lipschitz bound for the fixed cutoff controls its translated weight even when
the original points lie outside the local cylinder.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Set Metric
open scoped NNReal ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- A uniform Lipschitz constant for the fixed cutoff, independent of kernel
parameters. Compact support bounds the continuous derivative globally. -/
theorem patchCutoff_exists_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L (patchCutoff (d := d)) := by
  exact ContDiff.lipschitzWith_of_hasCompactSupport
    patchCutoff_hasCompactSupport patchCutoff_contDiff (by simp)

private theorem holder_weight_bounds (x y : Space d) :
    0 ≤ patchCutoff x * patchCutoff y ∧
      patchCutoff x * patchCutoff y ≤ 1 := by
  have hx := patchCutoff_mem_Icc x
  have hy := patchCutoff_mem_Icc y
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc
    patchCutoff x * patchCutoff y ≤ 1 * 1 :=
      mul_le_mul hx.2 hy.2 hy.1 zero_le_one
    _ = 1 := one_mul _

private theorem holder_cutoff_shift {L : ℝ≥0}
    (hL : LipschitzWith L (patchCutoff (d := d))) (x h : Space d) :
    |patchCutoff (x + h) - patchCutoff x| ≤ (L : ℝ) * ‖h‖ := by
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs, add_sub_cancel_left] using
    hL.dist_le_mul (x + h) x

private theorem holder_weight_shift {L : ℝ≥0}
    (hL : LipschitzWith L (patchCutoff (d := d)))
    {σ : ℝ} (hσ : σ ≤ 1) (x y h : Space d)
    (hh : h ∈ ball (0 : Space d) 1) :
    |patchCutoff (x + h) * patchCutoff (y + h) -
      patchCutoff x * patchCutoff y| ≤ 2 * (L : ℝ) * ‖h‖ ^ σ := by
  have hx := patchCutoff_mem_Icc (x + h)
  have hy := patchCutoff_mem_Icc y
  have hnorm : ‖h‖ ≤ 1 := by
    exact le_of_lt (by simpa only [mem_ball, dist_zero_right] using hh)
  have hpow := Real.self_le_rpow_of_le_one (norm_nonneg h) hnorm hσ
  have hdx := holder_cutoff_shift hL x h
  have hdy := holder_cutoff_shift hL y h
  calc
    |patchCutoff (x + h) * patchCutoff (y + h) -
        patchCutoff x * patchCutoff y| =
      |patchCutoff (x + h) * (patchCutoff (y + h) - patchCutoff y) +
        (patchCutoff (x + h) - patchCutoff x) * patchCutoff y| := by
          congr 1; ring
    _ ≤ |patchCutoff (x + h) * (patchCutoff (y + h) - patchCutoff y)| +
        |(patchCutoff (x + h) - patchCutoff x) * patchCutoff y| := abs_add_le _ _
    _ = patchCutoff (x + h) * |patchCutoff (y + h) - patchCutoff y| +
        |patchCutoff (x + h) - patchCutoff x| * patchCutoff y := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_nonneg hy.1]
    _ ≤ 1 * ((L : ℝ) * ‖h‖) + ((L : ℝ) * ‖h‖) * 1 := by
      exact add_le_add
        (mul_le_mul hx.2 hdy (abs_nonneg _) zero_le_one)
        (mul_le_mul hdx hy.2 hy.1 (mul_nonneg L.coe_nonneg (norm_nonneg h)))
    _ = 2 * (L : ℝ) * ‖h‖ := by ring
    _ ≤ 2 * (L : ℝ) * ‖h‖ ^ σ :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) L.coe_nonneg)

private theorem holder_weight_zero {x y : Space d}
    (hout : ¬ (x ∈ ball (0 : Space d) 1 ∧ y ∈ ball (0 : Space d) 1)) :
    patchCutoff x * patchCutoff y = 0 := by
  have hsub : ball (0 : Space d) (8 / 9 : ℝ) ⊆ ball 0 1 :=
    ball_subset_ball (by norm_num)
  by_cases hx : x ∈ ball (0 : Space d) 1
  · have hy : y ∉ ball (0 : Space d) (8 / 9 : ℝ) :=
      fun hy => hout ⟨hx, hsub hy⟩
    rw [patchCutoff_zero_of_not_mem_ball hy, mul_zero]
  · have hx' : x ∉ ball (0 : Space d) (8 / 9 : ℝ) := fun hx' => hx (hsub hx')
    rw [patchCutoff_zero_of_not_mem_ball hx', zero_mul]

/-- Faithful off-diagonal real formula. Finiteness of both summands is checked
before distributing `toReal` over the sum. -/
theorem patchedKernel_toReal {s lambda Lambda : ℝ} {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) {x y : Space d} (hxy : x ≠ y) :
    (patchedKernel K s lambda Lambda hlambda hLambda t x y).toReal =
      (patchCutoff x * patchCutoff y) * (K t x y).toReal +
        (1 - patchCutoff x * patchCutoff y) *
          (((lambda + Lambda) / 2) / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
  have hw := holder_weight_bounds x y
  have hr : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hm : 0 ≤ (lambda + Lambda) / 2 := by linarith
  have hJ : (ENNReal.ofReal ‖x - y‖) ^ (-((d : ℝ) + 2 * s)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_ne_zero (by simpa only [ne_eq, ENNReal.ofReal_eq_zero]
      using (not_le.mpr hr)) ENNReal.ofReal_ne_top
  have hfirst : ENNReal.ofReal (patchCutoff x * patchCutoff y) * K t x y ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (kernel_ne_top_offDiagonal hK t hxy)
  have hsecond : ENNReal.ofReal ((lambda + Lambda) / 2) *
      ENNReal.ofReal (1 - patchCutoff x * patchCutoff y) *
        (ENNReal.ofReal ‖x - y‖) ^ (-((d : ℝ) + 2 * s)) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hJ
  rw [patchedKernel_eq, ENNReal.toReal_add hfirst hsecond]
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (norm_nonneg (x - y)),
    ENNReal.toReal_ofReal hw.1, ENNReal.toReal_ofReal hm,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hw.2)]
  simp only [Real.rpow_neg (norm_nonneg (x - y)), div_eq_mul_inv]
  ring

private theorem holder_patch_algebra {w v a b c B A H L : ℝ}
    (hw : 0 ≤ w) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hHA : H ≤ A) (hweight : |v - w| ≤ 2 * L * H)
    (hlocal : w * |b - a| ≤ B * A)
    (hsize : |b - c| ≤ 2 * B) :
    |v * b + (1 - v) * c - (w * a + (1 - w) * c)| ≤
      (1 + 4 * L) * B * A := by
  calc
    |v * b + (1 - v) * c - (w * a + (1 - w) * c)| =
        |w * (b - a) + (v - w) * (b - c)| := by congr 1; ring
    _ ≤ |w * (b - a)| + |(v - w) * (b - c)| := abs_add_le _ _
    _ = w * |b - a| + |v - w| * |b - c| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hw]
    _ ≤ B * A + (2 * L * H) * (2 * B) :=
      add_le_add hlocal
        (mul_le_mul hweight hsize (abs_nonneg _)
          (le_trans (abs_nonneg _) hweight))
    _ ≤ B * A + (2 * L * A) * (2 * B) := by
      gcongr
    _ = (1 + 4 * L) * B * A := by ring

/-- The patched kernel satisfies a global simultaneous-shift estimate. The shifted points need not
lie in the original Hölder region. -/
theorem patchedKernel_isHolder_global_of_le_one {s σ : ℝ}
    (hσ : σ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lambda Lambda : ℝ)
      (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (K : Kernel d),
      IsEllipticKernel s lambda Lambda K →
      IsHolderKernelOn s σ Lambda (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1) K →
      IsHolderKernelOn s σ (C * Lambda) (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)))
        (patchedKernel K s lambda Lambda hlambda hLambda) := by
  obtain ⟨L, hL⟩ := patchCutoff_exists_lipschitz (d := d)
  refine ⟨1 + 4 * (L : ℝ), by positivity, ?_⟩
  intro lambda Lambda hlambda hLambda K hK hHolder t x y htx hty hxy τ hτ h hh
  have hxy' : x + h ≠ y + h := fun he => hxy (add_right_cancel he)
  have hdist : (x + h) - (y + h) = x - y := by abel
  let D : ℝ := ‖x - y‖ ^ ((d : ℝ) + 2 * s)
  let H : ℝ := ‖h‖ ^ σ
  let A : ℝ := H + |τ| ^ (σ / (2 * s))
  let B : ℝ := Lambda / D
  let m : ℝ := (lambda + Lambda) / 2
  have hD : 0 < D := Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hΛ : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have hB : 0 ≤ B := div_nonneg hΛ hD.le
  have hA : 0 ≤ A := add_nonneg (Real.rpow_nonneg (norm_nonneg h) _)
    (Real.rpow_nonneg (abs_nonneg τ) _)
  have hHA : H ≤ A := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg τ) _)
  have hb : (K (t + τ) (x + h) (y + h)).toReal ≤ B := by
    simpa only [hdist] using
      (kernel_toReal_bounds hK hlambda hLambda (t + τ) hxy').2
  have hc0 : 0 ≤ m / D := by
    apply div_nonneg _ hD.le
    dsimp [m]
    linarith
  have hc : m / D ≤ B := by
    apply (div_le_div_iff_of_pos_right hD).2
    dsimp [m]
    linarith
  have hsize : |(K (t + τ) (x + h) (y + h)).toReal - m / D| ≤ 2 * B := by
    calc
      |(K (t + τ) (x + h) (y + h)).toReal - m / D| ≤
          |(K (t + τ) (x + h) (y + h)).toReal| + |m / D| := abs_sub _ _
      _ = (K (t + τ) (x + h) (y + h)).toReal + m / D := by
        rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg hc0]
      _ ≤ B + B := add_le_add hb hc
      _ = 2 * B := by ring
  have hlocal : (patchCutoff x * patchCutoff y) *
      |(K (t + τ) (x + h) (y + h)).toReal - (K t x y).toReal| ≤ B * A := by
    by_cases hin : x ∈ ball (0 : Space d) 1 ∧ y ∈ ball (0 : Space d) 1
    · have hbound := hHolder t x y ⟨htx.1, hin.1⟩ ⟨hty.1, hin.2⟩ hxy τ hτ h hh
      have hbound' : |(K (t + τ) (x + h) (y + h)).toReal -
          (K t x y).toReal| ≤ B * A := by
        convert hbound using 1; dsimp [B, A, H, D]; ring
      calc
        _ ≤ 1 * (B * A) := mul_le_mul (holder_weight_bounds x y).2 hbound'
          (abs_nonneg _) zero_le_one
        _ = B * A := one_mul _
    · rw [holder_weight_zero hin, zero_mul]
      exact mul_nonneg hB hA
  have hresult := holder_patch_algebra (holder_weight_bounds x y).1 hB L.coe_nonneg hHA
    (holder_weight_shift hL hσ x y h hh) hlocal hsize
  rw [patchedKernel_toReal hlambda hLambda hK (t + τ) hxy',
    patchedKernel_toReal hlambda hLambda hK t hxy, hdist]
  calc
    _ ≤ (1 + 4 * (L : ℝ)) * B * A := hresult
    _ = ((1 + 4 * (L : ℝ)) * Lambda) *
        (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
      dsimp [B, A, H, D]
      ring

/-- The patched kernel retains ellipticity and has a global Hölder bound uniform over the input
kernels. -/
theorem patchedKernel_elliptic_holder_global {s σ : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (_hσ : 0 < σ) (hσs : σ < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lambda Lambda : ℝ)
      (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (K : Kernel d),
      IsEllipticKernel s lambda Lambda K →
      IsHolderKernelOn s σ Lambda (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1) K →
      IsEllipticKernel s lambda Lambda (patchedKernel K s lambda Lambda hlambda hLambda) ∧
      IsHolderKernelOn s σ (C * Lambda) (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d)))
        (patchedKernel K s lambda Lambda hlambda hLambda) := by
  obtain ⟨C, hC, hglobal⟩ := patchedKernel_isHolder_global_of_le_one (d := d)
    (s := s) (le_of_lt (lt_trans hσs hs1))
  refine ⟨C, hC, ?_⟩
  intro lambda Lambda hlambda hLambda K hK hHolder
  exact ⟨patchedKernel_isElliptic hs hlambda hLambda hK,
    hglobal lambda Lambda hlambda hLambda K hK hHolder⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
