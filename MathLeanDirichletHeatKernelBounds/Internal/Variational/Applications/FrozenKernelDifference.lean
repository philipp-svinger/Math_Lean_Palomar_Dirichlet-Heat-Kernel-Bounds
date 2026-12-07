/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics

/-! Pointwise estimates for the difference between the variable and frozen kernels, using Hölder
bounds at the unshifted points. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- Off the diagonal, the real frozen kernel is the actual half-sum of the
two original real kernel values. Finiteness precedes the conversion. -/
theorem frozenKernel_toReal_eq {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (t₀ t : ℝ) (x₀ x y : Space d) (hxy : x ≠ y) :
    (frozenKernel K t₀ x₀ t x y).toReal =
      (1 / 2 : ℝ) * ((K t₀ (x₀ + (x - y)) x₀).toReal +
        (K t₀ (x₀ - (x - y)) x₀).toReal) := by
  have hp : x₀ + (x - y) ≠ x₀ := by
    intro h
    have hz : x - y = 0 := by
      have := congrArg (fun z => z - x₀) h
      simpa only [add_sub_cancel_left, sub_self] using this
    exact hxy (sub_eq_zero.mp hz)
  have hm : x₀ - (x - y) ≠ x₀ := by
    intro h
    have hz : -(x - y) = 0 := by
      have := congrArg (fun z => z - x₀) h
      simpa only [sub_sub_cancel_left, sub_self] using this
    exact hxy (sub_eq_zero.mp (neg_eq_zero.mp hz))
  rw [frozenKernel_eq, frozenJumpKernel_eq, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.toReal_add (kernel_ne_top_offDiagonal hK t₀ hp)
      (kernel_ne_top_offDiagonal hK t₀ hm)]

/-- The two actual simultaneous shifts give the sharp local Hölder amplitude
for the literal frozen kernel. Only the unshifted points belong to `A`. -/
theorem frozenKernel_difference_le_of_shifts
    {s alpha lambda Lambda : ℝ} {K : Kernel d} {A : Set (SpaceTime d)}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hHolder : IsHolderKernelOn s alpha Lambda A K)
    (t₀ t : ℝ) (x₀ x y : Space d) (hxy : x ≠ y)
    (hbase : (t₀, x₀) ∈ A)
    (hplus : (t₀, x₀ + (x - y)) ∈ A)
    (hminus : (t₀, x₀ - (x - y)) ∈ A)
    (ht : t - t₀ ∈ Ioc (-1 : ℝ) 0)
    (hx : x - x₀ ∈ ball (0 : Space d) 1)
    (hy : y - x₀ ∈ ball (0 : Space d) 1) :
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
      Lambda * (((‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2) +
        |t - t₀| ^ (alpha / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have hpne : x₀ + (x - y) ≠ x₀ := by
    intro h
    exact hxy (sub_eq_zero.mp (by
      have := congrArg (fun z => z - x₀) h
      simpa only [add_sub_cancel_left, sub_self] using this))
  have hmne : x₀ - (x - y) ≠ x₀ := by
    intro h
    apply hxy
    have hh : -(x - y) = 0 := by
      have := congrArg (fun z => z - x₀) h
      simpa only [sub_sub_cancel_left, sub_self] using this
    exact sub_eq_zero.mp (neg_eq_zero.mp hh)
  have hpnorm : ‖(x₀ + (x - y)) - x₀‖ = ‖x - y‖ := by
    congr 1
    abel
  have hmnorm : ‖(x₀ - (x - y)) - x₀‖ = ‖x - y‖ := by
    rw [show (x₀ - (x - y)) - x₀ = -(x - y) by abel, norm_neg]
  have hpx : x₀ + (x - y) + (y - x₀) = x := by abel
  have hpy : x₀ + (y - x₀) = y := by abel
  have hmx : x₀ - (x - y) + (x - x₀) = y := by abel
  have hmy : x₀ + (x - x₀) = x := by abel
  have hp := hHolder t₀ (x₀ + (x - y)) x₀ hplus hbase hpne
    (t - t₀) ht (y - x₀) hy
  have hm := hHolder t₀ (x₀ - (x - y)) x₀ hminus hbase hmne
    (t - t₀) ht (x - x₀) hx
  rw [add_sub_cancel, hpx, hpy, hpnorm, abs_sub_comm] at hp
  rw [add_sub_cancel, hmx, hmy, hmnorm, hK.2.1 t y x, abs_sub_comm] at hm
  rw [frozenKernel_toReal_eq hK t₀ t x₀ x y hxy]
  calc
    _ = |((K t₀ (x₀ + (x - y)) x₀).toReal - (K t x y).toReal +
        ((K t₀ (x₀ - (x - y)) x₀).toReal - (K t x y).toReal)) / 2| := by
      congr 1
      ring
    _ ≤ (|(K t₀ (x₀ + (x - y)) x₀).toReal - (K t x y).toReal| +
        |(K t₀ (x₀ - (x - y)) x₀).toReal - (K t x y).toReal|) / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ ≤ (Lambda * (‖y - x₀‖ ^ alpha + |t - t₀| ^ (alpha / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) +
        Lambda * (‖x - x₀‖ ^ alpha + |t - t₀| ^ (alpha / (2 * s))) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hp hm) (by norm_num)
    _ = _ := by ring

/-- In the quarter-ball about a point of the half-ball, all unshifted
points needed by the preceding estimate lie in the original unit cylinder. -/
theorem frozenKernel_difference_le_on_quarterBall
    {s alpha lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hHolder : IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K)
    (t₀ t : ℝ) (x₀ x y : Space d)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (ht : t - t₀ ∈ Ioc (-1 : ℝ) 0)
    (hx : x ∈ ball x₀ (1 / 4)) (hy : y ∈ ball x₀ (1 / 4))
    (hxy : x ≠ y) :
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
      Lambda * (((‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2) +
        |t - t₀| ^ (alpha / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have hxnorm : ‖x - x₀‖ < 1 / 4 := by simpa only [mem_ball, dist_eq_norm] using hx
  have hynorm : ‖y - x₀‖ < 1 / 4 := by simpa only [mem_ball, dist_eq_norm] using hy
  have hx₀norm : ‖x₀‖ < 1 / 2 := by simpa only [mem_ball_zero_iff] using hx₀
  have hnormxy : ‖x - y‖ < 1 / 2 := by
    have hh := norm_sub_le (x - x₀) (y - x₀)
    rw [show (x - x₀) - (y - x₀) = x - y by abel] at hh
    linarith
  have hp : ‖x₀ + (x - y)‖ < 1 :=
    (norm_add_le _ _).trans_lt (by linarith)
  have hm : ‖x₀ - (x - y)‖ < 1 :=
    (norm_sub_le _ _).trans_lt (by linarith)
  have hbase : (t₀, x₀) ∈ cylinder s univ 1 := by
    simpa only [cylinder, Real.one_rpow, Set.mem_prod,
      Set.mem_inter_iff, Set.mem_univ, true_and, mem_ball_zero_iff] using
      And.intro ht₀ (show ‖x₀‖ < 1 by linarith)
  have hplus : (t₀, x₀ + (x - y)) ∈ cylinder s univ 1 := by
    simpa only [cylinder, Real.one_rpow, Set.mem_prod, Set.mem_inter_iff,
      Set.mem_univ, true_and, mem_ball_zero_iff] using And.intro ht₀ hp
  have hminus : (t₀, x₀ - (x - y)) ∈ cylinder s univ 1 := by
    simpa only [cylinder, Real.one_rpow, Set.mem_prod, Set.mem_inter_iff,
      Set.mem_univ, true_and, mem_ball_zero_iff] using And.intro ht₀ hm
  exact frozenKernel_difference_le_of_shifts hK hHolder t₀ t x₀ x y hxy
    hbase hplus hminus ht
    (by simpa only [mem_ball_zero_iff] using (show ‖x - x₀‖ < 1 by linarith))
    (by simpa only [mem_ball_zero_iff] using (show ‖y - x₀‖ < 1 by linarith))

/-- Ellipticity also bounds the difference at arbitrary distances. The real
values are nonnegative and bounded by the same upper kernel. -/
theorem frozenKernel_difference_le_uniform
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (hLambda : 0 ≤ Lambda)
    (t₀ t : ℝ) (x₀ x y : Space d) (hxy : x ≠ y) :
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
      Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have hden : 0 ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hu := ENNReal.toReal_le_of_le_ofReal (div_nonneg hLambda hden)
    (hK.2.2 t x y hxy).2
  have hf := ENNReal.toReal_le_of_le_ofReal (div_nonneg hLambda hden)
    ((frozenKernel_isElliptic hK t₀ x₀).2.2 t x y hxy).2
  have hnu : 0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg
  have hnf : 0 ≤ (frozenKernel K t₀ x₀ t x y).toReal := ENNReal.toReal_nonneg
  exact abs_sub_le_iff.mpr ⟨by linarith only [hf, hnu],
    by linarith only [hu, hnf]⟩

/-- On the near ball, the kernel difference has a factor `R^alpha` with a geometry-independent
coefficient. This bound controls the kernel contribution to `I₁`. -/
theorem frozenKernel_difference_le_on_nearBall
    {s alpha lambda Lambda : ℝ} {K : Kernel d}
    (hs : 0 < s) (halpha : 0 ≤ alpha) (hLambda : 0 ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hHolder : IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K)
    (t₀ t : ℝ) (x₀ x y : Space d) (R : ℝ) (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (ht : t ∈ Ioo (t₀ - R ^ (2 * s)) t₀)
    (hx : x ∈ ball x₀ (2 * R)) (hy : y ∈ ball x₀ (2 * R))
    (hxy : x ≠ y) :
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
      Lambda * (2 ^ alpha + 1) * R ^ alpha /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  have hRone : R < 1 := by linarith
  have hRpow : R ^ (2 * s) < 1 :=
    Real.rpow_lt_one hR.le hRone (by positivity)
  have hshift : t - t₀ ∈ Ioc (-1 : ℝ) 0 := by
    constructor <;> linarith [ht.1, ht.2]
  have hxnorm : ‖x - x₀‖ < 2 * R := by
    simpa only [mem_ball, dist_eq_norm] using hx
  have hynorm : ‖y - x₀‖ < 2 * R := by
    simpa only [mem_ball, dist_eq_norm] using hy
  have hxquarter : x ∈ ball x₀ (1 / 4) := by
    change dist x x₀ < 1 / 4
    rw [dist_eq_norm]
    linarith
  have hyquarter : y ∈ ball x₀ (1 / 4) := by
    change dist y x₀ < 1 / 4
    rw [dist_eq_norm]
    linarith
  have htime : |t - t₀| ≤ R ^ (2 * s) := by
    rw [abs_of_neg (sub_neg.mpr ht.2)]
    linarith [ht.1]
  have htimepow : |t - t₀| ^ (alpha / (2 * s)) ≤ R ^ alpha := by
    calc
      _ ≤ (R ^ (2 * s)) ^ (alpha / (2 * s)) :=
        Real.rpow_le_rpow (abs_nonneg _) htime (div_nonneg halpha (by positivity))
      _ = R ^ alpha := by
        rw [← Real.rpow_mul hR.le]
        congr 1
        field_simp [ne_of_gt hs]
  have hxpow := Real.rpow_le_rpow (norm_nonneg _) hxnorm.le halpha
  have hypow := Real.rpow_le_rpow (norm_nonneg _) hynorm.le halpha
  have hmul : (2 * R) ^ alpha = (2 : ℝ) ^ alpha * R ^ alpha :=
    Real.mul_rpow (by norm_num) hR.le
  have hamp : (‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2 +
      |t - t₀| ^ (alpha / (2 * s)) ≤ (2 ^ alpha + 1) * R ^ alpha := by
    rw [hmul] at hxpow hypow
    linarith
  calc
    _ ≤ Lambda * (((‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2) +
        |t - t₀| ^ (alpha / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      frozenKernel_difference_le_on_quarterBall hK hHolder t₀ t x₀ x y
        ht₀ hx₀ hshift hxquarter hyquarter hxy
    _ ≤ Lambda * ((2 ^ alpha + 1) * R ^ alpha) /
        ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hamp hLambda)
        (Real.rpow_nonneg (norm_nonneg _) _)
    _ = _ := by ring

/-- The truncated Hölder bound holds off the diagonal. Ellipticity handles the region outside the
quarter-ball, and two Hölder shifts handle the inside. -/
theorem frozenKernel_difference_le
    {s alpha lambda Lambda : ℝ} {K : Kernel d}
    (halpha : 0 ≤ alpha) (hLambda : 0 ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hHolder : IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K)
    (t₀ t : ℝ) (x₀ x y : Space d)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (ht : t - t₀ ∈ Ioc (-1 : ℝ) 0) (hxy : x ≠ y) :
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
      (2 * 4 ^ alpha) * Lambda *
        min (((‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2) +
          |t - t₀| ^ (alpha / (2 * s))) 2 /
            ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  let amp : ℝ := (‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2 +
    |t - t₀| ^ (alpha / (2 * s))
  let C : ℝ := 2 * 4 ^ alpha
  let den : ℝ := ‖x - y‖ ^ ((d : ℝ) + 2 * s)
  have hfour : 1 ≤ (4 : ℝ) ^ alpha := Real.one_le_rpow (by norm_num) halpha
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hC0 : 0 ≤ C := hC.trans' (by norm_num)
  have hden : 0 ≤ den := Real.rpow_nonneg (norm_nonneg _) _
  have hu := frozenKernel_difference_le_uniform hK hLambda t₀ t x₀ x y hxy
  have hamp :
      |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
        C * Lambda * amp / den := by
    by_cases hnear : x ∈ ball x₀ (1 / 4) ∧ y ∈ ball x₀ (1 / 4)
    · have hn := frozenKernel_difference_le_on_quarterBall hK hHolder
        t₀ t x₀ x y ht₀ hx₀ ht hnear.1 hnear.2 hxy
      have hamp0 : 0 ≤ amp := by
        dsimp [amp]
        exact add_nonneg (div_nonneg (add_nonneg
          (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _)) (by norm_num))
          (Real.rpow_nonneg (abs_nonneg _) _)
      apply hn.trans
      change Lambda * amp / den ≤ C * Lambda * amp / den
      apply div_le_div_of_nonneg_right _ hden
      have hmul := mul_le_mul_of_nonneg_right hC (mul_nonneg hLambda hamp0)
      simpa only [one_mul, mul_assoc] using hmul
    · have hfar : 1 / 4 ≤ ‖x - x₀‖ ∨ 1 / 4 ≤ ‖y - x₀‖ := by
        by_cases hx : x ∈ ball x₀ (1 / 4)
        · right
          have hy : y ∉ ball x₀ (1 / 4) := fun hy => hnear ⟨hx, hy⟩
          simpa only [mem_ball, dist_eq_norm, not_lt] using hy
        · left
          simpa only [mem_ball, dist_eq_norm, not_lt] using hx
      have hquarter : (1 / 4 : ℝ) ^ alpha ≤
          ‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha := by
        rcases hfar with hx | hy
        · exact (Real.rpow_le_rpow (by norm_num) hx halpha).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
        · exact (Real.rpow_le_rpow (by norm_num) hy halpha).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _))
      have hlow : (1 / 4 : ℝ) ^ alpha / 2 ≤ amp := by
        dsimp [amp]
        linarith only [hquarter, Real.rpow_nonneg (abs_nonneg (t - t₀))
          (alpha / (2 * s))]
      have hinv : (4 : ℝ) ^ alpha * (1 / 4 : ℝ) ^ alpha = 1 := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        norm_num
      have hCamp : 1 ≤ C * amp := by
        calc
          1 = C * ((1 / 4 : ℝ) ^ alpha / 2) := by
            dsimp [C]
            nlinarith only [hinv]
          _ ≤ C * amp := mul_le_mul_of_nonneg_left hlow hC0
      apply hu.trans
      change Lambda / den ≤ C * Lambda * amp / den
      apply div_le_div_of_nonneg_right _ hden
      have hh := mul_le_mul_of_nonneg_left hCamp hLambda
      simpa only [mul_one, mul_left_comm, mul_assoc] using hh
  have htwo :
      |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
        C * Lambda * 2 / den := by
    apply hu.trans
    change Lambda / den ≤ C * Lambda * 2 / den
    apply div_le_div_of_nonneg_right _ hden
    have hh := mul_le_mul_of_nonneg_right hC hLambda
    nlinarith only [hh, hLambda]
  change _ ≤ C * Lambda * min amp 2 / den
  by_cases h : amp ≤ 2
  · simpa only [min_eq_left h] using hamp
  · simpa only [min_eq_right (le_of_not_ge h)] using htwo

/-- A spatially separated kernel difference bound with power `-d - 2s + alpha` and a constant
independent of center and radius. -/
theorem frozenKernel_difference_le_on_separatedPair
    {s alpha lambda Lambda : ℝ} {K : Kernel d}
    (hs : 0 < s) (halpha : 0 ≤ alpha) (hLambda : 0 ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hHolder : IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K)
    (t₀ t : ℝ) (x₀ x y : Space d) (R : ℝ) (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (ht : t ∈ Ioo (t₀ - R ^ (2 * s)) t₀)
    (hx : x ∈ ball x₀ R) (hy : y ∉ ball x₀ (2 * R)) :
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
      (4 * 4 ^ alpha * 2 ^ ((d : ℝ) + 2 * s)) * Lambda *
        ‖y - x₀‖ ^ (alpha - ((d : ℝ) + 2 * s)) := by
  have hxnorm : ‖x - x₀‖ < R := by
    simpa only [mem_ball, dist_eq_norm] using hx
  have hynorm : 2 * R ≤ ‖y - x₀‖ := by
    simpa only [mem_ball, dist_eq_norm, not_lt] using hy
  have hypos : 0 < ‖y - x₀‖ := by linarith
  have htri : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle y x x₀
  have hsep : ‖y - x₀‖ ≤ 2 * ‖x - y‖ := by linarith
  have hdist : 0 < ‖x - y‖ := by linarith
  have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hdist)
  have hRpow : R ^ (2 * s) < 1 :=
    Real.rpow_lt_one hR.le (by linarith) (by positivity)
  have hshift : t - t₀ ∈ Ioc (-1 : ℝ) 0 := by
    constructor <;> linarith [ht.1, ht.2]
  have htime : |t - t₀| ≤ R ^ (2 * s) := by
    rw [abs_of_neg (sub_neg.mpr ht.2)]
    linarith [ht.1]
  have htimepow : |t - t₀| ^ (alpha / (2 * s)) ≤ ‖y - x₀‖ ^ alpha := by
    calc
      _ ≤ (R ^ (2 * s)) ^ (alpha / (2 * s)) :=
        Real.rpow_le_rpow (abs_nonneg _) htime (div_nonneg halpha (by positivity))
      _ = R ^ alpha := by
        rw [← Real.rpow_mul hR.le]
        congr 1
        field_simp [ne_of_gt hs]
      _ ≤ ‖y - x₀‖ ^ alpha :=
        Real.rpow_le_rpow hR.le (by linarith) halpha
  have hxpow : ‖x - x₀‖ ^ alpha ≤ ‖y - x₀‖ ^ alpha :=
    Real.rpow_le_rpow (norm_nonneg _) (by linarith) halpha
  have hamp : (‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2 +
      |t - t₀| ^ (alpha / (2 * s)) ≤ 2 * ‖y - x₀‖ ^ alpha := by
    linarith only [hxpow, htimepow]
  let q : ℝ := (d : ℝ) + 2 * s
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hP : 0 < ‖x - y‖ ^ q := Real.rpow_pos_of_pos hdist _
  have hY : 0 < ‖y - x₀‖ ^ q := Real.rpow_pos_of_pos hypos _
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hsep hq
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)] at hpow
  have hinv : 1 / ‖x - y‖ ^ q ≤ 2 ^ q / ‖y - x₀‖ ^ q := by
    apply (div_le_div_iff₀ hP hY).2
    simpa only [one_mul] using hpow
  have hcoef : 0 ≤ (2 * 4 ^ alpha) * Lambda := by positivity
  have hn := frozenKernel_difference_le halpha hLambda hK hHolder
    t₀ t x₀ x y ht₀ hx₀ hshift hxy
  calc
    _ ≤ (2 * 4 ^ alpha) * Lambda *
        min (((‖x - x₀‖ ^ alpha + ‖y - x₀‖ ^ alpha) / 2) +
          |t - t₀| ^ (alpha / (2 * s))) 2 / ‖x - y‖ ^ q := hn
    _ ≤ (2 * 4 ^ alpha) * Lambda * (2 * ‖y - x₀‖ ^ alpha) /
        ‖x - y‖ ^ q := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hamp) hcoef) hP.le
    _ ≤ (2 * 4 ^ alpha) * Lambda * (2 * ‖y - x₀‖ ^ alpha) *
        (2 ^ q / ‖y - x₀‖ ^ q) := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left
      · simpa only [one_div] using hinv
      · exact mul_nonneg hcoef (mul_nonneg (by norm_num)
          (Real.rpow_nonneg (norm_nonneg _) _))
    _ = (4 * 4 ^ alpha * 2 ^ q) * Lambda * ‖y - x₀‖ ^ (alpha - q) := by
      rw [Real.rpow_sub hypos]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
