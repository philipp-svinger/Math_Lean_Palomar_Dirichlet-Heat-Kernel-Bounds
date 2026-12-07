/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceCriticalLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The orthogonality contradiction for the two classified limits in the
translation-invariant parabolic boundary expansion. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

private theorem spatial_power_growth_of_eLpNorm_ball
    {d : ℕ} {β M : ℝ} (hM : 0 ≤ M)
    (φ : Space d → ℝ) (hφ : Continuous φ)
    (hGrowth : ∀ R : ℝ, 1 ≤ R → eLpNorm φ ∞
      (volume.restrict (ball (0 : Space d) R)) ≤ ENNReal.ofReal (M * R ^ β)) :
    ∀ x, |φ x| ≤ (M * 2 ^ β) * (1 + ‖x‖ ^ β) := by
  intro x
  let m := max 1 ‖x‖
  let R := 2 * m
  have hm : 1 ≤ m := le_max_left _ _
  have hR : 1 ≤ R := by dsimp only [R]; linarith only [hm]
  have hNonneg : 0 ≤ M * R ^ β := mul_nonneg hM (Real.rpow_nonneg (zero_le_one.trans hR) _)
  have hx : x ∈ ball (0 : Space d) R := by
    rw [mem_ball, dist_zero_right]
    have hx₀ : ‖x‖ ≤ m := le_max_right _ _
    dsimp only [R]
    linarith only [hm, hx₀]
  let U := ball (0 : Space d) R
  let P := M * R ^ β
  have hAE : ∀ᵐ y ∂(volume : Measure (Space d)).restrict U, |φ y| ≤ P := by
    filter_upwards [ae_le_eLpNormEssSup (f := φ)
      (μ := (volume : Measure (Space d)).restrict U)] with y hy
    rw [← ofReal_norm, Real.norm_eq_abs] at hy
    exact (ENNReal.ofReal_le_ofReal_iff hNonneg).mp
      (hy.trans (eLpNormEssSup_le_eLpNorm_top.trans (hGrowth R hR)))
  have hClamp : (fun y => max (|φ y|) P) =ᵐ[(volume : Measure (Space d)).restrict U]
      fun _ => P := hAE.mono fun _ hy => max_eq_right hy
  have hClampCont : Continuous (fun y => max (|φ y|) P) := hφ.abs.sup continuous_const
  have hPoint : |φ x| ≤ P := max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq hClamp isOpen_ball hClampCont.continuousOn continuousOn_const hx)
  have hMPow : m ^ β ≤ 1 + ‖x‖ ^ β := by
    rcases le_total ‖x‖ 1 with h | h
    · change (max 1 ‖x‖) ^ β ≤ _
      rw [max_eq_left h, Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
    · change (max 1 ‖x‖) ^ β ≤ _
      rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  calc
    |φ x| ≤ M * R ^ β := hPoint
    _ = (M * 2 ^ β) * m ^ β := by
      dsimp only [R]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (zero_le_one.trans hm), ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hMPow (by positivity)

private theorem unit_ball_integral_sq_pos_of_normalized
    {d : ℕ} (ν : Space d) (hν : ‖ν‖ = 1)
    (B : Space d → ℝ) (hB : Continuous B) (hBν : B ν = 1) :
    0 < ∫ x in ball (0 : Space d) 1, B x ^ 2 := by
  let U := ball (0 : Space d) 1
  have hνU : ν ∈ closure U := by
    change ν ∈ closure (ball (0 : Space d) 1)
    rw [closure_ball _ one_ne_zero, mem_closedBall, dist_zero_right]
    exact hν.le
  have hNonempty : (Function.support (fun x => B x ^ 2) ∩ U).Nonempty := by
    by_contra h
    have hSub : U ⊆ {x | B x = 0} := by
      intro x hx
      by_contra hB₀
      exact h ⟨x, pow_ne_zero 2 hB₀, hx⟩
    have hν₀ := closure_minimal hSub (isClosed_eq hB continuous_const) hνU
    exact one_ne_zero (hBν.symm.trans hν₀)
  have hInt : IntegrableOn (fun x => B x ^ 2) U volume :=
    ((hB.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall (0 : Space d) 1)).mono_set
      ball_subset_closedBall
  exact (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun x => sq_nonneg (B x)) hInt).2
      (((hB.pow 2).isOpen_support.inter isOpen_ball).measure_pos _ hNonempty)

/-- The two half-space limits of the boundary-expansion blow-up have the
same normalized barrier. Orthogonality on the original unit cylinder
then contradicts the positive lower bound for the limit solution. -/
theorem parabolic_expansion_halfspace_limit_contradiction
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (v : SpaceTime d → ℝ) (hv : ContinuousOn v (Iio (0 : ℝ) ×ˢ univ))
    (hWeak : ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) v 0)
    (hZero : v =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0)
    (M : ℝ) (hM : 0 < M)
    (hGrowth : ∀ R : ℝ, 1 ≤ R → eLpNorm v ∞
      (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤ ENNReal.ofReal (M * R ^ (s + ε)))
    (φ : Space d → ℝ) (hφ : Continuous φ)
    (hφLocal : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) φ)
    (hφZero : ∀ x, inner ℝ x ν ≤ 0 → φ x = 0)
    (hφForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 φ (Hs.toL2 s (p : Hs d s)) = 0)
    (P : ℝ) (hP : 0 ≤ P)
    (hφGrowth : ∀ R : ℝ, 1 ≤ R → eLpNorm φ ∞
      (volume.restrict (ball (0 : Space d) R)) ≤ ENNReal.ofReal (P * R ^ s))
    (hφPos : ∃ x, 0 < φ x)
    (hOrth : (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1, v (t, x) * φ x) = 0)
    (a : ℝ) (ha : 0 < a)
    (hNontriv : ENNReal.ofReal a ≤ eLpNorm v ∞
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1))) : False := by
  let A := Iio (0 : ℝ) ×ˢ (univ : Set (Space d))
  obtain ⟨b, hB, hB₀, hBν, hBZero, hBLocal, hBTail, hBForm, hAncient⟩ :=
    ancient_weak_halfspace_liouville hd hs hs₁ hlower hupper K₀ hK htrans ν hν
  let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  have hγε : s + ε < 2 * s := by linarith only [hεs]
  obtain ⟨k, hk⟩ := hAncient v hWeak hZero (s + ε) (add_pos hs hε) hγε M hM hGrowth
  have hVeq : EqOn v (fun z => k * B z.2) A := Measure.eqOn_open_of_ae_eq hk
    (isOpen_Iio.prod isOpen_univ) hv (continuous_const.mul (hB.comp continuous_snd)).continuousOn
  have hPower := spatial_power_growth_of_eLpNorm_ball hP φ hφ hφGrowth
  obtain ⟨b', j, hB', hB'₀, hB'ν, hB'Zero, hB'Local, hB'Tail, hB'Form, hφeq⟩ :=
    flat_halfspace_critical_liouville hd hs hs₁ hlower hupper
      K₀ hK htrans ν hν φ hφ hφLocal hφZero hφForm (P * 2 ^ s) (by positivity) hPower
  let B' : Space d → ℝ := fun x => b' (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  obtain ⟨_, _, _, _, hBarrier⟩ :=
    exists_normalized_unique_natural_normal_barrier_uniform_dimension hs hs₁ hlower hupper
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hUnique⟩ := hBarrier d hd K₀ hK htrans ν hν
  have hSame : B' = B :=
    (hUnique B' hB' hB'₀ hB'Zero hB'Local hB'Tail hB'Form hB'ν).trans
      (hUnique B hB hB₀ hBZero hBLocal hBTail hBForm hBν).symm
  have hφPoint (x : Space d) : φ x = j * B x := by
    have h : φ x = j * B' x := congrFun hφeq x
    rwa [hSame] at h
  obtain ⟨x, hx⟩ := hφPos
  have hj : 0 < j := by
    by_contra! hj
    have h := mul_nonpos_of_nonpos_of_nonneg hj (hB₀ x)
    exact (not_lt_of_ge h) ((hφPoint x) ▸ hx)
  let J : ℝ := ∫ x in ball (0 : Space d) 1, B x ^ 2
  have hJ : 0 < J := unit_ball_integral_sq_pos_of_normalized ν hν B hB hBν
  have hInner (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 0) :
      (∫ x in ball (0 : Space d) 1, v (t, x) * φ x) = (k * j) * J := by
    calc
      _ = ∫ x in ball (0 : Space d) 1, (k * j) * (B x ^ 2) := by
        apply setIntegral_congr_fun isOpen_ball.measurableSet
        intro y _
        change v (t, y) * φ y = (k * j) * B y ^ 2
        rw [hVeq (show (t, y) ∈ A from ⟨ht.2, mem_univ _⟩), hφPoint]
        ring
      _ = (k * j) * J := integral_const_mul _ _
  have hTime : (volume : Measure ℝ).real (Ioo (-1 : ℝ) 0) = 1 := by
    norm_num [measureReal_def, Real.volume_Ioo]
  have hZeroProduct : (k * j) * J = 0 := by
    have hh := (setIntegral_congr_fun measurableSet_Ioo hInner).symm.trans hOrth
    rwa [setIntegral_const, smul_eq_mul, hTime, one_mul] at hh
  have hk₀ : k = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp hZeroProduct).resolve_right hJ.ne')).resolve_right hj.ne'
  let Q := Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1
  have hVZero : v =ᵐ[(volume : Measure (SpaceTime d)).restrict Q] (fun _ => 0) := by
    apply EqOn.aeEq_restrict _ (isOpen_Ioo.prod isOpen_ball).measurableSet
    intro z hz
    have hzA : z ∈ A := ⟨hz.1.2, mem_univ _⟩
    simpa only [hk₀, zero_mul] using hVeq hzA
  have ha₀ : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
  rw [eLpNorm_congr_ae hVZero, eLpNorm_fun_zero] at hNontriv
  exact (not_le_of_gt ha₀) hNontriv

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
