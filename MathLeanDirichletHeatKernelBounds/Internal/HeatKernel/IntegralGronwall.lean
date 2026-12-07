/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.ProjIcc

/-! A scalar integral Grönwall estimate for the weighted short-jump energy, with a fixed
exponential spatial weight. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set

/-- Integral Grönwall inequality on a finite interval, in the exponential form used for
the weighted short-jump energy estimate. -/
theorem integral_gronwall_exp_bound
    {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M) {F : ℝ → ℝ}
    (hFcont : ContinuousOn F (Icc a b))
    (_hFnonneg : ∀ t ∈ Icc a b, 0 ≤ F t)
    (hFle : ∀ t ∈ Icc a b,
      F t ≤ F a + ∫ r in a..t, M * F r) :
    ∀ t ∈ Icc a b, F t ≤ Real.exp (M * (t - a)) * F a := by
  let Fbar : ℝ → ℝ := fun t =>
    (fun x : Icc a b => F x) (Set.projIcc a b hab.le t)
  have hFsub : Continuous (fun x : Icc a b => F x) := by
    change Continuous ((Icc a b).domRestrict F)
    exact continuousOn_iff_continuous_domRestrict.mp hFcont
  have hFbar_cont : Continuous Fbar := by
    change Continuous ((fun x : Icc a b => F x) ∘ Set.projIcc a b hab.le)
    exact hFsub.comp continuous_projIcc
  have hFbar_eq (t : ℝ) (ht : t ∈ Icc a b) : Fbar t = F t := by
    dsimp [Fbar]
    rw [Set.projIcc_of_mem hab.le ht]
  let q : ℝ → ℝ := fun r => M * Fbar r
  have hqcont : Continuous q := continuous_const.mul hFbar_cont
  let G : ℝ → ℝ := fun t => F a + ∫ r in a..t, q r
  have hInt_eq (t : ℝ) (ht : t ∈ Icc a b) :
      ∫ r in a..t, M * F r = ∫ r in a..t, q r := by
    apply intervalIntegral.integral_congr_Ioo_of_le ht.1
    intro r hr
    have hrab : r ∈ Icc a b :=
      ⟨le_of_lt hr.1, (le_of_lt hr.2).trans ht.2⟩
    change M * F r = M * Fbar r
    rw [hFbar_eq r hrab]
  have hFleG (t : ℝ) (ht : t ∈ Icc a b) : F t ≤ G t := by
    calc
      F t ≤ F a + ∫ r in a..t, M * F r := hFle t ht
      _ = G t := by
        dsimp [G, q]
        rw [hInt_eq t ht]
  have hIntdiff : Differentiable ℝ (fun t => ∫ r in a..t, q r) :=
    intervalIntegral.differentiable_integral_of_continuous (a := a) hqcont
  have hGcont : Continuous G := by
    change Continuous (fun t => F a + ∫ r in a..t, q r)
    exact continuous_const.add hIntdiff.continuous
  have hGderiv (t : ℝ) : HasDerivAt G (q t) t := by
    change HasDerivAt (fun x => F a + ∫ r in a..x, q r) (q t) t
    exact (intervalIntegral.integral_hasDerivAt_right
      (hqcont.intervalIntegrable a t)
      hqcont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hqcont.continuousAt).const_add (F a)
  let W : ℝ → ℝ := fun t => Real.exp (-M * (t - a))
  have hWcont : Continuous W := by
    change Continuous (Real.exp ∘ (fun t : ℝ => (-M) * (t - a)))
    exact Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hWderiv (t : ℝ) : HasDerivAt W (-M * W t) t := by
    have harg : HasDerivAt (fun x : ℝ => (-M) * (x - a)) (-M) t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).sub_const a).const_mul (-M)
    simpa only [W, mul_comm] using harg.exp
  let H : ℝ → ℝ := fun t => W t * G t
  have hHcont : ContinuousOn H (Icc a b) := by
    change ContinuousOn (fun t => W t * G t) (Icc a b)
    exact (hWcont.mul hGcont).continuousOn
  have hHderiv (t : ℝ) :
      HasDerivAt H ((-M * W t) * G t + W t * q t) t := by
    change HasDerivAt (fun x => W x * G x)
      ((-M * W t) * G t + W t * q t) t
    exact (hWderiv t).mul (hGderiv t)
  have hHdiff : DifferentiableOn ℝ H (interior (Icc a b)) := by
    intro t ht
    exact (hHderiv t).differentiableAt.differentiableWithinAt
  have hHderiv_nonpos (t : ℝ) (ht : t ∈ interior (Icc a b)) : deriv H t ≤ 0 := by
    have htcc : t ∈ Icc a b := interior_subset ht
    have hcoeff : q t ≤ M * G t := by
      change M * Fbar t ≤ M * G t
      rw [hFbar_eq t htcc]
      exact mul_le_mul_of_nonneg_left (hFleG t htcc) hM
    have hWnonneg : 0 ≤ W t := by
      dsimp [W]
      exact (Real.exp_pos _).le
    rw [(hHderiv t).deriv]
    calc
      (-M * W t) * G t + W t * q t = W t * (q t - M * G t) := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hWnonneg (sub_nonpos.mpr hcoeff)
  have hHanti : AntitoneOn H (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hHcont hHdiff hHderiv_nonpos
  have hHa : H a = F a := by
    simp [H, W, G]
  intro t ht
  have hHle : W t * G t ≤ F a := by
    calc
      W t * G t = H t := rfl
      _ ≤ H a := hHanti (left_mem_Icc.mpr hab.le) ht ht.1
      _ = F a := hHa
  have hWpos : 0 < W t := by
    dsimp [W]
    exact Real.exp_pos _
  have hInvHle : (W t)⁻¹ * (W t * G t) ≤ (W t)⁻¹ * F a :=
    mul_le_mul_of_nonneg_left hHle (inv_nonneg.mpr hWpos.le)
  have hGbound : G t ≤ (W t)⁻¹ * F a := by
    calc
      G t = (W t)⁻¹ * (W t * G t) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hWpos), one_mul]
      _ ≤ (W t)⁻¹ * F a := hInvHle
  have hWinv : (W t)⁻¹ = Real.exp (M * (t - a)) := by
    change (Real.exp ((-M) * (t - a)))⁻¹ = _
    rw [show (-M) * (t - a) = -(M * (t - a)) by ring, Real.exp_neg, inv_inv]
  rw [hWinv] at hGbound
  exact (hFleG t ht).trans hGbound

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
