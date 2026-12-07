/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Extend a kernel from a compact physical time window while fixing the
kernel on that window. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped NNReal

/-- Outside the prescribed time window the kernel takes its nearest endpoint
value. -/
def clampKernelTime {d : ℕ} {a b : ℝ} (hab : a ≤ b) (K : Kernel d) : Kernel d :=
  fun t x y => K (Set.projIcc a b hab t).val x y

theorem clampKernelTime_eq_of_mem {d : ℕ} {a b t : ℝ} (hab : a ≤ b) (K : Kernel d)
    (ht : t ∈ Icc a b) : clampKernelTime hab K t = K t := by
  funext x y
  change K (Set.projIcc a b hab t).val x y = K t x y
  rw [Set.projIcc_of_mem hab ht]

theorem clampKernelTime_elliptic {d : ℕ} {a b s lower upper : ℝ} (hab : a ≤ b)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) :
    IsEllipticKernel s lower upper (clampKernelTime hab K) := by
  rcases hK with ⟨hMeas, hSymm, hBd⟩
  have ht : Measurable (fun z : ℝ × Space d × Space d => (Set.projIcc a b hab z.1).val) :=
    (continuous_subtypeVal.comp (LipschitzWith.projIcc hab).continuous).measurable.comp
      measurable_fst
  refine ⟨hMeas.comp (ht.prodMk measurable_snd), ?_, ?_⟩
  · intro t x y
    exact hSymm (Set.projIcc a b hab t).val x y
  · intro t x y hxy
    exact hBd (Set.projIcc a b hab t).val x y hxy

/-- The monotone nonexpansive time projection preserves the simultaneous
backward-shift Hölder modulus. -/
theorem clampKernelTime_holder {d : ℕ} {a b s σ upper : ℝ} (hab : a ≤ b)
    (hs : 0 < s) (hσ : 0 < σ) (hUpper : 0 ≤ upper)
    {D : Set (Space d)} {K : Kernel d}
    (hK : IsHolderKernelOn s σ upper (Icc a b ×ˢ D) K) :
    IsHolderKernelOn s σ upper (univ ×ˢ D) (clampKernelTime hab K) := by
  intro t x y hx hy hxy τ hτ h hh
  let c (r : ℝ) := (Set.projIcc a b hab r).val
  let ε := c (t + τ) - c t
  have hε0 : ε ≤ 0 :=
    sub_nonpos.mpr (Set.monotone_projIcc hab (by linarith only [hτ.2] : t + τ ≤ t))
  have hAbs : |ε| ≤ |τ| := by
    have h := (LipschitzWith.projIcc hab).dist_le_mul (t + τ) t
    change dist (c (t + τ)) (c t) ≤ (↑(1 : ℝ≥0) : ℝ) * dist (t + τ) t at h
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_cancel_left] at h
    exact h
  have hε : ε ∈ Ioc (-1 : ℝ) 0 := by
    have hτAbs : |τ| < 1 := by rw [abs_of_nonpos hτ.2]; linarith only [hτ.1]
    rw [abs_of_nonpos hε0] at hAbs
    exact ⟨by linarith only [hAbs, hτAbs], hε0⟩
  have hShift : c t + ε = c (t + τ) := by dsimp only [ε]; ring
  have hH := hK (c t) x y
    ⟨(Set.projIcc a b hab t).property, hx.2⟩
    ⟨(Set.projIcc a b hab t).property, hy.2⟩ hxy ε hε h hh
  rw [hShift] at hH
  refine hH.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hUpper)
    (Real.rpow_nonneg (norm_nonneg _) _))
  exact add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg _) hAbs (by positivity))

/-- Weak equations are unchanged if their kernel slices agree at all
times in the actual open carrier. -/
theorem weak_solution_congr_kernel_on_time
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)} {K L : Kernel d}
    {u f : SpaceTime d → ℝ} (hK : ∀ t ∈ I, K t = L t) (hu : IsWeakSolution s K I D u f) :
    IsWeakSolution s L I D u f := by
  obtain ⟨hI, hD, hDbd, hMeas, hF, hInf, hTwo, hEnergy, hTail, hWeak⟩ := hu
  refine ⟨hI, hD, hDbd, hMeas, hF, hInf, hTwo, hEnergy, hTail, ?_⟩
  intro φ φt hφ
  obtain ⟨hTime, hSource, hPairs, hEq⟩ := hWeak φ φt hφ
  refine ⟨hTime, hSource, hPairs.congr ?_, ?_⟩
  · have hWindow :
        MeasurableSet (I ×ˢ (univ : Set (Space d × Space d))) :=
      hI.measurableSet.prod MeasurableSet.univ
    filter_upwards [ae_restrict_mem hWindow] with z hz
    rw [hK z.1 hz.1]
  · have hForm :
        (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) =
        ∫ t in I, energyForm L t (fun x => u (t, x)) (fun x => φ (t, x)) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hI.measurableSet] with t ht
      unfold energyForm
      rw [hK t ht]
    exact (show _ from hForm ▸ hEq)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
