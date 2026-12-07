/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The zero temporal shift in the simultaneous coefficient condition. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter Metric Set
open scoped Topology

/-- On an open base region the strictly negative shifts of the introductory
display imply the frozen estimate at zero shift, with exactly the same
constant. The shifted spatial points may lie outside the base region. -/
theorem isHolderKernelOn_iff_negative_time_shifts
    {d : ℕ} {s σ Λ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    {A : Set (SpaceTime d)} (hA : IsOpen A) (K : Kernel d) :
    IsHolderKernelOn s σ Λ A K ↔
      ∀ t x y, (t, x) ∈ A → (t, y) ∈ A → x ≠ y →
        ∀ τ ∈ Ioo (-1 : ℝ) 0, ∀ h ∈ ball (0 : Space d) 1,
          |(K (t + τ) (x + h) (y + h)).toReal - (K t x y).toReal| ≤
            Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := by
  constructor
  · intro H t x y hx hy hxy τ hτ
    exact H t x y hx hy hxy τ ⟨hτ.1, hτ.2.le⟩
  intro H t x y hx hy hxy τ hτ h hh
  rcases lt_or_eq_of_le hτ.2 with hneg | rfl
  · exact H t x y hx hy hxy τ ⟨hτ.1, hneg⟩ h hh
  let q := σ / (2 * s)
  let D := ‖x - y‖ ^ ((d : ℝ) + 2 * s)
  have hq : 0 < q := div_pos hσ (by positivity)
  have hbase (v : Space d) (hv : (t, v) ∈ A) :
      ∀ᶠ δ : ℝ in 𝓝[>] 0, (t + δ, v) ∈ A := by
    have hc : Continuous (fun δ : ℝ => (t + δ, v)) :=
      (continuous_const.add continuous_id).prodMk continuous_const
    have ht : Tendsto (fun δ : ℝ => (t + δ, v)) (𝓝[>] 0) (𝓝 (t + 0, v)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht.eventually (hA.mem_nhds (by simpa only [add_zero] using hv))
  have hbound : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      |(K t (x + h) (y + h)).toReal - (K t x y).toReal| ≤
        Λ * (‖h‖ ^ σ + δ ^ q) / D + Λ * δ ^ q / D := by
    filter_upwards [hbase x hx, hbase y hy, Ioo_mem_nhdsGT zero_lt_one] with δ hx' hy' hδ
    have hτ' : -δ ∈ Ioo (-1 : ℝ) 0 := ⟨neg_lt_neg hδ.2, neg_lt_zero.mpr hδ.1⟩
    have hShift := H (t + δ) x y hx' hy' hxy (-δ) hτ' h hh
    have hTime := H (t + δ) x y hx' hy' hxy (-δ) hτ' 0 (mem_ball_self zero_lt_one)
    simp only [add_neg_cancel_right, abs_neg, abs_of_pos hδ.1] at hShift hTime
    simp only [add_zero, norm_zero, Real.zero_rpow hσ.ne', zero_add] at hTime
    exact (abs_sub_le _ (K (t + δ) x y).toReal _).trans
      (add_le_add hShift (by rwa [abs_sub_comm] at hTime))
  have hpow : Tendsto (fun δ : ℝ => δ ^ q) (𝓝[>] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).rpow_const_nhds_zero hq
  have hlim : Tendsto (fun δ : ℝ => Λ * (‖h‖ ^ σ + δ ^ q) / D + Λ * δ ^ q / D)
      (𝓝[>] 0) (𝓝 (Λ * (‖h‖ ^ σ + 0) / D + Λ * 0 / D)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.add hpow)).div_const D).add
      ((tendsto_const_nhds.mul hpow).div_const D)
  simpa only [add_zero, abs_zero, Real.zero_rpow hq.ne', mul_zero, zero_div, q, D] using
    ge_of_tendsto hlim hbound

end MathLeanDirichletHeatKernelBounds.Internal
