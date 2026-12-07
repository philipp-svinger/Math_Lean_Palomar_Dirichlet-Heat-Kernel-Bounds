/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.SharpL2Tail

/-! Scale-sharp local smoothing from the global section energy. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Metric
open Variational Interior
open scoped ENNReal

/-- The signed local bound has scale `R ^ (-d/2)` for a homogeneous
zero-exterior solution whose spatial L² norm is at most `M`.
The constant is independent of the domain, the radius, and the datum. -/
theorem dirichlet_sharp_local_smoothing_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (a b t : ℝ) (x : Space d) (R : ℝ), 0 < R →
        backwardInterval s t R ⊆ Ioo a b →
        ∀ (u : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
          IsWeakSolution s K (Ioo a b) Ω u 0 →
          (∀ z, z.2 ∉ Ω → u z = 0) →
          (∀ τ ∈ Ioo a b, MemLp (fun y => u (τ, y)) 2 (volume.restrict Ω) ∧
            (eLpNorm (fun y => u (τ, y)) 2 (volume.restrict Ω)).toReal ≤ M) →
          ∀ᵐ z ∂volume.restrict
            (centeredCylinder s (Set.univ : Set (Space d)) t x (R / 2)),
            |u z| ≤ C * R ^ (-(d : ℝ) / 2) * M := by
  obtain ⟨C₁, hC₁, hTail⟩ := ordinary_tail_global_l2_bound_exists hd hs
  obtain ⟨C₀, hC₀, hLocal⟩ := publicWeak_physical_signed_L2_local_bound hd hs hs₁ hds
    ∞ ∞ 1 1 (by simp) (by simp)
    (by simpa only [invExponent_top, mul_zero, add_zero] using (mul_pos zero_lt_two hs))
    lower upper hlower hupper
  let e : ℝ := -(d : ℝ) / 2
  let B : ℝ := C₁ * (1 / 2 : ℝ) ^ e
  have hB : 0 ≤ B := mul_nonneg hC₁ (Real.rpow_nonneg (by norm_num) _)
  have hC₀pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  refine ⟨C₀ * (1 + B), mul_pos hC₀pos (by linarith), ?_⟩
  intro Ω hΩ hBounded K hK a b t x R hR hTime u M hM hu hZero hSections
  let I := backwardInterval s t R
  let D := Ω ∩ ball x R
  obtain ⟨hParent, _, _⟩ := dirichlet_evolution_local_data hs Ω hΩ hBounded
    a b t R x hR hTime u M hM hu.2.2.2.1 hZero hSections
  have hParentReal : (eLpNorm u 2 (volume.restrict
      (centeredCylinder s (Set.univ : Set (Space d)) t x R))).toReal ≤ R ^ s * M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hParent).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hR.le _) hM))
  have hScale : (R / 2) ^ e = R ^ e * (1 / 2 : ℝ) ^ e := by
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
      Real.mul_rpow hR.le (by norm_num)]
  have hBudget : 0 ≤ B * R ^ e * M := by positivity
  have hTail' : ∀ᵐ τ ∂volume.restrict I,
      tail s (R / 2) x u τ ≤ ENNReal.ofReal (B * R ^ e * M) := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet : MeasurableSet I)] with τ hτ
    let f (y : Space d) := u (τ, y)
    have hSec := hSections τ (hTime hτ)
    have hInd : Ω.indicator f = f := by
      funext y
      by_cases hy : y ∈ Ω
      · exact indicator_of_mem hy f
      · exact (indicator_of_notMem hy f).trans (hZero (τ, y) hy).symm
    have hf : MemLp f 2 (volume : Measure (Space d)) :=
      hInd ▸ (memLp_indicator_iff_restrict hΩ.measurableSet.nullMeasurableSet).2 hSec.1
    have hNorm : eLpNorm f 2 volume = eLpNorm f 2 (volume.restrict Ω) := by
      conv_lhs => rw [← hInd]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hΩ.measurableSet.nullMeasurableSet
    have hNormLe : eLpNorm f 2 (volume : Measure (Space d)) ≤ ENNReal.ofReal M := by
      rw [hNorm, ← ENNReal.ofReal_toReal hSec.1.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal hSec.2
    have hCoef : C₁ * (R / 2) ^ e * M = B * R ^ e * M := by
      rw [hScale]
      dsimp [B]
      ring
    calc
      tail s (R / 2) x u τ ≤ ENNReal.ofReal (C₁ * (R / 2) ^ e) * eLpNorm f 2 volume :=
        hTail (R / 2) (half_pos hR) x f hf
      _ ≤ ENNReal.ofReal (C₁ * (R / 2) ^ e) * ENNReal.ofReal M := by
        gcongr
      _ = ENNReal.ofReal (B * R ^ e * M) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (Real.rpow_nonneg (half_pos hR).le _)), hCoef]
  have hRestriction := IsWeakSolution.restrict s K (Ioo a b) I Ω D u 0 hu
    isOpen_Ioo hTime (hΩ.inter isOpen_ball) inter_subset_left
  have hZeroLocal : u =ᵐ[volume.restrict (I ×ˢ (ball x R \ Ω))] 0 := by
    filter_upwards [ae_restrict_mem
      (isOpen_Ioo.measurableSet.prod (measurableSet_ball.diff hΩ.measurableSet))] with z hz
    exact hZero z hz.2.2
  have hSource : mixedLpNorm ∞ ∞ I D (0 : SpaceTime d → ℝ) = 0 := by
    simp [mixedLpNorm]
  have hAE := hLocal Ω hΩ K hK t x R hR u 0 hRestriction hZeroLocal _ hBudget
    (hSource.trans_lt ENNReal.zero_lt_top) hTail'
  have hPow : R ^ (e - s) * R ^ s = R ^ e := by
    rw [← Real.rpow_add hR, sub_add_cancel]
  filter_upwards [hAE] with z hz
  rw [hSource, ENNReal.toReal_zero, mul_zero, add_zero] at hz
  refine hz.trans ?_
  calc
    _ ≤ C₀ * (R ^ (e - s) * (R ^ s * M) + B * R ^ e * M) := by
      gcongr
    _ = C₀ * (1 + B) * R ^ e * M := by
      rw [← mul_assoc (R ^ (e - s)), hPow]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
