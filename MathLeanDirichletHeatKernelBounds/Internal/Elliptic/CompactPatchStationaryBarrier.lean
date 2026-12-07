/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CompactPatchBarrierProfile
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData

/-! The stationary equation for a fixed barrier in each moving unit cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

/-- Restrict the actual global-energy stationary solution and transport it
with amplitude `a^s` to the very same coordinates as the weak solution. -/
theorem stationary_barrier_unit_cap_rescale
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {Ω D : Set (Space d)} (hΩ : IsOpen Ω) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (hIn : Ω ∩ ball 0 1 ⊆ D)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (ψ : Space d → ℝ) (hψ : MemHs s ψ)
    (hForm : ∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 ψ (Hs.toL2 s (p : Hs d s)) = 0)
    (t₀ : ℝ) (c : Space d) (hc : c ∈ ball (0 : Space d) (1 / 4))
    (a : ℝ) (ha : 0 < a) (haCap : a ≤ 1 / 4) :
    let Ω₁ := {x : Space d | c + a • x ∈ Ω}
    let K₁ (x y : Space d) := ENNReal.ofReal (a ^ ((d : ℝ) + 2 * s)) * K (c + a • x) (c + a • y)
    let φ (x : Space d) := ψ (c + a • x) / a ^ s
    IsWeakSolution s (fun _ : ℝ => K₁) (Ioo (-1) 0) (Ω₁ ∩ ball 0 1) (fun z => φ z.2) 0 := by
  intro Ω₁ K₁ φ
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine c a ha O
  let I := backwardInterval s t₀ a
  let B := ball c a
  let U : SpaceTime d → ℝ := fun z => ψ z.2
  have hB : B ⊆ ball (0 : Space d) 1 := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hc, haCap]
  have hOpen : IsOpen (Ω ∩ B) := hΩ.inter isOpen_ball
  have hSub : Ω ∩ B ⊆ D := (inter_subset_inter_right _ hB).trans hIn
  have hA : 0 < a ^ s := Real.rpow_pos_of_pos ha _
  have hTime : t₀ - a ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos ha _)
  have hWeakD : IsWeakSolution s (fun _ : ℝ => K) I D U 0 :=
    stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper K hK D hD hDb
      ψ hψ hForm _ _ hTime
  have hWeak := IsWeakSolution.restrict_space s (fun _ => K) I D (Ω ∩ B) U 0 hWeakD hOpen hSub
  have hRescale := IsWeakSolution.rescale hd s hs (fun _ => K) I (Ω ∩ B) U 0 hWeak
    t₀ c a (a ^ s) ha hA O
  have hI : timeAffine t₀ a s ha ⁻¹' I = Ioo (-1 : ℝ) 0 :=
    timeAffine_preimage_backwardInterval t₀ a s ha
  have hPreBall : A ⁻¹' B = ball 0 1 := by
    simpa only [O, A, B, spatialAffine_apply, map_zero, smul_zero, add_zero, mul_one] using
      spatialAffine_preimage_ball c a ha O (0 : Space d) 1
  have hPre : A ⁻¹' (Ω ∩ B) = Ω₁ ∩ ball 0 1 := by
    rw [preimage_inter, hPreBall]
    rfl
  change IsWeakSolution s (fun _ => K₁) (timeAffine t₀ a s ha ⁻¹' I)
    (A ⁻¹' (Ω ∩ B)) (fun z => (a ^ s)⁻¹ * ψ (c + a • z.2))
    (fun _ => (a ^ (2 * s) / a ^ s) * 0) at hRescale
  rw [hI, hPre] at hRescale
  change IsWeakSolution s (fun _ => K₁) (Ioo (-1) 0) (Ω₁ ∩ ball 0 1)
    (fun z => φ z.2) (fun _ => 0)
  simpa only [φ, Pi.zero_apply, mul_zero, div_eq_mul_inv, mul_comm, zero_mul] using hRescale

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
