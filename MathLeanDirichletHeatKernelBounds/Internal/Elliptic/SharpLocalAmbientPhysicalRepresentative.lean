/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffHalfPatch
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.C1AlphaAffinePullback
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData

/-! A continuous representative on the full spatial half cylinder by zero extension. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The boundary-trace representative extends by zero on the ambient open
half cylinder and pushes to the original physical coordinates. The solution
needs only the original finite ordinary tail, not global bounded data. -/
theorem sharp_local_kernel_ambient_physical_half_rep_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    (hKH : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K)
    (u f : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    IsWeakSolution s K I (Ω ∩ B) u f →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    mixedLpNorm q r I (Ω ∩ B) f < ∞ →
    tailTimeNorm p I s (R * (1 / 2)) x₀ u < ∞ →
    ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn (centeredCylinder s univ t₀ x₀ (R * (1 / 2))) u v := by
  intro I B hu huZero hF hT
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine t₀ x₀ R s hR O
  let X := spatialAffine x₀ R hR O
  let Ω₁ := X ⁻¹' Ω
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let U (z : SpaceTime d) := u (P z)
  let G (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  let J := Ioo (-1 : ℝ) 0
  let B₁ := ball (0 : Space d) 1
  let A := cylinder s Ω₁ (1 / 2)
  let A₁ := cylinder s (univ : Set (Space d)) (1 / 2)
  have hΩ₁ : IsC1AlphaDomain α Ω₁ := hΩ.preimage_spatialAffine hα.le x₀ R hR O
  obtain ⟨hWeak, hZero, hScale⟩ := sharp_boundary_equation_affine_data
    hd hs Ω hΩ.1 K t₀ x₀ R hR O q r u f hu huZero
  have hF₁ : mixedLpNorm q r J (Ω₁ ∩ B₁) G < ∞ := by
    change mixedLpNorm q r J (Ω₁ ∩ B₁) G = _ at hScale
    rw [hScale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF
  have hT₁ : tailTimeNorm p J s (1 / 2) (0 : Space d) U < ∞ := by
    have h := ordinary_tail_time_norm_affine hd hs p t₀ x₀ hR O
      (ρ := 1 / 2) (by norm_num) u hu.2.2.2.1
    change tailTimeNorm p J s (1 / 2) (0 : Space d) U = _ at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT
  have hK₁ : IsEllipticKernel s lower upper K₁ := IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hKH₁ : IsHolderKernelOn s σ upper (cylinder s univ 1) K₁ := by
    have h := IsHolderKernelOn.rescale hKH hs hσ (hlower.le.trans hupper) t₀ x₀ R hR hR₁ O
    rw [spacetimeAffine_preimage_cylinder] at h
    simpa only [cylinder, univ_inter, Real.one_rpow] using h
  obtain ⟨_, _, hSharp⟩ := sharp_boundary_holder_on_closed_half_of_local_kernel_with_trace_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hp hq hr hGap Ω₁ hΩ₁
  obtain ⟨V, hV, hVC, _, hTrace⟩ := hSharp K₁ hK₁ hKH₁ U G hWeak hZero hT₁ hF₁
  have hA : IsOpen A := isOpen_Ioo.prod (hΩ₁.1.inter isOpen_ball)
  have hA₁ : IsOpen A₁ := isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)
  have hSub : A ⊆ A₁ := Set.prod_mono le_rfl (inter_subset_inter_left _ (subset_univ _))
  have hTrace₁ (z : SpaceTime d) (hz : z ∈ A₁ ∩ frontier A) : V z = 0 := by
    have hfront := hz.2
    rw [hA.frontier_eq] at hfront
    apply hTrace z hfront.1
    rw [hΩ₁.1.frontier_eq]
    refine ⟨?_, fun h => hfront.2 ⟨hz.1.1, h, hz.1.2.2⟩⟩
    have hSubset : A ⊆ Prod.snd ⁻¹' closure Ω₁ := fun _ h => subset_closure h.2.1
    exact closure_minimal hSubset (isClosed_closure.preimage continuous_snd) hfront.1
  have hZero₁ : U =ᵐ[volume.restrict (A₁ \ A)] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset _ hZero
    intro z hz
    have hPow : (1 / 2 : ℝ) ^ (2 * s) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
    have ht : -(1 / 2 : ℝ) ^ (2 * s) < z.1 := hz.1.1.1
    exact ⟨⟨by linarith only [hPow, ht], hz.1.1.2⟩,
      ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hz.1.2.2,
      fun h => hz.2 ⟨hz.1.1, h, hz.1.2.2⟩⟩
  classical
  let W (z : SpaceTime d) := if z ∈ A then V z else 0
  have hW : IsContinuousRepresentativeOn A₁ U W :=
    continuousRepresentative_zeroExtension hA hA₁ hSub (hVC.mono inter_subset_right)
      hTrace₁ hV.2 hZero₁
  let S := centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R * (1 / 2))
  have hPre : P ⁻¹' S = A₁ := by
    have h := spacetimeAffine_preimage_centeredCylinder_mul s t₀ x₀ hR O
      (univ : Set (Space d)) (ρ := 1 / 2) (by norm_num)
    simpa only [preimage_univ] using h
  have hMap : MapsTo P.symm S A₁ := by
    intro z hz
    rw [← hPre]
    simpa only [mem_preimage, P.apply_symm_apply] using hz
  refine ⟨fun z => W (P.symm z), hW.1.comp P.symm.continuous.continuousOn hMap, ?_⟩
  have hAE : U =ᵐ[volume.restrict (P ⁻¹' S)] W := by rw [hPre]; exact hW.2
  have h := spacetimeAffine_ae_push t₀ x₀ R s hR O S hAE
  exact h.mono fun z hz => by
    change u (P (P.symm z)) = W (P.symm z) at hz
    rwa [P.apply_symm_apply] at hz

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
