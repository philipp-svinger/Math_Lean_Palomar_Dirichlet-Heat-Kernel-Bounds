/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyCompactPatchHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalStripBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.C1AlphaAffinePullback
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! One actual representative through the closed physical boundary cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem parabolic_unit_tail_finite_of_globally_bounded
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u : SpaceTime d → ℝ) (I : Set ℝ) (M : ℝ)
    (hMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ M) :
    tailTimeNorm ∞ I s 1 (0 : Space d) u < ∞ := by
  let C := |M| * ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s))
  have hTail : ∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal C := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hBound] with t ht
    rw [← tail_const_eq hd hs 1 one_pos (0 : Space d) M t]
    unfold tail
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply lintegral_mono_ae
    rw [Measure.restrict_univ] at ht
    filter_upwards [ae_restrict_of_ae ht] with x hx
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (hx.trans (le_abs_self M)) (Real.rpow_nonneg (norm_nonneg _) _))
  exact (Variational.Applications.ordinaryTailTimeNorm_top_le_of_ae
    s 1 I 0 u hMeas (ENNReal.ofReal C) hTail).trans_lt
    ENNReal.ofReal_lt_top

/-- The bounded actual weak solution on a physical curved cylinder has
one representative continuous on the closure of its domain half-cylinder.
Only finiteness of the original height and source norms is used. -/
theorem parabolic_bounded_physical_boundary_closure_rep_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (u f : SpaceTime d → ℝ) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    IsWeakSolution s (fun _ => K) I (Ω ∩ B) u f →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    eLpNorm u ∞ (volume.restrict (I ×ˢ univ)) < ∞ →
    eLpNorm f ∞ (volume.restrict (I ×ˢ (Ω ∩ B))) < ∞ →
    let Q := centeredCylinder s Ω t₀ x₀ (R / 2)
    ∃ v : SpaceTime d → ℝ, ContinuousOn v (closure Q) ∧ u =ᵐ[volume.restrict Q] v := by
  intro I B hu huZero huFin hfFin Q
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let Ω₁ := A ⁻¹' Ω
  let K₁ (x y : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
  let J := Ioo (-1 : ℝ) 0
  let B₁ := ball (0 : Space d) 1
  let D₁ := Ω₁ ∩ B₁
  let v (z : SpaceTime d) := u (P z)
  let h (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  obtain ⟨hvWeak, hvZero, hvFin, hhFin, _, _⟩ :=
    parabolic_boundary_expansion_affine_data hd hs Ω K t₀ x₀ R hR O u f hu huZero huFin hfFin
  obtain ⟨hK₁, hTrans₁⟩ := stationary_affine_kernel_data K hK hTrans x₀ R hR O
  have hΩ₁ : IsC1AlphaDomain α Ω₁ := hΩ.preimage_spatialAffine hα.1.le x₀ R hR O
  have hΩ₁c : Ω₁ᶜ.Nonempty := by
    obtain ⟨x, hx⟩ := hΩc
    refine ⟨A.symm x, ?_⟩
    change A (A.symm x) ∉ Ω
    rwa [A.apply_symm_apply]
  have hTwoS : 0 < 2 * s := by positivity
  have hhS : s / 2 < s := by linarith only [hs]
  have hKernel : IsHolderKernelOn s (s / 2) upper (cylinder s univ 1) (fun _ => K₁) := by
    intro t x y _ _ _ τ _ z _
    change |(K₁ (x + z) (y + z)).toReal - (K₁ x y).toReal| ≤ _
    rw [show K₁ (x + z) (y + z) = K₁ x y from hTrans₁ x y z, sub_self, abs_zero]
    have hUp : 0 ≤ upper := hlower.le.trans hupper
    positivity
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using hTwoS
  let M := (eLpNorm v ∞ (volume.restrict (J ×ˢ univ))).toReal
  let L := (eLpNorm h ∞ (volume.restrict (J ×ˢ D₁))).toReal
  have hvB : ∀ᵐ z ∂volume.restrict (J ×ˢ (univ : Set (Space d))), |v z| ≤ M :=
    Interior.ae_abs_le_eLpNorm_top_toReal _ v hvFin
  have hhB : ∀ᵐ z ∂volume.restrict (J ×ˢ D₁), |h z| ≤ L :=
    Interior.ae_abs_le_eLpNorm_top_toReal _ h hhFin
  have hTail : tailTimeNorm ∞ J s 1 (0 : Space d) v < ∞ :=
    parabolic_unit_tail_finite_of_globally_bounded hd hs v J M hvWeak.2.2.2.1 hvB
  have hSource : mixedLpNorm ∞ ∞ J D₁ h < ∞ := by
    have hLe := mixedLpNorm_le_const_of_ae_bound ∞ ∞ J D₁ hvWeak.2.2.2.2.1 L hhB
    apply hLe.trans_lt
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D₁) :=
      isFiniteMeasure_restrict.mpr ((measure_mono (show D₁ ⊆ B₁ from inter_subset_right)).trans_lt
        measure_ball_lt_top).ne
    have hc : eLpNorm (fun _ : Space d => L) ∞ (volume.restrict D₁) < ∞ :=
      (memLp_const L).eLpNorm_lt_top
    change eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => L) ∞ (volume.restrict D₁))
      ∞ (volume.restrict J) < ∞
    exact (memLp_const_eNorm (by simpa only [eNorm_eq_self] using hc.ne)).eLpNorm_lt_top
  obtain ⟨_, _, hRep⟩ := Variational.Applications.morrey_holder_on_compact_patch_exists
    hd hs hs₁ hds hα (half_pos hs) hhS (half_pos hs) hhS hlower hupper
    (q := ∞) (r := ∞) (by simp) (by simp) hGap hΩ₁ hΩ₁c
  obtain ⟨V, hVEq, hVCont, _⟩ := hRep (fun _ => K₁) hK₁ hKernel v h M ENNReal.toReal_nonneg
    hvWeak hvZero hSource
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ _)) hvB)
    hTail
  have hSpatial :
      A ⁻¹' ball x₀ (R / 2) = ball (0 : Space d) (1 / 2) := by
    simpa only [A, spatialAffine_apply, map_zero, smul_zero, add_zero,
      show R * (1 / 2 : ℝ) = R / 2 by ring]
      using spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 2)
  have hTime : timeAffine t₀ R s hR ⁻¹' backwardInterval s t₀ (R / 2) =
      Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 := by
    simpa only [backwardInterval, zero_sub, show R * (1 / 2 : ℝ) = R / 2 by ring]
      using timeAffine_preimage_backwardInterval_scaled s t₀ R (1 / 2) hR (by norm_num)
  have hPre : P ⁻¹' Q = cylinder s Ω₁ (1 / 2) := by
    change (timeAffine t₀ R s hR ⁻¹' backwardInterval s t₀ (R / 2)) ×ˢ
      (A ⁻¹' (Ω ∩ ball x₀ (R / 2))) = _
    rw [hTime, preimage_inter, hSpatial]
    rfl
  have hMap : MapsTo P.symm Q (cylinder s Ω₁ (1 / 2)) := by
    intro z hz
    rw [← hPre]
    change P (P.symm z) ∈ Q
    rwa [P.apply_symm_apply]
  let V₀ (z : SpaceTime d) := V (P.symm z)
  refine ⟨V₀, hVCont.comp P.symm.continuous.continuousOn (hMap.closure P.symm.continuous), ?_⟩
  have hEq : v =ᵐ[volume.restrict (P ⁻¹' Q)] V := by rw [hPre]; exact hVEq.2
  filter_upwards [spacetimeAffine_ae_push t₀ x₀ R s hR O Q hEq] with z hz
  change u (P (P.symm z)) = V₀ z at hz
  rwa [P.apply_symm_apply] at hz

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
