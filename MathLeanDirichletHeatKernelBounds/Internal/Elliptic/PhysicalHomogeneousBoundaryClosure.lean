/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalBoundaryClosureRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousPhysicalCutoff

/-! Terminal representatives obtained from actual homogeneous L¹ data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The bounded cutoff coincides with the original weak solution on a
smaller cylinder, where the actual bounded-source representative extends
through the original top face. -/
theorem parabolic_homogeneous_physical_l1_boundary_closure_rep_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (u : SpaceTime d → ℝ) (T : ℝ) (hT : 0 ≤ T) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    IntegrableOn u (I ×ˢ B) volume →
    (∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
    let Q := centeredCylinder s Ω t₀ x₀ (R / 8)
    ∃ v : SpaceTime d → ℝ, ContinuousOn v (closure Q) ∧ u =ᵐ[volume.restrict Q] v := by
  intro I B hu huZero huInt huTail Q
  obtain ⟨C, _, hCutoff⟩ :=
    parabolic_homogeneous_physical_l1_cutoff_exists hd hs hs₁ hds hlower hupper
  obtain ⟨f, hw, hwB, hfB, hwZ⟩ :=
    hCutoff Ω hΩ.1 K hK t₀ x₀ R hR u T hT hu huZero huInt huTail
  let w := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator u
  let a := R / 4
  let J := backwardInterval s t₀ a
  let J' := backwardInterval s t₀ (R / 2)
  let A := ball x₀ a
  let D := Ω ∩ A
  have ha : 0 < a := by dsimp only [a]; positivity
  have haq : a ≤ R / 2 := by dsimp only [a]; linarith only [hR]
  have hJ : J ⊆ J' :=
    backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow ha.le haq (by positivity)) _) le_rfl
  have hWeak : IsWeakSolution s (fun _ => K) J D w f :=
    IsWeakSolution.restrict_time s (fun _ => K) J' J D w f hw isOpen_Ioo hJ
  have hZero : w =ᵐ[volume.restrict (J ×ˢ (A \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (prod_mono hJ (sdiff_subset_sdiff_left (ball_subset_ball haq))) hwZ
  have hFinite (F : SpaceTime d → ℝ) (μ : Measure (SpaceTime d)) (M : ℝ)
      (hMeas : AEStronglyMeasurable F μ) (hBound : ∀ᵐ z ∂μ, |F z| ≤ M) :
      eLpNorm F ∞ μ < ∞ := by
    rw [eLpNorm_exponent_top hMeas]
    exact (eLpNormEssSup_le_of_ae_bound
      (by simpa only [Real.norm_eq_abs] using hBound)).trans_lt ENNReal.ofReal_lt_top
  have hwFin : eLpNorm w ∞ (volume.restrict (J ×ˢ univ)) < ∞ :=
    hFinite w _ _ hWeak.2.2.2.1
      (ae_restrict_of_ae_restrict_of_subset (prod_mono_left hJ) hwB)
  have hfFin : eLpNorm f ∞ (volume.restrict (J ×ˢ D)) < ∞ :=
    hFinite f _ _ hWeak.2.2.2.2.1
      (ae_restrict_of_ae_restrict_of_subset (prod_mono_left hJ) hfB)
  obtain ⟨v, hCont, hEq⟩ := parabolic_bounded_physical_boundary_closure_rep_exists
    hd hs hs₁ hds hlower hupper hα Ω hΩ hΩc K hK hTrans t₀ x₀ a ha w f
      hWeak hZero hwFin hfFin
  have hEqRadius : a / 2 = R / 8 := by dsimp only [a]; ring
  rw [hEqRadius] at hCont hEq
  refine ⟨v, hCont, ?_⟩
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball)
  filter_upwards [hEq, ae_restrict_mem hQ] with z hz hzQ
  change w z = v z at hz
  have hW : w z = u z := indicator_of_mem (mem_prod.mpr
    ⟨mem_univ _, ball_subset_ball (by linarith only [hR] : R / 8 ≤ R / 2) hzQ.2.2⟩) u
  rwa [hW] at hz

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
