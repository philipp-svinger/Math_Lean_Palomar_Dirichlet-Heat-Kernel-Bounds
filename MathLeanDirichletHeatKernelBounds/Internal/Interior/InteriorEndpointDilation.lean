/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ClosedCylinderHolderAffine
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData

/-! Physical-radius dilation for the local interior endpoint estimate.

Transport the actual local weak solution, mixed norm, ordinary tail and
closed-half-cylinder representative under the same parabolic affine map.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- Push an actual continuous representative and its parabolic Hölder pair
inequality from the normalized closed half cylinder to the physical one.
`parabolicHolderSeminorm_rescale` supplies the exact factor `R^(-γ)` and
uses the physical parabolic denominator. -/
theorem closed_half_cylinder_holder_seminorm_affine_pushforward
    {d : ℕ} {s γ : ℝ} (hs : 0 < s)
    (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (u V : SpaceTime d → ℝ) (C : ℝ) :
    let P := spacetimeAffine t₀ x₀ R s hR O
    let A₁ := centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 2)
    let A := centeredCylinder s (univ : Set (Space d)) t₀ x₀ (R / 2)
    let U (z : SpaceTime d) := u (P z)
    IsContinuousRepresentativeOn A₁ U V →
    ContinuousOn V (closure A₁) →
    parabolicHolderSeminorm s γ (closure A₁) V ≤ ENNReal.ofReal C →
    IsContinuousRepresentativeOn A u (fun z => V (P.symm z)) ∧
      ContinuousOn (fun z => V (P.symm z)) (closure A) ∧
      parabolicHolderSeminorm s γ (closure A) (fun z => V (P.symm z)) ≤
        ENNReal.ofReal (R ^ (-γ) * C) := by
  intro P A₁ A U hRep hVCont hVHolder
  have hA : P ⁻¹' A = A₁ := by
    dsimp only [P, A, A₁]
    rw [show R / 2 = R * (1 / 2 : ℝ) by ring]
    exact spacetimeAffine_preimage_centeredCylinder_mul_radius
      t₀ x₀ R s hR O (by norm_num)
  have hClose : P ⁻¹' closure A = closure A₁ := by
    rw [P.preimage_closure, hA]
  have hMap : MapsTo P.symm (closure A) (closure A₁) := by
    intro z hz
    rw [← hClose]
    simpa only [mem_preimage, P.apply_symm_apply] using hz
  let v : SpaceTime d → ℝ := fun z => V (P.symm z)
  have hCont : ContinuousOn v (closure A) :=
    hVCont.comp P.symm.continuous.continuousOn hMap
  have hRepEq : U =ᵐ[volume.restrict (P ⁻¹' A)] V := by
    rw [hA]
    exact hRep.2
  have hRepPush := spacetimeAffine_ae_push t₀ x₀ R s hR O A hRepEq
  have hRep' : u =ᵐ[volume.restrict A] v := by
    filter_upwards [hRepPush] with z hz
    change u (P (P.symm z)) = V (P.symm z) at hz
    simpa only [P.apply_symm_apply, v] using hz
  have hScale := parabolicHolderSeminorm_rescale γ s hs
    (closure A) v t₀ x₀ R 1 hR one_pos O
  change parabolicHolderSeminorm s γ (P ⁻¹' closure A)
      (fun z => (1 : ℝ)⁻¹ * v (P z)) = _ at hScale
  have hComp : (fun z => (1 : ℝ)⁻¹ * v (P z)) = V := by
    funext z
    simp only [inv_one, one_mul, v, P.symm_apply_apply]
  rw [hClose, hComp, inv_one, ENNReal.ofReal_one, one_mul] at hScale
  let k : ℝ≥0∞ := ENNReal.ofReal (R ^ γ)
  let l : ℝ≥0∞ := ENNReal.ofReal (R ^ (-γ))
  have hRγneg : 0 < R ^ (-γ) := Real.rpow_pos_of_pos hR (-γ)
  have hlk : l * k = 1 := by
    dsimp only [l, k]
    rw [← ENNReal.ofReal_mul hRγneg.le, ← Real.rpow_add hR, neg_add_cancel,
      Real.rpow_zero, ENNReal.ofReal_one]
  have hScaled : k * parabolicHolderSeminorm s γ (closure A) v =
      parabolicHolderSeminorm s γ (closure A₁) V := by
    simpa only [k, ENNReal.ofReal_one, one_mul] using hScale.symm
  have hHolder : parabolicHolderSeminorm s γ (closure A) v ≤
      ENNReal.ofReal (R ^ (-γ) * C) := by
    calc
      _ = l * (k * parabolicHolderSeminorm s γ (closure A) v) := by
        rw [← mul_assoc, hlk, one_mul]
      _ ≤ l * ENNReal.ofReal C := mul_le_mul' le_rfl (hScaled.le.trans hVHolder)
      _ = ENNReal.ofReal (R ^ (-γ) * C) := by
        dsimp only [l]
        rw [ENNReal.ofReal_mul hRγneg.le]
  exact ⟨⟨hCont.mono subset_closure, hRep'⟩, hCont, hHolder⟩

/-- Transport the weak equation, ellipticity, local squared norm, forcing and tail
at every positive physical radius. -/
theorem interior_endpoint_unit_data_affine
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s)
    {q r : ℝ≥0∞} (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f : SpaceTime d → ℝ)
    (hWeak : IsWeakSolution s K (backwardInterval s t₀ R) (ball x₀ R) u f)
    (T : ℝ)
    (hF : mixedLpNorm q r (backwardInterval s t₀ R) (ball x₀ R) f < ∞)
    (hTail : ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ R),
      tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) :
    let I₁ := Ioo (-1 : ℝ) 0
    let B₁ := ball (0 : Space d) 1
    let P := spacetimeAffine t₀ x₀ R s hR O
    let K₁ := rescaleKernel K s t₀ x₀ R hR O
    let U (z : SpaceTime d) := u (P z)
    let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
    IsWeakSolution s K₁ I₁ B₁ U F ∧
      IsEllipticKernel s lower upper K₁ ∧
      MemLp U 2 (volume.restrict (I₁ ×ˢ B₁)) ∧
      (eLpNorm U 2 (volume.restrict (I₁ ×ˢ B₁))).toReal =
        R ^ (-(d : ℝ) / 2 - s) *
          (eLpNorm u 2 (volume.restrict
            (backwardInterval s t₀ R ×ˢ ball x₀ R))).toReal ∧
      mixedLpNorm q r I₁ B₁ F < ∞ ∧
      (mixedLpNorm q r I₁ B₁ F).toReal =
        R ^ (2 * s - (2 * s * invExponent q + (d : ℝ) * invExponent r)) *
          (mixedLpNorm q r (backwardInterval s t₀ R) (ball x₀ R) f).toReal ∧
      (∀ᵐ t ∂volume.restrict I₁,
        tail s (1 / 2) (0 : Space d) U t ≤ ENNReal.ofReal T) := by
  intro I₁ B₁ P K₁ U F
  let I := backwardInterval s t₀ R
  let B := ball x₀ R
  let J := Ioo (-1 : ℝ) 0
  let B₀ := ball (0 : Space d) 1
  let X := spatialAffine x₀ R hR O
  let Tmap := timeAffine t₀ R s hR
  let u' : SpaceTime d → ℝ := fun z => u (P z)
  let f' : SpaceTime d → ℝ := fun z => R ^ (2 * s) * f (P z)
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (B \ (univ : Set (Space d))))] 0 := by
    simp only [sdiff_univ, prod_empty, Measure.restrict_empty, ae_zero]
    exact eventually_bot
  have hEquation := sharp_boundary_equation_affine_data hd hs
    (univ : Set (Space d)) isOpen_univ K t₀ x₀ R hR O q r u f
    (by simpa only [univ_inter] using hWeak) hzero
  have hWeak₁ : IsWeakSolution s K₁ J B₀ u' f' := by
    simpa only [K₁, J, B₀, u', f', preimage_univ, univ_inter] using hEquation.1
  have hSourceExact : mixedLpNorm q r J B₀ f' =
      ENNReal.ofReal (R ^ (2 * s - ((d : ℝ) * invExponent r +
        2 * s * invExponent q))) * mixedLpNorm q r I B f := by
    simpa only [J, B₀, f', preimage_univ, univ_inter] using hEquation.2.2
  have hK₁ : IsEllipticKernel s lower upper K₁ :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hzero₁ : u' =ᵐ[volume.restrict (J ×ˢ (B₀ \ B₀))] 0 := by
    simp only [sdiff_self, prod_empty, Measure.restrict_empty, ae_zero]
    exact eventually_bot
  have hMem₁ := (publicWeak_localZero_regionalData hd hs (-1) 0 K₁
    B₀ B₀ u' f' hWeak₁ Metric.isOpen_ball.measurableSet hzero₁).1
  have hIpre : Tmap ⁻¹' I = J := by
    simpa only [Tmap, I, J] using timeAffine_preimage_backwardInterval t₀ R s hR
  have hBpre : X ⁻¹' B = B₀ := by
    simpa only [X, B, B₀, spatialAffine_apply, map_zero, smul_zero,
      add_zero, mul_one] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) 1
  have hPpre : P ⁻¹' (I ×ˢ B) = J ×ˢ B₀ := by
    change (Tmap ⁻¹' I) ×ˢ (X ⁻¹' B) = J ×ˢ B₀
    rw [hIpre, hBpre]
  have humeasData := hWeak.2.2.2.1
  let um : SpaceTime d → ℝ := humeasData.mk u
  have hum : Measurable um := humeasData.measurable_mk
  have huAe : u =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] um :=
    humeasData.ae_eq_mk
  have hImeas : MeasurableSet I := by simp [I, backwardInterval]
  have hAffineMem : MemLp u' 2 (volume.restrict (P ⁻¹' (I ×ˢ B))) := by
    rwa [hPpre]
  have hL2Unit := (spacetime_eLpNorm_affine_of_memLp t₀ x₀ R s hR O
    (I ×ˢ B) (hImeas.prod Metric.isOpen_ball.measurableSet) u 2 hAffineMem).2
  change eLpNorm u' 2 (volume.restrict (P ⁻¹' (I ×ˢ B))) = _ at hL2Unit
  rw [hPpre] at hL2Unit
  have hL2UnitReal : (eLpNorm u' 2 (volume.restrict (J ×ˢ B₀))).toReal =
      R ^ (-(d : ℝ) / 2 - s) * (eLpNorm u 2 (volume.restrict (I ×ˢ B))).toReal := by
    rw [hL2Unit, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, invExponent_two,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)),
      ← Real.rpow_neg hR.le, ← Real.rpow_mul hR.le]
    rw [show -((d : ℝ) + 2 * s) * (1 / 2) = -(d : ℝ) / 2 - s by ring]
  have hSource₁ : mixedLpNorm q r J B₀ f' < ∞ := by
    rw [hSourceExact]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF
  have hSourceExponent :
      2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) =
        2 * s - (2 * s * invExponent q + (d : ℝ) * invExponent r) := by
    rw [add_comm ((d : ℝ) * invExponent r)]
  have hSourceReal : (mixedLpNorm q r J B₀ f').toReal =
      R ^ (2 * s - (2 * s * invExponent q + (d : ℝ) * invExponent r)) *
        (mixedLpNorm q r I B f).toReal := by
    rw [hSourceExact, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (Real.rpow_pos_of_pos hR _).le]
    rw [hSourceExponent]
  let Tall := fun t => tail s (R / 2) x₀ u t
  let TallModel := fun t => tail s (R / 2) x₀ um t
  have hTailRep : ∀ᵐ t ∂volume.restrict I, Tall t = TallModel t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict huAe] with t ht
    have ht' : (fun x => u (t, x)) =ᵐ[volume] (fun x => um (t, x)) := by
      change (fun x => u (t, x)) =ᵐ[volume.restrict (univ : Set (Space d))] _ at ht
      simpa only [Measure.restrict_univ] using ht
    exact tail_congr_ae s (R / 2) x₀ t ht'
  have hTailPull₀ := timeAffine_ae_pull t₀ R s hR I hTail
  have hTailRepPull₀ := timeAffine_ae_pull t₀ R s hR I hTailRep
  have hTailPull : ∀ᵐ t ∂volume.restrict J,
      tail s (R / 2) x₀ u (Tmap t) ≤ ENNReal.ofReal T := by
    change ∀ᵐ t ∂volume.restrict (Tmap ⁻¹' I), _ at hTailPull₀
    rw [hIpre] at hTailPull₀
    exact hTailPull₀
  have hTailRepPull : ∀ᵐ t ∂volume.restrict J,
      Tall (Tmap t) = TallModel (Tmap t) := by
    change ∀ᵐ t ∂volume.restrict (Tmap ⁻¹' I), _ at hTailRepPull₀
    rw [hIpre] at hTailRepPull₀
    exact hTailRepPull₀
  have hPpreAll : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J ×ˢ univ := by
    change (Tmap ⁻¹' I) ×ˢ (spatialAffine x₀ R hR O ⁻¹' (univ : Set (Space d))) = _
    rw [hIpre, preimage_univ]
  have huPullAll₀ := spacetimeAffine_ae_pull t₀ x₀ R s hR O
    (I ×ˢ (univ : Set (Space d))) huAe
  rw [hPpreAll] at huPullAll₀
  have huPullAll : u' =ᵐ[volume.restrict (J ×ˢ (univ : Set (Space d)))]
      (fun z => um (P z)) := by
    filter_upwards [huPullAll₀] with z hz
    change u (P z) = um (P z) at hz
    exact hz
  have hTailUnitEq : ∀ᵐ t ∂volume.restrict J,
      tail s (1 / 2) (0 : Space d) u' t =
        tail s (1 / 2) (0 : Space d) (fun z => um (P z)) t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict huPullAll] with t ht
    have ht' : (fun x => u' (t, x)) =ᵐ[volume]
        (fun x => um (P (t, x))) := by
      change (fun x => u' (t, x)) =ᵐ[volume.restrict (univ : Set (Space d))] _ at ht
      simpa only [Measure.restrict_univ] using ht
    exact tail_congr_ae s (1 / 2) 0 t ht'
  have hTailAffine (t : ℝ) :
      tail s (1 / 2) (0 : Space d) (fun z => um (P z)) t =
        TallModel (Tmap t) := by
    have h := tail_spatialAffine hd s hs um hum t₀ x₀ R hR O t
      (0 : Space d) (1 / 2 : ℝ) (by norm_num)
    have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
      simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
    have hrad : R * (1 / 2 : ℝ) = R / 2 := by ring
    rw [hcenter, hrad] at h
    exact h
  have hTail₁ : ∀ᵐ t ∂volume.restrict J,
      tail s (1 / 2) (0 : Space d) u' t ≤ ENNReal.ofReal T := by
    filter_upwards [hTailUnitEq, hTailPull, hTailRepPull] with t hUnit hPhysical hRep
    rw [hUnit, hTailAffine t, ← hRep]
    exact hPhysical
  refine ⟨hWeak₁, hK₁, ?_, ?_, hSource₁, hSourceReal, hTail₁⟩
  · simpa only [U, u', J, B₁, B₀] using hMem₁
  · simpa only [U, u', J, B₁, B₀, I, B, backwardInterval,
      centeredCylinder, univ_inter] using hL2UnitReal

/-- On a physical radius at most one, the given local shift modulus
controls the normalized unit cylinder with the original constant. -/
theorem isHolderKernelOn_rescale_centered_unit {d : ℕ} {s σ upper : ℝ}
    (hs : 0 < s) (hσ : 0 < σ) (hupper : 0 ≤ upper)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hR₁ : R ≤ 1)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (K : Kernel d)
    (hKH : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K) :
    IsHolderKernelOn s σ upper (centeredCylinder s univ 0 0 1)
      (rescaleKernel K s t₀ x₀ R hR O) := by
  have hPre : spacetimeAffine t₀ x₀ R s hR O ⁻¹'
        centeredCylinder s univ t₀ x₀ R = centeredCylinder s univ 0 0 1 := by
    simpa only [mul_one] using spacetimeAffine_preimage_centeredCylinder_mul_radius
      t₀ x₀ R s hR O (ρ := 1) one_pos
  rw [← hPre]
  exact IsHolderKernelOn.rescale hKH hs hσ hupper t₀ x₀ R hR hR₁ O

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
