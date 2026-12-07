/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousL1Cutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionInverseAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling

/-! The literal bounded cutoff on a physical homogeneous boundary cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem ae_tail_affine_pullback
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (t₀ : ℝ) (x₀ : Space d)
    (R r : ℝ) (hR : 0 < R) (hr : 0 < r) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) (T : ℝ)
    (hTail : ∀ᵐ t ∂volume.restrict I, tail s (R * r) x₀ u t ≤ ENNReal.ofReal T) :
    let P := spacetimeAffine t₀ x₀ R s hR O
    let J := timeAffine t₀ R s hR ⁻¹' I
    ∀ᵐ t ∂volume.restrict J, tail s r (0 : Space d) (fun z => u (P z)) t ≤ ENNReal.ofReal T := by
  intro P J
  let v := hu.mk u
  have hMeas : Measurable v := hu.measurable_mk
  have hEq : ∀ᵐ t ∂volume.restrict I, tail s (R * r) x₀ u t = tail s (R * r) x₀ v t := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk] with t ht
    apply tail_congr_ae s (R * r) x₀ t
    change ∀ᵐ x ∂(volume : Measure (Space d)), u (t, x) = v (t, x)
    simpa only [Measure.restrict_univ, v] using ht
  have hvTail : ∀ᵐ t ∂volume.restrict I, tail s (R * r) x₀ v t ≤ ENNReal.ofReal T := by
    filter_upwards [hTail, hEq] with t ht he
    rwa [← he]
  have hPull : ∀ᵐ t ∂volume.restrict J, tail s (R * r) x₀ v (timeAffine t₀ R s hR t) ≤
      ENNReal.ofReal T := timeAffine_ae_pull t₀ R s hR I hvTail
  have hUeq : (fun z => u (P z)) =ᵐ[volume.restrict (J ×ˢ (univ : Set (Space d)))]
      (fun z => v (P z)) := by
    have hPre : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J ×ˢ univ := by
      change (timeAffine t₀ R s hR ⁻¹' I) ×ˢ (spatialAffine x₀ R hR O ⁻¹' univ) = _
      rw [preimage_univ]
    rw [← hPre]
    exact spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ univ) hu.ae_eq_mk
  filter_upwards [hPull, ae_slices_of_ae_spacetime_restrict hUeq] with t ht he
  have hSame : tail s r (0 : Space d) (fun z => u (P z)) t =
      tail s r (0 : Space d) (fun z => v (P z)) t := by
    apply tail_congr_ae s r 0 t
    change ∀ᵐ x ∂(volume : Measure (Space d)), u (P (t, x)) = v (P (t, x))
    simpa only [Measure.restrict_univ] using he
  rw [hSame]
  have hh := tail_spatialAffine hd s hs v hMeas t₀ x₀ R hR O t (0 : Space d) r hr
  have hCenter : spatialAffine x₀ R hR O 0 = x₀ := by
    simp only [spatialAffine_apply, map_zero, smul_zero, add_zero]
  rw [hCenter] at hh
  exact hh.trans_le ht

/-- Cut the actual weak solution at the physical half radius. The original
parent mass and ordinary half-radius tail control the global height of the
cutoff and its produced source on the quarter ball, through the half-time strip. -/
theorem parabolic_homogeneous_physical_l1_cutoff_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ)) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
      let I := backwardInterval s t₀ R
      let B := ball x₀ R
      let J := backwardInterval s t₀ (R / 2)
      let U := ball x₀ (R / 2)
      let D := Ω ∩ ball x₀ (R / 4)
      let M := R ^ (-((d : ℝ) + 2 * s)) * ∫ z in I ×ˢ B, |u z|
      let w := ((univ : Set ℝ) ×ˢ U).indicator u
      IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
      u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
      IntegrableOn u (I ×ˢ B) volume →
      (∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
      ∃ f : SpaceTime d → ℝ,
        IsWeakSolution s (fun _ => K) J D w f ∧
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |w z| ≤ C * (M + T)) ∧
        (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * (C * (M + T))) ∧
        w =ᵐ[volume.restrict (J ×ˢ (U \ Ω))] 0 := by
  obtain ⟨C, hC, hCutoff⟩ := parabolic_homogeneous_unit_l1_cutoff_exists hd hs hs₁ hds hlower hupper
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK t₀ x₀ R hR u T hT I B J U D M w hu huZero huInt hTail
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := spatialAffine x₀ R hR O
  let H := timeAffine t₀ R s hR
  let P := spacetimeAffine t₀ x₀ R s hR O
  let Ω₁ := A ⁻¹' Ω
  let K₁ (x y : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (A x) (A y)
  let I₁ := Ioo (-1 : ℝ) 0
  let J₁ := backwardInterval s 0 (1 / 2)
  let B₁ := ball (0 : Space d) 1
  let U₁ := ball (0 : Space d) (1 / 2)
  let D₁ := Ω₁ ∩ ball (0 : Space d) (1 / 4)
  let v (z : SpaceTime d) := u (P z)
  let W := ((univ : Set ℝ) ×ˢ U₁).indicator v
  let F (z : SpaceTime d) := ∫ y in U₁ᶜ, v (z.1, y) * (K₁ z.2 y).toReal
  have hI : H ⁻¹' I = I₁ := timeAffine_preimage_backwardInterval t₀ R s hR
  have hJ : H ⁻¹' J = J₁ := by
    simpa only [J, J₁, H, show R * (1 / 2 : ℝ) = R / 2 by ring] using
      timeAffine_preimage_backwardInterval_scaled s t₀ R (1 / 2) hR (by norm_num)
  have hBall (r : ℝ) : A ⁻¹' ball x₀ (R * r) = ball 0 r := by
    simpa only [A, spatialAffine_apply, map_zero, smul_zero, add_zero] using
      spatialAffine_preimage_ball x₀ R hR O (0 : Space d) r
  have hB : A ⁻¹' B = B₁ := by simpa only [B, B₁, mul_one] using hBall 1
  have hU : A ⁻¹' U = U₁ := by
    simpa only [U, U₁, show R * (1 / 2 : ℝ) = R / 2 by ring] using hBall (1 / 2)
  have hD : A ⁻¹' D = D₁ := by
    change A ⁻¹' (Ω ∩ ball x₀ (R / 4)) = D₁
    rw [show R / 4 = R * (1 / 4) by ring, preimage_inter, hBall]
  have hQ : P ⁻¹' (I ×ˢ B) = I₁ ×ˢ B₁ := by
    change (H ⁻¹' I) ×ˢ (A ⁻¹' B) = _
    rw [hI, hB]
  have hWeak : IsWeakSolution s (fun _ => K₁) I₁ (Ω₁ ∩ B₁) v 0 := by
    have hw := IsWeakSolution.rescale hd s hs (fun _ => K) I (Ω ∩ B) u 0 hu
      t₀ x₀ R 1 hR one_pos O
    change IsWeakSolution s (fun _ => K₁) (H ⁻¹' I) (A ⁻¹' (Ω ∩ B))
      (fun z => (1 : ℝ)⁻¹ * v z) (fun _ => (R ^ (2 * s) / 1) * 0) at hw
    change IsWeakSolution s (fun _ => K₁) I₁ (Ω₁ ∩ B₁) v (fun _ => 0)
    simpa only [hI, preimage_inter, hB, inv_one, one_mul, mul_zero] using hw
  have hvZero : v =ᵐ[volume.restrict (I₁ ×ˢ (B₁ \ Ω₁))] 0 := by
    have hpre : P ⁻¹' (I ×ˢ (B \ Ω)) = I₁ ×ˢ (B₁ \ Ω₁) := by
      change (H ⁻¹' I) ×ˢ (A ⁻¹' (B \ Ω)) = _
      rw [hI, preimage_sdiff, hB]
    have hPush := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ (B \ Ω)) huZero
    rwa [show spacetimeAffine t₀ x₀ R s hR O = P from rfl, hpre] at hPush
  have hvTail : ∀ᵐ t ∂volume.restrict I₁, tail s (1 / 2) (0 : Space d) v t ≤ ENNReal.ofReal T := by
    have hh := ae_tail_affine_pullback hd hs t₀ x₀ R (1 / 2) hR (by norm_num) O I u
      hu.2.2.2.1 T (by simpa only [show R * (1 / 2 : ℝ) = R / 2 by ring] using hTail)
    simpa only [P, H, hI, v] using hh
  have hMeas : MeasurableSet (I ×ˢ B) := measurableSet_Ioo.prod measurableSet_ball
  have hvInt : Integrable v (volume.restrict (I₁ ×ˢ B₁)) := by
    have hh := spacetimeAffine_integral_restrict_of_integrable t₀ x₀ R s 1 hR O
      (I ×ˢ B) hMeas u huInt
    simpa only [P, hQ, one_mul, v] using hh.1
  have hMass : (eLpNorm v 1 (volume.restrict (I₁ ×ˢ B₁))).toReal = M := by
    have hi := spacetimeAffine_integral_restrict_of_integrable t₀ x₀ R s 1 hR O
      (I ×ˢ B) hMeas (fun z => |u z|) huInt.abs
    rw [eLpNorm_one_eq_lintegral_eNorm hvInt.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs]
    rw [← integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
      hvInt.abs.aestronglyMeasurable]
    simpa only [P, hQ, one_mul, M, Real.rpow_neg hR.le, v] using hi.2
  have hK₁ : IsEllipticKernel s lower upper (fun _ : ℝ => K₁) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  obtain ⟨hWC, hWB, hFB, hWZero⟩ :=
    hCutoff Ω₁ (hΩ.preimage A.continuous) K₁ hK₁ v T hT hWeak hvZero hvTail
  let f (z : SpaceTime d) := (R ^ (2 * s))⁻¹ * F (P.symm z)
  have hW (z : SpaceTime d) : W (P.symm z) = w z := by
    have hAInv : A (P.symm z).2 = z.2 := congrArg Prod.snd (P.apply_symm_apply z)
    have hmem : (P.symm z).2 ∈ U₁ ↔ z.2 ∈ U := by
      rw [← hU, mem_preimage, hAInv]
    change ((univ : Set ℝ) ×ˢ U₁).indicator v (P.symm z) = ((univ : Set ℝ) ×ˢ U).indicator u z
    by_cases hz : z.2 ∈ U
    · rw [indicator_of_mem (mem_prod.mpr ⟨mem_univ _, hmem.mpr hz⟩),
        indicator_of_mem (mem_prod.mpr ⟨mem_univ _, hz⟩)]
      change u (P (P.symm z)) = u z
      rw [P.apply_symm_apply]
    · rw [indicator_of_notMem (show P.symm z ∉ (univ : Set ℝ) ×ˢ U₁ from
          fun h => hz (hmem.mp (mem_prod.mp h).2)),
        indicator_of_notMem (show z ∉ (univ : Set ℝ) ×ˢ U from fun h => hz (mem_prod.mp h).2)]
  have hwWeak : IsWeakSolution s (fun _ => K) J D w f := by
    have hWC' : IsWeakSolution s (energyFormScaledKernel (fun _ => K) s t₀ x₀ R hR O)
        (H ⁻¹' J) (A ⁻¹' D) W F := by rwa [hJ, hD]
    have h := IsWeakSolution.inverse_affine hd hs (fun _ => K) J D W F t₀ x₀ R hR O hWC'
    have he : (fun z => W (P.symm z)) = w := funext hW
    simpa only [P, he, f] using h
  have hJFull : P ⁻¹' (J ×ˢ (univ : Set (Space d))) = J₁ ×ˢ univ := by
    change (H ⁻¹' J) ×ˢ (A ⁻¹' univ) = _
    rw [hJ, preimage_univ]
  have hJD : P ⁻¹' (J ×ˢ D) = J₁ ×ˢ D₁ := by
    change (H ⁻¹' J) ×ˢ (A ⁻¹' D) = _
    rw [hJ, hD]
  have hwB : ∀ᵐ z ∂volume.restrict (J ×ˢ (univ : Set (Space d))), |w z| ≤ C * (M + T) := by
    have hWB' : ∀ᵐ z ∂volume.restrict (P ⁻¹' (J ×ˢ univ)), |W z| ≤ C * (M + T) := by
      rw [hJFull, ← hMass]
      exact hWB
    exact (spacetimeAffine_ae_push t₀ x₀ R s hR O (J ×ˢ univ) hWB').mono fun z hz =>
      hW z ▸ hz
  have hfB : ∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * (C * (M + T)) := by
    have hFB' : ∀ᵐ z ∂volume.restrict (P ⁻¹' (J ×ˢ D)), |F z| ≤ C * (M + T) := by
      rw [hJD, ← hMass]
      exact hFB
    filter_upwards [spacetimeAffine_ae_push t₀ x₀ R s hR O (J ×ˢ D) hFB'] with z hz
    change |(R ^ (2 * s))⁻¹ * F (P.symm z)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (R ^ (2 * s))⁻¹), Real.rpow_neg hR.le]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have hCutZ : w =ᵐ[volume.restrict (J ×ˢ (U \ Ω))] 0 := by
    have hPre : P ⁻¹' (J ×ˢ (U \ Ω)) = J₁ ×ˢ (U₁ \ Ω₁) := by
      change (H ⁻¹' J) ×ˢ (A ⁻¹' (U \ Ω)) = _
      rw [hJ, preimage_sdiff, hU]
    have hh : W =ᵐ[volume.restrict (P ⁻¹' (J ×ˢ (U \ Ω)))] 0 := hPre.symm ▸ hWZero
    filter_upwards [spacetimeAffine_ae_push t₀ x₀ R s hR O (J ×ˢ (U \ Ω)) hh] with z hz
    change W (P.symm z) = 0 at hz
    rwa [hW] at hz
  exact ⟨f, hwWeak, hwB, hfB, hCutZ⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
