/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousUnitDepth
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE

/-! Return the homogeneous height and depth bounds to the original cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The original solution has the signed local mass and ordinary-tail bound
on a fixed fraction of its physical cylinder, through the actual top. -/
theorem parabolic_homogeneous_physical_depth_rep_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), x₀ ∈ ball (0 : Space d) (1 / 2) → 0 < R → R ≤ 1 →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := Ioc (t₀ - (R / 16) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball x₀ (R / 16))
        let M := ∫ z in I ×ˢ B, |u z|
        let H := C * ((R ^ ((d : ℝ) + 2 * s))⁻¹ * M + T)
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn Q u v ∧
          (∀ z ∈ Q, |v z| ≤ H) ∧
          ∀ z ∈ Q, |v z| ≤ H * (boundaryDistance Ω z.2 / R) ^ β := by
  obtain ⟨C, hC, hUnit⟩ := parabolic_homogeneous_unit_depth_rep_exists hd hs hs₁ hds
    hlower hupper hα hβ₀ hβ Ω hΩ hΩc
  let θ : ℝ := 1 / 16
  have hθ : 0 < θ := by norm_num [θ]
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hx₀ hR hR₁ K hK hTrans u T hT I B Q M H hu hZero hTail
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let X := spatialAffine x₀ R hR O
  let τ := timeAffine t₀ R s hR
  let P := spacetimeAffine t₀ x₀ R s hR O
  let D := X ⁻¹' Ω
  let I₁ := Ioo (-1 : ℝ) 0
  let B₁ := ball (0 : Space d) 1
  let K₁ (x y : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (X x) (X y)
  let u₁ (z : SpaceTime d) := u (P z)
  have hI : τ ⁻¹' I = I₁ := timeAffine_preimage_backwardInterval t₀ R s hR
  have hX₀ : X 0 = x₀ := by simp only [X, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hB : X ⁻¹' B = B₁ := by
    simpa only [X, B, B₁, hX₀, mul_one] using spatialAffine_preimage_ball x₀ R hR O 0 1
  have hProd (E : Set (Space d)) : P ⁻¹' (I ×ˢ E) = I₁ ×ˢ (X ⁻¹' E) := by
    change (τ ⁻¹' I) ×ˢ (X ⁻¹' E) = _
    rw [hI]
  have hD : D = {x : Space d | x₀ + R • x ∈ Ω} := by
    ext x
    change X x ∈ Ω ↔ x₀ + R • x ∈ Ω
    simp only [X, O, spatialAffine_apply, LinearIsometryEquiv.coe_refl, id_eq]
  have hWeak := IsWeakSolution.rescale hd s hs (fun _ => K) I (Ω ∩ B) u 0 hu
    t₀ x₀ R 1 hR one_pos O
  change IsWeakSolution s (fun _ => K₁) (τ ⁻¹' I) (X ⁻¹' (Ω ∩ B))
    (fun z => (1 : ℝ)⁻¹ * u (P z)) (fun z => (R ^ (2 * s) / 1) * (0 : SpaceTime d → ℝ) (P z))
    at hWeak
  rw [hI, preimage_inter, hB] at hWeak
  have hu₁ : IsWeakSolution s (fun _ => K₁) I₁ (D ∩ B₁) u₁ 0 := by
    simpa only [D, u₁, inv_one, one_mul, Pi.zero_apply, mul_zero,
      show (fun _ : SpaceTime d => (0 : ℝ)) = 0 from rfl] using hWeak
  have hZero₁ := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ (B \ Ω)) hZero
  change u₁ =ᵐ[volume.restrict (P ⁻¹' (I ×ˢ (B \ Ω)))] 0 at hZero₁
  rw [hProd, preimage_sdiff, hB] at hZero₁
  change u₁ =ᵐ[volume.restrict (I₁ ×ˢ (B₁ \ D))] 0 at hZero₁
  have huM := hu.2.2.2.1.aemeasurable
  let U := huM.mk u
  have hAffineTail := (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable hd hs ∞
    I measurableSet_Ioo u U huM.ae_eq_mk huM.measurable_mk t₀ x₀ R hR O 0 (1 / 2)
      (by norm_num)).1
  change ∀ᵐ t ∂volume.restrict (τ ⁻¹' I), tail s (1 / 2) 0 u₁ t =
    tail s (R * (1 / 2)) (X 0) u (τ t) at hAffineTail
  rw [hI, hX₀, ← div_eq_mul_one_div] at hAffineTail
  have hTail' := timeAffine_ae_pull t₀ R s hR I hTail
  change ∀ᵐ t ∂volume.restrict (τ ⁻¹' I), tail s (R / 2) x₀ u (τ t) ≤ ENNReal.ofReal T at hTail'
  rw [hI] at hTail'
  have hTail₁ : ∀ᵐ t ∂volume.restrict I₁, tail s (1 / 2) 0 u₁ t ≤ ENNReal.ofReal T := by
    filter_upwards [hAffineTail, hTail'] with t he hb'
    exact he.trans_le hb'
  have hPpre : P ⁻¹' (I ×ˢ B) = I₁ ×ˢ B₁ := by rw [hProd, hB]
  have hUeq : u =ᵐ[volume.restrict (I ×ˢ B)] U :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ _)) huM.ae_eq_mk
  have hUeq' := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ B) hUeq
  change u₁ =ᵐ[volume.restrict (P ⁻¹' (I ×ˢ B))] (fun z => U (P z)) at hUeq'
  have hU₁m : AEStronglyMeasurable u₁ (volume.restrict (I₁ ×ˢ B₁)) := by
    rw [hPpre] at hUeq'
    exact (huM.measurable_mk.comp P.continuous.measurable).aestronglyMeasurable.congr hUeq'.symm
  have hMass : (eLpNorm u₁ 1 (volume.restrict (I₁ ×ˢ B₁))).toReal =
      (R ^ ((d : ℝ) + 2 * s))⁻¹ * M := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hU₁m, ← hPpre]
    simp only [Real.norm_eq_abs]
    rw [integral_congr_ae (hUeq'.mono fun _ he => congrArg abs he)]
    rw [spacetimeAffine_integral_restrict t₀ x₀ R s hR O (I ×ˢ B)
      (measurableSet_Ioo.prod measurableSet_ball) (fun z => |U z|)
      (continuous_abs.measurable.comp huM.measurable_mk)]
    rw [integral_congr_ae (hUeq.symm.mono fun _ he => congrArg abs he)]
  obtain ⟨hK₁, hTrans₁⟩ := stationary_affine_kernel_data K hK hTrans x₀ R hR O
  rw [hD] at hu₁ hZero₁
  obtain ⟨w, hw, hHeight, hDepth⟩ := hUnit x₀ R hx₀ hR hR₁ K₁ hK₁ hTrans₁
    u₁ T hT hu₁ hZero₁ hTail₁
  let S := Ioc (-(θ ^ (2 * s))) 0 ×ˢ (D ∩ ball (0 : Space d) θ)
  have hS : S = Ioc (-(θ ^ (2 * s))) 0 ×ˢ
      ({x : Space d | x₀ + R • x ∈ Ω} ∩ ball 0 θ) := by
    change Ioc (-(θ ^ (2 * s))) 0 ×ˢ (D ∩ ball 0 θ) = _
    rw [hD]
  have hQpre : P ⁻¹' Q = S := by
    have hCap :
        P ⁻¹' (Ioc (t₀ - (R * θ) ^ (2 * s)) t₀ ×ˢ ball x₀ (R * θ)) =
          Ioc (-(θ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) θ := by
      rw [← spacetimeAffine_image_closed_top_cap t₀ x₀ R hR O θ hθ.le,
        preimage_image_eq _ P.injective]
    ext z
    have he := congrArg (fun A : Set (SpaceTime d) => z ∈ A) hCap
    have hRθ : R * θ = R / 16 := by dsimp only [θ]; ring
    rw [hRθ] at he
    change ((τ z.1 ∈ Ioc (t₀ - (R / 16) ^ (2 * s)) t₀) ∧
      X z.2 ∈ ball x₀ (R / 16)) =
      (z.1 ∈ Ioc (-(θ ^ (2 * s))) 0 ∧ z.2 ∈ ball 0 θ) at he
    change (τ z.1 ∈ Ioc (t₀ - (R / 16) ^ (2 * s)) t₀ ∧ X z.2 ∈ Ω ∧
      X z.2 ∈ ball x₀ (R / 16)) ↔ (z.1 ∈ Ioc (-(θ ^ (2 * s))) 0 ∧
      X z.2 ∈ Ω ∧ z.2 ∈ ball 0 θ)
    constructor
    · rintro ⟨ht, hΩ', hx⟩
      obtain ⟨ht', hx'⟩ := he ▸ And.intro ht hx
      exact ⟨ht', hΩ', hx'⟩
    · rintro ⟨ht, hΩ', hx⟩
      obtain ⟨ht', hx'⟩ := he.symm ▸ And.intro ht hx
      exact ⟨ht', hΩ', hx'⟩
  have hw' : IsContinuousRepresentativeOn S u₁ w := hS.symm ▸ hw
  have hFit : MapsTo P.symm Q S := fun z hz => by
    rw [← hQpre]
    change P (P.symm z) ∈ Q
    rwa [P.apply_symm_apply]
  have hEq : u₁ =ᵐ[volume.restrict (P ⁻¹' Q)] w := by rw [hQpre]; exact hw'.2
  let v (z : SpaceTime d) := w (P.symm z)
  refine ⟨v, ⟨hw'.1.comp P.symm.continuous.continuousOn hFit, ?_⟩, ?_, ?_⟩
  · have he := spacetimeAffine_ae_push t₀ x₀ R s hR O Q hEq
    filter_upwards [he] with z hz
    change u (P (P.symm z)) = w (P.symm z) at hz
    rwa [P.apply_symm_apply] at hz
  · intro z hz
    have he := hHeight (P.symm z) (hS ▸ hFit hz)
    rwa [hMass] at he
  · intro z hz
    have he := hDepth (P.symm z) (hS ▸ hFit hz)
    have hZ : X (P.symm z).2 = z.2 := congrArg Prod.snd (P.apply_symm_apply z)
    rw [hMass, ← hD, boundaryDistance_spatialAffine_preimage, hZ] at he
    simpa only [H, v, div_eq_inv_mul] using he

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
