/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfReferenceDepth
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfStationaryReferenceComparison
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicInteractionLiftScaling
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicBoundaryExpansionAffineData

/-! The radius-uniform stationary normal bound for the actual Hopf donor. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational DomainClosing
open scoped ENNReal InnerProductSpace

private theorem reference_domain_isometry_mapsTo {d : ℕ} (α : ℝ) (e ν : Space d)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (hO : O e = ν) :
    MapsTo O (hopfReferenceDomain α e) (hopfReferenceDomain α ν) := by
  intro x hx
  change ‖O x‖ ^ (1 + α) < inner ℝ (O x) ν
  rw [O.norm_map, ← hO, O.inner_map_map]
  exact hx

/-- A common interior ball around the normal segment has the sharp lower bound. The smallness
condition uses the actual uniform tangent-strip constant and the same
normal that locates the exterior donor. This specializes the stationary
input cited as Kim Lemma 7.5 in the parabolic Hopf proof. -/
theorem hopf_stationary_indicator_near_normal_lower_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ η ≤ 1 / 8 ∧
      ∀ (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (z : Space d)
        {a C R : ℝ} (_hA : 0 < a) (_hR : 0 < R) (_hRA : R ≤ a) (_hSmall : C * R ^ α ≤ 1)
        (chart : TangentIntersectionChart Ω z α a C),
      let D := Ω ∩ ball z R
      let B := ball (z + (4 * R) • chart.normal) R
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y b, K (x + b) (y + b) = K x y) →
      ∀ u : InteractionLift d s D, ContinuousOn (u : Space d → ℝ) D →
        (u : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] B.indicator (fun _ => (1 : ℝ)) →
        (0 : Space d → ℝ) ≤ᵐ[volume] (u : Space d → ℝ) →
        (∀ v : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (v : Hs d s)) = 0) →
      ∀ m : ℝ, 0 < m → m ≤ R / 2 →
      ∀ x ∈ ball (z + m • chart.normal) (η * m),
        x ∈ D ∧ c * R ^ (-s) * m ^ s ≤ u x := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  let e : Space d := PiLp.single 2 (β := fun _ : Fin d => ℝ) (⟨0, hd⟩ : Fin d) 1
  have he : ‖e‖ = 1 := by simp only [e, PiLp.norm_single, norm_one]
  let E := hopfReferenceDomain α e
  obtain ⟨c, hc, hReference⟩ :=
    hopf_stationary_unit_reference_comparison_exists hs hs₁ hds hlower hupper hα hαs e he
  obtain ⟨k, hk, hDepth⟩ :=
    hopf_reference_domain_normal_depth (d := d) hα (hαs.trans hs₁).le
  let η := min (1 / 8 : ℝ) (k / 2)
  have hη : 0 < η := lt_min (by norm_num) (half_pos hk)
  have hηk : 2 * η ≤ k := by linarith only [min_le_right (1 / 8 : ℝ) (k / 2)]
  refine ⟨c * η ^ s, η, mul_pos hc (Real.rpow_pos_of_pos hη _), hη, min_le_left _ _, ?_⟩
  intro Ω hΩ z a C R hA hR hRA hSmall chart D B K hK hTrans u huC huExt hu₀ huForm
  obtain ⟨O, hO⟩ := exists_reference_normal_isometry e chart.normal he chart.normal_unit
  let S := spatialAffine z R hR O
  let A := S ⁻¹' D
  have hAOpen : IsOpen A := (hΩ.inter isOpen_ball).preimage S.continuous
  have hED : E ⊆ A := by
    intro x hx
    exact chart.hopf_reference_domain_mapsTo hA hα hR hRA hSmall
      (reference_domain_isometry_mapsTo α e chart.normal O hO hx)
  have hS₀ : S 0 = z := by simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hA₁ : A ⊆ ball (0 : Space d) 1 := by
    have hBall := spatialAffine_preimage_ball z R hR O (0 : Space d) (1 : ℝ)
    change S ⁻¹' ball (S 0) (R * 1) = ball (0 : Space d) 1 at hBall
    rw [hS₀, mul_one] at hBall
    rw [← hBall]
    exact preimage_mono inter_subset_right
  have hSDonor : S ((4 : ℝ) • e) = z + (4 * R) • chart.normal := by
    simp only [S, spatialAffine_apply, map_smul, hO, smul_smul]
    rw [mul_comm R]
  have hB₁ : S ⁻¹' B = ball ((4 : ℝ) • e) 1 := by
    have hh := spatialAffine_preimage_ball z R hR O ((4 : ℝ) • e) (1 : ℝ)
    change S ⁻¹' ball (S ((4 : ℝ) • e)) (R * 1) = ball ((4 : ℝ) • e) 1 at hh
    simpa only [hSDonor, mul_one] using hh
  have hNormDonor : ‖(4 : ℝ) • e‖ = 4 := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  obtain ⟨v, hv, hvForm⟩ := exists_harmonic_interactionLift_spatialAffine
    hd hs K hK hlower hupper D (hΩ.inter isOpen_ball).measurableSet u huForm z R hR O
  let K₁ : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K (S x) (S y)
  have hK₁ := stationary_affine_kernel_data K hK hTrans z R hR O
  have hvEq : (v : Space d → ℝ) = fun x => u (S x) := funext hv
  have hvC : ContinuousOn (v : Space d → ℝ) A := by
    rw [hvEq]
    exact huC.comp S.continuous.continuousOn (fun _ hx => hx)
  have hvExt : (v : Space d → ℝ) =ᵐ[volume.restrict Aᶜ]
      (ball ((4 : ℝ) • e) 1).indicator (fun _ => (1 : ℝ)) := by
    have h := spatialAffine_ae_pull z R hR O Dᶜ huExt
    change ∀ᵐ x ∂volume.restrict Aᶜ, u (S x) = B.indicator (fun _ => (1 : ℝ)) (S x) at h
    filter_upwards [h] with x hx
    rw [hv x, hx, ← hB₁]
    rfl
  have hv₀ : (0 : Space d → ℝ) ≤ᵐ[volume] (v : Space d → ℝ) := by
    have hu' : ∀ᵐ x ∂volume.restrict (univ : Set (Space d)), 0 ≤ u x := by
      rw [Measure.restrict_univ]
      filter_upwards [hu₀] with x hx
      exact hx
    have h := spatialAffine_ae_pull z R hR O univ hu'
    rw [Set.preimage_univ, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    change 0 ≤ v x
    rw [hv x]
    exact hx
  have hLower := hReference A hAOpen hED hA₁ ((4 : ℝ) • e) hNormDonor K₁ hK₁.1 hK₁.2
    v hvC hvExt hv₀ hvForm
  intro m hm hmHalf x hx
  let t := m / R
  have ht : 0 < t := div_pos hm hR
  have htHalf : t ≤ 1 / 2 := (div_le_iff₀ hR).2 (by linarith only [hmHalf])
  obtain ⟨hBall, hDist⟩ := hDepth e he t ht htHalf
  have hSx : S (t • e) = z + m • chart.normal := by
    rw [show S (t • e) = z + (R * t) • chart.normal by
      simp only [S, spatialAffine_apply, map_smul, hO, smul_smul]]
    rw [show R * t = m by dsimp only [t]; field_simp]
  let y := S.symm x
  have hy : S y = x := S.apply_symm_apply x
  have hDistY : dist y (t • e) < η * t := by
    apply lt_of_mul_lt_mul_left _ hR.le
    rw [← spatialAffine_dist z R hR O y (t • e)]
    change dist (S y) (S (t • e)) < _
    rw [hy, hSx, show R * (η * t) = η * m by dsimp only [t]; field_simp]
    exact mem_ball.mp hx
  have hyE : y ∈ E := hBall (mem_ball.mpr (hDistY.trans_le
    (mul_le_mul_of_nonneg_right (by linarith only [hη, hηk]) ht.le)))
  have hDepthY : η * t ≤ boundaryDistance E y := by
    have h := boundaryDistance_le_add_dist E (t • e) y
    rw [dist_comm] at h
    linarith only [hDist, h, hDistY, mul_le_mul_of_nonneg_right hηk ht.le]
  refine ⟨hy ▸ hED hyE, ?_⟩
  have h := hLower y hyE
  rw [hv y, hy] at h
  calc
    (c * η ^ s) * R ^ (-s) * m ^ s = c * (η * t) ^ s := by
      dsimp only [t]
      rw [Real.mul_rpow hη.le ht.le, Real.rpow_neg hR.le, Real.div_rpow hm.le hR.le]
      ring
    _ ≤ c * boundaryDistance E y ^ s :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg hη.le ht.le) hDepthY hs.le) hc.le
    _ ≤ _ := h

/-- Uniform normal-line lower bound in the physical cap. The smallness
condition uses the actual uniform tangent-strip constant and the same
normal that locates the exterior donor. This specializes the stationary
input cited as Kim Lemma 7.5 in the parabolic Hopf proof. -/
theorem hopf_stationary_indicator_normal_lower_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (z : Space d)
        {a C R : ℝ} (_hA : 0 < a) (_hR : 0 < R) (_hRA : R ≤ a) (_hSmall : C * R ^ α ≤ 1)
        (chart : TangentIntersectionChart Ω z α a C),
      let D := Ω ∩ ball z R
      let B := ball (z + (4 * R) • chart.normal) R
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y b, K (x + b) (y + b) = K x y) →
      ∀ u : InteractionLift d s D, ContinuousOn (u : Space d → ℝ) D →
        (u : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] B.indicator (fun _ => (1 : ℝ)) →
        (0 : Space d → ℝ) ≤ᵐ[volume] (u : Space d → ℝ) →
        (∀ v : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (v : Hs d s)) = 0) →
      ∀ m : ℝ, 0 < m → m ≤ R / 2 →
        z + m • chart.normal ∈ D ∧ c * R ^ (-s) * m ^ s ≤ u (z + m • chart.normal) := by
  obtain ⟨c, η, hc, hη, _, hLower⟩ :=
    hopf_stationary_indicator_near_normal_lower_exists hs hs₁ hds hlower hupper hα hαs
  refine ⟨c, hc, ?_⟩
  intro Ω hΩ z a C R hA hR hRA hSmall chart D B K hK hTrans u huC huExt hu₀ huForm m hm hmHalf
  exact hLower Ω hΩ z hA hR hRA hSmall chart K hK hTrans u huC huExt hu₀ huForm
    m hm hmHalf _ (mem_ball_self (mul_pos hη hm))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
