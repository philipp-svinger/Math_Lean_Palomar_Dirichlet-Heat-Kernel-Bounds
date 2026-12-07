/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryDepthTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicPatchFit
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalInteriorCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! Sharp boundary Campanato mass from sharp growth and the mixed-source interior estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- Height bounds give both integrability and the actual unnormalized mass. -/
theorem cylinder_abs_mass_le_of_ae_height
    {d : ℕ} (hd : 0 < d) (s t₀ : ℝ) (x₀ : Space d) {R H : ℝ} (hR : 0 < R)
    (Ω : Set (Space d)) (u : SpaceTime d → ℝ) :
    let Q := centeredCylinder s Ω t₀ x₀ R
    AEStronglyMeasurable u (volume.restrict Q) →
    0 ≤ H → (∀ᵐ z ∂volume.restrict Q, |u z| ≤ H) →
    IntegrableOn u Q volume ∧
      (∫ z in Q, |u z|) ≤ ((volume : Measure (Space d)).real (ball 0 1)) *
        R ^ ((d : ℝ) + 2 * s) * H := by
  intro Q hu hH hBound
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  have hInt : Integrable u μ := memLp_one_iff_integrable.mp (MemLp.of_bound hu H
    (by simpa only [Real.norm_eq_abs] using hBound))
  have h := integral_mono_ae hInt.abs (integrable_const H) hBound
  rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ] at h
  exact ⟨hInt, h.trans (mul_le_mul_of_nonneg_right
    (centeredCylinder_volume_real_upper hd s t₀ R x₀ hR Ω) hH)⟩

-- The interior estimate is specialized to the same physical depth cylinder and raw norm.
private theorem interior_tail_budget {s a A Ct Cb M N : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hA : 0 ≤ A) (hCt : 0 ≤ Ct) (hCb : 0 ≤ Cb)
    (hN : 0 ≤ N) (hMN : M ≤ N) :
    Ct * (A * N + Cb * M) * (a / 2) ^ s ≤ Ct * (A + Cb) * N * a ^ s := by
  have ha2 : 0 ≤ a / 2 := div_nonneg ha.le (by norm_num)
  calc
    _ ≤ Ct * ((A + Cb) * N) * (a / 2) ^ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hMN hCb)).trans_eq (by ring)) hCt)
        (Real.rpow_nonneg ha2 _)
    _ ≤ Ct * ((A + Cb) * N) * a ^ s :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ha2 (half_le_self ha.le) hs.le) (by positivity)
    _ = _ := by ring

private theorem interior_campanato_data
    {d : ℕ} {s k a V H T N : ℝ} {Q : Set (SpaceTime d)} {u : SpaceTime d → ℝ}
    {F : ℝ≥0∞} (ha : 0 < a) (ha₁ : a ≤ 1) (hs : s ≤ 2 * s - k)
    (hInt : IntegrableOn u Q volume)
    (hMass : (∫ z in Q, |u z|) ≤ V * a ^ ((d : ℝ) + 2 * s) * (H * N * a ^ s))
    (hF : F.toReal ≤ N) :
    a ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict Q)).toReal +
        T * N * a ^ s + a ^ (2 * s - k) * F.toReal ≤ (V * H + T + 1) * N * a ^ s := by
  have hLp : (eLpNorm u 1 (volume.restrict Q)).toReal = ∫ z in Q, |u z| := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hInt.aestronglyMeasurable]
    rfl
  let p := (d : ℝ) + 2 * s
  have hMassA : a ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict Q)).toReal ≤
      (V * H) * N * a ^ s := by
    rw [hLp, show -(d : ℝ) - 2 * s = -p by dsimp only [p]; ring]
    refine (mul_le_mul_of_nonneg_left hMass (Real.rpow_nonneg ha.le _)).trans_eq ?_
    have he : a ^ (-p) * a ^ p = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    calc
      _ = (V * H) * N * a ^ s * (a ^ (-p) * a ^ p) := by dsimp only [p]; ring
      _ = _ := by rw [he, mul_one]
  have hForce : a ^ (2 * s - k) * F.toReal ≤ N * a ^ s := by
    rw [mul_comm N]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_ge ha ha₁ hs)
      hF ENNReal.toReal_nonneg (Real.rpow_nonneg ha.le _)
  exact (add_le_add (add_le_add hMassA le_rfl) hForce).trans_eq (by ring)

private theorem interior_campanato_radius_cancel {a ρ s Ci G N L : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (hCi : 0 ≤ Ci) (hL : L ≤ G * N * a ^ s) :
    Ci * (ρ / a) ^ s * L ≤ (Ci * G) * N * ρ ^ s := by
  refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq ?_
  rw [Real.div_rpow hρ.le ha.le]
  have he : ρ ^ s / a ^ s * a ^ s = ρ ^ s := div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha _).ne'
  calc
    _ = Ci * G * N * (ρ ^ s / a ^ s * a ^ s) := by ring
    _ = _ := by rw [he]

private theorem cylinder_integral_oscillation_le_of_ball_subset
    {d : ℕ} (hd : 0 < d) {s t₀ ρ B N C : ℝ} {x₀ : Space d}
    {Ω : Set (Space d)} {u : SpaceTime d → ℝ} (hρ : 0 < ρ) (hN : 0 ≤ N)
    (hB : ball x₀ ρ ⊆ Ω) (hOsc : cylinderMeanOscillation s univ t₀ x₀ ρ u ≤ B * N * ρ ^ s)
    (hC : (volume : Measure (Space d)).real (ball 0 1) * B ≤ C) :
    (∫ z in centeredCylinder s Ω t₀ x₀ ρ, |u z - cylinderAverage s Ω t₀ x₀ ρ u|) ≤
      C * N * ρ ^ ((d : ℝ) + 2 * s + s) := by
  let Qρ := centeredCylinder s univ t₀ x₀ ρ
  let μ := (volume : Measure (SpaceTime d)).restrict Qρ
  let p := (d : ℝ) + 2 * s
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ ρ x₀ hρ univ)
  have hQEq : centeredCylinder s Ω t₀ x₀ ρ = Qρ := by
    simp only [centeredCylinder, Qρ, univ_inter, inter_eq_right.mpr hB]
  have hm : cylinderAverage s Ω t₀ x₀ ρ u = cylinderAverage s univ t₀ x₀ ρ u := by
    dsimp only [cylinderAverage]
    rw [hQEq]
  rw [hQEq, hm]
  have hVol₀ : μ.real univ ≤ V * ρ ^ p := by
    rw [measureReal_restrict_apply_univ]
    exact centeredCylinder_volume_real_upper hd s t₀ ρ x₀ hρ univ
  have hEq : (∫ z in Qρ, |u z - cylinderAverage s univ t₀ x₀ ρ u|) =
      μ.real univ * cylinderMeanOscillation s univ t₀ x₀ ρ u := by
    simpa only [cylinderMeanOscillation, μ, Qρ, smul_eq_mul] using
      (measure_smul_average μ (fun z => |u z - cylinderAverage s univ t₀ x₀ ρ u|)).symm
  have hOscNonneg : 0 ≤ cylinderMeanOscillation s univ t₀ x₀ ρ u :=
    average_nonneg (fun _ => abs_nonneg _)
  rw [hEq]
  calc
    _ ≤ (V * ρ ^ p) * (B * N * ρ ^ s) := mul_le_mul hVol₀ hOsc hOscNonneg (by positivity)
    _ = (V * B) * N * ρ ^ (p + s) := by rw [Real.rpow_add hρ p s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC hN) (Real.rpow_nonneg hρ.le _)

/-- Sharp boundary growth gives the order-`s` Campanato mass estimate for
the original variable-coefficient solution. At large child radii the
growth bound applies directly. At small child radii the actual ordinary
tail and mixed source are paid for at the interior depth scale. -/
theorem sharp_boundary_campanato_on_sixteenth_patch_exists
    {d : ℕ} {s σ lower upper A : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hA : 0 < A) {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → (0 : Space d) ∈ frontier Ω →
      let J := Ioo (-1 : ℝ) 0
      let P := cylinder s (univ : Set (Space d)) (1 / 8)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let D := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J D f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J D u f → M < ∞ → F < ∞ →
        (∀ᵐ z ∂volume.restrict P, |u z| ≤ A * N * boundaryDistance Ω z.2 ^ s) →
        ∀ z₀ ∈ cylinder s Ω (1 / 16), ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
          (∫ z in centeredCylinder s Ω z₀.1 z₀.2 ρ,
            |u z - cylinderAverage s Ω z₀.1 z₀.2 ρ u|) ≤
              C * N * ρ ^ ((d : ℝ) + 2 * s + s) := by
  have hd : 0 < d := by exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let p := (d : ℝ) + 2 * s
  have hForcing : s ≤ 2 * s - k := by dsimp [k]; linarith only [hGap]
  obtain ⟨Ci, hCi, hInterior⟩ := Interior.publicWeak_physical_interior_campanato_exists
    (γ := s) hs hs₁ hds hσ (hσs.trans (by linarith only [hs])) hlower hupper
    hs (lt_min (by linarith only [hs]) hs₁) hq hr hForcing
  obtain ⟨Rfit, hRfit, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 1 / 16) (b := 1 / 8) hs (by norm_num) (by norm_num)
  let R₀ := min Rfit (1 / 16 : ℝ)
  have hR₀ : 0 < R₀ := lt_min hRfit (by norm_num)
  have hR₀fit : R₀ ≤ Rfit := min_le_left _ _
  have hR₀₁ : R₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let θ := min (1 / 8 : ℝ) R₀
  have hθ : 0 < θ := lt_min (by norm_num) hR₀
  have hθ₁ : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨Cb, hCb, hGlobalTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  let L : ℝ := 1 / 16
  have hL : 0 < L := by norm_num [L]
  obtain ⟨Ct, hCt, hTailAtDepth⟩ := sharp_boundary_depth_tail_le_exists
    (a := 2 / θ) hd hs hL (by norm_num [L]) (by positivity)
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let H := A * (1 + θ⁻¹) ^ s
  let T := Ct * (A + Cb)
  let G := V * H + T + 1
  let C := 2 * V * H + V * Ci * G
  have hH : 0 < H := by dsimp only [H]; positivity
  have hT : 0 < T := by dsimp only [T]; positivity
  have hC : 0 < C := by dsimp only [C, G]; positivity
  have hSecond : 0 ≤ V * Ci * G := by dsimp only [G]; positivity
  have hFirstLe : 2 * V * H ≤ C := le_add_of_nonneg_right hSecond
  have hSecondLe : V * Ci * G ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, R₀, hC, hR₀, ?_⟩
  intro Ω hΩ hFront J P K hK hKH u f D M F N hu hM hF hGrowth z₀ hz₀
  let t₀ := z₀.1
  let x₀ := z₀.2
  let δ := boundaryDistance Ω x₀
  let a := θ * δ
  let I₈ := backwardInterval s 0 (1 / 8)
  have hΩc : Ωᶜ.Nonempty := by
    rw [hΩ.frontier_eq] at hFront
    exact ⟨0, hFront.2⟩
  have hδ : 0 < δ := boundaryDistance_pos hΩ hΩc hz₀.2.1
  have hx : dist x₀ (0 : Space d) < 1 / 16 := hz₀.2.2
  have hδR : δ ≤ 1 / 16 := by
    have h := boundaryDistance_le_add_dist Ω x₀ 0
    rw [boundaryDistance_zero_of_frontier hFront, zero_add] at h
    exact h.trans hx.le
  have ha : 0 < a := mul_pos hθ hδ
  have haδ : a ≤ δ := mul_le_of_le_one_left hδ.le hθ₁
  have haR : a ≤ R₀ :=
    (mul_le_of_le_one_right hθ.le (hδR.trans (by norm_num))).trans (min_le_right _ _)
  have hDepthEq : δ = θ⁻¹ * a := by
    dsimp only [a]
    rw [← mul_assoc, inv_mul_cancel₀ hθ.ne', one_mul]
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hM₀ : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hMN : M.toReal ≤ N := le_add_of_nonneg_right ENNReal.toReal_nonneg
  have hI₈J : I₈ ⊆ J := by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
      (by norm_num : (1 / 8 : ℝ) < 1) (show 0 < 2 * s by positivity)
    exact Ioo_subset_Ioo (by linarith only [h]) le_rfl
  have hzTop : (t₀, x₀) ∈ cylinder s univ (1 / 16) := ⟨hz₀.1, mem_univ _, hz₀.2.2⟩
  have hFit' (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) :
      backwardInterval s t₀ ρ ⊆ I₈ ∧ ball x₀ ρ ⊆ ball 0 (1 / 8) :=
    hFit t₀ x₀ hzTop ρ hρ (hρR.trans hR₀fit)
  have hCar : I₈ ×ˢ ball (0 : Space d) (1 / 8) = P := by
    dsimp only [I₈, P, cylinder, backwardInterval]
    rw [univ_inter, zero_sub]
  have hSection : ∀ᵐ t ∂volume.restrict I₈,
      ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (1 / 8)),
        |u (t, x)| ≤ A * N * boundaryDistance Ω x ^ s :=
    ae_slices_of_ae_spacetime_restrict (hCar ▸ hGrowth)
  have hMeas (Q : Set (SpaceTime d)) (hQ : Q ⊆ J ×ˢ univ) :
      AEStronglyMeasurable u (volume.restrict Q) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono hQ le_rfl)
  have hHeight (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R₀) (hδρ : δ ≤ θ⁻¹ * ρ) (E : Set (Space d)) :
      ∀ᵐ z ∂volume.restrict (centeredCylinder s E t₀ x₀ ρ), |u z| ≤ H * N * ρ ^ s := by
    obtain ⟨hI, hB⟩ := hFit' ρ hρ hρR
    have hP : centeredCylinder s E t₀ x₀ ρ ⊆ P := by
      rw [← hCar]
      exact prod_mono hI (inter_subset_right.trans hB)
    have hQ : centeredCylinder s E t₀ x₀ ρ ⊆ centeredCylinder s univ t₀ x₀ ρ :=
      prod_mono le_rfl (inter_subset_inter_left _ (subset_univ _))
    have hMeasU : MeasurableSet (centeredCylinder s univ t₀ x₀ ρ) := by
      rw [centeredCylinder, univ_inter]
      exact measurableSet_Ioo.prod measurableSet_ball
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hP hGrowth,
      ae_restrict_of_ae_restrict_of_subset hQ (ae_restrict_mem hMeasU)] with z hz hzQ
    have hδz := boundaryDistance_le_add_dist Ω z.2 x₀
    change boundaryDistance Ω z.2 ≤ δ + dist z.2 x₀ at hδz
    have hDist := mem_ball.mp hzQ.2.2
    have hBnd : boundaryDistance Ω z.2 ≤ (1 + θ⁻¹) * ρ := by
      rw [add_mul, one_mul]
      linarith only [hδz, hDist, hδρ]
    have hh := Real.rpow_le_rpow (boundaryDistance_nonneg _ _) hBnd hs.le
    rw [Real.mul_rpow (by positivity) hρ.le] at hh
    exact hz.trans ((mul_le_mul_of_nonneg_left hh (mul_nonneg hA.le hN)).trans_eq
      (by dsimp only [H]; ring))
  intro ρ hρ hρR
  by_cases hNear : a ≤ ρ
  · have hδρ : δ ≤ θ⁻¹ * ρ := hDepthEq.trans_le
      (mul_le_mul_of_nonneg_left hNear (inv_nonneg.mpr hθ.le))
    let Q := centeredCylinder s Ω t₀ x₀ ρ
    have hQJ : Q ⊆ J ×ˢ (univ : Set (Space d)) :=
      prod_mono ((hFit' ρ hρ hρR).1.trans hI₈J) (subset_univ _)
    have hBudget : 0 ≤ H * N * ρ ^ s := by positivity
    obtain ⟨hInt, hMass⟩ := cylinder_abs_mass_le_of_ae_height hd s t₀ x₀ hρ Ω u
      (hMeas Q hQJ) hBudget (hHeight ρ hρ hρR hδρ Ω)
    let μ := (volume : Measure (SpaceTime d)).restrict Q
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (centeredCylinder_volume_ne_top hd s t₀ ρ x₀ hρ Ω)
    have hh := integral_abs_sub_average_le_twice_abs_sub_const μ u hInt 0
    simp only [sub_zero] at hh
    refine hh.trans ((mul_le_mul_of_nonneg_left hMass (by norm_num)).trans ?_)
    calc
      _ = (2 * V * H) * N * ρ ^ (p + s) := by
        change 2 * (V * ρ ^ p * (H * N * ρ ^ s)) = _
        rw [Real.rpow_add hρ p s]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hFirstLe hN)
        (Real.rpow_nonneg hρ.le _)
  · have hρa : ρ ≤ a := (lt_of_not_ge hNear).le
    obtain ⟨hIa, hBa⟩ := hFit' a ha haR
    let I := backwardInterval s t₀ a
    let Dₐ := ball x₀ a
    let Q := centeredCylinder s univ t₀ x₀ a
    have hIJ : I ⊆ J := hIa.trans hI₈J
    have hDΩ : Dₐ ⊆ Ω := (ball_subset_ball haδ).trans
      (ball_boundaryDistance_subset hz₀.2.1 hΩ hΩc)
    have hDD : Dₐ ⊆ D := subset_inter hDΩ (hBa.trans (ball_subset_ball (by norm_num)))
    have huₐ := IsWeakSolution.restrict s K J I D Dₐ u f hu isOpen_Ioo hIJ isOpen_ball hDD
    have hFa := frozen_mixed_source_norm_mono q r hIJ hDD hu.2.2.2.2.1
    have hFaFin := hFa.trans_lt hF
    have hFaReal : (mixedLpNorm q r I Dₐ f).toReal ≤ N :=
      (ENNReal.toReal_mono hF.ne hFa).trans (le_add_of_nonneg_left hM₀)
    have hKHₐ : IsHolderKernelOn s σ upper Q K := by
      intro t x y hx' hy'
      exact hKH t x y ⟨hIJ hx'.1, mem_univ _⟩ ⟨hIJ hy'.1, mem_univ _⟩
    have hBallOuter : ball x₀ L ⊆ ball (0 : Space d) (1 / 8) := by
      intro y hy
      have hh := dist_triangle y x₀ (0 : Space d)
      have hy' := mem_ball.mp hy
      dsimp only [L] at hy'
      exact mem_ball.mpr (by linarith only [hh, hx, hy'])
    have hCut : 0 < a / 2 := by positivity
    have hCutL : a / 2 ≤ L := by
      dsimp only [L]
      linarith only [haδ, hδR]
    have hDepth : δ ≤ (2 / θ) * (a / 2) := by
      rw [hDepthEq]
      ring_nf
      exact le_rfl
    have hMglobal := Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM
    have hFar := (hGlobalTail (-1) 0 (by norm_num) x₀ L M.toReal hL hM₀ ∞ u hu.2.2.2.1 hMglobal).1
    have hTail : ∀ᵐ t ∂volume.restrict I, tail s (a / 2) x₀ u t ≤
        ENNReal.ofReal (T * N * a ^ s) := by
      filter_upwards [ae_mono (Measure.restrict_mono hIa le_rfl) hSection,
        ae_mono (Measure.restrict_mono hIJ le_rfl) hFar] with t ht hFarT
      have h := hTailAtDepth Ω u x₀ t (a / 2) (A * N) (Cb * M.toReal) hCut hCutL
        (mul_nonneg hA.le hN) (mul_nonneg hCb.le hM₀) hDepth
        (ae_restrict_of_ae_restrict_of_subset hBallOuter ht) hFarT
      exact h.trans (ENNReal.ofReal_le_ofReal
        (interior_tail_budget hs ha hA.le hCt.le hCb.le hN hMN))
    have hQaJ : Q ⊆ J ×ˢ (univ : Set (Space d)) := prod_mono hIJ (subset_univ _)
    obtain ⟨hInt, hMass⟩ := cylinder_abs_mass_le_of_ae_height hd s t₀ x₀ ha univ u
      (hMeas Q hQaJ) (by positivity) (hHeight a ha haR hDepthEq.le univ)
    have hData := interior_campanato_data (T := T) ha (haR.trans hR₀₁) hForcing hInt hMass hFaReal
    have hInter := hInterior K hK t₀ x₀ a ha (haR.trans hR₀₁) hKHₐ u f (T * N * a ^ s)
      (by positivity) huₐ hFaFin hTail ρ hρ hρa
    have hOsc : cylinderMeanOscillation s univ t₀ x₀ ρ u ≤ (Ci * G) * N * ρ ^ s :=
      hInter.trans (interior_campanato_radius_cancel ha hρ hCi.le
        (by simpa only [Q, centeredCylinder, univ_inter] using hData))
    exact cylinder_integral_oscillation_le_of_ball_subset hd hρ hN
      ((ball_subset_ball hρa).trans hDΩ) hOsc (by simpa only [mul_assoc] using hSecondLe)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
