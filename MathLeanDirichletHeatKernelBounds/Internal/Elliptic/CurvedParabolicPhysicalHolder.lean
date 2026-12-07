/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicBoundaryHolderFromGraph
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftAffineTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.FieldSimp

/-! Affine transport of the normalized graph estimate to a physical boundary cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- A small-slope graph at a physical boundary scale gives a closed-top
Hölder representative with the exact scaled forcing and an explicit
bound for the transported weighted tail. -/
theorem parabolic_boundary_holder_on_physical_graph_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ s ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (x₀ : Space d), x₀ ∈ frontier Ω →
      ∀ (t₀ R : ℝ), 0 < R →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (g : Space d → ℝ), g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 1) →
        (∀ x ∈ ball (0 : Space d) 1, x₀ + R • x ∈ Ω ↔ g x < inner ℝ x ν) →
      ∀ (u f : SpaceTime d → ℝ),
        let I := Ioo (t₀ - R ^ (2 * s)) t₀
        let D := Ω ∩ ball x₀ R
        IsWeakSolution s (fun _ => K₀) I D u f →
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball x₀ R \ Ω))] 0 →
        ∀ (M T F : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ F →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (I ×ˢ ball x₀ (R * (3 / 4))), |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), |f z| ≤ F) →
        let S := Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀ ×ˢ ball x₀ (R / 32)
        let B := C * (M + (R ^ d)⁻¹ * (1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s) * T
          + R ^ (2 * s) * F)
        ∃ v : SpaceTime d → ℝ, ContinuousOn v S ∧ u =ᵐ[volume.restrict S] v ∧
          (∀ z ∈ S, z.2 ∉ Ω → v z = 0) ∧
          (∀ z ∈ S, |v z| ≤ B * (boundaryDistance Ω z.2 / R) ^ κ) ∧
          ∀ z ∈ S, ∀ w ∈ S,
            |v z - v w| ≤ B * ((‖z.2 - w.2‖ / R) ^ κ +
              (|z.1 - w.1| / R ^ (2 * s)) ^ (κ / (2 * s))) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨κ, C, hκ, hκs, hC, hHolder⟩ :=
    parabolic_boundary_holder_from_normalized_graph_exists (d := d) hs hs₁ hds hlower hupper
  refine ⟨κ, C, hκ, hκs, hC, ?_⟩
  intro K₀ hK hTrans Ω hΩ x₀ hx₀ t₀ R hR ν hν g hg₀ hgLip hGraph u f I D hu hZero
    M T F hM hT hF hLocal hTail hSource S B
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let A := timeAffine t₀ R s hR
  let X := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let H := X ⁻¹' Ω
  let J := Ioo (-1 : ℝ) 0
  let V := Ioc (-1 / 4 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 32)
  let K₁ (x y : Space d) := ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (X x) (X y)
  let u₁ (z : SpaceTime d) := u (P z)
  let f₁ (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  let T₁ := (R ^ d)⁻¹ * (1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s) * T
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hX (q : Space d) : X q = x₀ + R • q := rfl
  have hX₀ : X 0 = x₀ := by simp [hX]
  have hH : IsOpen H := X.isOpen_preimage.mpr hΩ
  have hFront : (0 : Space d) ∈ frontier H := by
    rw [show H = X ⁻¹' Ω from rfl, ← X.preimage_frontier]
    simpa only [mem_preimage, hX₀] using hx₀
  have hGraph₁ (q : Space d) (hq : q ∈ ball 0 1) :
      q ∈ H ↔ g q < inner ℝ q ν := hGraph q hq
  have hXA (a : ℝ) : X ⁻¹' ball x₀ (R * a) = ball 0 a := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) a
    change X ⁻¹' ball (X 0) (R * a) = ball 0 a at h
    rwa [hX₀] at h
  have hXBall : X ⁻¹' ball x₀ R = ball 0 1 := by simpa only [mul_one] using hXA 1
  have hInv (a : ℝ) : A.symm (t₀ - a * R ^ (2 * s)) = -a := by
    rw [show A = timeAffine t₀ R s hR from rfl, timeAffine_symm_apply]
    field_simp [hRpow.ne']
    ring
  have hInv₀ : A.symm t₀ = 0 := by simp only [A, timeAffine_symm_apply, sub_self, mul_zero]
  have hJ : A ⁻¹' I = J := by
    change timeAffine t₀ R s hR ⁻¹' Ioo (t₀ - R ^ (2 * s)) t₀ = J
    rw [timeAffine_preimage_Ioo, ← one_mul (R ^ (2 * s)), hInv, hInv₀]
  have hV : P ⁻¹' S = V := by
    change (A ⁻¹' Ioc (t₀ - (1 / 4 : ℝ) * R ^ (2 * s)) t₀) ×ˢ
      (X ⁻¹' ball x₀ (R / 32)) = V
    rw [show A = timeAffine t₀ R s hR from rfl, timeAffine_preimage_Ioc, hInv, hInv₀,
      show R / 32 = R * (1 / 32) by ring, hXA, ← neg_div]
  have hD : X ⁻¹' D = H ∩ ball 0 1 := by
    change X ⁻¹' (Ω ∩ ball x₀ R) = H ∩ ball 0 1
    rw [preimage_inter, hXBall]
  have hWeak : IsWeakSolution s (fun _ => K₁) J (H ∩ ball 0 1) u₁ f₁ := by
    have h := IsWeakSolution.rescale hd s hs (fun _ => K₀) I D u f hu t₀ x₀ R 1
      hR zero_lt_one O
    change IsWeakSolution s (fun _ => K₁) (A ⁻¹' I) (X ⁻¹' D)
      (fun z => (1 : ℝ)⁻¹ * u (P z)) (fun z => (R ^ (2 * s) / 1) * f (P z)) at h
    simpa only [hJ, hD, inv_one, one_mul, div_one, u₁, f₁] using h
  have hK₁ : IsEllipticKernel s lower upper (fun _ => K₁) :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hTrans₁ (x y a : Space d) : K₁ (x + a) (y + a) = K₁ x y := by
    have hAdd (q : Space d) : X (q + a) = X q + R • a := by rw [hX, hX, smul_add, add_assoc]
    simp only [K₁, hAdd, hTrans]
  have hZero₁ : u₁ =ᵐ[volume.restrict (J ×ˢ (ball 0 1 \ H))] 0 := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O _ hZero
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      ((A ⁻¹' I) ×ˢ (X ⁻¹' (ball x₀ R \ Ω))), u₁ z = 0 at h
    rwa [hJ, preimage_sdiff, hXBall] at h
  have hLocal₁ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ ball 0 (3 / 4)),
      |u₁ z| ≤ M := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O _ hLocal
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      ((A ⁻¹' I) ×ˢ (X ⁻¹' ball x₀ (R * (3 / 4)))), |u₁ z| ≤ M at h
    rwa [hJ, hXA] at h
  have hSource₁ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ (H ∩ ball 0 1)),
      |f₁ z| ≤ R ^ (2 * s) * F := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O _ hSource
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict ((A ⁻¹' I) ×ˢ (X ⁻¹' D)),
      |f (P z)| ≤ F at h
    rw [hJ, hD] at h
    filter_upwards [h] with z hz
    simpa only [f₁, abs_mul, abs_of_pos hRpow] using mul_le_mul_of_nonneg_left hz hRpow.le
  have hMeas := hu.2.2.2.1.aemeasurable
  have hSections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      AEMeasurable (fun y => u (t, y)) volume := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hMeas.ae_eq_mk] with t ht
    have he : (fun y => u (t, y)) =ᵐ[volume] (fun y => hMeas.mk u (t, y)) := by
      change ∀ᵐ y ∂volume, u (t, y) = hMeas.mk u (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (hMeas.measurable_mk.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr
      he.symm
  have hTailPull := timeAffine_ae_pull t₀ R s hR I (hSections.and hTail)
  change ∀ᵐ t ∂(volume : Measure ℝ).restrict (A ⁻¹' I),
    AEMeasurable (fun y => u (A t, y)) volume ∧
      weightedTailNorm s (fun y => u (A t, y)) ≤ ENNReal.ofReal T at hTailPull
  rw [hJ] at hTailPull
  have hTail₁ : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      weightedTailNorm s (fun y => u₁ (t, y)) ≤ ENNReal.ofReal T₁ := by
    filter_upwards [hTailPull] with t ht
    refine (weightedTailNorm_spatialAffine_le_aemeasurable hd s hs _ ht.1 x₀ R hR O).trans ?_
    refine (mul_le_mul' le_rfl ht.2).trans_eq ?_
    dsimp only [T₁]
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (R ^ d)⁻¹ *
      (1 + ‖x₀‖ + R) ^ ((d : ℝ) + 2 * s)), ENNReal.ofReal_mul (by positivity)]
  obtain ⟨w, hw, hRep, hZeroW, hHeight, hMod⟩ := hHolder K₁ hK₁ hTrans₁ H hH hFront ν hν
    g hg₀ hgLip hGraph₁ u₁ f₁ hWeak hZero₁ M T₁ (R ^ (2 * s) * F)
    hM (by dsimp [T₁]; positivity) (mul_nonneg hRpow.le hF) hLocal₁ hTail₁ hSource₁
  have hMem {z : SpaceTime d} (hz : z ∈ S) : P.symm z ∈ V := by
    rw [← hV]
    simpa only [mem_preimage, P.apply_symm_apply] using hz
  refine ⟨w ∘ P.symm, hw.comp P.symm.continuous.continuousOn (fun z hz => hMem hz),
    ?_, ?_, ?_, ?_⟩
  · change u₁ =ᵐ[volume.restrict V] w at hRep
    rw [← hV] at hRep
    have h := spacetimeAffine_ae_push t₀ x₀ R s hR O S hRep
    exact h.mono (fun z hz => by
      change u (P (P.symm z)) = w (P.symm z) at hz
      simpa only [P.apply_symm_apply, Function.comp_apply] using hz)
  · intro z hz he
    apply hZeroW (P.symm z) (hMem hz)
    change X (X.symm z.2) ∉ Ω
    rwa [X.apply_symm_apply]
  · intro z hz
    have h := hHeight (P.symm z) (hMem hz)
    change |w (P.symm z)| ≤ B * boundaryDistance (X ⁻¹' Ω) (X.symm z.2) ^ κ at h
    rw [boundaryDistance_spatialAffine_preimage x₀ R hR O, X.apply_symm_apply, mul_comm R⁻¹,
      ← div_eq_mul_inv] at h
    exact h
  · intro z hz z' hz'
    have h := hMod (P.symm z) (hMem hz) (P.symm z') (hMem hz')
    have hSpace : ‖X.symm z.2 - X.symm z'.2‖ = ‖z.2 - z'.2‖ / R := by
      apply (eq_div_iff hR.ne').mpr
      have he := spatialAffine_dist x₀ R hR O (X.symm z.2) (X.symm z'.2)
      change dist (X (X.symm z.2)) (X (X.symm z'.2)) = R * dist (X.symm z.2) (X.symm z'.2) at he
      rw [X.apply_symm_apply, X.apply_symm_apply] at he
      simpa only [dist_eq_norm, mul_comm] using he.symm
    have hTime : |A.symm z.1 - A.symm z'.1| = |z.1 - z'.1| / R ^ (2 * s) := by
      rw [show A = timeAffine t₀ R s hR from rfl, timeAffine_symm_apply, timeAffine_symm_apply,
        ← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos (inv_pos.mpr hRpow),
        div_eq_mul_inv, mul_comm]
    change |w (P.symm z) - w (P.symm z')| ≤ B *
      (‖X.symm z.2 - X.symm z'.2‖ ^ κ + |A.symm z.1 - A.symm z'.1| ^ (κ / (2 * s))) at h
    rwa [hSpace, hTime] at h

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
