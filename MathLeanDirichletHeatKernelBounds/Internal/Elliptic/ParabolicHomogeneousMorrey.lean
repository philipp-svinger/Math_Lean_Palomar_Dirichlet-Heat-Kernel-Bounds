/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousPhysicalDepth
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicMorreySection
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FrozenCorrectionParentMass

/-! Homogeneous weighted Morrey decay on the physical compact domain patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem morrey_radius_scale
    (d : ℕ) {s ε ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R) :
    (R / ρ) ^ ε * ρ ^ d * (R ^ ((d : ℝ) + 2 * s))⁻¹ =
      ρ ^ (-2 * s) * (ρ / R) ^ ((d : ℝ) + 2 * s - ε) := by
  let m : ℝ := (d : ℝ) + 2 * s
  change (R / ρ) ^ ε * ρ ^ d * (R ^ m)⁻¹ = ρ ^ (-2 * s) * (ρ / R) ^ (m - ε)
  have hρexp : -2 * s + (m - ε) = (d : ℝ) - ε := by dsimp only [m]; ring
  have hRexp : -(m - ε) = ε - m := by ring
  rw [Real.div_rpow hR.le hρ.le, Real.div_rpow hρ.le hR.le, ← Real.rpow_natCast]
  calc
    (R ^ ε / ρ ^ ε) * ρ ^ (d : ℝ) * (R ^ m)⁻¹ =
        (ρ ^ (d : ℝ) / ρ ^ ε) * (R ^ ε / R ^ m) := by ring
    _ = ρ ^ ((d : ℝ) - ε) * R ^ (ε - m) := by rw [← Real.rpow_sub hρ, ← Real.rpow_sub hR]
    _ = ρ ^ (-2 * s) * (ρ ^ (m - ε) / R ^ (m - ε)) := by
      rw [div_eq_mul_inv, ← mul_assoc, ← Real.rpow_add hρ, hρexp, ← Real.rpow_neg hR.le, hRexp]

/-- The actual homogeneous comparison on the physical parent cylinder has
weighted Morrey decay through its terminal time, at every radius up to
one sixteenth of the parent radius. The parent tail is the ordinary tail
at half the parent radius. -/
theorem parabolic_homogeneous_morrey_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : α ∈ Ioo 0 1) (hε : 0 < ε) (hεs : ε < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), x₀ ∈ ball (0 : Space d) (1 / 2) → 0 < R → R ≤ R₀ →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let D := Ω ∩ B
        let Q := Ioc (t₀ - (R / 16) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball x₀ (R / 16))
        let W (z : SpaceTime d) := |u z| / boundaryDistance Ω z.2 ^ s
        let A := ∫ z in I ×ˢ D, W z
        let L := max R (boundaryDistance Ω x₀)
        IsWeakSolution s (fun _ => K) I D u 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn W (I ×ˢ D) volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal T) →
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn Q u v ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
            ∀ t ∈ Ioc (t₀ - ρ ^ (2 * s)) t₀,
              IntegrableOn (fun x => |v (t, x)| / boundaryDistance Ω x ^ s)
                (Ω ∩ ball x₀ ρ) volume ∧
              (∫ x in Ω ∩ ball x₀ ρ, |v (t, x)| / boundaryDistance Ω x ^ s) ≤
                C * ρ ^ (-2 * s) * (ρ / R) ^ ((d : ℝ) + 2 * s - ε) *
                  (A + L ^ (-s) * R ^ ((d : ℝ) + 2 * s) * T) := by
  obtain ⟨C₀, hC₀, hCompare⟩ := parabolic_homogeneous_physical_depth_rep_exists
    hd hs hs₁ hds hlower hupper hα.1 (sub_pos.mpr hεs) (sub_lt_self _ hε) Ω hΩ hΩc
  obtain ⟨δ, hδ, C₁, hC₁, hMoment⟩ :=
    integral_boundaryDistance_neg_rpow hd hΩ hα hΩc (0 : Space d) 1 ε
      ⟨hε, hεs.trans hs₁⟩
  let C := ((16 : ℝ) ^ (s - ε) * C₁) * C₀ * (2 : ℝ) ^ s
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, min 1 δ, hC, lt_min one_pos hδ, ?_⟩
  intro t₀ x₀ R hx₀ hR hR₀ K hK hTrans u T hT I B D Q W A L hu hZero hInt hTail
  obtain ⟨v, hv, hHeight, hDepth⟩ := hCompare t₀ x₀ R hx₀ hR
    (hR₀.trans (min_le_left _ _)) K hK hTrans u T hT hu hZero hTail
  let M := ∫ z in I ×ˢ B, |u z|
  let m := (d : ℝ) + 2 * s
  let H := C₀ * ((R ^ m)⁻¹ * M + T)
  have hM : 0 ≤ M := integral_nonneg fun _ => abs_nonneg _
  have hA : 0 ≤ A := integral_nonneg fun z => div_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hL : 0 < L := hR.trans_le (le_max_left _ _)
  have hm : 0 < R ^ m := Real.rpow_pos_of_pos hR _
  have hMass : M ≤ (2 : ℝ) ^ s * L ^ s * A := by
    have h := ReplacementEstimates.frozen_parent_mass_le_depth_weighted_mass
      hs hΩ.1 hΩc (t₀ := t₀) (x₀ := x₀) (R := R / 8) (by positivity) u
    have hEight : 8 * (R / 8) = R := by ring
    have he : u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn W (I ×ˢ D) volume → M ≤ (2 : ℝ) ^ s * L ^ s * A := by
      simpa only [hEight, I, B, D, M, W, L, A] using h
    exact he hZero hInt
  have hBudget : H * L ^ (-s) ≤ C₀ * (2 : ℝ) ^ s *
      ((R ^ m)⁻¹ * A + L ^ (-s) * T) := by
    have hW : M * L ^ (-s) ≤ (2 : ℝ) ^ s * A := by
      have he := mul_le_mul_of_nonneg_right hMass (Real.rpow_nonneg hL.le (-s))
      refine he.trans_eq ?_
      rw [Real.rpow_neg hL.le]
      field_simp [(Real.rpow_pos_of_pos hL s).ne']
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.le
    dsimp only [H]
    calc
      C₀ * ((R ^ m)⁻¹ * M + T) * L ^ (-s) =
          C₀ * ((R ^ m)⁻¹ * (M * L ^ (-s)) + L ^ (-s) * T) := by ring
      _ ≤ C₀ * ((R ^ m)⁻¹ * ((2 : ℝ) ^ s * A) + (2 : ℝ) ^ s * (L ^ (-s) * T)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hW (inv_nonneg.mpr hm.le))
          (le_mul_of_one_le_left (by positivity) h2)) hC₀.le
      _ = _ := by ring
  refine ⟨v, hv, ?_⟩
  intro ρ hρ hρR t ht
  have hρR' : ρ ≤ R := by linarith
  have hρδ : ρ ≤ δ := hρR'.trans (hR₀.trans (min_le_right _ _))
  have hx₀' : x₀ ∈ ball (0 : Space d) 1 := ball_subset_ball (by norm_num) hx₀
  obtain ⟨hWeight, hIntegral⟩ := hMoment x₀ hx₀' ρ hρ hρδ
  let E := Ω ∩ ball x₀ ρ
  have htFit : t ∈ Ioc (t₀ - (R / 16) ^ (2 * s)) t₀ :=
    Ioc_subset_Ioc_left (sub_le_sub_left
      (Real.rpow_le_rpow hρ.le hρR (by positivity)) t₀) ht
  have hEFit : E ⊆ Ω ∩ ball x₀ (R / 16) := inter_subset_inter_right _ (ball_subset_ball hρR)
  have hFit : MapsTo (fun x : Space d => (t, x)) E Q :=
    fun _ hx => ⟨htFit, hEFit hx⟩
  have hCont := hv.1.comp (continuous_const.prodMk continuous_id).continuousOn hFit
  obtain ⟨hI, hSec⟩ := parabolic_morrey_weighted_section
    hs hε hεs hR hρ hρR hH hC₁.le Ω hΩ.1 hΩc x₀ (fun x => v (t, x))
    hCont (fun x hx => hHeight (t, x) (hFit hx))
    (fun x hx => hDepth (t, x) (hFit hx)) hWeight hIntegral
  refine ⟨hI, hSec.trans ?_⟩
  have hScale := morrey_radius_scale d (s := s) (ε := ε) hρ hR
  change ((16 : ℝ) ^ (s - ε) * C₁) * H * L ^ (-s) * (R / ρ) ^ ε * ρ ^ d ≤ _
  calc
    ((16 : ℝ) ^ (s - ε) * C₁) * H * L ^ (-s) * (R / ρ) ^ ε * ρ ^ d =
        ((16 : ℝ) ^ (s - ε) * C₁) * (R / ρ) ^ ε * ρ ^ d * (H * L ^ (-s)) := by ring
    _ ≤ ((16 : ℝ) ^ (s - ε) * C₁) * (R / ρ) ^ ε * ρ ^ d *
        (C₀ * (2 : ℝ) ^ s * ((R ^ m)⁻¹ * A + L ^ (-s) * T)) :=
      mul_le_mul_of_nonneg_left hBudget (by positivity)
    _ = C * ((R / ρ) ^ ε * ρ ^ d * (R ^ m)⁻¹) *
        (A + L ^ (-s) * R ^ m * T) := by
      dsimp only [C]
      field_simp [hm.ne']
    _ = _ := by rw [hScale]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
