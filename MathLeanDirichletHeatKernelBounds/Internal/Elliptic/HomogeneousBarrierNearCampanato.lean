/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NearestBoundaryRemainder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientSectionBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierBoundaryData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousPhysicalCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundedPatchDistanceMoment

/-! The near-boundary part of the quotient Campanato estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The quotient remainder and inverse-distance moment give the Campanato power. -/
theorem quotient_near_scale_eq
    {d : ℕ} {s ε R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    let p := (d : ℝ) + 2 * s
    R ^ (s - p) * (ρ / R) ^ (s + ε) * ρ ^ ((d : ℝ) - s) =
      ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) := by
  intro p
  have hSpace : ρ ^ (s + ε) * ρ ^ ((d : ℝ) - s) = ρ ^ ((d : ℝ) + ε) := by
    rw [← Real.rpow_add hρ, show s + ε + ((d : ℝ) - s) = (d : ℝ) + ε by ring]
  have hTime : ρ ^ (-(2 * s)) * ρ ^ (p + ε) = ρ ^ ((d : ℝ) + ε) := by
    rw [← Real.rpow_add hρ, show -(2 * s) + (p + ε) = (d : ℝ) + ε by dsimp only [p]; ring]
  have hParent : R ^ (s - p) * (R ^ (s + ε))⁻¹ = (R ^ (p + ε))⁻¹ := by
    rw [← Real.rpow_neg hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    rw [show (s - p) + -(s + ε) = -(p + ε) by ring]
  rw [Real.div_rpow hρ.le hR.le, Real.div_rpow hρ.le hR.le]
  calc
    _ = (ρ ^ (s + ε) * ρ ^ ((d : ℝ) - s)) * (R ^ (s - p) * (R ^ (s + ε))⁻¹) := by
      ring
    _ = _ := by rw [hSpace, hParent, ← hTime]; ring

/-- In the near-boundary range, apply the expansion to the actual shifted
bounded cutoff, then integrate the inverse barrier using the distance
moment. The original parent and child quotient means and ordinary parent
tail at `R/4` give the stated power on all near child radii. -/
theorem homogeneous_barrier_quotient_near_campanato_exists_of_mem_closure
    {d : ℕ} (hd : 0 < d) {s α lower upper ε a₀ A b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1)
    (hε : 0 < ε) (ha₀ : 0 < a₀) (hA : 0 < A) (hb : 0 < b) (hH : 0 < H)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ,
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
        HasPhysicalBoundaryExpansionOnPatch s ε a₀ A Ω (fun _ => K) ψ →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ closure Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 → boundaryDistance Ω x₀ ≤ R / 4 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 4 → boundaryDistance Ω x₀ ≤ ρ →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
            (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
              C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
  obtain ⟨C₀, hC₀, hCutoff⟩ :=
    parabolic_homogeneous_physical_l1_cutoff_exists hd hs hs₁ hds hlower hupper
  obtain ⟨C₁, hC₁, hRem⟩ :=
    nearest_boundary_cutoff_remainder_exists_of_mem_closure (d := d) hs hε ha₀ hA
  obtain ⟨C₂, hC₂, hMoment⟩ :=
    DistanceIntegrals.integral_boundaryDistance_neg_rpow_on_bounded_patch_exists
      hd hΩ hα hΩc (1 / 8) (1 / 8) s ⟨hs, hs₁⟩
  let J := H * (2 : ℝ) ^ s
  let L := C₀ * (J + (2 : ℝ) ^ (2 * s))
  let C := 2 * (C₁ * L / b) * C₂
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hL : 0 < L := by dsimp only [L]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK ψ hPowers hψZero hExpand t₀ x₀ hx₀ R hR hR₈ hDepth u T hT
    I B Q q c U p X hu hψWeak hZero hq hTail ρ hρ hρR hρDepth
  have hBquarter : B ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀.2, hR₈]
  have hψB (x : Space d) (hx : x ∈ Ω ∩ B) : 0 < ψ x ∧ ψ x ≤ J * R ^ s := by
    obtain ⟨hLow, hUp⟩ := hPowers x ⟨hx.1, hBquarter hx.2⟩
    have hPos := boundaryDistance_pos hΩ.1 hΩc hx.1
    have hDx : boundaryDistance Ω x ≤ 2 * R := by
      have hLipschitz := boundaryDistance_le_add_dist Ω x x₀
      linarith only [hLipschitz, hDepth, mem_ball.mp hx.2, hR]
    refine ⟨(mul_pos hb (Real.rpow_pos_of_pos hPos s)).trans_le hLow, hUp.trans ?_⟩
    dsimp only [J]
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hPos.le hDx hs.le) hH.le
  have hΨExt (x : Space d) (hx : x ∈ B \ Ω) : ψ x = 0 :=
    hψZero x ⟨hBquarter hx.1, hx.2⟩
  obtain ⟨hUWeak, hUZero, hUInt, hUTail, hBudget⟩ :=
    homogeneous_barrier_shift_boundary_data hd hR hJ hT Ω hΩ.1 (fun _ => K) x₀ u ψ
      hu hψWeak hZero hq hψB hΨExt hTail
  let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator U
  let B₀ := R ^ (-p) * (∫ z in I ×ˢ B, |U z|) + (2 : ℝ) ^ (2 * s) * T
  let M := L * (R ^ (s - p) * X)
  have hX : 0 ≤ X := by
    dsimp only [X]
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hBM : C₀ * B₀ ≤ M := by
    calc
      _ ≤ C₀ * ((J + (2 : ℝ) ^ (2 * s)) * (R ^ (s - p) * X)) :=
        mul_le_mul_of_nonneg_left hBudget hC₀.le
      _ = _ := by dsimp only [M, L]; ring
  obtain ⟨f, hWWeak, hWBound, hfBound, hWZero⟩ := hCutoff Ω hΩ.1 K hK t₀ x₀ R hR U
    ((2 : ℝ) ^ (2 * s) * T) (by positivity) hUWeak hUZero hUInt hUTail
  obtain ⟨k, hRemainder⟩ := hRem Ω hΩ.1 hΩc (fun _ => K) ψ hExpand
    t₀ x₀ hx₀ R hR hR₈ W f M hM hWWeak hWZero
    (hWBound.mono fun _ hz => hz.trans hBM)
    (hfBound.mono fun _ hz => hz.trans (mul_le_mul_of_nonneg_left hBM (by positivity)))
    ρ hρ hρR hρDepth
  let Iρ := backwardInterval s t₀ ρ
  let Dρ := Ω ∩ ball x₀ ρ
  let Qρ := Iρ ×ˢ Dρ
  let E := C₁ * M * (ρ / R) ^ (s + ε)
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hρR₁ : ρ ≤ R := hρR.trans (by linarith only [hR])
  have hρQuarter : ball x₀ ρ ⊆ ball (0 : Space d) (1 / 4) :=
    (ball_subset_ball hρR₁).trans hBquarter
  have hQρMeas : MeasurableSet Qρ := measurableSet_Ioo.prod
    (hΩ.1.measurableSet.inter measurableSet_ball)
  have hqρ : IntegrableOn q Qρ volume := hq.mono_set (prod_mono
    (backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow hρ.le hρR₁ (by positivity)) _) le_rfl)
    (inter_subset_inter_right Ω (ball_subset_ball hρR₁)))
  have hApproximated : ∀ᵐ z ∂volume.restrict Qρ, |u z - (c + k) * ψ z.2| ≤ E := by
    filter_upwards [hRemainder, ae_restrict_mem hQρMeas] with z hz hzQ
    have hzW : W z = U z := indicator_of_mem
      (mem_prod.mpr ⟨mem_univ _, ball_subset_ball (hρR.trans (by linarith only [hR])) hzQ.2.2⟩) U
    have he : u z - (c + k) * ψ z.2 = W z - k * ψ z.2 := by rw [hzW]; dsimp only [U]; ring
    rwa [he]
  obtain ⟨hDistInt, hDistBound⟩ := hMoment x₀ hx₀.2 ρ hρ (hρR₁.trans hR₈)
  have hh := ae_barrier_quotient_section_le_of_remainder_of_mem_closure hρ hb hE Ω hΩ.1 hΩc x₀ hx₀.1
    u ψ (c + k) hqρ hDistInt (fun x hx => (hPowers x ⟨hx.1, hρQuarter hx.2⟩).1)
    hApproximated
  filter_upwards [hh] with t ht
  calc
    _ ≤ 2 * ((E / b) * ∫ x in Dρ, boundaryDistance Ω x ^ (-s)) := ht
    _ ≤ 2 * ((E / b) * (C₂ * ρ ^ ((d : ℝ) - s))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDistBound
        (div_nonneg hE hb.le)) (by norm_num)
    _ = C * (R ^ (s - p) * (ρ / R) ^ (s + ε) * ρ ^ ((d : ℝ) - s)) * X := by
      dsimp only [E, M, C]
      ring
    _ = C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
      rw [quotient_near_scale_eq (d := d) hR hρ]
      ring

/-- The interior-center export is a specialization of the reusable
closure-center near-boundary Campanato estimate. -/
theorem homogeneous_barrier_quotient_near_campanato_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper ε a₀ A b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1)
    (hε : 0 < ε) (ha₀ : 0 < a₀) (hA : 0 < A) (hb : 0 < b) (hH : 0 < H)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ,
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
        HasPhysicalBoundaryExpansionOnPatch s ε a₀ A Ω (fun _ => K) ψ →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 → boundaryDistance Ω x₀ ≤ R / 4 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 4 → boundaryDistance Ω x₀ ≤ ρ →
          ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
            (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
              C * ρ ^ (-(2 * s)) * (ρ / R) ^ ((d : ℝ) + 2 * s + ε) * X := by
  obtain ⟨C, hC, hNear⟩ :=
    homogeneous_barrier_quotient_near_campanato_exists_of_mem_closure
      (d := d) hd hs hs₁ hds hlower hupper hα hε ha₀ hA hb hH Ω hΩ hΩc
  refine ⟨C, hC, ?_⟩
  intro K hK ψ hPowers hψZero hExpand t₀ x₀ hx₀ R hR hR₈ hDepth u T hT
    I B Q q c U p X hu hψWeak hZero hq hTail ρ hρ hρR hρDepth
  exact hNear K hK ψ hPowers hψZero hExpand t₀ x₀
    ⟨subset_closure hx₀.1, hx₀.2⟩ R hR hR₈ hDepth u T hT hu hψWeak hZero hq hTail
    ρ hρ hρR hρDepth

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
