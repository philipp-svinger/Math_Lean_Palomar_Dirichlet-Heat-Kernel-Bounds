/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierBoundaryData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousPhysicalCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! One original parent budget for the cutoff and all near-depth estimates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The genuine quotient-centered cutoff with the maximum-depth factor.
The same budget controls its height, forced equation and original outer tail. -/
theorem homogeneous_barrier_parent_cutoff_max_budget_at_center_exists
    {d : ℕ} (hd : 0 < d) {s lower upper b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hb : 0 < b) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ,
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let ℓ := max R (boundaryDistance Ω x₀)
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + ℓ ^ (-s) * R ^ p * T
        let M := C * (ℓ ^ s * R ^ (-p) * X)
        let J := backwardInterval s t₀ (R / 2)
        let D := Ω ∩ ball x₀ (R / 4)
        let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator U
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        T ≤ M ∧ ∃ f : SpaceTime d → ℝ,
          IsWeakSolution s (fun _ => K) J D W f ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |W z| ≤ M) ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) ∧
          W =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 := by
  obtain ⟨C₀, hC₀, hCutoff⟩ :=
    parabolic_homogeneous_physical_l1_cutoff_exists hd hs hs₁ hds hlower hupper
  let L := H * (2 : ℝ) ^ s
  let C := C₀ * (L + (2 : ℝ) ^ (2 * s)) + 1
  have hL : 0 < L := by dsimp only [L]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₁ : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀ R hR hR₈ u T hT
    ℓ I B Q q c U p X M J D W hu hψWeak hZero hq hTail
  have hRℓ : R ≤ ℓ := le_max_left _ _
  have hℓ : 0 < ℓ := hR.trans_le hRℓ
  have hDepthℓ : boundaryDistance Ω x₀ ≤ ℓ := le_max_right _ _
  have hBquarter : B ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀, hR₈]
  have hψB (x : Space d) (hx : x ∈ Ω ∩ B) : 0 < ψ x ∧ ψ x ≤ L * ℓ ^ s := by
    obtain ⟨hLow, hUp⟩ := hPowers x ⟨hx.1, hBquarter hx.2⟩
    have hPos := boundaryDistance_pos hΩ hΩc hx.1
    have hDx : boundaryDistance Ω x ≤ 2 * ℓ := by
      have hLipschitz := boundaryDistance_le_add_dist Ω x x₀
      linarith only [hLipschitz, hDepthℓ, hRℓ, mem_ball.mp hx.2]
    refine ⟨(mul_pos hb (Real.rpow_pos_of_pos hPos s)).trans_le hLow, hUp.trans ?_⟩
    dsimp only [L]
    rw [mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hℓ.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hPos.le hDx hs.le) hH.le
  have hΨExt (x : Space d) (hx : x ∈ B \ Ω) : ψ x = 0 :=
    hψZero x ⟨hBquarter hx.1, hx.2⟩
  obtain ⟨hUWeak, hUZero, hUInt, hUTail, hBudget⟩ :=
    homogeneous_barrier_shift_domain_data hd hR hℓ hL hT Ω hΩ (fun _ => K) x₀ u ψ
      hu hψWeak hZero hq hψB hΨExt hTail
  let B₀ := R ^ (-p) * (∫ z in I ×ˢ B, |U z|) + (2 : ℝ) ^ (2 * s) * T
  have hX : 0 ≤ X := by
    dsimp only [X]
    exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hB₀M : C₀ * B₀ ≤ M := by
    calc
      _ ≤ C₀ * ((L + (2 : ℝ) ^ (2 * s)) * (ℓ ^ s * R ^ (-p) * X)) :=
        mul_le_mul_of_nonneg_left hBudget hC₀.le
      _ = (C₀ * (L + (2 : ℝ) ^ (2 * s))) * (ℓ ^ s * R ^ (-p) * X) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  have hTM : T ≤ M := by
    have hℓCancel : ℓ ^ s * ℓ ^ (-s) = 1 := by
      rw [← Real.rpow_add hℓ, add_neg_cancel, Real.rpow_zero]
    have hRCancel : R ^ (-p) * R ^ p = 1 := by
      rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero]
    calc
      T = (ℓ ^ s * ℓ ^ (-s)) * (R ^ (-p) * R ^ p) * T := by
        rw [hℓCancel, hRCancel, one_mul, one_mul]
      _ = (ℓ ^ s * R ^ (-p)) * (ℓ ^ (-s) * R ^ p * T) := by ring
      _ ≤ ℓ ^ s * R ^ (-p) * X := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (integral_nonneg fun _ => abs_nonneg _)) (by positivity)
      _ ≤ M := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hC₁ (by positivity : 0 ≤ ℓ ^ s * R ^ (-p) * X)
  obtain ⟨f, hWeak, hBound, hForcing, hZeroW⟩ := hCutoff Ω hΩ K hK t₀ x₀ R hR U
    ((2 : ℝ) ^ (2 * s) * T) (by positivity) hUWeak hUZero hUInt hUTail
  exact ⟨hTM, f, hWeak, hBound.mono (fun _ hz => hz.trans hB₀M),
    hForcing.mono (fun _ hz => hz.trans (mul_le_mul_of_nonneg_left hB₀M (by positivity))), hZeroW⟩

/-- The parent cutoff budget with an interior center, retained as the
original interface for existing callers. -/
theorem homogeneous_barrier_parent_cutoff_max_budget_exists
    {d : ℕ} (hd : 0 < d) {s lower upper b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hb : 0 < b) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ,
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let ℓ := max R (boundaryDistance Ω x₀)
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + ℓ ^ (-s) * R ^ p * T
        let M := C * (ℓ ^ s * R ^ (-p) * X)
        let J := backwardInterval s t₀ (R / 2)
        let D := Ω ∩ ball x₀ (R / 4)
        let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator U
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        T ≤ M ∧ ∃ f : SpaceTime d → ℝ,
          IsWeakSolution s (fun _ => K) J D W f ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |W z| ≤ M) ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) ∧
          W =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 := by
  obtain ⟨C, hC, hCutoff⟩ :=
    homogeneous_barrier_parent_cutoff_max_budget_at_center_exists
      hd hs hs₁ hds hlower hupper hb hH
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀ R hR hR₈ u T hT
    ℓ I B Q q c U p X M J D W hu hψWeak hZero hq hTail
  exact hCutoff Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀.2 R hR hR₈ u T hT
    hu hψWeak hZero hq hTail

/-- The actual parent-mean shift produces one physical cutoff with uniform
height and forcing. The same real budget also controls the original
ordinary tail at radius `R/4`. -/
theorem homogeneous_barrier_parent_cutoff_budget_at_center_exists
    {d : ℕ} (hd : 0 < d) {s lower upper b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hb : 0 < b) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ,
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 → boundaryDistance Ω x₀ ≤ R →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T
        let M := C * (R ^ (s - p) * X)
        let J := backwardInterval s t₀ (R / 2)
        let D := Ω ∩ ball x₀ (R / 4)
        let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator U
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        T ≤ M ∧ ∃ f : SpaceTime d → ℝ,
          IsWeakSolution s (fun _ => K) J D W f ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |W z| ≤ M) ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) ∧
          W =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 := by
  obtain ⟨C, hC, hCutoff⟩ := homogeneous_barrier_parent_cutoff_max_budget_at_center_exists
    hd hs hs₁ hds hlower hupper hb hH
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀ R hR hR₈ hDepth u T hT
    I B Q q c U p X M J D W hu hψWeak hZero hq hTail
  have hScale : R ^ s * R ^ (-((d : ℝ) + 2 * s)) = R ^ (s - ((d : ℝ) + 2 * s)) := by
    rw [← Real.rpow_add hR, sub_eq_add_neg]
  simpa only [max_eq_left hDepth, hScale] using
    hCutoff Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀ R hR hR₈ u T hT
      hu hψWeak hZero hq hTail

/-- The parent cutoff budget with an interior center, retained as the
original interface for existing callers. -/
theorem homogeneous_barrier_parent_cutoff_budget_exists
    {d : ℕ} (hd : 0 < d) {s lower upper b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hb : 0 < b) (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ,
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 → boundaryDistance Ω x₀ ≤ R →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T
        let M := C * (R ^ (s - p) * X)
        let J := backwardInterval s t₀ (R / 2)
        let D := Ω ∩ ball x₀ (R / 4)
        let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator U
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        T ≤ M ∧ ∃ f : SpaceTime d → ℝ,
          IsWeakSolution s (fun _ => K) J D W f ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |W z| ≤ M) ∧
          (∀ᵐ z ∂volume.restrict (J ×ˢ D), |f z| ≤ R ^ (-(2 * s)) * M) ∧
          W =ᵐ[volume.restrict (J ×ˢ (ball x₀ (R / 2) \ Ω))] 0 := by
  obtain ⟨C, hC, hCutoff⟩ := homogeneous_barrier_parent_cutoff_budget_at_center_exists
    hd hs hs₁ hds hlower hupper hb hH
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀ R hR hR₈ hDepth u T hT
    I B Q q c U p X M J D W hu hψWeak hZero hq hTail
  exact hCutoff Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀.2 R hR hR₈ hDepth u T hT
    hu hψWeak hZero hq hTail

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
