/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierParentCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalPowerOrdinaryTail

/-! The remaining exterior tail at a radius comparable to the parent. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual child-mean shift has a controlled ordinary tail at each of the
comparable outer radii. The height of the parent shift comes from its genuine
physical cutoff and the mean difference costs the same parent budget. -/
theorem homogeneous_quotient_outer_tail_at_center_exists
    {d : ℕ} (hd : 0 < d) {s lower upper b H C : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hb : 0 < b) (hH : 0 < H) (hC : 0 < C) :
    ∃ P : ℝ, 0 < P ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ, Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I (r : ℝ) := backwardInterval s t₀ r
        let B := ball x₀ R
        let Q := I R ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let m (r : ℝ) := cylinderAverage s Ω t₀ x₀ r q
        let U (r : ℝ) (z : SpaceTime d) := u z - m r * ψ z.2
        let p := (d : ℝ) + 2 * s
        let ℓ := max R (boundaryDistance Ω x₀)
        let X := (∫ z in Q, |q z - m R|) + ℓ ^ (-s) * R ^ p * T
        IsWeakSolution s (fun _ => K) (I R) (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) (I R) (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I R ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict (I R), tail s (R / 4) x₀ (U R) t ≤ ENNReal.ofReal T) →
        (∀ r : ℝ, 0 < r → r ≤ R / 16 → |m r - m R| ≤ C * R ^ (-p) * X) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → ∀ a : ℝ, 0 < a → a ≤ R / 4 →
          ∀ᵐ t ∂volume.restrict (I ρ),
            tail s a x₀ (U ρ) t ≤ ENNReal.ofReal (P * ℓ ^ s * R ^ (-p) * X) := by
  obtain ⟨C₀, hC₀, hCutoff⟩ :=
    homogeneous_barrier_parent_cutoff_max_budget_at_center_exists
    hd hs hs₁ hds hlower hupper hb hH
  obtain ⟨C₁, hC₁, hHeight⟩ := tail_le_of_local_height_and_outer_tail_exists hd hs
  obtain ⟨C₂, hC₂, hBarrier⟩ := tail_le_of_holder_barrier_value_exists hd hs
  let P := C₁ * C₀ + C * C₂ * H
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨P, hP, ?_⟩
  intro Ω hΩ hΩc K hK ψ hψ hHold hPowers hψZero t₀ x₀ hx₀ R hR hR8 u T hT
    I B Q q m U p ℓ X hu hψWeak huZero hq hTail hMean ρ hρ hρR a ha haR
  let M := C₀ * (ℓ ^ s * R ^ (-p) * X)
  let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator (U R)
  have hℓ : 0 < ℓ := hR.trans_le (le_max_left _ _)
  have hX : 0 ≤ X := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨hTM, f, _, hW, _, _⟩ :=
    hCutoff Ω hΩ hΩc K hK ψ hPowers hψZero t₀ x₀ hx₀ R hR hR8 u T hT
      hu hψWeak huZero hq hTail
  have hρHalf : ρ ≤ R / 2 := hρR.trans (by linarith only [hR])
  have hIHalf : I ρ ⊆ I (R / 2) := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hρ hρHalf) _) le_rfl
  have hIR : I ρ ⊆ I R := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hρ (hρR.trans (by linarith only [hR]))) _) le_rfl
  have hLocal : ∀ᵐ t ∂volume.restrict (I ρ),
      ∀ᵐ x ∂volume.restrict (ball x₀ (R / 4)), |U R (t, x)| ≤ M := by
    apply ae_slices_of_ae_spacetime_restrict (p := fun z => |U R z| ≤ M)
    have hSub : I ρ ×ˢ ball x₀ (R / 4) ⊆ I (R / 2) ×ˢ (univ : Set (Space d)) :=
      prod_mono hIHalf (subset_univ _)
    filter_upwards [ae_mono (Measure.restrict_mono hSub le_rfl) hW,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z hz hzMem
    have hIn : z ∈ (univ : Set ℝ) ×ˢ ball x₀ (R / 2) :=
      ⟨mem_univ _, ball_subset_ball (by linarith only [hR]) hzMem.2⟩
    change |W z| ≤ M at hz
    dsimp only [W] at hz
    rwa [indicator_of_mem hIn] at hz
  have hψ0Bound : |ψ x₀| ≤ H * ℓ ^ s := by
    by_cases hxΩ : x₀ ∈ Ω
    · have hψ0 := hPowers x₀ ⟨hxΩ, ball_subset_ball (by norm_num) hx₀⟩
      have hψ0Pos : 0 ≤ ψ x₀ :=
        (mul_nonneg hb.le (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)).trans hψ0.1
      rw [abs_of_nonneg hψ0Pos]
      exact hψ0.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (boundaryDistance_nonneg _ _) (le_max_right _ _) hs.le) hH.le)
    · have hψ0Zero : ψ x₀ = 0 :=
        hψZero x₀ ⟨ball_subset_ball (by norm_num) hx₀, hxΩ⟩
      rw [hψ0Zero, abs_zero]
      positivity
  have haℓ : a ≤ ℓ := haR.trans ((by linarith only [hR] : R / 4 ≤ R).trans (le_max_left _ _))
  have hOuter := ae_mono (Measure.restrict_mono hIR le_rfl) hTail
  filter_upwards [hLocal, hOuter] with t ht htTail
  have hU := hHeight (U R) x₀ t a (R / 4) M ha (by positivity) haR hM ht
    (htTail.trans (ENNReal.ofReal_le_ofReal hTM))
  have hB := hBarrier ψ H hH.le hHold x₀ ℓ a ha haℓ hψ0Bound t
  have hShift := tail_sub_stationary_le_of_real_bounds s a t x₀ (U R) ψ hψ.measurable
    (m ρ - m R) (C₁ * M) (C₂ * H * ℓ ^ s) (C * R ^ (-p) * X)
    (mul_nonneg hC₁.le hM) (by positivity) hU hB (hMean ρ hρ hρR)
  have he : (fun z => U R z - (m ρ - m R) * ψ z.2) = U ρ := by
    funext z; dsimp only [U]; ring
  rw [he] at hShift
  exact hShift.trans_eq (congrArg ENNReal.ofReal (by dsimp only [M, P]; ring))

/-- The original interior-center interface for the comparable outer tail. -/
theorem homogeneous_quotient_outer_tail_exists
    {d : ℕ} (hd : 0 < d) {s lower upper b H C : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hb : 0 < b) (hH : 0 < H) (hC : 0 < C) :
    ∃ P : ℝ, 0 < P ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ, Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let I (r : ℝ) := backwardInterval s t₀ r
        let B := ball x₀ R
        let Q := I R ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let m (r : ℝ) := cylinderAverage s Ω t₀ x₀ r q
        let U (r : ℝ) (z : SpaceTime d) := u z - m r * ψ z.2
        let p := (d : ℝ) + 2 * s
        let ℓ := max R (boundaryDistance Ω x₀)
        let X := (∫ z in Q, |q z - m R|) + ℓ ^ (-s) * R ^ p * T
        IsWeakSolution s (fun _ => K) (I R) (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) (I R) (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I R ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict (I R), tail s (R / 4) x₀ (U R) t ≤ ENNReal.ofReal T) →
        (∀ r : ℝ, 0 < r → r ≤ R / 16 → |m r - m R| ≤ C * R ^ (-p) * X) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → ∀ a : ℝ, 0 < a → a ≤ R / 4 →
          ∀ᵐ t ∂volume.restrict (I ρ),
            tail s a x₀ (U ρ) t ≤ ENNReal.ofReal (P * ℓ ^ s * R ^ (-p) * X) := by
  obtain ⟨P, hP, hGeneral⟩ := homogeneous_quotient_outer_tail_at_center_exists
    hd hs hs₁ hds hlower hupper hb hH hC
  refine ⟨P, hP, ?_⟩
  intro Ω hΩ hΩc K hK ψ hψ hHold hPowers hψZero t₀ x₀ hx₀ R hR hR8 u T hT
    I B Q q m U p ℓ X hu hψWeak huZero hq hTail hMean ρ hρ hρR a ha haR
  exact hGeneral Ω hΩ hΩc K hK ψ hψ hHold hPowers hψZero t₀ x₀ hx₀.2 R hR hR8 u T hT
    hu hψWeak huZero hq hTail hMean ρ hρ hρR a ha haR

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
