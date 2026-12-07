/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpTerminalDavies
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEvolutionL1
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.L2LocalizedDuality
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpMidpointPairing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpSharpExponent

/-! Off-diagonal testing through the actual short-jump midpoint evolutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set Metric MeasureTheory Filter Variational
open scoped ENNReal InnerProductSpace

/-- Dualizing the signed terminal Davies estimate gives the local L² mass
of the forward short-jump evolution on any measurable target outside the
separation ball. -/
theorem wholeSpace_jumpTruncated_local_L2_davies_dual_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (ρ : ℝ) (hρ : 0 < ρ) (a b : ℝ) (hab : a < b),
        let δ := b - a
        let L := δ ^ (1 / (2 * s))
        let κ := shortJumpDaviesKappa ρ s δ
        L ≤ ρ / 2 →
        ∀ (y : Space d) (σ : ℝ), 0 ≤ σ →
        ∀ (E : Set (Space d)), MeasurableSet E → ball y σ ⊆ Eᶜ →
        ∀ (f : Lp ℝ 2 (volume : Measure (Space d))),
          Integrable (f : Space d → ℝ) volume →
          0 ≤ᵐ[volume] (f : Space d → ℝ) →
          (∀ᵐ x ∂volume, x ∉ ball y (L / 2) → f x = 0) →
          let T := wholeSpaceEnergyTriple hd s hs hs₁
          let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
          Real.sqrt (∫ x in E, (evolution T A a b hab.le f x) ^ 2) ≤
            C * (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ))) *
              Real.exp (2 * κ * ρ - κ * σ) * ∫ x, f x := by
  obtain ⟨C, hC, hTerminal⟩ :=
    wholeSpace_jumpTruncated_terminal_davies_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro K hK ρ hρ a b hab δ L κ hLρ y σ hσ E hE hSep f hf hf0 hSupp T A
  let Q := jumpTruncatedForm hd hs hs₁ (IsEllipticKernel.reverse hK a b) hlower hupper hρ
  let M := C * (ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ))) * Real.exp (2 * κ * ρ - κ * σ)
  have hL : 0 < L := Real.rpow_pos_of_pos (sub_pos.mpr hab) _
  have hM : 0 ≤ M := mul_nonneg
    (mul_nonneg hC.le (mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hL.le _)))
    (Real.exp_pos _).le
  have hdual := localized_l2_bound_of_adjoint_order
    (evolution T A a b hab.le) (evolution T Q a b hab.le)
    (fun v w => wholeSpace_jumpTruncated_evolution_reflected_adjoint hd hs hs₁ hK
      hlower hupper hρ hab v w)
    (Lp.memLp f) hf hf0 (ball y (L / 2)) E measurableSet_ball hE hSupp hM
  have hBound := hdual (by
    intro g hg
    have hgSep : ∀ᵐ z ∂volume, z ∈ ball y σ → g z = 0 := by
      apply (ae_restrict_iff' measurableSet_ball).mp
      exact ae_restrict_of_ae_restrict_of_subset hSep hg
    have h := hTerminal (reverseKernel a b K) (IsEllipticKernel.reverse hK a b)
      ρ hρ a b hab g y σ hσ hgSep hLρ
    filter_upwards [h] with x hx
    simpa only [M, L, κ, δ, mul_assoc] using hx)
  rw [Lp.toLp_coeFn] at hBound
  exact hBound

/-- At far separated centers, the pairing of the literal finite-range
evolution between nonnegative endpoint data has the sharp stable-kernel
power. The two regions of the midpoint use opposite weighted factors. -/
theorem shortJump_offDiagonal_endpoint_pairing_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ N : ℕ, 16 ≤ N ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
        (a b : ℝ) (hab : a < b) (x y : Space d),
        let ℓ := b - a
        let D := dist x y
        let L := (ℓ / 2) ^ (1 / (2 * s))
        4 * (N : ℝ) * ℓ ^ (1 / (2 * s)) ≤ D →
        ∃ hρ : 0 < D / (N : ℝ),
          ∀ (f g : Lp ℝ 2 (volume : Measure (Space d))),
            Integrable (f : Space d → ℝ) volume →
            Integrable (g : Space d → ℝ) volume →
            0 ≤ᵐ[volume] (f : Space d → ℝ) →
            0 ≤ᵐ[volume] (g : Space d → ℝ) →
            (∀ᵐ z ∂volume, z ∉ ball y (L / 2) → f z = 0) →
            (∀ᵐ z ∂volume, z ∉ ball x (L / 2) → g z = 0) →
            let T := wholeSpaceEnergyTriple hd s hs hs₁
            let A := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
            ⟪evolution T A a b hab.le f, g⟫_ℝ ≤
              C * (ℓ / D ^ ((d : ℝ) + 2 * s)) * ((∫ z, f z) * (∫ z, g z)) := by
  obtain ⟨N, hN, _, hCN, hExp⟩ := shortJumpSharpExponent_parameters hd hs
  obtain ⟨C₀, hC₀, hDual⟩ :=
    wholeSpace_jumpTruncated_local_L2_davies_dual_exists hd hs hs₁ hlower hupper
  let CN : ℝ := (N : ℝ) ^ ((d : ℝ) + 2 * s) / 2
  let C := 2 * C₀ ^ 2 * CN
  have hC : 0 < C := mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hC₀)) hCN
  refine ⟨N, hN, C, hC, ?_⟩
  intro K hK a b hab x y ℓ D L hD
  let ρ := D / (N : ℝ)
  let σ := D / 8
  let δ := ℓ / 2
  let κ := shortJumpDaviesKappa ρ s δ
  let m := (a + b) / 2
  let E := ball x (D / 2)
  have hℓ : 0 < ℓ := sub_pos.mpr hab
  obtain ⟨hρ, hδ, hσ, hLρ, _, hSharp⟩ := hExp ℓ D hℓ hD
  have hD0 : 0 < D := by
    have : 0 < (N : ℝ) := Nat.cast_pos.mpr ((by norm_num : 0 < 16).trans_le hN)
    exact (mul_pos (mul_pos (by norm_num) this)
      (Real.rpow_pos_of_pos hℓ _)).trans_le hD
  have ham : a < m := by dsimp only [m]; linarith only [hab]
  have hmb : m < b := by dsimp only [m]; linarith only [hab]
  have hSpan₁ : m - a = δ := by dsimp only [m, δ, ℓ]; ring
  have hSpan₂ : b - m = δ := by dsimp only [m, δ, ℓ]; ring
  have hδL : 0 < L := Real.rpow_pos_of_pos hδ _
  have hE : MeasurableSet E := measurableSet_ball
  obtain ⟨hFar₁, hFar₂⟩ := shortJump_midpoint_partition x y (D := D) rfl hD0
  refine ⟨hρ, ?_⟩
  intro f g hf hg hf0 hg0 hfSupp hgSupp T A
  let K' := reverseKernel m b K
  let hK' := IsEllipticKernel.reverse hK m b
  let B := jumpTruncatedForm hd hs hs₁ hK' hlower hupper hρ
  let p := evolution T A a m ham.le f
  let q := evolution T B m b hmb.le g
  let S := ρ ^ ((d : ℝ) / 2) * L ^ (-(d : ℝ))
  let F := C₀ * S * Real.exp (2 * κ * ρ - κ * σ)
  let G := C₀ * S * Real.exp (2 * κ * ρ)
  have hS : 0 ≤ S := mul_nonneg (Real.rpow_nonneg hρ.le _) (Real.rpow_nonneg hδL.le _)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg hC₀.le hS) (Real.exp_pos _).le
  have hG : 0 ≤ G := mul_nonneg (mul_nonneg hC₀.le hS) (Real.exp_pos _).le
  have hM : 0 ≤ ∫ z, f z := integral_nonneg_of_ae hf0
  have hZ : 0 ≤ ∫ z, g z := integral_nonneg_of_ae hg0
  have hFits₁ : (m - a) ^ (1 / (2 * s)) ≤ ρ / 2 := by rw [hSpan₁]; exact hLρ
  have hFits₂ : (b - m) ^ (1 / (2 * s)) ≤ ρ / 2 := by rw [hSpan₂]; exact hLρ
  have hfSupp' :
      ∀ᵐ z ∂volume, z ∉ ball y ((m - a) ^ (1 / (2 * s)) / 2) → f z = 0 := by
    rw [hSpan₁]
    exact hfSupp
  have hgSupp' :
      ∀ᵐ z ∂volume, z ∉ ball x ((b - m) ^ (1 / (2 * s)) / 2) → g z = 0 := by
    rw [hSpan₂]
    exact hgSupp
  have hpFar : Real.sqrt (∫ z in E, p z ^ 2) ≤ F * ∫ z, f z := by
    have h := hDual K hK ρ hρ a m ham hFits₁ y σ hσ.le E hE hFar₁ f hf hf0 hfSupp'
    simpa only [hSpan₁, p, F, S, κ, L] using h
  have hqFar : Real.sqrt (∫ z in Eᶜ, q z ^ 2) ≤ F * ∫ z, g z := by
    have hSep : ball x σ ⊆ (Eᶜ)ᶜ := by simpa only [compl_compl] using hFar₂
    have h := hDual K' hK' ρ hρ m b hmb hFits₂ x σ hσ.le Eᶜ hE.compl hSep
      g hg hg0 hgSupp'
    simpa only [hSpan₂, q, F, S, κ, L] using h
  have hpAny : Real.sqrt (∫ z in Eᶜ, p z ^ 2) ≤ G * ∫ z, f z := by
    have hSep : ball y 0 ⊆ (Eᶜ)ᶜ := by rw [Metric.ball_zero]; exact empty_subset _
    have h := hDual K hK ρ hρ a m ham hFits₁ y 0 le_rfl Eᶜ hE.compl hSep f hf hf0 hfSupp'
    simpa only [hSpan₁, p, G, S, κ, L, mul_zero, sub_zero] using h
  have hqAny : Real.sqrt (∫ z in E, q z ^ 2) ≤ G * ∫ z, g z := by
    have hSep : ball x 0 ⊆ Eᶜ := by rw [Metric.ball_zero]; exact empty_subset _
    have h := hDual K' hK' ρ hρ m b hmb hFits₂ x 0 le_rfl E hE hSep g hg hg0 hgSupp'
    simpa only [hSpan₂, q, G, S, κ, L, mul_zero, sub_zero] using h
  have hPair := real_L2_inner_le_of_two_local_bounds E hE p q hF hG hM hZ
    hpFar hqAny hpAny hqFar
  have hDirect : ⟪evolution T A a b hab.le f, g⟫_ℝ = ⟪p, q⟫_ℝ := by
    rw [← evolution_compose T A a m b ham.le hmb.le f]
    exact wholeSpace_jumpTruncated_evolution_reflected_adjoint hd hs hs₁ hK
      hlower hupper hρ hmb p g
  have hSq : S ^ (2 : ℕ) = δ ^ (-((d : ℝ) / (2 * s))) *
      shortJumpDaviesRatio ρ s δ ^ ((d : ℝ) / (2 * s)) :=
    shortJump_terminal_scale_sq (d := d) hs hδ hρ
  have hCost :
      2 * (F * G) ≤ C * (ℓ / D ^ ((d : ℝ) + 2 * s)) := by
    calc
      _ = (2 * C₀ ^ 2) * (S ^ 2 * Real.exp (4 * κ * ρ - κ * σ)) := by
        dsimp only [F, G]
        have hEx : Real.exp (2 * κ * ρ - κ * σ) * Real.exp (2 * κ * ρ) =
            Real.exp (4 * κ * ρ - κ * σ) := by rw [← Real.exp_add]; congr 1; ring
        calc
          _ = (2 * C₀ ^ 2) * (S ^ 2 *
              (Real.exp (2 * κ * ρ - κ * σ) * Real.exp (2 * κ * ρ))) := by ring
          _ = _ := by rw [hEx]
      _ ≤ (2 * C₀ ^ 2) * (CN * ℓ / D ^ ((d : ℝ) + 2 * s)) := by
        rw [hSq]
        exact mul_le_mul_of_nonneg_left hSharp (mul_nonneg zero_le_two (sq_nonneg _))
      _ = _ := by dsimp only [C]; ring
  rw [hDirect]
  exact hPair.trans (mul_le_mul_of_nonneg_right hCost (mul_nonneg hM hZ))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
