/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletCauchyDensityComparison

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEndpointDiagonal
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryDonorProfile
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBallPairingComparison
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpOffDiagonalPairing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceMeyerPairing

/-! The whole-space profile upper bound for the actual continuous Dirichlet kernel. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- One structural constant bounds any continuous endpoint density of a
measurable elliptic evolution on a bounded open domain by the stable profile. -/
theorem dirichlet_endpoint_rough_upper_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a b : ℝ}, 0 ≤ a → ∀ (hab : a < b), b < 1 →
        ∀ (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
          (L : Kernel d) (hL : IsEllipticKernel s lower upper L),
        let P := dirichlet_evolution_operator hd hs hs₁ D hD hDb hL hlower hupper a b hab.le
        let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ D hD hDb hL hlower hupper
          a b hab.le
        ∀ (k : ContinuousEndpointKernel D P Q) (x y : D),
          k.density (x, y) ≤ C * wholeSpaceHeatKernelProfile s (b - a) x.val y.val := by
  obtain ⟨N, hN, Cρ, hCρ, hShort⟩ := shortJump_offDiagonal_endpoint_pairing_exists
    hd hs hs₁ hlower hupper
  obtain ⟨Cdiag, hCdiag, hDiag⟩ := dirichlet_endpoint_diagonal_bound_bounded_open_exists
    hd hs hs₁ hds hlower hupper
  let q := (d : ℝ) + 2 * s
  let M : ℝ := 4 * (N : ℝ)
  let Cfar := Cρ + upper * (N : ℝ) ^ q
  let Cnear := Cdiag * M ^ q
  let C := Cfar + Cnear
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr
    ((show 0 < (16 : ℕ) by norm_num).trans_le hN)
  have hM : 0 < M := mul_pos (by norm_num) hN0
  have hM1 : 1 ≤ M := by
    have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
    dsimp only [M]
    linarith only [hN']
  have hq : 0 < q := add_pos (Nat.cast_pos.mpr hd) (mul_pos zero_lt_two hs)
  have hCfar : 0 < Cfar := add_pos hCρ
    (mul_pos (hlower.trans_le hupper) (Real.rpow_pos_of_pos hN0 _))
  have hCnear : 0 < Cnear := mul_pos hCdiag (Real.rpow_pos_of_pos hM _)
  refine ⟨C, add_pos hCfar hCnear, ?_⟩
  intro a c _ha hac _hc Ω hΩ hBounded K hK P Q k x y
  let ℓ := c - a
  let L := ℓ ^ (1 / (2 * s))
  let D := dist x.val y.val
  let Ψ := wholeSpaceHeatKernelProfile s ℓ x.val y.val
  have hℓ : 0 < ℓ := sub_pos.mpr hac
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hΨ : Ψ = ℓ / max L D ^ q := by
    simpa only [Ψ, L, D, q, dist_eq_norm] using
      wholeSpaceHeatKernelProfile_eq_div_max hs hℓ x.val y.val
  have hΨ0 : 0 ≤ Ψ := by
    rw [hΨ]
    exact div_nonneg hℓ.le (Real.rpow_nonneg (hL.le.trans (le_max_left _ _)) _)
  by_cases hFar : M * L ≤ D
  · have hLD : L ≤ D := (le_mul_of_one_le_left hL.le hM1).trans hFar
    have hD : 0 < D := hL.trans_le hLD
    have hΨFar : Ψ = ℓ / D ^ q := hΨ.trans (by rw [max_eq_right hLD])
    obtain ⟨hρ, hTruncated⟩ := hShort K hK a c hac x.val y.val hFar
    let ρ := D / (N : ℝ)
    let L₁ := (ℓ / 2) ^ (1 / (2 * s))
    let B := L₁ / 2
    have hB : 0 < B := half_pos (Real.rpow_pos_of_pos (half_pos hℓ) _)
    have hDensity : k.density (x, y) ≤ Cfar * Ψ := by
      apply k.density_le_of_indicator_pairings hΩ x y hB
      intro r hr hrB hx hy f g
      let F := wholeSpaceBallIndicator y.val r
      let G := wholeSpaceBallIndicator x.val r
      let T := wholeSpaceEnergyTriple hd s hs hs₁
      let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
      let Aρ := jumpTruncatedForm hd hs hs₁ hK hlower hupper hρ
      let Vx := (volume : Measure (Space d)).real (ball x.val r)
      let Vy := (volume : Measure (Space d)).real (ball y.val r)
      obtain ⟨hF, hF0, hFSupp, hFM⟩ := wholeSpaceBallIndicator_data y.val r
      obtain ⟨hG, hG0, hGSupp, hGM⟩ := wholeSpaceBallIndicator_data x.val r
      have hFout : ∀ᵐ z ∂volume, z ∉ ball y.val (L₁ / 2) → F z = 0 := by
        filter_upwards [hFSupp] with z hz hzOut
        exact hz fun hw => hzOut (ball_subset_ball hrB hw)
      have hGout : ∀ᵐ z ∂volume, z ∉ ball x.val (L₁ / 2) → G z = 0 := by
        filter_upwards [hGSupp] with z hz hzOut
        exact hz fun hw => hzOut (ball_subset_ball hrB hw)
      have hTrunc : ⟪evolution T Aρ a c hac.le F, G⟫_ℝ ≤ Cρ * (ℓ / D ^ q) * (Vy * Vx) := by
        have h := hTruncated F G hF hG hF0 hG0 hFout hGout
        rw [hFM, hGM] at h
        exact h
      have hCmp : ⟪P f, g⟫_ℝ ≤ ⟪evolution T A a c hac.le F, G⟫_ℝ :=
        dirichlet_ball_indicator_pairing_le_cauchy hd hs hs₁ hac Ω hΩ hBounded
          hK hlower hupper x.val y.val r hr hx hy
      have hMeyer := wholeSpace_meyer_pairing_gain_bound hd hs hs₁ hK hlower hupper
        hρ hac F G hF hG hF0 hG0
      have hρPow : ρ ^ q = D ^ q / (N : ℝ) ^ q := Real.div_rpow hD.le hN0.le q
      have hDq : 0 < D ^ q := Real.rpow_pos_of_pos hD _
      have hNq : 0 < (N : ℝ) ^ q := Real.rpow_pos_of_pos hN0 _
      have hScale :
          ℓ * (upper / ρ ^ q) * Vy * Vx =
            (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) := by
        rw [hρPow]
        field_simp [hDq.ne', hNq.ne']
      have hFull : ⟪evolution T A a c hac.le F, G⟫_ℝ ≤
          ⟪evolution T Aρ a c hac.le F, G⟫_ℝ +
            (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) := by
        have hFmass : (∫ z, F z) = Vy := hFM
        have hGmass : (∫ z, G z) = Vx := hGM
        have h : ⟪evolution T A a c hac.le F, G⟫_ℝ -
            ⟪evolution T Aρ a c hac.le F, G⟫_ℝ ≤
              ℓ * (upper / ρ ^ q) * (∫ z, F z) * (∫ z, G z) := hMeyer
        rw [hFmass, hGmass, hScale] at h
        exact sub_le_iff_le_add'.mp h
      calc
        _ ≤ ⟪evolution T Aρ a c hac.le F, G⟫_ℝ +
            (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) := hCmp.trans hFull
        _ ≤ Cρ * (ℓ / D ^ q) * (Vy * Vx) +
            (upper * (N : ℝ) ^ q) * (ℓ / D ^ q) * (Vy * Vx) :=
          add_le_add hTrunc le_rfl
        _ = _ := by rw [hΨFar]; dsimp only [Cfar, Vy, Vx]; ring
    exact hDensity.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hCnear.le) hΨ0)
  · have hMax : max L D ≤ M * L :=
      max_le (le_mul_of_one_le_left hL.le hM1) (le_of_not_ge hFar)
    have hMul : 0 < M * L := mul_pos hM hL
    have hPower : max L D ^ q ≤ (M * L) ^ q :=
      Real.rpow_le_rpow (hL.le.trans (le_max_left _ _)) hMax hq.le
    have hRatio : ℓ / (M * L) ^ q ≤ Ψ := by
      rw [hΨ]
      exact div_le_div_of_nonneg_left hℓ.le
        (Real.rpow_pos_of_pos (hL.trans_le (le_max_left _ _)) _) hPower
    have hs₂ : 0 < 2 * s := mul_pos zero_lt_two hs
    have hLpow : L ^ (2 * s) = ℓ := by
      dsimp only [L]
      rw [← Real.rpow_mul hℓ.le, div_mul_cancel₀ 1 hs₂.ne', Real.rpow_one]
    have hLq : L ^ q = L ^ d * ℓ := by
      dsimp only [q]
      rw [Real.rpow_add hL, hLpow, Real.rpow_natCast]
    have hMN : 0 < M ^ q := Real.rpow_pos_of_pos hM _
    calc
      _ ≤ Cdiag / L ^ d := hDiag hac Ω hΩ hBounded K hK k x y
      _ = Cnear * (ℓ / (M * L) ^ q) := by
        rw [Real.mul_rpow hM.le hL.le, hLq]
        dsimp only [Cnear]
        field_simp [hMN.ne', hℓ.ne', (pow_pos hL d).ne']
      _ ≤ Cnear * Ψ := mul_le_mul_of_nonneg_left hRatio hCnear.le
      _ ≤ C * Ψ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCfar.le) hΨ0

/-- Every continuous canonical endpoint density satisfies the rough stable
profile with one structural constant, uniformly in the domain and both kernel
regularity exponents. -/
theorem dirichlet_endpoint_rough_upper_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (_hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ {a c b : ℝ}, 0 ≤ a → ∀ (hac : a < c), c < b → b ≤ 1 →
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a c hac.le
      let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
        hK hlower hupper a c hac.le
      ∀ (k : ContinuousEndpointKernel Ω P Q) (x y : Ω),
        k.density (x, y) ≤ C * wholeSpaceHeatKernelProfile s (c - a) x.val y.val := by
  obtain ⟨C, hC, hRough⟩ := dirichlet_endpoint_rough_upper_all_times_exists
    hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro α σ hα hαs hσ hσs a c b ha hac hcb hb Ω Ω' hΩ hBounded hΩ' hSub K hK hKH P Q k x y
  exact hRough hac Ω hΩ.1 hBounded K hK k x y

/-- Every continuous canonical endpoint density satisfies the rough stable
profile uniformly over starting times and both spatial points. -/
theorem dirichlet_endpoint_rough_upper_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a c b : ℝ}, 0 ≤ a → ∀ (hac : a < c), c < b → b ≤ 1 →
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper a c hac.le
      let Q := dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded
        hK hlower hupper a c hac.le
      ∀ (k : ContinuousEndpointKernel Ω P Q) (x y : Ω),
        k.density (x, y) ≤ C * wholeSpaceHeatKernelProfile s (c - a) x.val y.val := by
  obtain ⟨C, hC, hUniform⟩ := dirichlet_endpoint_rough_upper_uniform_exists
    hd hs hs₁ hds hlower hupper
  exact ⟨C, hC, hUniform α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
