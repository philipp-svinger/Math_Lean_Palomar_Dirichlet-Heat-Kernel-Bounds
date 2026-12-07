/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessPreIteration
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExcessIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Geometric decay of the physical Morrey excess with variable coefficients. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Geometric decay of the physical Morrey excess on a fixed compact patch, with the forcing term
scaled at the original parent radius. -/
theorem morrey_excess_decay_with_parent_scale_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R
        let D := Ω ∩ ball x₀ R
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := (mixedLpNorm q r I D f).toReal
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let β := (d : ℝ) + 2 * s + min (s - k) (-ε)
        let γ := (d : ℝ) + 3 * s - k
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 →
        mixedLpNorm q r I D f < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ m : ℕ,
          let a := ((128 : ℝ)⁻¹) ^ m
          let ρ := a * R
          morreyExcess s σ Ω t₀ x₀ ρ u ≤
            C * (a ^ β * morreyExcess s σ Ω t₀ x₀ R u +
              ρ ^ β * R ^ (γ - β) * (M + S.toReal + F)) := by
  let p := (d : ℝ) + 2 * s
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let γ := (d : ℝ) + 3 * s - k
  let β := p + min (s - k) (-ε)
  let a := p - ε / 2
  have hk : k < 2 * s := by dsimp only [k]; linarith only [hgap]
  have hβ : 0 < β := by
    have h : -s < min (s - k) (-ε) := lt_min (by linarith) (by linarith)
    dsimp only [β, p]
    linarith only [h, hs, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d]
  have hβa : β < a := by
    dsimp only [β, a]
    linarith only [min_le_right (s - k) (-ε), hε]
  have hβγ : β ≤ γ := by
    dsimp only [β, p, γ]
    linarith only [min_le_left (s - k) (-ε)]
  obtain ⟨C₀, P₀, hC₀, hP₀, hPre⟩ := morrey_excess_pre_iteration_exists
    hd hs hs₁ hds hα hσ.le hσs (half_pos hε) (by linarith) hlambda hLambda hq hr hgap hΩ hΩc
  let θ : ℝ := 128
  have hθ : 1 < θ := by norm_num [θ]
  have hθinv : 0 < θ⁻¹ := inv_pos.mpr (zero_lt_one.trans hθ)
  obtain ⟨η, C₁, hη, hC₁, hIter⟩ := geometricScaleIteration C₀ a β θ hC₀ hβ hβa hθ
  let R₀ := min P₀ (min (1 / 16 : ℝ) (η ^ σ⁻¹))
  have hR₀ : 0 < R₀ :=
    lt_min hP₀ (lt_min (by norm_num) (Real.rpow_pos_of_pos hη _))
  have hR₀fit : R₀ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  let C := C₁ * max 1 C₀
  have hC : 0 < C := mul_pos hC₁ (zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨C, R₀, hC, hR₀, hR₀fit, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ R hR hRsmall u f M hM I DΩ S F k' β' γ'
    hu hZero hf hLocal hS m b ρ
  let Φ (R : ℝ) := morreyExcess s σ Ω t₀ x₀ R u
  let B := M + S.toReal + F
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let D := C₀ * R ^ (γ - β) * B
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hPreRec : ∀ P : ℝ, 0 < P → P ≤ R → ∀ n : ℕ,
      Φ (θ⁻¹ ^ n * P) ≤
        C₀ * (θ⁻¹ ^ ((n : ℝ) * a) + η) * Φ P + D * P ^ β := by
    intro P hP hPR n
    let J := backwardInterval s t₀ P
    let E := Ω ∩ ball x₀ P
    have hJ : J ⊆ I := by
      apply backwardInterval_subset _ le_rfl
      exact sub_le_sub_left (Real.rpow_le_rpow hP.le hPR (by positivity)) _
    have hBfit : ball x₀ P ⊆ ball x₀ R := ball_subset_ball hPR
    have hE : E ⊆ DΩ := inter_subset_inter_right Ω hBfit
    have huJ := IsWeakSolution.restrict s K I J DΩ E u f hu isOpen_Ioo hJ
      (hΩ.1.inter isOpen_ball) hE
    have hNorm := frozen_mixed_source_norm_mono q r hJ hE hu.2.2.2.2.1
    have hFar : tailTimeNorm ∞ J s 1 (0 : Space d) u ≤ S :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hJ)
    have he := hPre K hK hHolder t₀ x₀ ht₀ hx₀ P hP
      (hPR.trans (hRsmall.trans (min_le_left _ _))) u f M hM huJ
      (ae_restrict_of_ae_restrict_of_subset (prod_mono hJ (sdiff_subset_sdiff_left hBfit)) hZero)
      (hNorm.trans_lt hf)
      (ae_restrict_of_ae_restrict_of_subset (prod_mono_left hJ) hLocal)
      (hFar.trans_lt hS) n
    let H := tailTimeNorm ∞ J s 1 (0 : Space d) u
    let L := (mixedLpNorm q r J E f).toReal
    change Φ (θ⁻¹ ^ n * P) ≤
      C₀ * ((((θ⁻¹ ^ n * P) / P) ^ a + P ^ σ) * Φ P + P ^ γ * (M + H.toReal + L)) at he
    have hRatioPower : (((θ⁻¹) ^ n * P) / P) ^ a = (θ⁻¹) ^ ((n : ℝ) * a) := by
      rw [mul_div_cancel_right₀ _ hP.ne', ← Real.rpow_natCast θ⁻¹ n, ← Real.rpow_mul hθinv.le]
    rw [hRatioPower] at he
    have hηP : P ^ σ ≤ η := by
      have hPfit : P ≤ η ^ σ⁻¹ :=
        (hPR.trans (hRsmall.trans (min_le_right _ _))).trans (min_le_right _ _)
      exact (Real.rpow_le_rpow hP.le hPfit hσ.le).trans_eq
        (Real.rpow_inv_rpow hη.le hσ.ne')
    have hForce : P ^ γ * (M + H.toReal + L) ≤ R ^ (γ - β) * P ^ β * B := by
      have hγβ : 0 ≤ γ - β := sub_nonneg.mpr hβγ
      have hPower : P ^ γ ≤ R ^ (γ - β) * P ^ β := by
        calc
          P ^ γ = P ^ (γ - β) * P ^ β := by
            rw [← Real.rpow_add hP]
            congr 1
            ring
          _ ≤ R ^ (γ - β) * P ^ β :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hP.le hPR hγβ)
              (Real.rpow_nonneg hP.le β)
      have hData : M + H.toReal + L ≤ B := by
        dsimp only [B]
        exact add_le_add (add_le_add le_rfl (ENNReal.toReal_mono hS.ne hFar))
          (ENNReal.toReal_mono hf.ne hNorm)
      exact mul_le_mul hPower hData (by positivity) (by positivity)
    have hPhi : 0 ≤ Φ P := morreyExcess_nonneg s σ Ω t₀ x₀ hP u
    refine he.trans ((mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl hηP) hPhi) hForce) hC₀.le).trans_eq ?_)
    dsimp only [D]
    ring
  have h := hIter D R Φ η hD hR hη.le le_rfl
    (fun P hP => morreyExcess_nonneg s σ Ω t₀ x₀ hP u) hPreRec R hR le_rfl m
  change Φ ρ ≤ C₁ * (Φ R / R ^ β + D) * ρ ^ β at h
  have hPow : ρ ^ β = b ^ β * R ^ β :=
    Real.mul_rpow (pow_nonneg hθinv.le _) hR.le
  have hDivide : (Φ R / R ^ β + D) * ρ ^ β =
      b ^ β * Φ R + C₀ * (ρ ^ β * R ^ (γ - β) * B) := by
    rw [add_mul, hPow]
    dsimp only [D]
    field_simp [(Real.rpow_pos_of_pos hR β).ne']
  change Φ ρ ≤ C * (b ^ β * Φ R + ρ ^ β * R ^ (γ - β) * B)
  rw [mul_assoc, hDivide] at h
  have hPhiR : 0 ≤ Φ R := morreyExcess_nonneg s σ Ω t₀ x₀ hR u
  refine h.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_left (by positivity : 0 ≤ b ^ β * Φ R) (le_max_left 1 C₀))
    (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (by positivity))) hC₁.le).trans_eq ?_)
  dsimp only [C]
  ring

/-- The original compact-patch decay estimate follows from the stronger
parent-scale version because every allowed parent radius is at most one. -/
theorem morrey_excess_decay_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R
        let D := Ω ∩ ball x₀ R
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := (mixedLpNorm q r I D f).toReal
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let β := (d : ℝ) + 2 * s + min (s - k) (-ε)
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 →
        mixedLpNorm q r I D f < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ m : ℕ,
          let a := ((128 : ℝ)⁻¹) ^ m
          let ρ := a * R
          morreyExcess s σ Ω t₀ x₀ ρ u ≤
            C * (a ^ β * morreyExcess s σ Ω t₀ x₀ R u + ρ ^ β * (M + S.toReal + F)) := by
  obtain ⟨C, R₀, hC, hR₀, hR₀fit, hDecay⟩ :=
    morrey_excess_decay_with_parent_scale_on_compact_patch_exists
      hd hs hs₁ hds hα hσ hσs hε hεs hlambda hLambda hq hr hgap hΩ hΩc
  let p := (d : ℝ) + 2 * s
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let γ := (d : ℝ) + 3 * s - k
  let β := p + min (s - k) (-ε)
  have hβγ : β ≤ γ := by
    dsimp only [β, p, γ]
    linarith only [min_le_left (s - k) (-ε)]
  refine ⟨C, R₀, hC, hR₀, hR₀fit, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ R hR hRsmall u f M hM I D S F k' β'
    hu hZero hf hLocal hS m a ρ
  have hStrong := hDecay K hK hHolder t₀ x₀ ht₀ hx₀ R hR hRsmall
    u f M hM hu hZero hf hLocal hS m
  have hRone : R ≤ 1 := hRsmall.trans (hR₀fit.trans (by norm_num))
  have hRscale : R ^ (γ - β) ≤ 1 :=
    Real.rpow_le_one hR.le hRone (sub_nonneg.mpr hβγ)
  have hSource :
      ρ ^ β * R ^ (γ - β) * (M + S.toReal + F) ≤ ρ ^ β * (M + S.toReal + F) := by
    calc
      ρ ^ β * R ^ (γ - β) * (M + S.toReal + F) ≤
          (ρ ^ β * 1) * (M + S.toReal + F) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRscale (by positivity)) (by positivity)
      _ = ρ ^ β * (M + S.toReal + F) := by ring
  exact hStrong.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hSource) hC.le)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
