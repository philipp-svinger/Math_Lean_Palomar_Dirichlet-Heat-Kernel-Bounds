/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessDecay
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyInitialExcess
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The geometric excess decay gives the same bound at every child radius. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Vary the initial radius within one geometric step of the fixed parent.
This retains both the original weighted mass and the literal modified
tail cutoff at every child radius. -/
theorem morrey_excess_all_radii_on_compact_patch_with_cap_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (Rcap : ℝ) (hRcap : 0 < Rcap) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧ R₀ ≤ Rcap ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R₀
        let D := Ω ∩ ball x₀ R₀
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := (mixedLpNorm q r I D f).toReal
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let β := (d : ℝ) + 2 * s + min (s - k) (-ε)
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R₀ \ Ω))] 0 →
        mixedLpNorm q r I D f < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
          let J := backwardInterval s t₀ ρ
          let E := Ω ∩ ball x₀ ρ
          IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (J ×ˢ E) volume ∧
          modifiedTailTimeNorm ∞ J s σ (ball 0 1) (ρ / 128) x₀ u < ∞ ∧
          morreyExcess s σ Ω t₀ x₀ ρ u ≤ C * ρ ^ β * (M + S.toReal + F) := by
  obtain ⟨C₀, R₁, hC₀, hR₁, hR₁fit, hDecay⟩ := morrey_excess_decay_on_compact_patch_exists
    hd hs hs₁ hds hα hσ hσs hε hεs hlambda hLambda hq hr hgap hΩ hΩc
  obtain ⟨C₁, R₂, hC₁, hR₂, hInit⟩ := morrey_initial_excess_le_of_local_height_exists
    hd hs hs₁ hα (hσs.trans (by linarith)) hΩ hΩc
  let R₀ := min (min R₁ R₂) Rcap
  have hR₀ : 0 < R₀ := lt_min (lt_min hR₁ hR₂) hRcap
  have hR₀R₁ : R₀ ≤ R₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hR₀R₂ : R₀ ≤ R₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hR₀fit : R₀ ≤ 1 / 16 := hR₀R₁.trans hR₁fit
  let θ : ℝ := (128 : ℝ)⁻¹
  have hθ : 0 < θ := by norm_num [θ]
  have hθ₁ : θ < 1 := by norm_num [θ]
  let p := (d : ℝ) + 2 * s
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let β := p + min (s - k) (-ε)
  have hβ : 0 < β := by
    have hk : k < 2 * s := by dsimp only [k]; linarith only [hgap]
    have h : -s < min (s - k) (-ε) := lt_min (by linarith) (by linarith)
    dsimp only [β, p]
    linarith only [h, hs, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d]
  let C₂ := C₁ * (R₀ * θ) ^ (-β)
  let C := C₀ * (C₂ + 1)
  have hC₂ : 0 < C₂ := mul_pos hC₁ (Real.rpow_pos_of_pos (mul_pos hR₀ hθ) _)
  have hC : 0 < C := mul_pos hC₀ (add_pos hC₂ one_pos)
  refine ⟨C, R₀, hC, hR₀, hR₀fit, min_le_right _ _, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ u f M hM I D S F k' β' hu hZero hf hLocal hS
    ρ hρ hρR J E
  have hI (r' : ℝ) (hrr : 0 < r') (hrfit : r' ≤ R₀) :
      backwardInterval s t₀ r' ⊆ I := by
    apply backwardInterval_subset _ le_rfl
    exact sub_le_sub_left (Real.rpow_le_rpow hrr.le hrfit (by positivity)) _
  obtain ⟨hρInt, hρFin, _⟩ := hInit t₀ x₀ hx₀ ρ hρ (hρR.trans hR₀R₂)
    u M hM
    (hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _ (prod_mono_left (hI ρ hρ hρR))))
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_left (hI ρ hρ hρR)) hLocal)
  refine ⟨hρInt, hρFin, ?_⟩
  obtain ⟨m, hm₁, hm₂, _⟩ := exists_geometric_radius_bracket hθ hθ₁ hρ hρR
  let b := θ ^ m
  have hb : 0 < b := pow_pos hθ _
  let P := ρ / b
  have hP : 0 < P := div_pos hρ hb
  have hPR : P ≤ R₀ := (div_le_iff₀ hb).2 (by simpa only [b, mul_comm] using hm₁)
  have hPlo : R₀ * θ ≤ P := by
    apply (le_div_iff₀ hb).2
    have he := (le_div_iff₀ hθ).1 hm₂
    simpa only [b, mul_assoc, mul_comm, mul_left_comm] using he
  have hPρ : b * P = ρ := by dsimp only [P]; rw [mul_div_cancel₀ _ hb.ne']
  let I₁ := backwardInterval s t₀ P
  let D₁ := Ω ∩ ball x₀ P
  let S₁ := tailTimeNorm ∞ I₁ s 1 (0 : Space d) u
  let F₁ := (mixedLpNorm q r I₁ D₁ f).toReal
  have hI₁ : I₁ ⊆ I := hI P hP hPR
  have hBall : ball x₀ P ⊆ ball x₀ R₀ := ball_subset_ball hPR
  have hD₁ : D₁ ⊆ D := inter_subset_inter_right Ω hBall
  have hu₁ := IsWeakSolution.restrict s K I I₁ D D₁ u f hu isOpen_Ioo hI₁
    (hΩ.1.inter isOpen_ball) hD₁
  have hF₁ := frozen_mixed_source_norm_mono q r hI₁ hD₁ hu.2.2.2.2.1
  have hSF : S₁ ≤ S := eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hI₁)
  have hHeight₁ := ae_restrict_of_ae_restrict_of_subset (prod_mono_left hI₁) hLocal
  obtain ⟨_, _, hBase⟩ := hInit t₀ x₀ hx₀ P hP (hPR.trans hR₀R₂) u M hM
    hu₁.2.2.2.1 hHeight₁
  have h := hDecay K hK hHolder t₀ x₀ ht₀ hx₀ P hP (hPR.trans hR₀R₁)
    u f M hM hu₁
    (ae_restrict_of_ae_restrict_of_subset (prod_mono hI₁ (sdiff_subset_sdiff_left hBall)) hZero)
    (hF₁.trans_lt hf) hHeight₁ (hSF.trans_lt hS) m
  change morreyExcess s σ Ω t₀ x₀ (b * P) u ≤ C₀ *
    (b ^ β * morreyExcess s σ Ω t₀ x₀ P u + (b * P) ^ β * (M + S₁.toReal + F₁)) at h
  rw [hPρ] at h
  have hPfit : P ≤ 1 := hPR.trans (hR₀fit.trans (by norm_num))
  have hScale₁ : (max P (boundaryDistance Ω x₀)) ^ (-s) * P ^ p ≤ 1 := by
    have hpow := Real.rpow_le_rpow_of_nonpos hP
      (show P ≤ max P (boundaryDistance Ω x₀) from le_max_left _ _) (neg_nonpos.mpr hs.le)
    have hPower := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hP.le p)
    rw [← Real.rpow_add hP] at hPower
    exact hPower.trans (Real.rpow_le_one hP.le hPfit (by
      dsimp only [p]
      linarith only [hs, show 0 ≤ (d : ℝ) from Nat.cast_nonneg d]))
  have hBase' : morreyExcess s σ Ω t₀ x₀ P u ≤ C₁ * M := hBase.trans
    (by rw [mul_assoc (C₁ * M)]; exact mul_le_of_le_one_right (by positivity) hScale₁)
  have hBpow : b ^ β * P ^ β = ρ ^ β := by rw [← Real.mul_rpow hb.le hP.le, hPρ]
  have hShape : b ^ β ≤ ρ ^ β * (R₀ * θ) ^ (-β) := by
    have he := Real.rpow_le_rpow_of_nonpos (mul_pos hR₀ hθ) hPlo (neg_nonpos.mpr hβ.le)
    calc
      b ^ β = ρ ^ β * P ^ (-β) := by
        rw [← hBpow, mul_assoc, ← Real.rpow_add hP, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hρ.le _)
  have hFirst : b ^ β * morreyExcess s σ Ω t₀ x₀ P u ≤ ρ ^ β * C₂ * M := by
    calc
      _ ≤ b ^ β * (C₁ * M) := mul_le_mul_of_nonneg_left hBase' (by positivity)
      _ ≤ (ρ ^ β * (R₀ * θ) ^ (-β)) * (C₁ * M) :=
        mul_le_mul_of_nonneg_right hShape (by positivity)
      _ = _ := by dsimp only [C₂]; ring
  let B := M + S.toReal + F
  have hMle : M ≤ B := by dsimp only [B]; linarith only [ENNReal.toReal_nonneg (a := S),
    show 0 ≤ F from ENNReal.toReal_nonneg]
  have hData : M + S₁.toReal + F₁ ≤ B :=
    add_le_add (add_le_add le_rfl (ENNReal.toReal_mono hS.ne hSF))
      (ENNReal.toReal_mono hf.ne hF₁)
  refine h.trans ?_
  calc
    _ ≤ C₀ * (ρ ^ β * C₂ * B + ρ ^ β * B) := mul_le_mul_of_nonneg_left (add_le_add
      (hFirst.trans (mul_le_mul_of_nonneg_left hMle (by positivity)))
      (mul_le_mul_of_nonneg_left hData (by positivity))) hC₀.le
    _ = _ := by dsimp only [C]; ring

/-- All-radius excess decay with the original structural radius bound. -/
theorem morrey_excess_all_radii_on_compact_patch_exists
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
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R₀
        let D := Ω ∩ ball x₀ R₀
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := (mixedLpNorm q r I D f).toReal
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let β := (d : ℝ) + 2 * s + min (s - k) (-ε)
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R₀ \ Ω))] 0 →
        mixedLpNorm q r I D f < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
          let J := backwardInterval s t₀ ρ
          let E := Ω ∩ ball x₀ ρ
          IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (J ×ˢ E) volume ∧
          modifiedTailTimeNorm ∞ J s σ (ball 0 1) (ρ / 128) x₀ u < ∞ ∧
          morreyExcess s σ Ω t₀ x₀ ρ u ≤ C * ρ ^ β * (M + S.toReal + F) := by
  obtain ⟨C, R₀, hC, hR₀, hR₀fit, _, h⟩ :=
    morrey_excess_all_radii_on_compact_patch_with_cap_exists hd hs hs₁ hds hα hσ hσs hε hεs
      hlambda hLambda hq hr hgap hΩ hΩc 1 one_pos
  exact ⟨C, R₀, hC, hR₀, hR₀fit, h⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
