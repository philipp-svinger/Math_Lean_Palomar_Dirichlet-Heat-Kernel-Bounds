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

/-! All-radius weighted Morrey decay with the scale of the actual parent. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The bounded-forcing specialization of the subcritical Morrey estimate
keeps the exact forcing factor of the actual parent, uniformly for all
sufficiently small parent radii in a fixed physical boundary patch. -/
theorem morrey_excess_all_radii_with_parent_scale_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R
        let D := Ω ∩ ball x₀ R
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := mixedLpNorm ∞ ∞ I D f
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R \ Ω))] 0 →
        F < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ r : ℝ, 0 < r → r ≤ R →
          let J := backwardInterval s t₀ r
          let E := Ω ∩ ball x₀ r
          IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (J ×ˢ E) volume ∧
          modifiedTailTimeNorm ∞ J s σ (ball 0 1) (r / 128) x₀ u < ∞ ∧
          morreyExcess s σ Ω t₀ x₀ r u ≤ C * r ^ ((d : ℝ) + 2 * s - ε) *
            R ^ (-(s - ε)) * (M + S.toReal + R ^ (2 * s) * F.toReal) := by
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simp only [invExponent_top, mul_zero, add_zero]
    exact mul_pos zero_lt_two hs
  obtain ⟨C₀, R₁, hC₀, hR₁, hR₁fit, hDecay⟩ :=
    morrey_excess_decay_with_parent_scale_on_compact_patch_exists
      hd hs hs₁ hds hα hσ hσs hε hεs hlower hupper (by simp) (by simp) hGap hΩ hΩc
  obtain ⟨C₁, R₂, hC₁, hR₂, hInit⟩ := morrey_initial_excess_le_of_local_height_exists (σ := σ)
    hd hs hs₁ hα (by linarith only [hσs, hs]) hΩ hΩc
  let R₀ := min R₁ R₂
  let θ : ℝ := (128 : ℝ)⁻¹
  let p := (d : ℝ) + 2 * s
  let γ := s - ε
  let β := p - ε
  let C₂ := C₁ * θ ^ (-γ)
  let C := C₀ * (C₂ + 1)
  have hγ : 0 < γ := sub_pos.mpr hεs
  have hβ : 0 < β := by dsimp only [β, p]; linarith only [hεs, hs, Nat.cast_nonneg (α := ℝ) d]
  have hθ : 0 < θ := by norm_num [θ]
  have hθ₁ : θ < 1 := by norm_num [θ]
  have hC₂ : 0 < C₂ := mul_pos hC₁ (Real.rpow_pos_of_pos hθ _)
  have hC : 0 < C := mul_pos hC₀ (add_pos hC₂ one_pos)
  refine ⟨C, R₀, hC, lt_min hR₁ hR₂, (min_le_left _ _).trans hR₁fit, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ R hR hRR u f M hM I D S F hu hZero hf hLocal hS r hr hrR J E
  have hR₀₁ : R ≤ R₁ := hRR.trans (min_le_left _ _)
  have hR₀₂ : R ≤ R₂ := hRR.trans (min_le_right _ _)
  have hR1 : R ≤ 1 := (hR₀₁.trans hR₁fit).trans (by norm_num)
  have hI (r' : ℝ) (hr' : 0 < r') (hr'R : r' ≤ R) :
      backwardInterval s t₀ r' ⊆ I :=
    backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow hr'.le hr'R (mul_pos zero_lt_two hs).le) _) le_rfl
  obtain ⟨hInt, hFin, _⟩ := hInit t₀ x₀ hx₀ r hr (hrR.trans hR₀₂) u M hM
    (hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _ (prod_mono_left (hI r hr hrR))))
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_left (hI r hr hrR)) hLocal)
  refine ⟨hInt, hFin, ?_⟩
  obtain ⟨m, hm₁, hm₂, _⟩ := exists_geometric_radius_bracket hθ hθ₁ hr hrR
  let b := θ ^ m
  have hb : 0 < b := pow_pos hθ _
  let P := r / b
  have hP : 0 < P := div_pos hr hb
  have hPR : P ≤ R := (div_le_iff₀ hb).mpr (by simpa only [b, mul_comm] using hm₁)
  have hPlo : R * θ ≤ P := by
    apply (le_div_iff₀ hb).mpr
    have he := (le_div_iff₀ hθ).mp hm₂
    simpa only [b, mul_assoc, mul_comm, mul_left_comm] using he
  have hPr : b * P = r := by dsimp only [P]; rw [mul_div_cancel₀ _ hb.ne']
  let I₁ := backwardInterval s t₀ P
  let D₁ := Ω ∩ ball x₀ P
  let S₁ := tailTimeNorm ∞ I₁ s 1 (0 : Space d) u
  let F₁ := mixedLpNorm ∞ ∞ I₁ D₁ f
  have hI₁ : I₁ ⊆ I := hI P hP hPR
  have hBall : ball x₀ P ⊆ ball x₀ R := ball_subset_ball hPR
  have hD₁ : D₁ ⊆ D := inter_subset_inter_right Ω hBall
  have hu₁ := IsWeakSolution.restrict s K I I₁ D D₁ u f hu isOpen_Ioo hI₁
    (hΩ.1.inter isOpen_ball) hD₁
  have hF₁ : F₁ ≤ F := frozen_mixed_source_norm_mono ∞ ∞ hI₁ hD₁ hu.2.2.2.2.1
  have hS₁ : S₁ ≤ S := eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hI₁)
  have hHeight := ae_restrict_of_ae_restrict_of_subset (prod_mono_left hI₁) hLocal
  obtain ⟨_, _, hBase⟩ := hInit t₀ x₀ hx₀ P hP (hPR.trans hR₀₂) u M hM
    hu₁.2.2.2.1 hHeight
  have hSource0 : (d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞ = 0 := by
    simp only [invExponent_top, mul_zero, add_zero]
  have hβEq : (d : ℝ) + 2 * s +
      min (s - ((d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞)) (-ε) = β := by
    rw [hSource0, sub_zero, min_eq_right (by linarith only [hs, hε])]
    dsimp only [β]
    ring
  have hγEq : (d : ℝ) + 3 * s - ((d : ℝ) * invExponent ∞ + 2 * s * invExponent ∞) - β =
      s + ε := by
    rw [hSource0, sub_zero]
    dsimp only [β, p]
    ring
  have h := hDecay K hK hHolder t₀ x₀ ht₀ hx₀ P hP (hPR.trans hR₀₁) u f M hM hu₁
    (ae_restrict_of_ae_restrict_of_subset (prod_mono hI₁ (sdiff_subset_sdiff_left hBall)) hZero)
    (hF₁.trans_lt hf) hHeight (hS₁.trans_lt hS) m
  have hDecay' : morreyExcess s σ Ω t₀ x₀ r u ≤ C₀ *
      (b ^ β * morreyExcess s σ Ω t₀ x₀ P u +
        r ^ β * P ^ (s + ε) * (M + S₁.toReal + F₁.toReal)) := by
    change morreyExcess s σ Ω t₀ x₀ (b * P) u ≤ _ at h
    rw [hPr] at h
    simpa only [hβEq, hγEq, b, θ, S₁, F₁] using h
  have hΦ₀ : morreyExcess s σ Ω t₀ x₀ P u ≤ C₁ * M * P ^ (p - s) := by
    have hFactor : (max P (boundaryDistance Ω x₀)) ^ (-s) * P ^ p ≤ P ^ (p - s) := by
      calc
        _ ≤ P ^ (-s) * P ^ p :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hP (le_max_left _ _) (neg_nonpos.mpr hs.le))
            (Real.rpow_nonneg hP.le _)
        _ = _ := by rw [← Real.rpow_add hP]; congr 1; ring
    exact hBase.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hFactor (mul_nonneg hC₁.le hM))
  have hbPr : b ^ β * P ^ β = r ^ β := by rw [← Real.mul_rpow hb.le hP.le, hPr]
  have hIdentity : b ^ β * P ^ (p - s) = r ^ β * P ^ (-γ) := by
    have hExp : β + -γ = p - s := by dsimp only [γ, β]; ring
    rw [← hbPr, mul_assoc, ← Real.rpow_add hP, hExp]
  have hFirst : b ^ β * morreyExcess s σ Ω t₀ x₀ P u ≤ C₂ * r ^ β * R ^ (-γ) * M := by
    calc
      _ ≤ b ^ β * (C₁ * M * P ^ (p - s)) :=
        mul_le_mul_of_nonneg_left hΦ₀ (Real.rpow_nonneg hb.le _)
      _ = C₁ * M * (r ^ β * P ^ (-γ)) := by
        rw [← hIdentity]
        ring
      _ ≤ C₁ * M * (r ^ β * (R * θ) ^ (-γ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (mul_pos hR hθ) hPlo (neg_nonpos.mpr hγ.le))
            (Real.rpow_nonneg hr.le _)) (mul_nonneg hC₁.le hM)
      _ = _ := by rw [Real.mul_rpow hR.le hθ.le]; dsimp only [C₂]; ring
  let X := M + S.toReal + R ^ (2 * s) * F.toReal
  have hX₀ : 0 ≤ X := add_nonneg (add_nonneg hM ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
  have hMX : M ≤ X :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg))
  have hSecond : r ^ β * P ^ (s + ε) * (M + S₁.toReal + F₁.toReal) ≤
      r ^ β * R ^ (-γ) * X := by
    have hData : M + S₁.toReal + F₁.toReal ≤ M + S.toReal + F.toReal :=
      add_le_add (add_le_add le_rfl (ENNReal.toReal_mono hS.ne hS₁))
        (ENNReal.toReal_mono hf.ne hF₁)
    have hData₀ : 0 ≤ M + S.toReal + F.toReal :=
      add_nonneg (add_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
    have hScale : R ^ (s + ε) = R ^ (-γ) * R ^ (2 * s) := by
      rw [← Real.rpow_add hR]
      congr 1
      dsimp only [γ]
      ring
    have hClose : R ^ (2 * s) * (M + S.toReal + F.toReal) ≤ X := by
      have hRpow : R ^ (2 * s) ≤ 1 := Real.rpow_le_one hR.le hR1 (mul_pos zero_lt_two hs).le
      dsimp only [X]
      rw [mul_add]
      exact add_le_add
        (mul_le_of_le_one_left (add_nonneg hM ENNReal.toReal_nonneg) hRpow) le_rfl
    calc
      _ ≤ (r ^ β * P ^ (s + ε)) * (M + S.toReal + F.toReal) :=
        mul_le_mul_of_nonneg_left hData
          (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hP.le _))
      _ ≤ (r ^ β * R ^ (s + ε)) * (M + S.toReal + F.toReal) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hP.le hPR (add_pos hs hε).le)
            (Real.rpow_nonneg hr.le _)) hData₀
      _ = (r ^ β * R ^ (-γ)) * (R ^ (2 * s) * (M + S.toReal + F.toReal)) := by
        rw [hScale]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hClose
        (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg hR.le _))
  calc
    _ ≤ C₀ * (b ^ β * morreyExcess s σ Ω t₀ x₀ P u +
        r ^ β * P ^ (s + ε) * (M + S₁.toReal + F₁.toReal)) := hDecay'
    _ ≤ C₀ * (C₂ * r ^ β * R ^ (-γ) * X + r ^ β * R ^ (-γ) * X) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (hFirst.trans (mul_le_mul_of_nonneg_left hMX
          (mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hr.le _)) (Real.rpow_nonneg hR.le _))))
        hSecond) hC₀.le
    _ = _ := by dsimp only [C, β, p, γ, X]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

end
