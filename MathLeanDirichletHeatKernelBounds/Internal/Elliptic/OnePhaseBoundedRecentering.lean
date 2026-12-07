/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Recenter an actual bounded one-phase minimum at an interior zero by a
fixed-amplitude spatial affine pullback. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Recenter a continuous pointwise `[0,1]` representative of an actual
finite-interaction minimum at a zero in `B(0,1/8)`. The amplitude stays one,
so the phase coefficient is exactly `M * (1/2)^(2*s)`. -/
theorem exists_onePhase_bounded_recentered_minimum
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x z b : Space d, K0 (x + b) (z + b) = K0 x z)
    (D : Set (Space d)) (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D)
    (hDunit : Metric.closedBall (0 : Space d) 1 ⊆ D)
    (M : ℝ) (hM : 0 ≤ M) (u : InteractionLift d s D)
    (hminimum : ∀ z : InteractionLift d s D,
      (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
        (u : Space d → ℝ) →
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => K0) 0
          (u : Space d → ℝ) (u : Space d → ℝ) q) +
          M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => K0) 0
          (z : Space d → ℝ) (z : Space d → ℝ) q) +
          M * (volume (D ∩ {x | 0 < (z : Space d → ℝ) x})).toReal)
    (hrange : ∀ x : Space d, 0 ≤ u x ∧ u x ≤ 1)
    (hcontinuous : ContinuousOn (u : Space d → ℝ) D)
    (y : Space d) (hy : y ∈ Metric.ball (0 : Space d) (1 / 8 : ℝ))
    (hyzero : u y = 0) :
    let hhalf : 0 < (1 / 2 : ℝ) := by norm_num
    let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
    let S : Space d ≃ₜ Space d := spatialAffine y (1 / 2 : ℝ) hhalf O
    let Dhat : Set (Space d) := S ⁻¹' D
    let Khat : Kernel d := rescaleKernel (fun _ : ℝ => K0) s 0 y
      (1 / 2 : ℝ) hhalf O
    IsOpen Dhat ∧
    Bornology.IsBounded Dhat ∧
    Metric.closedBall (0 : Space d) 1 ⊆ Dhat ∧
    IsEllipticKernel s lower upper Khat ∧
    (∀ t : ℝ, ∀ x z : Space d, Khat t x z = Khat 0 x z) ∧
    (∀ t : ℝ, ∀ x z b : Space d,
      Khat t (x + b) (z + b) = Khat t x z) ∧
    0 ≤ M * (1 / 2 : ℝ) ^ (2 * s) ∧
    ∃ v : InteractionLift d s Dhat,
      (∀ x : Space d, (v : Space d → ℝ) x =
        u (y + (1 / 2 : ℝ) • x)) ∧
      (∀ x : Space d, 0 ≤ v x ∧ v x ≤ 1) ∧
      ContinuousOn (v : Space d → ℝ) Dhat ∧
      (v : Space d → ℝ) 0 = 0 ∧
      (∀ z : InteractionLift d s Dhat,
        (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dhatᶜ]
          (v : Space d → ℝ) →
        (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ,
          energyIntegrand Khat 0 (v : Space d → ℝ) (v : Space d → ℝ) q) +
            (M * (1 / 2 : ℝ) ^ (2 * s)) *
              (volume (Dhat ∩ {x | 0 < (v : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ,
          energyIntegrand Khat 0 (z : Space d → ℝ) (z : Space d → ℝ) q) +
            (M * (1 / 2 : ℝ) ^ (2 * s)) *
              (volume (Dhat ∩ {x | 0 < (z : Space d → ℝ) x})).toReal) := by
  classical
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let S : Space d ≃ₜ Space d := spatialAffine y (1 / 2 : ℝ) hhalf O
  let Dhat : Set (Space d) := S ⁻¹' D
  let Khat : Kernel d := rescaleKernel (fun _ : ℝ => K0) s 0 y
    (1 / 2 : ℝ) hhalf O
  have hDhatOpen : IsOpen Dhat := hDopen.preimage S.continuous
  have hDhatBounded : Bornology.IsBounded Dhat := by
    have hcompact : IsCompact (S.symm '' closure D) :=
      hDbounded.isCompact_closure.image S.symm.continuous
    apply hcompact.isBounded.subset
    intro x hx
    change S x ∈ D at hx
    exact ⟨S x, subset_closure hx, by simp⟩
  have hyNorm : ‖y‖ < (1 / 8 : ℝ) := by
    have h := Metric.mem_ball.mp hy
    simpa only [dist_zero_right] using h
  have hDhatUnit : Metric.closedBall (0 : Space d) 1 ⊆ Dhat := by
    intro x hx
    have hxNorm : ‖x‖ ≤ (1 : ℝ) := by
      have h := Metric.mem_closedBall.mp hx
      simpa only [dist_zero_right] using h
    have hscaledNorm : ‖(1 / 2 : ℝ) • x‖ ≤ (1 / 2 : ℝ) := by
      calc
        ‖(1 / 2 : ℝ) • x‖ = (1 / 2 : ℝ) * ‖x‖ := by
          rw [norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
        _ ≤ (1 / 2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hxNorm (by norm_num)
        _ = (1 / 2 : ℝ) := by norm_num
    have hpointNorm : ‖y + (1 / 2 : ℝ) • x‖ < 1 := by
      calc
        ‖y + (1 / 2 : ℝ) • x‖ ≤ ‖y‖ + ‖(1 / 2 : ℝ) • x‖ :=
          norm_add_le _ _
        _ ≤ ‖y‖ + (1 / 2 : ℝ) := by linarith
        _ < (1 / 8 : ℝ) + (1 / 2 : ℝ) := by linarith
        _ < 1 := by norm_num
    have hpointNormS : ‖S x‖ < 1 := by
      simpa only [S, spatialAffine_apply, O,
        LinearIsometryEquiv.coe_refl, id_eq] using hpointNorm
    have hSclosed : S x ∈ Metric.closedBall (0 : Space d) 1 := by
      apply Metric.mem_closedBall.mpr
      simpa only [dist_zero_right] using hpointNormS.le
    change S x ∈ D
    exact hDunit hSclosed
  have hKhatElliptic : IsEllipticKernel s lower upper Khat :=
    IsEllipticKernel.rescale hK 0 y (1 / 2 : ℝ) hhalf O
  have hKhatStatic : ∀ t : ℝ, ∀ x z : Space d,
      Khat t x z = Khat 0 x z := by
    intro t x z
    rfl
  have hKhatTranslation : ∀ t : ℝ, ∀ x z b : Space d,
      Khat t (x + b) (z + b) = Khat t x z := by
    intro t x z b
    simp only [Khat, rescaleKernel, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq]
    have hx : y + (1 / 2 : ℝ) • (x + b) =
        (y + (1 / 2 : ℝ) • x) + (1 / 2 : ℝ) • b := by
      simp only [smul_add, add_assoc]
    have hz : y + (1 / 2 : ℝ) • (z + b) =
        (y + (1 / 2 : ℝ) • z) + (1 / 2 : ℝ) • b := by
      simp only [smul_add, add_assoc]
    rw [hx, hz, htrans (y + (1 / 2 : ℝ) • x)
      (y + (1 / 2 : ℝ) • z) ((1 / 2 : ℝ) • b)]
  have hMhat : 0 ≤ M * (1 / 2 : ℝ) ^ (2 * s) :=
    mul_nonneg hM (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ)) _)
  have hminimumAtZero :
      ∀ w : InteractionLift d s D,
        (w : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
          (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0) (timeAffine 0 (1 / 2 : ℝ) s hhalf 0)
            (u : Space d → ℝ) (u : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0) (timeAffine 0 (1 / 2 : ℝ) s hhalf 0)
            (w : Space d → ℝ) (w : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (w : Space d → ℝ) x})).toReal := by
    intro w hext
    exact hminimum w hext
  obtain ⟨v, hvraw, hvminimum⟩ :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      hd hs (fun _ : ℝ => K0) hK hlower hupper
      D D hDopen hDbounded hDopen.measurableSet Subset.rfl
      M u 0 y (1 / 2 : ℝ) hhalf O 0 hminimumAtZero 1 zero_lt_one
  have hvrawFormula : ∀ x : Space d, (v : Space d → ℝ) x =
      u (y + (1 / 2 : ℝ) • x) := by
    intro x
    simpa only [one_mul, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq] using hvraw x
  have hvrawS : ∀ x : Space d, (v : Space d → ℝ) x = u (S x) := by
    intro x
    have hSx : S x = y + (1 / 2 : ℝ) • x := by
      simp only [S, spatialAffine_apply, O,
        LinearIsometryEquiv.coe_refl, id_eq]
    rw [hSx]
    exact hvrawFormula x
  have hvrange : ∀ x : Space d, 0 ≤ v x ∧ v x ≤ 1 := by
    intro x
    rw [hvrawFormula x]
    exact hrange (y + (1 / 2 : ℝ) • x)
  have hSzero : S 0 = y := by simp [S, O]
  have hvzero : (v : Space d → ℝ) 0 = 0 := by
    rw [hvrawS 0, hSzero]
    exact hyzero
  have hmap : MapsTo S Dhat D := by
    intro x hx
    change S x ∈ D at hx
    exact hx
  have hvcontinuous : ContinuousOn (v : Space d → ℝ) Dhat :=
    (hcontinuous.comp S.continuous.continuousOn hmap).congr
      (fun x _ => hvrawS x)
  refine ⟨hDhatOpen, hDhatBounded, hDhatUnit, hKhatElliptic,
    hKhatStatic, hKhatTranslation, hMhat, ?_⟩
  refine ⟨v, hvrawFormula, hvrange, hvcontinuous, hvzero, ?_⟩
  intro z hz
  simpa only [one_pow, mul_one] using hvminimum z hz

end MathLeanDirichletHeatKernelBounds.Internal
