/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHighPenaltyNondegeneracy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import Mathlib.Analysis.Real.Sqrt

/-! The bounded physical free-boundary penalty is cleared by the structural
unit-scale high-penalty nondegeneracy estimate. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- A bounded continuous actual minimum with a free-boundary point in a ball
must have bounded physical phase penalty. The structural bound is chosen
before the kernel, domain, coefficient, and minimum. -/
theorem one_phase_bounded_free_boundary_physical_penalty_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ Lambda : ℝ, 0 < Lambda ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x z b : Space d, K0 (x + b) (z + b) = K0 x z) →
        ∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
          ∀ M : ℝ, 0 ≤ M →
            ∀ u : InteractionLift d s D,
              (∀ v : InteractionLift d s D,
                (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                  (u : Space d → ℝ) →
                (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                  energyIntegrand (fun _ : ℝ => K0) 0
                    (u : Space d → ℝ) (u : Space d → ℝ) q) +
                    M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
                (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                  energyIntegrand (fun _ : ℝ => K0) 0
                    (v : Space d → ℝ) (v : Space d → ℝ) q) +
                    M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal) →
              (∀ x : Space d, 0 ≤ u x ∧ u x ≤ 1) →
              ContinuousOn (u : Space d → ℝ) D →
              ∀ x₀ : Space d,
                (u : Space d → ℝ) x₀ = 0 →
                x₀ ∈ closure {q | 0 < (u : Space d → ℝ) q} →
                ∀ R : ℝ, 0 < R → Metric.closedBall x₀ R ⊆ D →
                  M * R ^ (2 * s) ≤ Lambda := by
  obtain ⟨C, hC, hhigh⟩ :=
    one_phase_bounded_large_penalty_nondegeneracy_exists
      hd hs hs1 hlower hupper
  let Lambda : ℝ := max 1 (1 / C ^ 2)
  have hLambda : 0 < Lambda := by
    dsimp only [Lambda]
    exact lt_of_lt_of_le zero_lt_one (le_max_left 1 (1 / C ^ 2))
  refine ⟨Lambda, hLambda, ?_⟩
  intro K0 hK htrans D hDopen hDbounded M hM u hminimum hrange hcontinuous
    x₀ hzero hclosure R hR hclosedBall
  let O : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.refl ℝ (Space d)
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let Dhat : Set (Space d) := S ⁻¹' D
  let N : ℝ := M * R ^ (2 * s)
  have hDhatOpen : IsOpen Dhat := hDopen.preimage S.continuous
  have hDhatBounded : Bornology.IsBounded Dhat := by
    have hcompact : IsCompact (S.symm '' closure D) :=
      hDbounded.isCompact_closure.image S.symm.continuous
    apply hcompact.isBounded.subset
    intro x hx
    exact ⟨S x, subset_closure hx, by simp⟩
  have hSzero : S 0 = x₀ := by simp [S, O]
  have hDhatUnit : Metric.closedBall (0 : Space d) 1 ⊆ Dhat := by
    intro x hx
    have hxdist : dist x 0 ≤ 1 := Metric.mem_closedBall.mp hx
    have hSdist : dist (S x) x₀ = R * dist x 0 := by
      simpa only [S, spatialAffine_apply, O,
        LinearIsometryEquiv.coe_refl, id_eq, smul_zero, add_zero] using
        spatialAffine_dist x₀ R hR O x 0
    have hSdistBound : dist (S x) x₀ ≤ R := by
      rw [hSdist]
      calc
        R * dist x 0 ≤ R * 1 := mul_le_mul_of_nonneg_left hxdist hR.le
        _ = R := mul_one R
    have hSclosed : S x ∈ Metric.closedBall x₀ R :=
      Metric.mem_closedBall.mpr hSdistBound
    change S x ∈ D
    exact hclosedBall hSclosed
  have hminimumAtZero :
      ∀ w : InteractionLift d s D,
        (w : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
          (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 R s hR 0)
            (u : Space d → ℝ) (u : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 R s hR 0)
            (w : Space d → ℝ) (w : Space d → ℝ) q) +
            M * (volume (D ∩ {x | 0 < (w : Space d → ℝ) x})).toReal := by
    intro w hext
    simpa only [timeAffine_apply, mul_zero, zero_add] using hminimum w hext
  obtain ⟨v, hvraw, hvminimum⟩ :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      hd hs (fun _ : ℝ => K0) hK hlower hupper
      D D hDopen hDbounded hDopen.measurableSet Subset.rfl
      M u 0 x₀ R hR O 0 hminimumAtZero 1 zero_lt_one
  have hvrawFormula : ∀ x : Space d, (v : Space d → ℝ) x = u (S x) := by
    intro x
    simpa only [one_mul] using hvraw x
  have hvrange : ∀ x : Space d, 0 ≤ v x ∧ v x ≤ 1 := by
    intro x
    rw [hvrawFormula x]
    exact hrange (S x)
  have hvzero : (v : Space d → ℝ) 0 = 0 := by
    rw [hvrawFormula 0, hSzero]
    exact hzero
  have hcontinuousMap : MapsTo S Dhat D := by
    intro x hx
    change S x ∈ D at hx
    exact hx
  have hvcontinuous : ContinuousOn (v : Space d → ℝ) Dhat :=
    (hcontinuous.comp S.continuous.continuousOn hcontinuousMap).congr
      (fun x _ => hvrawFormula x)
  have hpositivePreimage :
      S ⁻¹' {q : Space d | 0 < (u : Space d → ℝ) q} =
        {q : Space d | 0 < (v : Space d → ℝ) q} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [hvrawFormula q]
  have hclosurePreimage :
      (0 : Space d) ∈
        closure (S ⁻¹' {q : Space d | 0 < (u : Space d → ℝ) q}) := by
    have hmem :
        (0 : Space d) ∈
          S ⁻¹' closure {q : Space d | 0 < (u : Space d → ℝ) q} := by
      change S 0 ∈ closure {q : Space d | 0 < (u : Space d → ℝ) q}
      rw [hSzero]
      exact hclosure
    rw [S.preimage_closure] at hmem
    exact hmem
  have hvclosure :
      (0 : Space d) ∈ closure {q : Space d | 0 < (v : Space d → ℝ) q} := by
    rw [← hpositivePreimage]
    exact hclosurePreimage
  let Khat : Space d → Space d → ℝ≥0∞ := fun x y =>
    rescaleKernel (fun _ : ℝ => K0) s 0 x₀ R hR O 0 x y
  have hKhatEq : (fun _ : ℝ => Khat) =
      rescaleKernel (fun _ : ℝ => K0) s 0 x₀ R hR O := by
    funext t x y
    rfl
  have hKhat : IsEllipticKernel s lower upper (fun _ : ℝ => Khat) := by
    rw [hKhatEq]
    exact IsEllipticKernel.rescale hK 0 x₀ R hR O
  have hKhatTranslation :
      ∀ x z b : Space d, Khat (x + b) (z + b) = Khat x z := by
    intro x z b
    simp only [Khat, rescaleKernel, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq]
    have hx : x₀ + R • (x + b) = (x₀ + R • x) + R • b := by
      simp only [smul_add, add_assoc]
    have hz : x₀ + R • (z + b) = (x₀ + R • z) + R • b := by
      simp only [smul_add, add_assoc]
    rw [hx, hz, htrans (x₀ + R • x) (x₀ + R • z) (R • b)]
  have hvminimumUnit :
      ∀ z : InteractionLift d s Dhat,
        (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dhatᶜ]
          (v : Space d → ℝ) →
        (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Khat) 0
            (v : Space d → ℝ) (v : Space d → ℝ) q) +
            N * (volume (Dhat ∩ {x | 0 < (v : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Khat) 0
            (z : Space d → ℝ) (z : Space d → ℝ) q) +
            N * (volume (Dhat ∩ {x | 0 < (z : Space d → ℝ) x})).toReal := by
    intro z hz
    have h := hvminimum z hz
    rw [← hKhatEq] at h
    simpa only [N, one_pow, mul_one] using h
  have hNLambda : N ≤ Lambda := by
    dsimp only [Lambda]
    by_cases hsmall : N < 1
    · exact le_trans (le_of_lt hsmall) (le_max_left 1 (1 / C ^ 2))
    · have hlarge : 1 ≤ N := le_of_not_gt hsmall
      obtain ⟨q, hqball, hqheight⟩ :=
        hhigh N hlarge Khat hKhat hKhatTranslation Dhat
          hDhatOpen hDhatBounded hDhatUnit v hvminimumUnit
          hvrange hvcontinuous hvzero hvclosure 1 zero_lt_one le_rfl
      have hheight : C * Real.sqrt N ≤ v q := by
        simpa only [Real.one_rpow, mul_one] using hqheight
      have hCroot : C * Real.sqrt N ≤ 1 :=
        le_trans hheight (hvrange q).2
      have hroot : Real.sqrt N ≤ 1 / C := by
        apply (le_div_iff₀ hC).2
        simpa only [mul_comm] using hCroot
      have hNbound : N ≤ 1 / C ^ 2 := by
        have hsqrtBound := (Real.sqrt_le_iff).mp hroot
        simpa only [div_pow, one_pow] using hsqrtBound.2
      exact le_trans hNbound (le_max_right 1 (1 / C ^ 2))
  simpa only [N] using hNLambda

end MathLeanDirichletHeatKernelBounds.Internal
