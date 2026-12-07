/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedOptimalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Interior Hölder estimates for actual bounded minima on physical balls. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The fixed-amplitude affine transport of an actual bounded minimum gives
an interior Hölder estimate on any contained physical ball. The constant
precedes the kernel, center, domain and minimum. -/
theorem onePhase_bounded_minimizer_physical_cs_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 ≤ M) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K : Space d → Space d → ℝ≥0∞,
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a : Space d, K (x + a) (y + a) = K x y) →
        ∀ (x₀ : Space d) (D : Set (Space d)),
          IsOpen D → Bornology.IsBounded D → closedBall x₀ R ⊆ D →
          ∀ u : InteractionLift d s D,
            (∀ z : InteractionLift d s D,
              (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K) 0 u u q) +
                  M * (volume (D ∩ {x | 0 < u x})).toReal ≤
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K) 0 z z q) +
                  M * (volume (D ∩ {x | 0 < z x})).toReal) →
            (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D →
            ∀ x ∈ ball x₀ (R / 2), ∀ y ∈ ball x₀ (R / 2),
              |u x - u y| ≤ C * ‖x - y‖ ^ s := by
  have hMscaled : 0 ≤ M * R ^ (2 * s) :=
    mul_nonneg hM (Real.rpow_nonneg hR.le _)
  obtain ⟨C₀, hC₀, hholder⟩ := onePhase_bounded_minimizer_raw_cs_exists
    hd hs hs1 hlower hupper (M * R ^ (2 * s)) hMscaled
  have hpow : 0 < R ^ s := Real.rpow_pos_of_pos hR _
  refine ⟨C₀ / R ^ s, div_pos hC₀ hpow, ?_⟩
  intro K hK htrans x₀ D hD hDb hcontained u hminimum hrange hcontinuous
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let Dhat : Set (Space d) := S ⁻¹' D
  let Khat : Kernel d := rescaleKernel (fun _ : ℝ => K) s 0 x₀ R hR O
  have hDhat : IsOpen Dhat := hD.preimage S.continuous
  have hDbhat : Bornology.IsBounded Dhat := by
    apply (hDb.isCompact_closure.image S.symm.continuous).isBounded.subset
    intro x hx
    exact ⟨S x, subset_closure hx, S.symm_apply_apply x⟩
  have hunit : closedBall (0 : Space d) 1 ⊆ Dhat := by
    intro x hx
    apply hcontained
    change dist (S x) x₀ ≤ R
    rw [dist_eq_norm]
    have hxn : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hnorm : ‖S x - x₀‖ = R * ‖x‖ := by
      simp only [S, spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq,
        add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    rw [hnorm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hxn hR.le
  have hKhat : IsEllipticKernel s lower upper Khat :=
    IsEllipticKernel.rescale hK 0 x₀ R hR O
  have hstatic : (fun _ : ℝ => Khat 0) = Khat := rfl
  have htranslation : ∀ x y a : Space d, Khat 0 (x + a) (y + a) = Khat 0 x y := by
    intro x y a
    simp only [Khat, rescaleKernel, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq]
    have hx : x₀ + R • (x + a) = (x₀ + R • x) + R • a := by
      simp only [smul_add, add_assoc]
    have hy : x₀ + R • (y + a) = (x₀ + R • y) + R • a := by
      simp only [smul_add, add_assoc]
    rw [hx, hy, htrans]
  obtain ⟨v, hvraw, hvminimum⟩ :=
    exists_interactionLift_minimum_spatialAffine_on_subset hd hs
      (fun _ : ℝ => K) hK hlower hupper D D hD hDb hD.measurableSet
      Subset.rfl M u 0 x₀ R hR O 0 hminimum 1 zero_lt_one
  have hvrawS : ∀ x, v x = u (S x) := by
    intro x
    simpa only [one_mul, S] using hvraw x
  have hvrange : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := by
    intro x
    rw [hvrawS]
    exact hrange (S x)
  have hvcont : ContinuousOn (v : Space d → ℝ) Dhat :=
    (hcontinuous.comp S.continuous.continuousOn (fun _ hx => hx)).congr
      (fun x _ => hvrawS x)
  have hminhat : ∀ z : InteractionLift d s Dhat,
      (z : Space d → ℝ) =ᵐ[volume.restrict Dhatᶜ] (v : Space d → ℝ) →
      (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ, energyIntegrand (fun _ : ℝ => Khat 0) 0 v v q) +
        (M * R ^ (2 * s)) * (volume (Dhat ∩ {x | 0 < v x})).toReal ≤
      (∫ q in (Dhatᶜ ×ˢ Dhatᶜ)ᶜ, energyIntegrand (fun _ : ℝ => Khat 0) 0 z z q) +
        (M * R ^ (2 * s)) * (volume (Dhat ∩ {x | 0 < z x})).toReal := by
    intro z hz
    simpa only [one_pow, mul_one, hstatic] using hvminimum z hz
  have hh := hholder (Khat 0) (hstatic.symm ▸ hKhat) htranslation Dhat
    hDhat hDbhat hunit v hminhat hvrange hvcont
  have himage : S '' ball (0 : Space d) (1 / 2 : ℝ) = ball x₀ (R / 2) := by
    change spatialAffine x₀ R hR O '' ball (0 : Space d) (1 / 2 : ℝ) = ball x₀ (R / 2)
    rw [spatialAffine_image_ball]
    simp only [spatialAffine_apply, O, LinearIsometryEquiv.coe_refl,
      id_eq, smul_zero, add_zero, mul_one_div]
  intro x hx y hy
  obtain ⟨p, hp, hpx⟩ := show x ∈ S '' ball (0 : Space d) (1 / 2 : ℝ) by
    rw [himage]; exact hx
  obtain ⟨q, hq, hqy⟩ := show y ∈ S '' ball (0 : Space d) (1 / 2 : ℝ) by
    rw [himage]; exact hy
  have hnorm : ‖x - y‖ = R * ‖p - q‖ := by
    rw [← hpx, ← hqy]
    simp only [S, spatialAffine_apply, O, LinearIsometryEquiv.coe_refl, id_eq,
      add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  have hpower : ‖x - y‖ ^ s = R ^ s * ‖p - q‖ ^ s := by
    rw [hnorm, Real.mul_rpow hR.le (norm_nonneg _)]
  have hbound := hh p hp q hq
  rw [hvrawS p, hvrawS q, hpx, hqy] at hbound
  calc
    |u x - u y| ≤ C₀ * ‖p - q‖ ^ s := hbound
    _ = (C₀ / R ^ s) * ‖x - y‖ ^ s := by
      rw [hpower]
      field_simp [ne_of_gt hpow]

end MathLeanDirichletHeatKernelBounds.Internal
