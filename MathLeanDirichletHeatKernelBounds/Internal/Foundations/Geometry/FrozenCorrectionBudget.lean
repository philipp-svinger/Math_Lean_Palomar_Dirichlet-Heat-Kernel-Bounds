/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FrozenCorrectionDepth
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FrozenCorrectionParentMass

/-! Weighted freezing error bounds from the unweighted L¹-data estimate and the parent mass. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- An unweighted correction estimate and the parent L¹ mass control the weighted correction on a
compact boundary patch. The inputs `T` and `F` bound the modified tail and scaled mixed source
norm. -/
theorem frozen_weighted_budget_of_l1_correction_exists
    {d : ℕ} (hd : 0 < d) {s α σ : ℝ} (hs : 0 < s) (hα : 0 < α)
    {Ω P : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩne : Ωᶜ.Nonempty)
    (hP : IsCompact P) (hPfront : P ⊆ frontier Ω) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R A M T F : ℝ), 0 < R → R ≤ R₀ →
        0 ≤ A → 0 ≤ M → 0 ≤ T → 0 ≤ F →
        frontier Ω ∩ closedBall x₀ R ⊆ P →
      ∀ u w : SpaceTime d → ℝ,
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let I₈ := backwardInterval s t₀ (8 * R)
      let B₈ := ball x₀ (8 * R)
      let D₈ := Ω ∩ B₈
      let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
      let L := ∫ z in I₈ ×ˢ D₈, |u z| / boundaryDistance Ω z.2 ^ s
      u =ᵐ[volume.restrict (I₈ ×ˢ (B₈ \ Ω))] 0 →
      IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (I₈ ×ˢ D₈) volume →
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 →
      E < ∞ →
      (∀ t ∈ I, eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
        ENNReal.ofReal A) →
      A + E.toReal ^ (1 / 2 : ℝ) ≤
        C₀ * (R ^ (σ - 2 * s - (d : ℝ) / 2) * (∫ z in I₈ ×ˢ B₈, |u z|) +
          R ^ (σ + (d : ℝ) / 2) * T + R ^ ((d : ℝ) / 2 + 2 * s) * (M + F)) →
        (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) +
          (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * A ≤
        C * (R ^ σ * (L + R ^ ((d : ℝ) + 2 * s) *
          (max (8 * R) (boundaryDistance Ω x₀)) ^ (-s) * T) +
          R ^ ((d : ℝ) + 3 * s) * (M + F)) := by
  obtain ⟨C₁, R₀, hC₁, hR₀, hDepth⟩ :=
    frozen_correction_actual_depth_bound_on_compact_patch_exists hd hs hα hΩ hΩne hP hPfront
  let C₂ : ℝ := (16 : ℝ) ^ s + (8 : ℝ) ^ s + 1
  have hC₈ : 0 ≤ (8 : ℝ) ^ s := by positivity
  have hC₁₆ : 0 ≤ (16 : ℝ) ^ s := by positivity
  have hC₂ : 0 < C₂ := by dsimp [C₂]; linarith
  refine ⟨C₁ * C₀ * C₂, R₀, mul_pos (mul_pos hC₁ hC₀) hC₂, hR₀, ?_⟩
  intro t₀ x₀ R A M T F hR hr hA hM hT hF hcover u w I D I₈ B₈ D₈ E L
    hzU hLInt hw hzW hE hsections hbudget
  let D₁ := max R (boundaryDistance Ω x₀)
  let D₈max := max (8 * R) (boundaryDistance Ω x₀)
  let factor := D₁ ^ (-s) * R ^ (2 * s + (d : ℝ) / 2)
  have hD₁ : 0 < D₁ := hR.trans_le (le_max_left ..)
  have hRD₁ : R ≤ D₁ := le_max_left ..
  have hD₈ : 0 < D₈max := (show 0 < 8 * R by positivity).trans_le (le_max_left ..)
  have hD₁₈ : D₈max ≤ 8 * D₁ := by
    apply max_le
    · exact mul_le_mul_of_nonneg_left hRD₁ (by norm_num)
    · exact (le_max_right R (boundaryDistance Ω x₀)).trans (by linarith)
  have hfactor : 0 ≤ factor := by dsimp [factor]; positivity
  have hDpow : D₈max ^ s ≤ (8 : ℝ) ^ s * D₁ ^ s := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) hD₁.le]
    exact Real.rpow_le_rpow hD₈.le hD₁₈ hs.le
  have hDpow' : D₁ ^ (-s) ≤ (8 : ℝ) ^ s * D₈max ^ (-s) := by
    rw [Real.rpow_neg hD₁.le, Real.rpow_neg hD₈.le, ← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hD₁ _) (Real.rpow_pos_of_pos hD₈ _)).2
    simpa only [one_mul] using hDpow
  have hDPowerMass : D₁ ^ (-s) * ((2 : ℝ) ^ s * D₈max ^ s) ≤ (16 : ℝ) ^ s := by
    calc
      _ ≤ D₁ ^ (-s) * ((2 : ℝ) ^ s * ((8 : ℝ) ^ s * D₁ ^ s)) := by gcongr
      _ = ((2 : ℝ) ^ s * (8 : ℝ) ^ s) * (D₁ ^ (-s) * D₁ ^ s) := by ring
      _ = _ := by
        rw [← Real.rpow_add hD₁, neg_add_cancel, Real.rpow_zero, mul_one,
          ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 8)]
        norm_num
  have hL : 0 ≤ L := integral_nonneg fun z =>
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hU := frozen_parent_mass_le_depth_weighted_mass hs hΩ.1 hΩne hR u hzU hLInt
  let massTerm := R ^ σ * L
  let tailTerm := R ^ σ * (R ^ ((d : ℝ) + 2 * s) * D₈max ^ (-s) * T)
  let sourceTerm := R ^ ((d : ℝ) + 3 * s) * (M + F)
  have hmassTerm : 0 ≤ massTerm := by dsimp [massTerm]; positivity
  have htailTerm : 0 ≤ tailTerm := by dsimp [tailTerm]; positivity
  have hsourceTerm : 0 ≤ sourceTerm := by dsimp [sourceTerm]; positivity
  have hmass : factor * (R ^ (σ - 2 * s - (d : ℝ) / 2) * (∫ z in I₈ ×ˢ B₈, |u z|)) ≤
      (16 : ℝ) ^ s * massTerm := by
    have hscale : R ^ (2 * s + (d : ℝ) / 2) * R ^ (σ - 2 * s - (d : ℝ) / 2) = R ^ σ := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    calc
      _ ≤ factor * (R ^ (σ - 2 * s - (d : ℝ) / 2) * ((2 : ℝ) ^ s * D₈max ^ s * L)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU
          (Real.rpow_nonneg hR.le _)) hfactor
      _ = (D₁ ^ (-s) * ((2 : ℝ) ^ s * D₈max ^ s)) * massTerm := by
        dsimp only [factor, massTerm]
        rw [show D₁ ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) *
          (R ^ (σ - 2 * s - (d : ℝ) / 2) * ((2 : ℝ) ^ s * D₈max ^ s * L)) =
          (D₁ ^ (-s) * ((2 : ℝ) ^ s * D₈max ^ s)) *
          ((R ^ (2 * s + (d : ℝ) / 2) * R ^ (σ - 2 * s - (d : ℝ) / 2)) * L) by ring,
          hscale]
      _ ≤ _ := mul_le_mul_of_nonneg_right hDPowerMass hmassTerm
  have htail : factor * (R ^ (σ + (d : ℝ) / 2) * T) ≤ (8 : ℝ) ^ s * tailTerm := by
    have hscale : R ^ (2 * s + (d : ℝ) / 2) * R ^ (σ + (d : ℝ) / 2) =
        R ^ σ * R ^ ((d : ℝ) + 2 * s) := by
      rw [← Real.rpow_add hR, ← Real.rpow_add hR]
      congr 1
      ring
    calc
      _ = D₁ ^ (-s) * ((R ^ (2 * s + (d : ℝ) / 2) * R ^ (σ + (d : ℝ) / 2)) * T) := by
        dsimp only [factor]; ring
      _ ≤ ((8 : ℝ) ^ s * D₈max ^ (-s)) *
          ((R ^ (2 * s + (d : ℝ) / 2) * R ^ (σ + (d : ℝ) / 2)) * T) :=
        mul_le_mul_of_nonneg_right hDpow' (by positivity)
      _ = _ := by dsimp only [tailTerm]; rw [hscale]; ring
  have hsource : factor * (R ^ ((d : ℝ) / 2 + 2 * s) * (M + F)) ≤ sourceTerm := by
    have hscale : R ^ (2 * s + (d : ℝ) / 2) * R ^ ((d : ℝ) / 2 + 2 * s) =
        R ^ ((d : ℝ) + 4 * s) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    have hinv := Real.rpow_le_rpow_of_nonpos hR hRD₁ (show -s ≤ 0 by linarith)
    calc
      _ = D₁ ^ (-s) * ((R ^ (2 * s + (d : ℝ) / 2) * R ^ ((d : ℝ) / 2 + 2 * s)) * (M + F)) := by
        dsimp only [factor]; ring
      _ ≤ R ^ (-s) * (R ^ ((d : ℝ) + 4 * s) * (M + F)) := by
        rw [hscale]
        exact mul_le_mul_of_nonneg_right hinv (by positivity)
      _ = _ := by
        dsimp only [sourceTerm]
        rw [← mul_assoc, ← Real.rpow_add hR]
        congr 2
        ring
  have hsum : factor * (R ^ (σ - 2 * s - (d : ℝ) / 2) * (∫ z in I₈ ×ˢ B₈, |u z|) +
      R ^ (σ + (d : ℝ) / 2) * T + R ^ ((d : ℝ) / 2 + 2 * s) * (M + F)) ≤
        C₂ * (massTerm + tailTerm + sourceTerm) := by
    calc
      _ ≤ (16 : ℝ) ^ s * massTerm + (8 : ℝ) ^ s * tailTerm + sourceTerm := by
        simp only [mul_add]
        exact add_le_add (add_le_add hmass htail) (by simpa only [mul_add] using hsource)
      _ ≤ _ := by
        simp only [mul_add]
        dsimp only [C₂]
        exact add_le_add (add_le_add
          (mul_le_mul_of_nonneg_right (by linarith) hmassTerm)
          (mul_le_mul_of_nonneg_right (by linarith) htailTerm))
          ((one_mul sourceTerm).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith)
            hsourceTerm))
  have htotal := hDepth t₀ x₀ R A hR hr hA hcover w hw hzW hE hsections
  refine htotal.trans ?_
  change C₁ * factor * (A + E.toReal ^ (1 / 2 : ℝ)) ≤ _
  have hlin := mul_le_mul_of_nonneg_left hbudget (mul_nonneg hC₁.le hfactor)
  refine hlin.trans ?_
  calc
    _ = (C₁ * C₀) * (factor * (R ^ (σ - 2 * s - (d : ℝ) / 2) *
      (∫ z in I₈ ×ˢ B₈, |u z|) + R ^ (σ + (d : ℝ) / 2) * T +
        R ^ ((d : ℝ) / 2 + 2 * s) * (M + F))) := by ring
    _ ≤ (C₁ * C₀) * (C₂ * (massTerm + tailTerm + sourceTerm)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hC₁.le hC₀.le)
    _ = _ := by dsimp only [massTerm, tailTerm, sourceTerm, D₈max]; ring

end MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates
