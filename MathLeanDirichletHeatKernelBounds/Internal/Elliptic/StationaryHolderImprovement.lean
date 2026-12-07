/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SpatialCampanatoLinear
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCylinderOscillation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHolderShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoScaleBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PhysicalStationaryForcedMeanOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One higher-exponent step for stationary forced weak solutions. The
smallness of the height and physical tail comes from the actual Hölder
profile and constant shift. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

private theorem spatial_oscillation_sub_const {d : ℕ} (x : Space d) {r : ℝ} (hr : 0 < r)
    (u : Space d → ℝ) (c : ℝ) (hu : IntegrableOn u (ball x r) volume) :
    (∫ y in ball x r, |(u y - c) - (⨍ z in ball x r, u z - c)|) =
      ∫ y in ball x r, |u y - (⨍ z in ball x r, u z)| := by
  obtain ⟨hpos, hfinite⟩ := ball_volume_pos_finite x hr
  let _ : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x r)) :=
    isFiniteMeasure_restrict.mpr hfinite.ne
  have hmean : (⨍ z in ball x r, u z - c) = (⨍ z in ball x r, u z) - c := by
    rw [setAverage_fun_sub hu (integrable_const c), setAverage_const hpos.ne' hfinite.ne]
  simp only [hmean, sub_sub_sub_cancel_right]

/-- Improve the exponent of an actual stationary Hölder profile on a
smaller concentric ball, keeping the original forcing and exterior data.
The constants depend on the structural parameters and the input radius. -/
theorem stationary_holder_improve_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ < min (2 * s) 1)
    {β ρ : ℝ} (hβ₀ : 0 ≤ β) (hβ : β < Γ) (hρ : 0 < ρ) (hρ₂ : ρ ≤ 2) :
    let D := (d : ℝ) + 2 * s
    let β' := Γ + ((D + 2 * Γ) / (D + 4 * s + 2 * Γ - 2 * β)) * (β - Γ)
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ), Measurable u → weightedTailNorm s u < ⊤ →
      MemLp f ⊤ (volume.restrict (ball (0 : Space d) 2)) →
      (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b)
        (ball (0 : Space d) 2) (fun z => u z.2) (fun z => f z.2)) →
      ∀ A M : ℝ, 0 ≤ A → 0 ≤ M →
      (∀ y ∈ ball (0 : Space d) ρ, |u y| ≤ M) →
      (∀ y ∈ ball (0 : Space d) ρ, ∀ z ∈ ball (0 : Space d) ρ,
        |u y - u z| ≤ A * ‖y - z‖ ^ β) →
      ∃ w : ball (0 : Space d) (ρ / 4) → ℝ, Continuous w ∧
        (∀ᵐ y : ball (0 : Space d) (ρ / 4) ∂volume.comap Subtype.val, u y.val = w y) ∧
        ∀ y z, |w y - w z| ≤ C * (A + M + (weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal) *
          ‖y.val - z.val‖ ^ β' := by
  intro D β'
  let T := D + 2 * β
  let m := 2 * s - β
  let δ := Γ - β
  let a := (T + 2 * δ) / (T + 2 * m + 2 * δ)
  have hΓ₂ : Γ < 2 * s := hΓmax.trans_le (min_le_left _ _)
  have hβ₂ : β < 2 * s := hβ.trans hΓ₂
  have hD : 0 < D := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (by positivity)
  have hT : 0 < T := add_pos_of_pos_of_nonneg hD (mul_nonneg (by norm_num) hβ₀)
  have hm : 0 < m := sub_pos.mpr hβ₂
  have hδ : 0 < δ := sub_pos.mpr hβ
  have hnum : T + 2 * δ = D + 2 * Γ := by dsimp only [T, δ]; ring
  have hden : T + 2 * m + 2 * δ = D + 4 * s + 2 * Γ - 2 * β := by
    dsimp only [T, m, δ]
    ring
  have hExp : β' = β + δ * (1 - a) := by
    dsimp only [β', a]
    rw [hnum, hden]
    dsimp only [δ]
    ring
  obtain ⟨ha, ha₁⟩ := campanato_scale_exponent_bounds T m δ hT hm hδ
  have hβ' : 0 < β' := by
    rw [hExp]
    exact add_pos_of_nonneg_of_pos hβ₀ (mul_pos hδ (sub_pos.mpr ha₁))
  have hβ'Γ : β' < Γ := calc
    β' = β + δ * (1 - a) := hExp
    _ < β + δ * 1 := add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_self _ ha) hδ) _
    _ = Γ := by dsimp only [δ]; ring
  obtain ⟨C₀, κ, hC₀, hκ, hκ₈, hosc⟩ :=
    stationary_source_physical_mean_oscillation_exists hd hs hs₁ hlower hupper Γ hΓ hΓmax
  obtain ⟨r₁, hr₁, hscale⟩ := campanato_balanced_scale_choice T m δ κ (ρ / 128)
    hT hm hδ hκ (div_pos hρ (by norm_num))
  obtain ⟨C₁, _, hpatch⟩ :=
    stationary_holder_shifted_data_on_patches_exists hd hs hs₁ hβ₀ hβ₂ hρ hρ₂
  let r₀ := min r₁ (ρ / 4)
  let L := max C₁ 1
  let C := 2 * C₀ * L ^ 2
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let P := V ^ (1 / 2 : ℝ) * Real.sqrt C
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) hC₀) (pow_pos hL _)
  have hP : 0 < P := mul_pos (Real.rpow_pos_of_pos (unit_ball_volume_real_pos hd) _)
    (Real.sqrt_pos.mpr hC)
  obtain ⟨C₂, hC₂, hembed⟩ := bounded_spatial_campanato_linear_representative hd β' hβ'
    (hβ'Γ.trans (hΓmax.trans_le (min_le_right _ _))) hρ
    (lt_min hr₁ (div_pos hρ (by norm_num))) (min_le_right r₁ (ρ / 4))
  refine ⟨C₂ * (1 + P), mul_pos hC₂ (by linarith), ?_⟩
  intro K₀ hK htrans u f hu hTail hf hweak A M hA hM hheight hHolder
  let F₂ := (eLpNorm f ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal
  let W := A + M + (weightedTailNorm s u).toReal + F₂
  have hF₂ : 0 ≤ F₂ := ENNReal.toReal_nonneg
  have hTail₀ : 0 ≤ (weightedTailNorm s u).toReal := ENNReal.toReal_nonneg
  have hMW : M ≤ W := by dsimp only [W]; linarith
  have hW : 0 ≤ W := hM.trans hMW
  have hheightW : ∀ᵐ y ∂volume.restrict (ball (0 : Space d) ρ), |u y| ≤ W := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (hheight y hy).trans hMW
  apply hembed 0 u hu W P hW hP.le hheightW
  intro x hx h hh hsmall
  let R := h ^ a
  obtain ⟨hR, hRsmall, hhR, hbalance⟩ := hscale h hh (hsmall.trans (min_le_left _ _))
  change 0 < R at hR
  change R ≤ ρ / 128 at hRsmall
  change h ≤ κ * R at hhR
  have hRₕ : h ≤ R := hhR.trans (mul_le_of_le_one_left hR.le (hκ₈.trans (by norm_num)))
  have hball (r : ℝ) (hr : r ≤ ρ / 2) : ball x r ⊆ ball (0 : Space d) ρ := by
    intro y hy
    simp only [mem_ball] at hx hy ⊢
    exact (dist_triangle y x 0).trans_lt (by linarith)
  have hbal : h ^ (D + 2 * Γ) * R ^ (-2 * δ) + R ^ (D + 4 * s) =
      2 * h ^ (D + 2 * β') := by
    change h ^ (T + 2 * δ) * R ^ (-2 * δ) + R ^ (T + 2 * m) =
      2 * h ^ (T + 2 * (δ * (1 - a))) at hbalance
    rw [hnum, show T + 2 * m = D + 4 * s by dsimp only [T, m]; ring,
      show T + 2 * (δ * (1 - a)) = D + 2 * β' by rw [hExp]; dsimp only [T]; ring] at hbalance
    exact hbalance
  obtain ⟨hfR, hweakR, hlocal⟩ := hpatch (fun _ => K₀) u f hu hTail hf hweak
    A M hA hM hheight hHolder x hx R hR hRsmall
  obtain ⟨hheightR, htailR, hbudget⟩ := hlocal 0
  let v : Space d → ℝ := fun y => u y - u x
  let U : SpaceTime d → ℝ := fun z => v z.2
  let Q := centeredCylinder s univ 0 x h
  let F := (eLpNorm f ⊤ (volume.restrict (ball x (2 * R)))).toReal
  let M₀ := A * (2 * R) ^ β
  let H := M₀ + (tailTimeNorm ⊤ (backwardInterval s 0 R) s R x U).toReal + R ^ (2 * s) * F
  have hM₀ : 0 ≤ M₀ := mul_nonneg hA (Real.rpow_nonneg (by positivity) _)
  have hH : 0 ≤ H := add_nonneg (add_nonneg hM₀ ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
  have hHL : H ≤ L * W * R ^ β := hbudget.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hW) (Real.rpow_nonneg hR.le _))
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hsub : ball x (2 * R) ⊆ ball (0 : Space d) 2 :=
    (hball _ (by linarith)).trans (ball_subset_ball hρ₂)
  have hF₂le : F ≤ F₂ :=
    (ENNReal.toReal_le_toReal hfR.eLpNorm_lt_top.ne hf.eLpNorm_lt_top.ne).mpr
      (eLpNorm_mono_measure f (Measure.restrict_mono_set _ hsub))
  have hFL : F ≤ L * W := hF₂le.trans <|
    (show F₂ ≤ W by dsimp only [W]; linarith).trans (le_mul_of_one_le_left hW (le_max_right _ _))
  have hRexp : (R ^ β) ^ 2 * R ^ (-2 * Γ) = R ^ (-2 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
    congr 1
    dsimp only [δ]
    norm_num
    ring
  have hQ : (∫ z in Q, (U z - cylinderAverage s univ 0 x h U) ^ 2) ≤
      C * W ^ 2 * h ^ (D + 2 * β') := calc
    _ ≤ C₀ * (H ^ 2 * R ^ (-2 * Γ) * h ^ (D + 2 * Γ) + F ^ 2 * R ^ (D + 4 * s)) :=
      (hosc K₀ hK htrans x R hR f hfR v hweakR 0 M₀ hM₀ hheightR htailR h hh hhR).2
    _ ≤ C₀ * ((L * W * R ^ β) ^ 2 * R ^ (-2 * Γ) * h ^ (D + 2 * Γ) +
        (L * W) ^ 2 * R ^ (D + 4 * s)) := by
      apply mul_le_mul_of_nonneg_left _ hC₀.le
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hH hHL _) (Real.rpow_nonneg hR.le _))
        (Real.rpow_nonneg hh.le _))
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF hFL _) (Real.rpow_nonneg hR.le _))
    _ = C₀ * ((L * W) ^ 2 * (h ^ (D + 2 * Γ) * R ^ (-2 * δ) + R ^ (D + 4 * s))) := by
      rw [mul_pow (L * W), mul_assoc ((L * W) ^ 2), hRexp]
      ring
    _ = _ := by rw [hbal]; dsimp only [C]; ring
  let _ : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x h)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huh : MemLp u 2 (volume.restrict (ball x h)) := by
    apply MemLp.of_bound hu.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs]
    exact hheight _ (hball h (by linarith) hy)
  have hvh : MemLp v 2 (volume.restrict (ball x h)) := huh.sub (memLp_const (u x))
  rw [(stationary_cylinder_quadratic_oscillation s 0 x h hh v hvh).2.2.2] at hQ
  have hpow : h ^ (2 * s) * h ^ ((d : ℝ) + 2 * β') = h ^ (D + 2 * β') := by
    rw [← Real.rpow_add hh]
    congr 1
    dsimp only [D]
    ring
  have hSpatial : (∫ y in ball x h, (v y - (⨍ z in ball x h, v z)) ^ 2) ≤
      (Real.sqrt C * W) ^ 2 * h ^ ((d : ℝ) + 2 * β') := by
    apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hh (2 * s))
    calc
      _ ≤ C * W ^ 2 * h ^ (D + 2 * β') := hQ
      _ = _ := by rw [← hpow, mul_pow, Real.sq_sqrt hC.le]; ring
  rw [← spatial_oscillation_sub_const x hh u (u x) (huh.integrable (by norm_num))]
  calc
    _ ≤ V ^ (1 / 2 : ℝ) * (Real.sqrt C * W) * h ^ ((d : ℝ) + β') :=
      spatial_l1_oscillation_le_of_quadratic hd x hh
        (mul_nonneg (Real.sqrt_nonneg _) hW) v hvh hSpatial
    _ = _ := by rw [← mul_assoc]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
