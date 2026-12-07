/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Parent-cylinder geometry and norm estimates for the forced regional energy bounds. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem forcedRegional_norm_sq_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ)
    (hg : MemLp g 2 μ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ, |g x| ≤ M) :
    (eLpNorm g 2 μ) ^ 2 ≤ ENNReal.ofReal (μ.real Set.univ * M ^ 2) := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    simpa [Real.sqrt_eq_rpow] using
      hg.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hi : Integrable (fun x => g x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  have hb' : (∫ x, g x ^ 2 ∂μ) ≤ μ.real Set.univ * M ^ 2 := by
    have hh := integral_mono_ae hi (integrable_const (M ^ 2))
      (hb.mono fun x hx => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (g x)) hM).2 hx)
    simpa only [sq_abs, integral_const, smul_eq_mul] using hh
  rw [hnorm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simpa only [Real.norm_eq_abs, sq_abs] using ENNReal.ofReal_le_ofReal hb'
  · exact integral_nonneg fun x => sq_nonneg ‖g x‖

theorem forcedRegional_parent_subsets {d : ℕ} {s t₀ R : ℝ} {x₀ : Space d}
    (ht₀ : t₀ ∈ Ioo (-(1 / 2 : ℝ)) 0)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 4))
    (hRsmall : R ≤ 1 / 8) (hparent : (4 * R) ^ (2 * s) ≤ 1 / 2) :
    let I₄ := Ioo (t₀ - (4 * R) ^ (2 * s)) t₀
    let B₄ := ball x₀ (4 * R)
    I₄ ⊆ Ioo (-1 : ℝ) 0 ∧ B₄ ⊆ ball (0 : Space d) 1 := by
  intro I₄ B₄
  let I₀ := Ioo (-1 : ℝ) 0
  let B₀ := ball (0 : Space d) 1
  have h4Rle : 4 * R ≤ 1 / 2 := by nlinarith only [hRsmall]
  have hI₄sub : I₄ ⊆ I₀ := by
    intro t ht
    simp only [I₄, I₀, mem_Ioo] at ht ⊢
    constructor
    · have hlo : (-1 : ℝ) < t₀ - (4 * R) ^ (2 * s) := by
        linarith only [ht₀.1, hparent]
      exact lt_trans hlo ht.1
    · exact lt_trans ht.2 ht₀.2
  have hB₄sub : B₄ ⊆ B₀ := by
    intro x hx
    have hx' : dist x x₀ < 4 * R := by
      simpa only [B₄, Metric.mem_ball] using hx
    have hx₀' : dist x₀ (0 : Space d) < 1 / 4 := by
      simpa only [Metric.mem_ball] using hx₀
    change dist x (0 : Space d) < 1
    calc
      dist x 0 ≤ dist x x₀ + dist x₀ 0 := dist_triangle x x₀ 0
      _ < 4 * R + 1 / 4 := add_lt_add hx' hx₀'
      _ ≤ 1 / 2 + 1 / 4 := add_le_add h4Rle le_rfl
      _ < 1 := by norm_num
  exact ⟨hI₄sub, hB₄sub⟩

theorem forcedRegional_parent_norms {d : ℕ} (hd : 0 < d)
    {s t₀ R Ct M : ℝ} {x₀ : Space d}
    (h4R : 0 < 4 * R) (hCt : 0 < Ct) (hM : 0 ≤ M) (u : SpaceTime d → ℝ) :
    let I₄ := Ioo (t₀ - (4 * R) ^ (2 * s)) t₀
    let Q₄ := I₄ ×ˢ ball x₀ (4 * R)
    let μ₄ := (volume : Measure (SpaceTime d)).restrict Q₄
    let μI₄ := (volume : Measure ℝ).restrict I₄
    let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
    AEStronglyMeasurable u μ₄ →
    (∀ᵐ z ∂μ₄, |u z| ≤ M) →
    MemLp (fun t => (tail s (2 * R) x₀ u t).toReal) 2 μI₄ →
    (∀ᵐ t ∂μI₄, |(tail s (2 * R) x₀ u t).toReal| ≤ Ct * M) →
    μ₄.real Set.univ = (4 * R) ^ (2 * s) * ((4 * R) ^ (d : ℝ) * V) ∧
    (eLpNorm u 2 μ₄) ^ 2 ≤ ENNReal.ofReal (μ₄.real Set.univ * M ^ 2) ∧
    (eLpNorm (fun t => (tail s (2 * R) x₀ u t).toReal) 2 μI₄) ^ 2 ≤
      ENNReal.ofReal ((4 * R) ^ (2 * s) * Ct ^ 2 * M ^ 2) := by
  intro I₄ Q₄ μ₄ μI₄ V huMeas₄loc hbound₄loc hTailLp hTailReal
  let B₄ := ball x₀ (4 * R)
  have hI₄volume : (volume : Measure ℝ) I₄ =
      ENNReal.ofReal ((4 * R) ^ (2 * s)) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hμI₄real : μI₄.real Set.univ = (4 * R) ^ (2 * s) := by
    rw [measureReal_restrict_apply_univ, Measure.real_def, hI₄volume]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg h4R.le _)
  have hQ₄volume : (volume : Measure (SpaceTime d)) Q₄ =
      ENNReal.ofReal ((4 * R) ^ (2 * s)) *
        (ENNReal.ofReal ((4 * R) ^ (d : ℝ)) *
          (volume : Measure (Space d)) (Metric.ball (0 : Space d) 1)) := by
    change (volume : Measure (SpaceTime d)) (I₄ ×ˢ B₄) = _
    rw [spacetime_volume_eq_prod, Measure.prod_prod, hI₄volume,
      ball_volume_eq_radius_pow hd x₀ h4R]
    simp only [Real.rpow_natCast]
  have hQ₄real : μ₄.real Set.univ =
      (4 * R) ^ (2 * s) * ((4 * R) ^ (d : ℝ) * V) := by
    rw [measureReal_restrict_apply_univ, Measure.real_def, hQ₄volume,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofReal (Real.rpow_nonneg h4R.le _),
      Measure.real_def, V]
  have hQ₄finite : (volume : Measure (SpaceTime d)) Q₄ < ∞ := by
    change (volume : Measure (SpaceTime d)) (I₄ ×ˢ B₄) < ∞
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top measure_ball_lt_top
  let : IsFiniteMeasure μ₄ := isFiniteMeasure_restrict.mpr hQ₄finite.ne
  let : IsFiniteMeasure μI₄ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have huLp₄ : MemLp u 2 μ₄ :=
    MemLp.of_bound huMeas₄loc M
      (by simpa only [Real.norm_eq_abs] using hbound₄loc)
  have huNorm₄ : (eLpNorm u 2 μ₄) ^ 2 ≤
      ENNReal.ofReal (μ₄.real Set.univ * M ^ 2) :=
    forcedRegional_norm_sq_bound μ₄ u huLp₄ M hM hbound₄loc
  have hTailNorm :
      (eLpNorm (fun t => (tail s (2 * R) x₀ u t).toReal) 2 μI₄) ^ 2 ≤
        ENNReal.ofReal ((4 * R) ^ (2 * s) * Ct ^ 2 * M ^ 2) := by
    have hh := forcedRegional_norm_sq_bound μI₄
      (fun t => (tail s (2 * R) x₀ u t).toReal) hTailLp (Ct * M)
      (mul_nonneg hCt.le hM) hTailReal
    calc
      _ ≤ ENNReal.ofReal (μI₄.real Set.univ * (Ct * M) ^ 2) := hh
      _ = ENNReal.ofReal ((4 * R) ^ (2 * s) * Ct ^ 2 * M ^ 2) := by
        rw [hμI₄real]
        congr 1
        ring
  exact ⟨hQ₄real, huNorm₄, hTailNorm⟩

theorem forcedRegional_scaled_energy_budget
    (d : ℕ) {s R Cc Ct V M beta volume₄ : ℝ}
    {uNorm tailNorm smallSource source energy traceNorm : ℝ≥0∞}
    (hR : 0 < R) (hCc : 0 < Cc) (hV : 0 ≤ V)
    (hQ₄real : volume₄ = (4 * R) ^ (2 * s) * ((4 * R) ^ (d : ℝ) * V))
    (huNorm₄ : uNorm ≤ ENNReal.ofReal (volume₄ * M ^ 2))
    (hTailNorm : tailNorm ≤ ENNReal.ofReal ((4 * R) ^ (2 * s) * Ct ^ 2 * M ^ 2))
    (hN₄square : smallSource ^ 2 ≤ source ^ 2)
    (hNsquare : source ^ 2 = ENNReal.ofReal (source.toReal ^ 2))
    (hparent' : traceNorm + energy ≤
      ENNReal.ofReal Cc * ((ENNReal.ofReal ((4 * R) ^ (-2 * s)) * uNorm +
        ENNReal.ofReal ((4 * R) ^ ((d : ℝ) - 2 * s)) * tailNorm) +
          ENNReal.ofReal ((4 * R) ^ beta) * smallSource ^ 2)) :
    let A := (4 : ℝ) ^ (d : ℝ) * (V + Ct ^ 2)
    let B := (4 : ℝ) ^ beta
    let C := Cc * (A + B + 1)
    energy ≤ ENNReal.ofReal (C * (R ^ (d : ℝ) * M ^ 2 +
      R ^ beta * source.toReal ^ 2)) := by
  intro A B C
  have h4R : 0 < 4 * R := by positivity
  have hpowCancel : (4 * R) ^ (-2 * s) * (4 * R) ^ (2 * s) = 1 := by
    rw [← Real.rpow_add h4R]
    rw [show -2 * s + 2 * s = 0 by ring, Real.rpow_zero]
  have hpowTail : (4 * R) ^ ((d : ℝ) - 2 * s) *
      (4 * R) ^ (2 * s) = (4 * R) ^ (d : ℝ) := by
    rw [← Real.rpow_add h4R]
    congr 1
    ring
  have huTerm :
      ENNReal.ofReal ((4 * R) ^ (-2 * s)) * uNorm ≤
        ENNReal.ofReal ((4 * R) ^ (d : ℝ) * V * M ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal ((4 * R) ^ (-2 * s)) *
          ENNReal.ofReal (volume₄ * M ^ 2) :=
        mul_le_mul_of_nonneg_left huNorm₄ (by positivity)
      _ = ENNReal.ofReal (((4 * R) ^ (-2 * s)) *
          (volume₄ * M ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h4R.le _)]
      _ = _ := by
        congr 1
        rw [hQ₄real]
        calc
          (4 * R) ^ (-2 * s) *
              ((4 * R) ^ (2 * s) * ((4 * R) ^ (d : ℝ) * V) * M ^ 2) =
            ((4 * R) ^ (-2 * s) * (4 * R) ^ (2 * s)) *
              (4 * R) ^ (d : ℝ) * V * M ^ 2 := by ring
          _ = (4 * R) ^ (d : ℝ) * V * M ^ 2 := by rw [hpowCancel]; ring
  have htailTerm :
      ENNReal.ofReal ((4 * R) ^ ((d : ℝ) - 2 * s)) *
          tailNorm ≤
        ENNReal.ofReal ((4 * R) ^ (d : ℝ) * Ct ^ 2 * M ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal ((4 * R) ^ ((d : ℝ) - 2 * s)) *
          ENNReal.ofReal ((4 * R) ^ (2 * s) * Ct ^ 2 * M ^ 2) :=
        mul_le_mul_of_nonneg_left hTailNorm (by positivity)
      _ = ENNReal.ofReal (((4 * R) ^ ((d : ℝ) - 2 * s)) *
          ((4 * R) ^ (2 * s) * Ct ^ 2 * M ^ 2)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h4R.le _)]
      _ = _ := by
        congr 1
        calc
          (4 * R) ^ ((d : ℝ) - 2 * s) *
              ((4 * R) ^ (2 * s) * Ct ^ 2 * M ^ 2) =
            ((4 * R) ^ ((d : ℝ) - 2 * s) * (4 * R) ^ (2 * s)) *
              Ct ^ 2 * M ^ 2 := by ring
          _ = (4 * R) ^ (d : ℝ) * Ct ^ 2 * M ^ 2 := by rw [hpowTail]
  have hsourceTerm :
      ENNReal.ofReal ((4 * R) ^ beta) *
          smallSource ^ 2 ≤
        ENNReal.ofReal ((4 * R) ^ beta *
          source.toReal ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal ((4 * R) ^ beta) *
          source ^ 2 :=
        mul_le_mul_of_nonneg_left hN₄square (by positivity)
      _ = ENNReal.ofReal ((4 * R) ^ beta) *
          ENNReal.ofReal (source.toReal ^ 2) := by
        rw [hNsquare]
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h4R.le _)]
  have hsum :
      ((ENNReal.ofReal ((4 * R) ^ (-2 * s)) * uNorm +
          ENNReal.ofReal ((4 * R) ^ ((d : ℝ) - 2 * s)) *
            tailNorm) +
        ENNReal.ofReal ((4 * R) ^ beta) *
          smallSource ^ 2) ≤
      ENNReal.ofReal (((4 * R) ^ (d : ℝ) * (V + Ct ^ 2) * M ^ 2) +
        (4 * R) ^ beta * source.toReal ^ 2) := by
    calc
      _ ≤ ENNReal.ofReal ((4 * R) ^ (d : ℝ) * V * M ^ 2) +
          ENNReal.ofReal ((4 * R) ^ (d : ℝ) * Ct ^ 2 * M ^ 2) +
          ENNReal.ofReal ((4 * R) ^ beta *
            source.toReal ^ 2) := by
        exact add_le_add (add_le_add huTerm htailTerm) hsourceTerm
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have henergy₂ :
      energy ≤
        ENNReal.ofReal (Cc * (((4 * R) ^ (d : ℝ) * (V + Ct ^ 2) * M ^ 2) +
          (4 * R) ^ beta * source.toReal ^ 2)) := by
    have hparentEnergy :
        energy ≤
          ENNReal.ofReal Cc *
            (((ENNReal.ofReal ((4 * R) ^ (-2 * s)) *
                  uNorm +
                ENNReal.ofReal ((4 * R) ^ ((d : ℝ) - 2 * s)) *
                  tailNorm) +
              ENNReal.ofReal ((4 * R) ^ beta) *
                smallSource ^ 2)) := by
      have hnonneg : 0 ≤ traceNorm := by positivity
      exact le_trans (le_add_of_nonneg_left hnonneg) hparent'
    exact hparentEnergy.trans <| calc
      _ ≤ ENNReal.ofReal Cc *
          ENNReal.ofReal (((4 * R) ^ (d : ℝ) * (V + Ct ^ 2) * M ^ 2) +
            (4 * R) ^ beta * source.toReal ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by rw [← ENNReal.ofReal_mul hCc.le]
  have hpowD : (4 * R) ^ (d : ℝ) =
      (4 : ℝ) ^ (d : ℝ) * R ^ (d : ℝ) :=
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le
  have hpowBeta : (4 * R) ^ beta = (4 : ℝ) ^ beta * R ^ beta :=
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hR.le
  have hscaledAbsorb :
      Cc * (((4 * R) ^ (d : ℝ) * (V + Ct ^ 2) * M ^ 2) +
        (4 * R) ^ beta * source.toReal ^ 2) ≤
      C * (R ^ (d : ℝ) * M ^ 2 +
        R ^ beta * source.toReal ^ 2) := by
    dsimp [C, A, B]
    rw [hpowD, hpowBeta]
    have hX : 0 ≤ R ^ (d : ℝ) * M ^ 2 := by positivity
    have hY : 0 ≤ R ^ beta * source.toReal ^ 2 := by
      positivity
    have hA : 0 ≤ (4 : ℝ) ^ (d : ℝ) * (V + Ct ^ 2) := by positivity
    have hB : 0 ≤ (4 : ℝ) ^ beta := by positivity
    have hExtra : 0 ≤ R ^ (d : ℝ) * M ^ 2 +
        R ^ beta * source.toReal ^ 2 := add_nonneg hX hY
    have hInside :
        (4 : ℝ) ^ (d : ℝ) * (V + Ct ^ 2) * (R ^ (d : ℝ) * M ^ 2) +
          (4 : ℝ) ^ beta *
            (R ^ beta * source.toReal ^ 2) ≤
        ((4 : ℝ) ^ (d : ℝ) * (V + Ct ^ 2) + (4 : ℝ) ^ beta + 1) *
          (R ^ (d : ℝ) * M ^ 2 +
            R ^ beta * source.toReal ^ 2) := by
      nlinarith only [hX, hY, hA, hB, hExtra,
        mul_nonneg hA hY, mul_nonneg hB hX]
    have hmain := mul_le_mul_of_nonneg_left hInside hCc.le
    nlinarith only [hmain, hCc]
  exact henergy₂.trans (ENNReal.ofReal_le_ofReal hscaledAbsorb)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
