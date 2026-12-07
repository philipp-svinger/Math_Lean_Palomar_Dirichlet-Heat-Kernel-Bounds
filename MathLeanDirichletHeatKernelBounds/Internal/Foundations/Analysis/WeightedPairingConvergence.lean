/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailRealIntegral
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedL1PairingConvergence

/-! Pairing convergence for the literal project weighted tail and uniformly
decaying varying tests. No PDE or Sobolev assumption is involved. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Strong convergence in the actual weighted tail norm and pointwise
convergence of tests with a common reciprocal-weight bound imply convergence
of their integral pairings. All prelimit and limit pairings are integrable.
This holds in every dimension and for every real order. -/
theorem integral_mul_tendsto_of_weightedTailNorm_tendsto_zero
    {d : ℕ} (s : ℝ)
    (uSeq : ℕ → Space d → ℝ) (u : Space d → ℝ)
    (FSeq : ℕ → Space d → ℝ) (F : Space d → ℝ)
    (huSeq : ∀ n, AEMeasurable (uSeq n) volume) (hu : AEMeasurable u volume)
    (huSeqFinite : ∀ n, weightedTailNorm s (uSeq n) < ⊤)
    (huFinite : weightedTailNorm s u < ⊤)
    (hstrong : Tendsto (fun n => weightedTailNorm s (fun x => uSeq n x - u x))
      atTop (𝓝 0))
    (hFSeq : ∀ n, AEMeasurable (FSeq n) volume) (hF : AEMeasurable F volume)
    (C : ℝ) (hC : 0 ≤ C)
    (hFSeqBound : ∀ n x, |FSeq n x| ≤ C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
    (hFBound : ∀ x, |F x| ≤ C / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))
    (hFlimit : ∀ x, Tendsto (fun n => FSeq n x) atTop (𝓝 (F x))) :
    (∀ n, Integrable (fun x => uSeq n x * FSeq n x) volume) ∧
      Integrable (fun x => u x * F x) volume ∧
      Tendsto (fun n => ∫ x, uSeq n x * FSeq n x) atTop
        (𝓝 (∫ x, u x * F x)) := by
  let w : Space d → ℝ := fun x => ((1 + ‖x‖) ^ ((d : ℝ) + 2 * s))⁻¹
  have hwPoint (x : Space d) : 0 ≤ w x :=
    (inv_pos.mpr (Real.rpow_pos_of_pos
      (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)) _)).le
  have hw : 0 ≤ᵐ[(volume : Measure (Space d))] w := Eventually.of_forall hwPoint
  have hWeightedU : Integrable (fun x => |u x| * w x) volume := by
    simpa only [w, div_eq_mul_inv] using
      integrable_weightedTailIntegrand s u hu huFinite
  have hDiffMeas (n : ℕ) : AEMeasurable (fun x => uSeq n x - u x) volume :=
    (huSeq n).sub hu
  have hDiffFinite (n : ℕ) : weightedTailNorm s (fun x => uSeq n x - u x) < ⊤ :=
    weightedTailNorm_sub_lt_top s (uSeq n) u (huSeq n) hu (huSeqFinite n) huFinite
  have hWeightedDiff (n : ℕ) : Integrable (fun x => |uSeq n x - u x| * w x) volume := by
    simpa only [w, div_eq_mul_inv] using
      integrable_weightedTailIntegrand s (fun x => uSeq n x - u x) (hDiffMeas n) (hDiffFinite n)
  have hDiffIntegral := weightedTailNorm_tendsto_zero_integral s
    (fun n x => uSeq n x - u x) hDiffMeas hDiffFinite hstrong
  have hWeightedDiffTendsto :
      Tendsto (fun n => ∫ x, |uSeq n x - u x| * w x) atTop (𝓝 0) := by
    simpa only [w, div_eq_mul_inv] using hDiffIntegral
  have hSeqBounds : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)), |FSeq n x| ≤ C * w x := by
    intro n
    exact Eventually.of_forall fun x => by
      simpa only [w, div_eq_mul_inv] using hFSeqBound n x
  have hLimitBounds (x : Space d) : |F x| ≤ C * w x := by
    simpa only [w, div_eq_mul_inv] using hFBound x
  have hLimitMajorant : ∀ᵐ x ∂(volume : Measure (Space d)),
      ‖u x * F x‖ ≤ C * (|u x| * w x) := by
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |u x| * |F x| ≤ |u x| * (C * w x) :=
          mul_le_mul_of_nonneg_left (hLimitBounds x) (abs_nonneg _)
        _ = C * (|u x| * w x) := mul_left_comm _ _ _
  have hLimitIntegrable : Integrable (fun x => u x * F x) volume :=
    (hWeightedU.const_mul C).mono'
      (hu.aestronglyMeasurable.mul hF.aestronglyMeasurable) hLimitMajorant
  have hPairings := integrable_pairings_and_tendsto_of_weightedL1
    (μ := (volume : Measure (Space d))) (u := u) (uSeq := uSeq)
    (F := F) (FSeq := FSeq) (w := w) (C := C)
    hC hw hu.aestronglyMeasurable (fun n => (huSeq n).aestronglyMeasurable)
    hF.aestronglyMeasurable (fun n => (hFSeq n).aestronglyMeasurable)
    hWeightedU hWeightedDiff hWeightedDiffTendsto hSeqBounds (Eventually.of_forall hFlimit)
  exact ⟨hPairings.1, hLimitIntegrable, hPairings.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal
