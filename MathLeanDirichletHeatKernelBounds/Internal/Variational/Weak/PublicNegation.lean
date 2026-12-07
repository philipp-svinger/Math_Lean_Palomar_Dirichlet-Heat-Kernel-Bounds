/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Negation preserves the literal buffered public weak-solution class and
its equation for every admissible public test. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem energyForm_neg_left (K : Kernel d) (t : ℝ)
    (v w : Space d → ℝ) :
    energyForm K t (fun x => -v x) w = -energyForm K t v w := by
  unfold energyForm
  have hinner (x : Space d) :
      (∫ y,
        ((-v x) - (-v y)) * (w x - w y) * (K t x y).toReal) =
      -(∫ y, (v x - v y) * (w x - w y) * (K t x y).toReal) := by
    have hpoint :
        (fun y : Space d =>
          ((-v x) - (-v y)) * (w x - w y) * (K t x y).toReal) =
        (fun y => -((v x - v y) * (w x - w y) * (K t x y).toReal)) := by
      funext y
      ring
    rw [hpoint, integral_neg]
  have houter :
      (fun x : Space d =>
        ∫ y, ((-v x) - (-v y)) * (w x - w y) * (K t x y).toReal) =
      (fun x => -(∫ y, (v x - v y) * (w x - w y) * (K t x y).toReal)) := by
    funext x
    exact hinner x
  rw [houter, integral_neg]
  ring

/-- Negating both the solution and source preserves the literal public weak
solution predicate, including every integrability and test requirement. -/
theorem publicWeak_neg (s : ℝ) (K : Kernel d)
    (I : Set ℝ) (D : Set (Space d)) (u f : SpaceTime d → ℝ)
    (h : IsWeakSolution s K I D u f) :
    IsWeakSolution s K I D (fun z => -u z) (fun z => -f z) := by
  rcases h with ⟨hI, hD, hDb, huMeas, hfMeas, hInf, hTwo,
    ⟨U, hU, hDU, hLocalEnergy⟩, hTail, hEquation⟩
  let uRep := huMeas.mk u
  have huRepMeas : Measurable uRep := huMeas.measurable_mk
  have huRepAE : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)] uRep :=
    huMeas.ae_eq_mk
  have huD : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)] uRep :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono_right (fun _ _ => Set.mem_univ _)) huRepAE
  have hnegD : (fun z => -u z) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
      (fun z => (-1 : ℝ) * uRep z) := by
    filter_upwards [huD] with z hz
    rw [hz]
    ring
  have hnorm (q : ℝ≥0∞) :
      mixedLpNorm q 2 I D (fun z => -u z) = mixedLpNorm q 2 I D u := by
    calc
      _ = mixedLpNorm q 2 I D (fun z => (-1 : ℝ) * uRep z) :=
        mixedLpNorm_congr_ae q 2 I D hnegD
      _ = ‖(-1 : ℝ)‖ₑ * mixedLpNorm q 2 I D uRep :=
        mixedLpNorm_smul q 2 I D (-1) uRep huRepMeas
      _ = mixedLpNorm q 2 I D uRep := by simp
      _ = mixedLpNorm q 2 I D u :=
        (mixedLpNorm_congr_ae q 2 I D huD).symm
  have henergyPoint (t : ℝ) :
      fractionalEnergy s D U (fun x => -u (t, x)) =
        fractionalEnergy s D U (fun x => u (t, x)) := by
    rw [show (fun x : Space d => -u (t, x)) =
        (fun x => (-1 : ℝ) * u (t, x)) by
          funext x
          ring]
    rw [fractionalEnergy_smul]
    simp
  have hLocalEnergyNeg :
      (∫⁻ t in I, fractionalEnergy s D U (fun x => -u (t, x))) <
        (∞ : ℝ≥0∞) := by
    calc
      _ = ∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x)) := by
        apply lintegral_congr_ae
        exact Filter.Eventually.of_forall henergyPoint
      _ < (∞ : ℝ≥0∞) := hLocalEnergy
  have htailPoint (t : ℝ) :
      weightedTailNorm s (fun x => -u (t, x)) =
        weightedTailNorm s (fun x => u (t, x)) := by
    rw [show (fun x : Space d => -u (t, x)) =
        (fun x => (-1 : ℝ) * u (t, x)) by
          funext x
          ring]
    rw [weightedTailNorm_smul]
    simp
  have hTailNeg :
      (∫⁻ t in I, weightedTailNorm s (fun x => -u (t, x))) <
        (∞ : ℝ≥0∞) := by
    calc
      _ = ∫⁻ t in I, weightedTailNorm s (fun x => u (t, x)) := by
        apply lintegral_congr_ae
        exact Filter.Eventually.of_forall htailPoint
      _ < (∞ : ℝ≥0∞) := hTail
  refine ⟨hI, hD, hDb, huMeas.neg, hfMeas.neg, ?_, ?_,
    ⟨U, hU, hDU, hLocalEnergyNeg⟩, hTailNeg, ?_⟩
  · rw [hnorm]
    exact hInf
  · rw [hnorm]
    exact hTwo
  · intro φ φt hφ
    rcases hEquation φ φt hφ with ⟨hTime, hSource, hTriple, hWeak⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [Pi.neg_def, neg_mul] using hTime.neg
    · simpa only [Pi.neg_def, neg_mul] using hSource.neg
    · have htripleAlgebra :
          (fun z : ℝ × Space d × Space d =>
            -((u (z.1, z.2.1) - u (z.1, z.2.2)) *
              (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
              (K z.1 z.2.1 z.2.2).toReal)) =
          (fun z =>
            ((-u (z.1, z.2.1)) - (-u (z.1, z.2.2))) *
              (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
              (K z.1 z.2.1 z.2.2).toReal) := by
        funext z
        ring
      exact hTriple.neg.congr (Filter.Eventually.of_forall fun z =>
        congrFun htripleAlgebra z)
    · have htimeNeg :
          (∫ t in I, ∫ x in D, (-u (t, x)) * φt (t, x)) =
            -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) := by
        simp only [neg_mul, integral_neg]
      have hsourceNeg :
          (∫ t in I, ∫ x in D, (-f (t, x)) * φ (t, x)) =
            -(∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) := by
        simp only [neg_mul, integral_neg]
      have hformTime :
          (fun t : ℝ => energyForm K t (fun x => -u (t, x))
            (fun x => φ (t, x))) =
          (fun t => -energyForm K t (fun x => u (t, x))
            (fun x => φ (t, x))) := by
        funext t
        exact energyForm_neg_left K t (fun x => u (t, x))
          (fun x => φ (t, x))
      have henergyNeg :
          (∫ t in I, energyForm K t (fun x => -u (t, x))
            (fun x => φ (t, x))) =
            -(∫ t in I, energyForm K t (fun x => u (t, x))
              (fun x => φ (t, x))) := by
        calc
          _ = ∫ t in I, -energyForm K t (fun x => u (t, x))
                (fun x => φ (t, x)) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun t => congrFun hformTime t
          _ = _ := by rw [integral_neg]
      rw [htimeNeg, henergyNeg, hsourceNeg]
      calc
        -(-(∫ t in I, ∫ x in D, u (t, x) * φt (t, x))) +
            -(∫ t in I, energyForm K t (fun x => u (t, x))
              (fun x => φ (t, x))) =
            -(-(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
              ∫ t in I, energyForm K t (fun x => u (t, x))
                (fun x => φ (t, x))) := by ring
        _ = -(∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) :=
          congrArg (fun a : ℝ => -a) hWeak

end MathLeanDirichletHeatKernelBounds.Internal.Variational
