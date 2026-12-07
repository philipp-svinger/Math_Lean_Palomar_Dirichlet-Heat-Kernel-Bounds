/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalRelativeEnergyVariation

/-! The scalar error contributed by the actual one-phase penalty.

The phase term is kept literal. Its bound uses finite volume of the bounded
comparison domain, without measurability of either positivity set. The forced
variation uses the integral of the quadratic difference, so neither separate
active quadratic energy of the local input is required to be finite.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The actual phase penalty difference is bounded by the penalty times the
finite volume of the domain. Both functions are unrestricted pointwise maps;
in particular their positivity sets need not be measurable. -/
theorem onePhase_penalty_difference_le
    (D : Set (Space d)) (hD : Bornology.IsBounded D)
    (u v : Space d → ℝ) (M : ℝ) (hM : 0 ≤ M) :
    M * ((volume (D ∩ {x | 0 < v x})).toReal -
      (volume (D ∩ {x | 0 < u x})).toReal) ≤ M * volume.real D := by
  have hDfinite : (volume : Measure (Space d)) D ≠ ∞ := hD.measure_lt_top.ne
  have hphase (a : Space d → ℝ) :
      0 ≤ (volume (D ∩ {x | 0 < a x})).toReal ∧
        (volume (D ∩ {x | 0 < a x})).toReal ≤ volume.real D := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    exact ENNReal.toReal_mono hDfinite (measure_mono inter_subset_left)
  apply mul_le_mul_of_nonneg_left _ hM
  exact (sub_le_self _ (hphase u).1).trans (hphase v).2

/-- A literal relative one-phase almost-comparison yields the forced quadratic
variation with scalar error `ε + M * volume.real D`. The energy is unhalved,
`M` is real and nonnegative, and `κ` and `ε` are unrestricted real numbers.
No separate energy or forcing integral of `u` is assumed finite. -/
theorem localEnergy_forced_variation_nonneg_of_relative_onePhase_comparison
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D))
    (κ ε M : ℝ) (hM : 0 ≤ M)
    (hmin : ∀ c : ℝ, 0 ≤
      ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t (fun x => u x + c * w x) (fun x => u x + c * w x) z -
          energyIntegrand K t u u z) -
        κ * ∫ x in D, f x * ((u x + c * w x) - u x)) +
      M * ((volume (D ∩ {x | 0 < u x + c * w x})).toReal -
        (volume (D ∩ {x | 0 < u x})).toReal) + ε) :
    ∀ c : ℝ, 0 ≤ 4 * c * energyForm K t u w +
      2 * c ^ 2 * energyForm K t w w - κ * c * (∫ x in D, f x * w x) +
        (ε + M * volume.real D) := by
  intro c
  have h := hmin c
  have hrelative := (localEnergy_forced_relative_increment hd hs hK hlower hupper
    t D U hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero f hf κ c).2.2
  rw [hrelative] at h
  have hphase := onePhase_penalty_difference_le D hD u
    (fun x => u x + c * w x) M hM
  calc
    0 ≤ (4 * c * energyForm K t u w + 2 * c ^ 2 * energyForm K t w w -
        κ * c * (∫ x in D, f x * w x)) +
        M * ((volume (D ∩ {x | 0 < u x + c * w x})).toReal -
          (volume (D ∩ {x | 0 < u x})).toReal) + ε := h
    _ ≤ (4 * c * energyForm K t u w + 2 * c ^ 2 * energyForm K t w w -
        κ * c * (∫ x in D, f x * w x)) + M * volume.real D + ε :=
      add_le_add (add_le_add le_rfl hphase) le_rfl
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal
