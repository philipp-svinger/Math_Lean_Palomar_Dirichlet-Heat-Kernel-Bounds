/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RelativeForcedAlmostMinimumLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RelativeOnePhaseError

/-! A vanishing one-phase penalty in the actual relative-energy comparison.
The function convergence and local budgets remain explicit inputs. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Vanishing real phase penalties produce the limiting forced first variation.
The single kernel subsequence is fixed before domains, functions and penalty
sequences. No finiteness of the individual quadratic energies is required.
This is the penalty-removal step, not extraction of minimizers or recovery of
competitors. The unhalved energy has variation `4 * energyForm`. -/
theorem exists_ellipticKernel_relative_onePhase_limit
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (α : ℝ) (D U : Set (Space d)), IsC1AlphaDomain α D → α ∈ Ioo 0 1 →
        Bornology.IsBounded D → MeasurableSet U → closure D ⊆ U →
        ∀ δ : ℝ, 0 < δ → (∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) →
        ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
          (∀ n, AEMeasurable (un n) volume) → AEMeasurable u volume →
          Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0) →
          ∀ B L T : ℝ≥0∞, B < ⊤ → L < ⊤ → T < ⊤ →
            (∀ n, fractionalEnergy s D U (un n) ≤ B) →
            (∀ n, eLpNorm (un n) 2 ((volume : Measure (Space d)).restrict D) ≤ L) →
            (∀ n, weightedTailNorm s (un n) ≤ T) →
            ∀ (f : ℕ → Lp ℝ 2 (volume.restrict D))
              (fInf : Lp ℝ 2 (volume.restrict D)),
              (∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
                Tendsto (fun n => ℓ (f n)) atTop (𝓝 (ℓ fInf))) →
              ∀ (κ : ℝ) (ε M : ℕ → ℝ), Tendsto ε atTop (𝓝 0) →
                (∀ n, 0 ≤ M n) → Tendsto M atTop (𝓝 0) →
                (∀ n, ∀ w : HsZero d s D, ∀ c : ℝ, 0 ≤
                  ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
                    energyIntegrand (fun _ : ℝ => Kn n) 0
                      (fun x => un n x + c * Hs.toL2 s (w : Hs d s) x)
                      (fun x => un n x + c * Hs.toL2 s (w : Hs d s) x) z -
                      energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) -
                    κ * ∫ x in D, f n x *
                      ((un n x + c * Hs.toL2 s (w : Hs d s) x) - un n x)) +
                    M n * ((volume (D ∩ {x | 0 < un n x +
                      c * Hs.toL2 s (w : Hs d s) x})).toReal -
                      (volume (D ∩ {x | 0 < un n x})).toReal) + ε n) →
                MemLocalEnergy s D U u ∧ weightedTailNorm s u < ⊤ ∧
                  ∀ w : HsZero d s D,
                    Integrable (energyIntegrand (fun _ : ℝ => Kinf) 0 u
                      (Hs.toL2 s (w : Hs d s))) volume ∧
                    Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
                      (volume.restrict D) ∧
                    4 * energyForm (fun _ : ℝ => Kinf) 0 u
                      (Hs.toL2 s (w : Hs d s)) =
                      κ * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hlimit⟩ :=
    exists_ellipticKernel_relative_almost_minimum_limit hd hs0 hs1 hlower
      hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro α D U hD hα hb hU hDU δ hδ hsep un u hmeasn hmeas hconv
    B L T hB hL hT henergy hL2 htail f fInf hweak κ ε M hε hM hMt hmin
  apply hlimit α D U hD hα hb hU hDU δ hδ hsep un u hmeasn hmeas hconv
    B L T hB hL hT henergy hL2 htail f fInf hweak κ
      (fun n => ε n + M n * volume.real D)
  · simpa only [zero_mul, zero_add] using hε.add (hMt.mul_const (volume.real D))
  · intro n w c
    have hp := onePhase_penalty_difference_le D hb (un n)
      (fun x => un n x + c * Hs.toL2 s (w : Hs d s) x) (M n) (hM n)
    linarith only [hmin n w c, hp]

end MathLeanDirichletHeatKernelBounds.Internal
