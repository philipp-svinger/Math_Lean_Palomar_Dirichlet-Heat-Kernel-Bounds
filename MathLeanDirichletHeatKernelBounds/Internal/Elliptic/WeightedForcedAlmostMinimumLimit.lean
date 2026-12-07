/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedBudgetEnergyConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedAlmostMinimumLimit

/-! Fixed-domain forced almost-minimum stability with energy convergence produced
from actual uniform local budgets and strong weighted convergence. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

open Variational

/-- One kernel subsequence works for all fixed-domain almost-minimum sequences.
The limit's local-energy membership and test-energy convergence are produced.
The original function convergence and finite active energies of the actual
interaction lifts remain hypotheses. The unhalved functional retains arbitrary
forcing coefficient `κ`, giving the literal equation `4 * energyForm = κ * F`.
This does not assert growing-domain or infinite-total-energy compactness. -/
theorem exists_ellipticKernel_forced_almost_minimum_limit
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
        ∀ (g : ℕ → InteractionLift d s D) (u : Space d → ℝ),
          AEMeasurable u volume →
          Tendsto (fun n => weightedTailNorm s (fun x => g n x - u x)) atTop (𝓝 0) →
          ∀ B L T : ℝ≥0∞, B < ⊤ → L < ⊤ → T < ⊤ →
            (∀ n, fractionalEnergy s D U (g n) ≤ B) →
            (∀ n, eLpNorm (g n) 2 ((volume : Measure (Space d)).restrict D) ≤ L) →
            (∀ n, weightedTailNorm s (g n) ≤ T) →
            ∀ (f : ℕ → Lp ℝ 2 (volume.restrict D))
              (fInf : Lp ℝ 2 (volume.restrict D)),
              (∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
                Tendsto (fun n => ℓ (f n)) atTop (𝓝 (ℓ fInf))) →
              ∀ (κ : ℝ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) →
                (∀ n, ∀ z : HsZero d s D,
                  ((∫ p in (Dᶜ ×ˢ Dᶜ)ᶜ,
                      energyIntegrand (fun _ : ℝ => Kn n) 0 (g n) (g n) p) -
                    κ * ∫ x in D, f n x * g n x) ≤
                  ((∫ p in (Dᶜ ×ˢ Dᶜ)ᶜ,
                      energyIntegrand (fun _ : ℝ => Kn n) 0
                        (fun x => g n x + Hs.toL2 s (z : Hs d s) x)
                        (fun x => g n x + Hs.toL2 s (z : Hs d s) x) p) -
                    κ * ∫ x in D, f n x *
                      (g n x + Hs.toL2 s (z : Hs d s) x)) + ε n) →
                MemLocalEnergy s D U u ∧ weightedTailNorm s u < ⊤ ∧
                  ∀ w : HsZero d s D,
                    Integrable (energyIntegrand (fun _ : ℝ => Kinf) 0 u
                      (Hs.toL2 s (w : Hs d s))) volume ∧
                    Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
                      (volume.restrict D) ∧
                    4 * energyForm (fun _ : ℝ => Kinf) 0 u
                      (Hs.toL2 s (w : Hs d s)) =
                      κ * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hbudget⟩ :=
    exists_ellipticKernel_weighted_budget_energy_subsequence hd hs0 hs1 hlower
      hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro α D U hD hα hb hU hDU δ hδ hsep g u hmeas hconv
    B L T hB hL hT henergy hL2 htail f fInf hweak κ ε hε hmin
  have hmeasn (n : ℕ) : AEMeasurable (g n : Space d → ℝ) volume := by
    simpa only [Measure.restrict_univ] using (g n).localEnergy.1
  obtain ⟨hu, hutail, hpair⟩ := hbudget α D U hD hα hb hU hDU δ hδ hsep
    (fun n => (g n : Space d → ℝ)) u hmeasn hmeas hconv
    B L T hB hL hT henergy hL2 htail
  have hlimit := forced_almost_minimum_firstVariation_limit hd hD.1.measurableSet
    hlower hupper (fun n => Kn (σ n)) (fun n => hK (σ n))
    (fun n => g (σ n)) u (fun _ : ℝ => Kinf)
    (fun n => f (σ n)) fInf (fun ℓ => (hweak ℓ).comp hσ.tendsto_atTop)
    κ (fun n => ε (σ n)) (hε.comp hσ.tendsto_atTop)
    (fun n => hmin (σ n))
    (fun w => hpair (Hs.toL2 s (w : Hs d s))
      (Hs.memHs_rep s (w : Hs d s)) (HsZero.exterior_ae_zero s D w))
  refine ⟨hu, hutail, fun w => ?_⟩
  exact ⟨localEnergy_testPair_integrable hd hs0 hKinf hlower hupper 0 D U
      hb hD.1.measurableSet hU hDU δ hδ hsep u (Hs.toL2 s (w : Hs d s)) hu
      (hmeas.restrict (s := Uᶜ)) hutail (Hs.memHs_rep s (w : Hs d s))
      (HsZero.exterior_ae_zero s D w),
    (hlimit w).2.1, (hlimit w).2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal
