/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedSmoothEnergyConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.UniformEnergySmoothDensity

/-! Actual convergence against supported Hˢ tests, with the local-energy
budgets of both the sequence and its limit stated explicitly. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- One kernel subsequence works for all bounded regular test domains and all
weighted-convergent local-energy data with a common local budget. The smooth
pairing convergence is produced, then extended using a single approximating
test for the entire sequence. This does not extract the first-input sequence
or establish its limit's local-energy membership and bounds. -/
theorem exists_ellipticKernel_weighted_hs_energy_subsequence
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (α : ℝ) (D U : Set (Space d)), IsC1AlphaDomain α D → α ∈ Ioo 0 1 →
        Bornology.IsBounded D → MeasurableSet U → closure D ⊆ U →
        ∀ δ : ℝ, 0 < δ → (∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) →
        ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ)
          (hun : ∀ n, MemLocalEnergy s D U (un n)) (hu : MemLocalEnergy s D U u),
          (∀ n, AEMeasurable (un n) ((volume : Measure (Space d)).restrict Uᶜ)) →
          AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ) →
          (∀ n, weightedTailNorm s (un n) < ⊤) → weightedTailNorm s u < ⊤ →
          Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0) →
          ∀ M : ℝ, 0 ≤ M →
            (∀ n, (fractionalEnergy s D U (un n)).toReal ^ (1 / 2 : ℝ) ≤ M) →
            (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) ≤ M →
            (∀ n, ‖(hun n).2.1.toLp (un n)‖ ≤ M) → ‖hu.2.1.toLp u‖ ≤ M →
            (∀ n, (weightedTailNorm s (un n)).toReal ≤ M) →
            (weightedTailNorm s u).toReal ≤ M →
            ∀ (v : Space d → ℝ), MemHs s v →
              (∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0) →
              Tendsto (fun n => energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) v)
                atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 u v)) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hsmooth⟩ :=
    exists_ellipticKernel_weighted_smooth_energy_subsequence hd hs0 hs1 hlower
      hlowerupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro α D U hD hα hb hU hDU δ hδ hsep un u hun hu hextn hext htailn htail
    hconv M hM henergyn henergy hlocaln hlocal hbudgetn hbudget
  apply localEnergy_tendsto_of_smooth_tests hd hs0 hs1 hD hα hb hlower hlowerupper
    U hU hDU δ hδ hsep M hM
    (fun n _ => Kn (σ n)) (fun _ => Kinf) (fun n => hK (σ n)) hKinf
    (fun _ => 0) 0 (fun n => un (σ n)) u (fun n => hun (σ n)) hu
    (fun n => hextn (σ n)) hext (fun n => htailn (σ n)) htail
    (fun n => henergyn (σ n)) henergy (fun n => hlocaln (σ n)) hlocal
    (fun n => hbudgetn (σ n)) hbudget
  intro φ hφ hcompact hsupport
  exact hsmooth D U hb hD.1.measurableSet hU hDU δ hδ hsep un u hun hu
    hextn hext htailn htail hconv φ hφ hcompact
    ((subset_tsupport φ).trans hsupport)

end MathLeanDirichletHeatKernelBounds.Internal
