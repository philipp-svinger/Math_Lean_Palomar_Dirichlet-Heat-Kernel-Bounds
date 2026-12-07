/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedSmoothKernelPairingConvergence

/-! One comparable-kernel subsequence gives convergence of the actual local
energy pairings for every smooth supported test and weighted-convergent input. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The kernel subsequence and limiting kernel are chosen before all domains,
local-energy inputs and smooth tests. Local-energy membership of the limit
is an honest premise here; extracting limits of minimizers is a separate
compactness step. No convergence in absolute kernel difference is assumed. -/
theorem exists_ellipticKernel_weighted_smooth_energy_subsequence
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (D U : Set (Space d)), Bornology.IsBounded D → MeasurableSet D →
        MeasurableSet U → closure D ⊆ U →
        ∀ δ : ℝ, 0 < δ → (∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) →
        ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
          (∀ n, MemLocalEnergy s D U (un n)) → MemLocalEnergy s D U u →
          (∀ n, AEMeasurable (un n) ((volume : Measure (Space d)).restrict Uᶜ)) →
          AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ) →
          (∀ n, weightedTailNorm s (un n) < ⊤) → weightedTailNorm s u < ⊤ →
          Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0) →
          ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
            Function.support φ ⊆ D →
            Tendsto (fun n => energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) φ)
              atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 u φ)) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hpair⟩ :=
    exists_ellipticKernel_weighted_smooth_pairing_subsequence hd hs0 hs1 hlower
      hlowerupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro D U hD hDmeas hU hDU δ hδ hsep un u hun hu hextn hext htailn htail
    hconv φ hφ hcompact hsupport
  have hgn : ∀ n, AEMeasurable (un n) volume := fun n =>
    localEnergy_aemeasurable_global s D U (un n) (hun n) (hextn n)
  have hg := localEnergy_aemeasurable_global s D U u hu hext
  have hn (n : ℕ) := local_energy_smooth_kernel_identity hd hs0 hs1 hlower
    hlowerupper D U hD hDmeas hU hDU δ hδ hsep (Kn (σ n)) (hK (σ n))
    (htrans (σ n)) (un (σ n)) φ (hun (σ n)) (hextn (σ n)) (htailn (σ n))
    hφ hcompact hsupport
  have hlim := local_energy_smooth_kernel_identity hd hs0 hs1 hlower hlowerupper
    D U hD hDmeas hU hDU δ hδ hsep Kinf hKinf htransInf u φ hu hext htail
    hφ hcompact hsupport
  have htwice : Tendsto
      (fun n => 2 * energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) φ)
      atTop (𝓝 (2 * energyForm (fun _ : ℝ => Kinf) 0 u φ)) := by
    simpa only [(hn _).2, hlim.2] using
      (hpair un u hgn hg htailn htail hconv φ hφ hcompact).2.2
  have hhalf := htwice.const_mul (1 / 2 : ℝ)
  simpa only [← mul_assoc, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    using hhalf

end MathLeanDirichletHeatKernelBounds.Internal
