/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedHsEnergyConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyWeightedLimit

/-! Kernel energy stability from actual uniform local budgets and strong
weighted-tail convergence, with the limit's membership and bounds produced. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- One comparable-kernel subsequence gives actual energy convergence against
all supported Hˢ tests. Uniform budgets are imposed on the sequence only;
the limit's local-energy membership, finite tail and bounds are proved from
strong weighted convergence. An auxiliary almost-everywhere subsequence is
used only to prove these bounds and does not change the chosen kernel
subsequence. Extraction of the original function sequence is not claimed. -/
theorem exists_ellipticKernel_weighted_budget_energy_subsequence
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
        ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
          (∀ n, AEMeasurable (un n) volume) → AEMeasurable u volume →
          Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0) →
          ∀ B L T : ℝ≥0∞, B < ⊤ → L < ⊤ → T < ⊤ →
            (∀ n, fractionalEnergy s D U (un n) ≤ B) →
            (∀ n, eLpNorm (un n) 2 ((volume : Measure (Space d)).restrict D) ≤ L) →
            (∀ n, weightedTailNorm s (un n) ≤ T) →
            MemLocalEnergy s D U u ∧ weightedTailNorm s u < ⊤ ∧
              ∀ (v : Space d → ℝ), MemHs s v →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0) →
                Tendsto (fun n => energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) v)
                  atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 u v)) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hpair⟩ :=
    exists_ellipticKernel_weighted_hs_energy_subsequence hd hs0 hs1 hlower
      hlowerupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro α D U hD hα hb hU hDU δ hδ hsep un u hmeasn hmeas hconv
    B L T hB hL hT henergyn hL2n htailn
  have hlimit := memLocalEnergy_of_weightedTailNorm_tendsto_of_uniform_budgets
    s D U un u hmeasn hmeas hconv B L T henergyn hL2n htailn hB hL hT
  let hun : ∀ n, MemLocalEnergy s D U (un n) := fun n =>
    ⟨(hmeasn n).restrict (s := U),
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 ((hL2n n).trans_lt hL),
      (henergyn n).trans_lt hB⟩
  let M : ℝ := B.toReal ^ (1 / 2 : ℝ) + L.toReal + T.toReal
  have hroot : 0 ≤ B.toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbounds (f : Space d → ℝ) (hf : MemLocalEnergy s D U f)
      (hfe : fractionalEnergy s D U f ≤ B)
      (hfl : eLpNorm f 2 ((volume : Measure (Space d)).restrict D) ≤ L)
      (hft : weightedTailNorm s f ≤ T) :
      (fractionalEnergy s D U f).toReal ^ (1 / 2 : ℝ) ≤ M ∧
        ‖hf.2.1.toLp f‖ ≤ M ∧ (weightedTailNorm s f).toReal ≤ M := by
    have he : (fractionalEnergy s D U f).toReal ^ (1 / 2 : ℝ) ≤
        B.toReal ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hB.ne hfe)
        (by norm_num)
    have hl : ‖hf.2.1.toLp f‖ ≤ L.toReal := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono hL.ne hfl
    have ht : (weightedTailNorm s f).toReal ≤ T.toReal :=
      ENNReal.toReal_mono hT.ne hft
    have hln : 0 ≤ L.toReal := ENNReal.toReal_nonneg
    have htn : 0 ≤ T.toReal := ENNReal.toReal_nonneg
    dsimp [M]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hn (n : ℕ) := hbounds (un n) (hun n) (henergyn n) (hL2n n) (htailn n)
  have hu := hbounds u hlimit.1 hlimit.2.1 hlimit.2.2.1 hlimit.2.2.2.1
  refine ⟨hlimit.1, hlimit.2.2.2.2, ?_⟩
  exact hpair α D U hD hα hb hU hDU δ hδ hsep un u hun hlimit.1
    (fun n => (hmeasn n).restrict (s := Uᶜ)) (hmeas.restrict (s := Uᶜ))
    (fun n => (htailn n).trans_lt hT) hlimit.2.2.2.2 hconv M hM
    (fun n => (hn n).1) hu.1 (fun n => (hn n).2.1) hu.2.1
    (fun n => (hn n).2.2) hu.2.2

end MathLeanDirichletHeatKernelBounds.Internal
