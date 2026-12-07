/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedBudgetEnergyConvergence

/-! One kernel subsequence works for eventual local budgets. Altering a finite
prefix inside this proof does not change the functions in the conclusion. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The kernel subsequence is chosen before every domain and function sequence.
Eventual local energy, L² and tail budgets suffice for convergence against all
supported Hˢ tests; no finite energy is required for the discarded prefix. -/
theorem exists_ellipticKernel_weighted_eventual_budget_energy_subsequence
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
            (∀ᶠ n : ℕ in atTop, fractionalEnergy s D U (un n) ≤ B ∧
              eLpNorm (un n) 2 ((volume : Measure (Space d)).restrict D) ≤ L ∧
              weightedTailNorm s (un n) ≤ T) →
            MemLocalEnergy s D U u ∧ weightedTailNorm s u < ⊤ ∧
              ∀ (v : Space d → ℝ), MemHs s v →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0) →
                Tendsto (fun n => energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) v)
                  atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 u v)) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hpair⟩ :=
    exists_ellipticKernel_weighted_budget_energy_subsequence
      hd hs0 hs1 hlower hlowerupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro α D U hD hα hb hU hDU δ hδ hsep un u hmeasn hmeas hconv
    B L T hB hL hT hbudget
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hbudget
  let w : ℕ → Space d → ℝ := fun n => if N ≤ n then un n else 0
  have hwmeas (n : ℕ) : AEMeasurable (w n) (volume : Measure (Space d)) := by
    by_cases hn : N ≤ n
    · simpa only [w, ite_eq_left hn] using hmeasn n
    · simp only [w, ite_eq_right hn]
      exact aemeasurable_const
  have hwenergy (n : ℕ) : fractionalEnergy s D U (w n) ≤ B := by
    by_cases hn : N ≤ n
    · simpa only [w, ite_eq_left hn] using (hN n hn).1
    · simp [w, hn, fractionalEnergy]
  have hwL2 (n : ℕ) : eLpNorm (w n) 2 ((volume : Measure (Space d)).restrict D) ≤ L := by
    by_cases hn : N ≤ n
    · simpa only [w, ite_eq_left hn] using (hN n hn).2.1
    · simp [w, hn]
  have hwtail (n : ℕ) : weightedTailNorm s (w n) ≤ T := by
    by_cases hn : N ≤ n
    · simpa only [w, ite_eq_left hn] using (hN n hn).2.2
    · simp [w, hn, weightedTailNorm]
  have hwconv : Tendsto (fun n => weightedTailNorm s (fun x => w n x-u x))
      atTop (𝓝 0) := by
    apply hconv.congr'
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    simp only [w, ite_eq_left hn]
  obtain ⟨hlocal, htail, htests⟩ :=
    hpair α D U hD hα hb hU hDU δ hδ hsep w u hwmeas hmeas hwconv
      B L T hB hL hT hwenergy hwL2 hwtail
  refine ⟨hlocal, htail, ?_⟩
  intro v hv hsupport
  apply (htests v hv hsupport).congr'
  filter_upwards [hσ.tendsto_atTop.eventually (Filter.eventually_ge_atTop N)] with n hn
  simp only [w, ite_eq_left hn]

end MathLeanDirichletHeatKernelBounds.Internal
