/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedEventualBudgetEnergyConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalRelativeEnergyVariation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.InteractionEnergyWeightedTail

/-! Fixed supported relative quadratic-energy increments converge along the
single kernel subsequence supplied by the weighted eventual-budget producer.
The prelimit profiles need only eventual regional energy, local-L² and tail
budgets; their initial terms need not have finite local energy. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {d : ℕ}

/-- Along one elliptic, static, translation-invariant kernel subsequence,
every fixed supported Hˢ perturbation has a convergent literal relative
quadratic-energy increment. Its self-pairing convergence is obtained by
applying the same universal pairing producer to the constant profile sequence.
Only the quadratic difference is integrated; separate total energies are not
assumed finite. -/
theorem exists_ellipticKernel_fixed_supported_relative_increment_convergence
    {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧
      IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (α : ℝ) (D U : Set (Space d)), IsC1AlphaDomain α D → α ∈ Ioo 0 1 →
        Bornology.IsBounded D → MeasurableSet U → closure D ⊆ U →
        ∀ δ : ℝ, 0 < δ → (∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) →
        ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
          (∀ n, AEMeasurable (un n) (volume : Measure (Space d))) →
          AEMeasurable u (volume : Measure (Space d)) →
          Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x))
            atTop (𝓝 0) →
          ∀ B L T : ℝ≥0∞, B < ⊤ → L < ⊤ → T < ⊤ →
            (∀ᶠ n : ℕ in atTop,
              fractionalEnergy s D U (un n) ≤ B ∧
                eLpNorm (un n) 2
                  ((volume : Measure (Space d)).restrict D) ≤ L ∧
                weightedTailNorm s (un n) ≤ T) →
            MemLocalEnergy s D U u ∧ weightedTailNorm s u < ⊤ ∧
              ∀ (w : Space d → ℝ), MemHs s w →
                (∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0) →
                ∀ c : ℝ,
                  Integrable
                    (fun z =>
                      energyIntegrand (fun _ : ℝ => Kinf) 0
                          (fun x => u x + c * w x)
                          (fun x => u x + c * w x) z -
                        energyIntegrand (fun _ : ℝ => Kinf) 0 u u z)
                    (volume : Measure (Space d × Space d)) ∧
                  Integrable
                    (fun z =>
                      energyIntegrand (fun _ : ℝ => Kinf) 0
                          (fun x => u x + c * w x)
                          (fun x => u x + c * w x) z -
                        energyIntegrand (fun _ : ℝ => Kinf) 0 u u z)
                    ((volume : Measure (Space d × Space d)).restrict
                      ((Dᶜ ×ˢ Dᶜ)ᶜ)) ∧
                  (∀ᶠ n : ℕ in atTop,
                    Integrable
                      (fun z =>
                        energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
                            (fun x => un (σ n) x + c * w x)
                            (fun x => un (σ n) x + c * w x) z -
                          energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
                            (un (σ n)) (un (σ n)) z)
                      (volume : Measure (Space d × Space d))) ∧
                  (∀ᶠ n : ℕ in atTop,
                    Integrable
                      (fun z =>
                        energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
                            (fun x => un (σ n) x + c * w x)
                            (fun x => un (σ n) x + c * w x) z -
                          energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
                            (un (σ n)) (un (σ n)) z)
                      ((volume : Measure (Space d × Space d)).restrict
                        ((Dᶜ ×ˢ Dᶜ)ᶜ))) ∧
                  Tendsto
                    (fun n =>
                      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
                        energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
                            (fun x => un (σ n) x + c * w x)
                            (fun x => un (σ n) x + c * w x) z -
                          energyIntegrand (fun _ : ℝ => Kn (σ n)) 0
                            (un (σ n)) (un (σ n)) z)
                    atTop
                    (𝓝 (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
                      energyIntegrand (fun _ : ℝ => Kinf) 0
                          (fun x => u x + c * w x)
                          (fun x => u x + c * w x) z -
                        energyIntegrand (fun _ : ℝ => Kinf) 0 u u z)) := by
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hdata⟩ :=
    exists_ellipticKernel_weighted_eventual_budget_energy_subsequence
      hd hs0 hs1 hlower hlowerupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro α D U hD hα hDbounded hU hDU δ hδ hsep un u hmeasn hmeasu hstrong
    B L T hB hL hT hbudget
  obtain ⟨hlocalu, htailu, hpair⟩ :=
    hdata α D U hD hα hDbounded hU hDU δ hδ hsep
      un u hmeasn hmeasu hstrong B L T hB hL hT hbudget
  refine ⟨hlocalu, htailu, ?_⟩
  intro w hw hwsupport c
  have hcross : Tendsto
      (fun n => energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) w)
      atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 u w)) :=
    hpair w hw hwsupport
  have hglobalEnergyW :
      fractionalEnergy s Set.univ Set.univ w < ⊤ := hw.2
  have hlocalEnergyW : fractionalEnergy s D U w ≤
      fractionalEnergy s Set.univ Set.univ w :=
    fractionalEnergy_mono s w (subset_univ D) (subset_univ U)
  have hglobalL2W : eLpNorm w 2 (volume : Measure (Space d)) < ⊤ :=
    hw.1.eLpNorm_lt_top
  have hlocalL2W :
      eLpNorm w 2 ((volume : Measure (Space d)).restrict D) ≤
        eLpNorm w 2 (volume : Measure (Space d)) :=
    eLpNorm_mono_measure w Measure.restrict_le_self
  have htailW : weightedTailNorm s w < ⊤ :=
    weightedTailNorm_lt_top_of_fractionalEnergy hd hs0 Set.univ
      MeasurableSet.univ (by
        exact (Metric.measure_ball_pos volume (0 : Space d) (zero_lt_one : (0 : ℝ) < 1)).trans_le
          (measure_mono (subset_univ _))) w
      hw.1.aestronglyMeasurable.aemeasurable hglobalEnergyW
  have hconstantStrong : Tendsto
      (fun _ : ℕ => weightedTailNorm s (fun x => w x - w x))
      atTop (𝓝 0) := by
    simp [weightedTailNorm]
  have hconstantBudget : ∀ᶠ n : ℕ in atTop,
      fractionalEnergy s D U w ≤ fractionalEnergy s Set.univ Set.univ w ∧
        eLpNorm w 2 ((volume : Measure (Space d)).restrict D) ≤
          eLpNorm w 2 (volume : Measure (Space d)) ∧
        weightedTailNorm s w ≤ weightedTailNorm s w := by
    filter_upwards with n
    exact ⟨hlocalEnergyW, hlocalL2W, le_rfl⟩
  obtain ⟨_, _, hselfTests⟩ :=
    hdata α D U hD hα hDbounded hU hDU δ hδ hsep
      (fun _ : ℕ => w) w
      (fun _ => hw.1.aestronglyMeasurable.aemeasurable)
      hw.1.aestronglyMeasurable.aemeasurable hconstantStrong
      (fractionalEnergy s Set.univ Set.univ w)
      (eLpNorm w 2 (volume : Measure (Space d)))
      (weightedTailNorm s w)
      hglobalEnergyW hglobalL2W htailW hconstantBudget
  have hself : Tendsto
      (fun n => energyForm (fun _ : ℝ => Kn (σ n)) 0 w w)
      atTop (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 w w)) :=
    hselfTests w hw hwsupport
  have hlimitIncrement :=
    localEnergy_relative_increment hd hs0 hKinf hlower hlowerupper 0 D U
      hDbounded hD.1.measurableSet hU hDU δ hδ hsep u w hlocalu
      (hmeasu.restrict (s := Uᶜ)) htailu hw hwsupport c
  have hbudgetσ : ∀ᶠ n : ℕ in atTop,
      fractionalEnergy s D U (un (σ n)) ≤ B ∧
        eLpNorm (un (σ n)) 2 ((volume : Measure (Space d)).restrict D) ≤ L ∧
        weightedTailNorm s (un (σ n)) ≤ T :=
    hσ.tendsto_atTop.eventually hbudget
  have hprelimitIncrement (n : ℕ)
      (hn : fractionalEnergy s D U (un (σ n)) ≤ B ∧
        eLpNorm (un (σ n)) 2 ((volume : Measure (Space d)).restrict D) ≤ L ∧
        weightedTailNorm s (un (σ n)) ≤ T) := by
    have hlocaln : MemLocalEnergy s D U (un (σ n)) := by
      exact ⟨(hmeasn (σ n)).restrict (s := U),
        (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 (hn.2.1.trans_lt hL),
        hn.1.trans_lt hB⟩
    have htailn : weightedTailNorm s (un (σ n)) < ⊤ := hn.2.2.trans_lt hT
    exact localEnergy_relative_increment hd hs0 (hK (σ n)) hlower hlowerupper
      0 D U hDbounded hD.1.measurableSet hU hDU δ hδ hsep (un (σ n)) w
      hlocaln ((hmeasn (σ n)).restrict (s := Uᶜ)) htailn hw hwsupport c
  have hpre := hbudgetσ.mono hprelimitIncrement
  have hpreFormula := hpre.mono (fun _ hn => hn.2.2.2.trans hn.2.2.1)
  have hcombo : Tendsto
      (fun n =>
        4 * c * energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n)) w +
          2 * c ^ 2 * energyForm (fun _ : ℝ => Kn (σ n)) 0 w w)
      atTop
      (𝓝 (4 * c * energyForm (fun _ : ℝ => Kinf) 0 u w +
        2 * c ^ 2 * energyForm (fun _ : ℝ => Kinf) 0 w w)) := by
    exact (hcross.const_mul (4 * c)).add (hself.const_mul (2 * c ^ 2))
  refine ⟨hlimitIncrement.1, hlimitIncrement.2.1,
    hpre.mono (fun _ hn => hn.1), hpre.mono (fun _ hn => hn.2.1), ?_⟩
  rw [hlimitIncrement.2.2.2.trans hlimitIncrement.2.2.1]
  exact hcombo.congr' (hpreFormula.mono fun n hn => hn.symm)

end MathLeanDirichletHeatKernelBounds.Internal

end
