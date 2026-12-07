/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedBudgetEnergyConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalRelativeEnergyVariation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedL2WeakCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuadraticPerturbationLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyFormOperators

/-! Stability of actual relative almost comparisons. Only the energy differences
are integrated; no individual total quadratic energy is assumed finite. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A single kernel subsequence yields the limiting forced variation from
actual relative comparisons, uniform local budgets and strong weighted
convergence. The limit energy is genuinely integrable against the tests.
No finite individual active energy, global Hˢ/L² of the sequence, or limiting
energy convergence is assumed. Original function convergence remains an input. -/
theorem exists_ellipticKernel_relative_almost_minimum_limit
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
              ∀ (κ : ℝ) (ε : ℕ → ℝ), Tendsto ε atTop (𝓝 0) →
                (∀ n, ∀ w : HsZero d s D, ∀ c : ℝ, 0 ≤
                  ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
                    energyIntegrand (fun _ : ℝ => Kn n) 0
                      (fun x => un n x + c * Hs.toL2 s (w : Hs d s) x)
                      (fun x => un n x + c * Hs.toL2 s (w : Hs d s) x) z -
                      energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) -
                    κ * ∫ x in D, f n x *
                      ((un n x + c * Hs.toL2 s (w : Hs d s) x) - un n x)) + ε n) →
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
  intro α D U hD hα hb hU hDU δ hδ hsep un u hmeasn hmeas hconv
    B L T hB hL hT henergy hL2 htail f fInf hweak κ ε hε hmin
  obtain ⟨hu, hutail, hpair⟩ := hbudget α D U hD hα hb hU hDU δ hδ hsep
    un u hmeasn hmeas hconv B L T hB hL hT henergy hL2 htail
  have hun (n : ℕ) : MemLocalEnergy s D U (un n) :=
    ⟨(hmeasn n).restrict (s := U),
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 ((hL2 n).trans_lt hL),
      (henergy n).trans_lt hB⟩
  refine ⟨hu, hutail, ?_⟩
  intro w
  have hw := Hs.memHs_rep s (w : Hs d s)
  have hwzero := HsZero.exterior_ae_zero s D w
  have hforcing :
      Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
        (volume.restrict D) ∧
      Tendsto (fun n => ∫ x in D, f (σ n) x * Hs.toL2 s (w : Hs d s) x)
        atTop (𝓝 (∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x)) := by
    have ht := weakL2_testIntegral_convergence (volume.restrict D)
      (fun ℓ => (hweak ℓ).comp hσ.tendsto_atTop)
      (Hs.toL2 s (w : Hs d s)) (hw.1.mono_measure Measure.restrict_le_self)
    simpa only [Real.inner_apply, mul_comm] using ht.2
  let C : ℝ := 2 * ((upper / 2) * ‖(w : Hs d s)‖ * ‖(w : Hs d s)‖)
  have hC : 0 ≤ C := by
    have : 0 ≤ upper := hlower.le.trans hupper
    dsimp [C]
    positivity
  have hquad (n : ℕ) :
      2 * hsEnergyForm (fun _ : ℝ => Kn (σ n)) 0 (w : Hs d s) (w : Hs d s) ≤ C :=
    mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (hsEnergyForm_norm_bound hd (hK (σ n)) hlower hupper 0
        (w : Hs d s) (w : Hs d s))) (by norm_num)
  have hvariation (n : ℕ) (c : ℝ) :
      0 ≤ 2 * c * (2 * energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n))
          (Hs.toL2 s (w : Hs d s))) +
        c ^ 2 * (2 * hsEnergyForm (fun _ : ℝ => Kn (σ n)) 0
          (w : Hs d s) (w : Hs d s)) -
        κ * c * (∫ x in D, f (σ n) x * Hs.toL2 s (w : Hs d s) x) + ε (σ n) := by
    have h := localEnergy_forced_variation_nonneg_of_relative_almost_minimum
      hd hs0 (hK (σ n)) hlower hupper 0 D U hb hD.1.measurableSet hU hDU δ hδ hsep
      (un (σ n)) (Hs.toL2 s (w : Hs d s)) (hun (σ n))
      ((hmeasn (σ n)).restrict (s := Uᶜ)) ((htail (σ n)).trans_lt hT)
      hw hwzero (f (σ n)) (Lp.memLp (f (σ n))) κ (ε (σ n)) (hmin (σ n) w) c
    dsimp only [hsEnergyForm]
    convert h using 1
    ring
  have heq := quadratic_firstVariation_limit
    (fun n => 2 * energyForm (fun _ : ℝ => Kn (σ n)) 0 (un (σ n))
      (Hs.toL2 s (w : Hs d s)))
    (fun n => 2 * hsEnergyForm (fun _ : ℝ => Kn (σ n)) 0
      (w : Hs d s) (w : Hs d s))
    (fun n => ∫ x in D, f (σ n) x * Hs.toL2 s (w : Hs d s) x)
    (fun n => ε (σ n))
    (2 * energyForm (fun _ : ℝ => Kinf) 0 u (Hs.toL2 s (w : Hs d s)))
    (∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x) C κ hC
    ((hpair (Hs.toL2 s (w : Hs d s)) hw hwzero).const_mul 2)
    hforcing.2 (hε.comp hσ.tendsto_atTop) hquad hvariation
  refine ⟨localEnergy_testPair_integrable hd hs0 hKinf hlower hupper 0 D U
      hb hD.1.measurableSet hU hDU δ hδ hsep u (Hs.toL2 s (w : Hs d s)) hu
      (hmeas.restrict (s := Uᶜ)) hutail hw hwzero, hforcing.1, ?_⟩
  calc
    4 * energyForm (fun _ : ℝ => Kinf) 0 u (Hs.toL2 s (w : Hs d s)) =
      2 * (2 * energyForm (fun _ : ℝ => Kinf) 0 u (Hs.toL2 s (w : Hs d s))) := by ring
    _ = κ * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := heq

end MathLeanDirichletHeatKernelBounds.Internal
