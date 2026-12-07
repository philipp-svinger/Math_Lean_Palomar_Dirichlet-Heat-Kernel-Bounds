/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.RegionalTruncationCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.BoundedTruncationEnergyBudgets
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RelativeOnePhaseLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedL2WeakCompactness

/-! Conditional stability with actual extraction of bounded regional truncations
and uniformly order-bounded forcing. No minimizer or scaling adapter is asserted.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Actual regional function and weak forcing extraction followed by the same
kernel subsequence and the relative one-phase limiting first variation.
The relative comparison is a literal hypothesis; individual active energies
need not be finite. The original functions need no global Sobolev membership. -/
theorem regional_bounded_truncation_relative_onePhase_limit
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (r : ℝ) (hr : 0 < r) (hrR : r < 2 * R)
    (vn : ℕ → Space d → ℝ)
    (hvn : ∀ n, MemLocalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n))
    (B E : ℝ) (hB : ∀ n, ‖(hvn n).2.1.toLp (vn n)‖ ≤ B)
    (hE : ∀ n, (fractionalEnergy s (ball x₀ (2 * R))
      (ball x₀ (2 * R)) (vn n)).toReal ≤ E)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ n, ∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)),
      |vn n x| ≤ C)
    (α : ℝ) (D U : Set (Space d)) (hD : IsC1AlphaDomain α D)
    (hα : α ∈ Ioo 0 1) (hb : Bornology.IsBounded D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (hUT : U ⊆ ball x₀ r)
    (f : ℕ → Lp ℝ 2 (volume.restrict D)) (F : ℝ) (hF : 0 ≤ F)
    (hf : ∀ n, ∀ᵐ x ∂(volume.restrict D), 0 ≤ f n x ∧ f n x ≤ F)
    (κ : ℝ) (ε M : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hM : ∀ n, 0 ≤ M n) (hMt : Tendsto M atTop (𝓝 0)) :
    let wn : ℕ → Space d → ℝ := fun n => (ball x₀ r).indicator (vn n)
    (∀ n, ∀ w : HsZero d s D, ∀ c : ℝ, 0 ≤
      ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn n) 0
          (fun x => wn n x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => wn n x + c * Hs.toL2 s (w : Hs d s) x) z -
        energyIntegrand (fun _ : ℝ => Kn n) 0 (wn n) (wn n) z) -
        κ * ∫ x in D, f n x *
          ((wn n x + c * Hs.toL2 s (w : Hs d s) x) - wn n x)) +
        M n * ((volume (D ∩ {x | 0 < wn n x +
          c * Hs.toL2 s (w : Hs d s) x})).toReal -
          (volume (D ∩ {x | 0 < wn n x})).toReal) + ε n) →
    ∃ (uInf : Space d → ℝ) (fInf : Lp ℝ 2 (volume.restrict D))
      (Kinf : Space d → Space d → ℝ≥0∞) (σ : ℕ → ℕ),
      StrictMono σ ∧ AEMeasurable uInf volume ∧
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ r)ᶜ), uInf x = 0) ∧
      weightedTailNorm s uInf < ⊤ ∧
      (∀ᵐ x ∂(volume.restrict D), 0 ≤ fInf x ∧ fInf x ≤ F) ∧
      IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      (∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => wn (σ n) x) atTop (𝓝 (uInf x))) ∧
      Tendsto (fun n => weightedTailNorm s (fun x => wn (σ n) x - uInf x))
        atTop (𝓝 0) ∧
      (∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (f (σ n))) atTop (𝓝 (ℓ fInf))) ∧
      MemLocalEnergy s D U uInf ∧
      ∀ w : HsZero d s D,
        Integrable (energyIntegrand (fun _ : ℝ => Kinf) 0 uInf
          (Hs.toL2 s (w : Hs d s))) volume ∧
        Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
          (volume.restrict D) ∧
        4 * energyForm (fun _ : ℝ => Kinf) 0 uInf
          (Hs.toL2 s (w : Hs d s)) =
          κ * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := by
  classical
  dsimp only
  intro hmin
  let wn : ℕ → Space d → ℝ := fun n => (ball x₀ r).indicator (vn n)
  obtain ⟨uInf, huMeas, huZero, huTail, τ, hτ, haeτ, hweightedτ⟩ :=
    regional_bounded_truncation_exists_ae_weightedTailNorm_subsequence
      hd hs0 hs1 x₀ R hR r hr hrR vn hvn B E hB hE C hC hbound
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨fInf, ρ, hρ, hfInf, hweakρ⟩ :=
    boundedL2_weak_subsequence (volume.restrict D) 0 F (le_refl 0) hF
      (fun n => f (τ n)) (fun n => hf (τ n))
  let ν : ℕ → ℕ := τ ∘ ρ
  have hν : StrictMono ν := hτ.comp hρ
  have haeν : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => wn (ν n) x) atTop (𝓝 (uInf x)) := by
    filter_upwards [haeτ] with x hx
    simpa only [wn, ν, Function.comp_def] using hx.comp hρ.tendsto_atTop
  have hweightedν :
      Tendsto (fun n => weightedTailNorm s (fun x => wn (ν n) x - uInf x))
        atTop (𝓝 0) := by
    simpa only [wn, ν, Function.comp_def] using hweightedτ.comp hρ.tendsto_atTop
  have hweakν : ∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (f (ν n))) atTop (𝓝 (ℓ fInf)) := by
    intro ℓ
    simpa only [ν, Function.comp_def] using hweakρ ℓ
  obtain ⟨hEf, hBf, hTf, hbudgets⟩ :=
    bounded_truncation_uniform_local_energy_budgets s hs0.le x₀ R r hrR
      vn hvn B E hB hE C hC hbound
  have hsub : D ⊆ U := subset_closure.trans hDU
  obtain ⟨η, Kinf, hη, hKinf, htransInf, hlimit⟩ :=
    exists_ellipticKernel_relative_onePhase_limit hd hs0 hs1 hlower hupper
      (fun n => Kn (ν n)) (fun n => hK (ν n)) (fun n => htrans (ν n))
  have hresult := hlimit α D U hD hα hb hU hDU δ hδ hsep
    (fun n => wn (ν n)) uInf (fun n => (hbudgets (ν n)).1) huMeas hweightedν
    (ENNReal.ofReal E) (ENNReal.ofReal B)
    (ENNReal.ofReal C * (volume : Measure (Space d)) (ball x₀ r)) hEf hBf hTf
    (fun n => ((hbudgets (ν n)).2.2 D U hsub hUT).2.1)
    (fun n => ((hbudgets (ν n)).2.2 D U hsub hUT).2.2)
    (fun n => (hbudgets (ν n)).2.1)
    (fun n => f (ν n)) fInf hweakν κ (fun n => ε (ν n)) (fun n => M (ν n))
    (hε.comp hν.tendsto_atTop) (fun n => hM (ν n))
    (hMt.comp hν.tendsto_atTop) (fun n w c => hmin (ν n) w c)
  let σ : ℕ → ℕ := ν ∘ η
  have hσ : StrictMono σ := hν.comp hη
  have haeσ : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => wn (σ n) x) atTop (𝓝 (uInf x)) := by
    filter_upwards [haeν] with x hx
    simpa only [σ, Function.comp_def] using hx.comp hη.tendsto_atTop
  have hweightedσ :
      Tendsto (fun n => weightedTailNorm s (fun x => wn (σ n) x - uInf x))
        atTop (𝓝 0) := by
    simpa only [σ, Function.comp_def] using hweightedν.comp hη.tendsto_atTop
  have hweakσ : ∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (f (σ n))) atTop (𝓝 (ℓ fInf)) := by
    intro ℓ
    simpa only [σ, Function.comp_def] using (hweakν ℓ).comp hη.tendsto_atTop
  exact ⟨uInf, fInf, Kinf, σ, hσ, huMeas, huZero, huTail, hfInf,
    hKinf, htransInf, haeσ, hweightedσ, hweakσ, hresult.1, hresult.2.2⟩

end MathLeanDirichletHeatKernelBounds.Internal
