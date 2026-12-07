/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedOptimalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedHolderBlowupCompactness
import Mathlib.Tactic.NormNum

/-! Compactness for blow-ups of actual bounded finite-interaction minima with
one common structural Hölder constant and globally bounded representatives. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- Actual bounded finite-interaction minima with continuous representatives,
pointwise zero at the origin, and pointwise range in `[0,1]` have a common
blow-up subsequence converging locally uniformly and in the weighted tail norm.
The limit is continuous, nonnegative, zero at the origin, and has global
`s`-growth. -/
theorem onePhase_bounded_minimizer_blowup_subsequence_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
        ∀ (D : ℕ → Set (Space d)),
          (∀ n, IsOpen (D n)) →
          (∀ n, Bornology.IsBounded (D n)) →
          (∀ n, closedBall (0 : Space d) 1 ⊆ D n) →
          ∀ (u : ∀ n, InteractionLift d s (D n)),
            (∀ n, ∀ z : InteractionLift d s (D n),
              (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict (D n)ᶜ]
                (u n : Space d → ℝ) →
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 (u n) (u n) q) +
                  M * (volume (D n ∩ {x | 0 < u n x})).toReal ≤
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 z z q) +
                  M * (volume (D n ∩ {x | 0 < z x})).toReal) →
            (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
            (∀ n, ContinuousOn (u n : Space d → ℝ) (D n)) →
            (∀ n, u n 0 = 0) →
            ∀ (R : ℕ → ℝ), (∀ n, 0 < R n) →
              Tendsto R atTop (𝓝 0) →
              ∃ v : Space d → ℝ, Continuous v ∧
                weightedTailNorm s v < ⊤ ∧
                v 0 = 0 ∧
                (∀ x, 0 ≤ v x) ∧
                (∀ x, |v x| ≤ A * ‖x‖ ^ s) ∧
                ∃ σ : ℕ → ℕ, StrictMono σ ∧
                  TendstoLocallyUniformly
                    (fun n x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x)) v atTop ∧
                  (∀ Q : Set (Space d), IsCompact Q →
                    TendstoUniformlyOn
                      (fun n x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x))
                      v atTop Q) ∧
                  Tendsto (fun n => weightedTailNorm s
                    (fun x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x) - v x))
                    atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hrawCs⟩ :=
    onePhase_bounded_minimizer_raw_cs_exists hd hs hs1 hlower hupper M hM
  let A : ℝ := C + 1 / (1 / 2 : ℝ) ^ s
  have hhalfPow : 0 < (1 / 2 : ℝ) ^ s :=
    Real.rpow_pos_of_pos (by norm_num) s
  have hA : 0 < A := by
    dsimp [A]
    exact add_pos hC (one_div_pos.mpr hhalfPow)
  refine ⟨A, hA, ?_⟩
  intro K hK htranslation D hDOpen hDBounded hDunit u hminimum hrange hcontinuous hzero
    R hR hRzero
  have hholder : ∀ n, ∀ x ∈ ball (0 : Space d) (1 / 2 : ℝ),
      ∀ y ∈ ball (0 : Space d) (1 / 2 : ℝ),
        |u n x - u n y| ≤ C * ‖x - y‖ ^ s := by
    intro n x hx y hy
    exact hrawCs (K n) (hK n) (htranslation n) (D n) (hDOpen n) (hDBounded n)
      (hDunit n) (u n) (hminimum n) (hrange n) (hcontinuous n) x hx y hy
  have hmeas (n : ℕ) :
      AEMeasurable (u n : Space d → ℝ) (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using (u n).localEnergy.1
  have hbound : ∀ n x, |u n x| ≤ 1 := by
    intro n x
    rw [abs_of_nonneg (hrange n x).1]
    exact (hrange n x).2
  obtain ⟨v, hvcontinuous, hvtail, hvzero, hvgrowth,
      σ, hσ, hlocal, hcompact, hweighted⟩ :=
    exists_weighted_blowup_subsequence_of_uniformly_bounded_local_holder
      hd hs (fun n => (u n : Space d → ℝ)) hmeas (0 : Space d) hzero
      (1 / 2 : ℝ) C 1 (by norm_num) hC.le (by norm_num)
      hbound hholder R hR hRzero
  have hlocal' :
      TendstoLocallyUniformly
        (fun n x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x)) v atTop := by
    simpa only [zero_add] using hlocal
  have hcompact' :
      ∀ Q : Set (Space d), IsCompact Q →
        TendstoUniformlyOn
          (fun n x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x)) v atTop Q := by
    simpa only [zero_add] using hcompact
  have hweighted' :
      Tendsto (fun n => weightedTailNorm s
        (fun x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x) - v x))
        atTop (𝓝 0) := by
    simpa only [zero_add] using hweighted
  have hpoint (x : Space d) :
      Tendsto
        (fun n : ℕ => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x))
        atTop (𝓝 (v x)) := by
    exact (hlocal'.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hscaledNonneg (n : ℕ) (x : Space d) :
      0 ≤ (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x) := by
    have hscale : 0 < (R (σ n)) ^ s := Real.rpow_pos_of_pos (hR (σ n)) s
    exact mul_nonneg (inv_nonneg.mpr hscale.le) (hrange (σ n) (R (σ n) • x)).1
  have hvnonneg (x : Space d) : 0 ≤ v x := by
    exact ge_of_tendsto (hpoint x)
      (Filter.Eventually.of_forall fun n => hscaledNonneg n x)
  refine ⟨v, hvcontinuous, hvtail, hvzero, hvnonneg, ?_, σ, hσ,
    hlocal', hcompact', hweighted'⟩
  intro x
  simpa only [A] using hvgrowth x

end MathLeanDirichletHeatKernelBounds.Internal
