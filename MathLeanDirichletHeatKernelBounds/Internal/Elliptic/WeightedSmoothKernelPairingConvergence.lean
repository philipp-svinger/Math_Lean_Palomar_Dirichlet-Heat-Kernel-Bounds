/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothKernelOperatorDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedTailRealIntegral
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeightedL1PairingConvergence

/-! Strong weighted-tail convergence paired with the actual smooth operators
of one common subsequence of comparable translation-invariant kernels. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- One actual elliptic kernel subsequence works for all smooth compact tests
and all data converging in the existing weighted tail norm. Every outer
pairing integral is genuinely absolutely integrable. -/
theorem exists_ellipticKernel_weighted_smooth_pairing_subsequence
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (un : ℕ → Space d → ℝ) (u : Space d → ℝ),
        (∀ n, AEMeasurable (un n) volume) → AEMeasurable u volume →
        (∀ n, weightedTailNorm s (un n) < ⊤) → weightedTailNorm s u < ⊤ →
        Tendsto (fun n => weightedTailNorm s (fun x => un n x - u x)) atTop (𝓝 0) →
        ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
          (∀ n, Integrable (fun x => un (σ n) x * (∫ h : Space d,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal)) volume) ∧
          Integrable (fun x => u x * (∫ h : Space d,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal)) volume ∧
          Tendsto (fun n => ∫ x, un (σ n) x * (∫ h : Space d,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal))
            atTop (𝓝 (∫ x, u x * (∫ h : Space d,
              (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal))) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hop⟩ :=
    exists_ellipticKernel_smooth_operator_subsequence hd hs0 hs1 hlower hlowerupper
      Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro un u hun hu hunfinite hufinite hconv φ hφ hcompact
  let w : Space d → ℝ := fun x => 1 / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)
  let Fn : ℕ → Space d → ℝ := fun n x => ∫ h : Space d,
    (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal
  let F : Space d → ℝ := fun x => ∫ h : Space d,
    (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal
  obtain ⟨C, hC, hdecay⟩ := smooth_compact_kernel_operator_decay hd hs0 hs1
    (hlower.trans_le hlowerupper) φ hφ hcompact
  have hFn : ∀ n, Measurable (Fn n) := fun n =>
    (hdecay lower hlower hlowerupper (Kn (σ n)) (hK (σ n))).1
  have hF : Measurable F := (hdecay lower hlower hlowerupper Kinf hKinf).1
  have hw : 0 ≤ᵐ[volume] w := Filter.Eventually.of_forall fun x => by
    dsimp [w]
    positivity
  have huintegrable : Integrable (fun x => |u x| * w x) volume := by
    simpa only [w, mul_one_div] using
      integrable_weightedTailIntegrand s u hu hufinite
  have hdiffFinite (n : ℕ) : weightedTailNorm s (fun x => un n x - u x) < ⊤ :=
    weightedTailNorm_sub_lt_top s (un n) u (hun n) hu (hunfinite n) hufinite
  have hdiffIntegrable (n : ℕ) :
      Integrable (fun x => |un (σ n) x - u x| * w x) volume := by
    simpa only [w, mul_one_div] using integrable_weightedTailIntegrand s
      (fun x => un (σ n) x - u x) ((hun (σ n)).sub hu) (hdiffFinite (σ n))
  have hdiffConv : Tendsto (fun n => ∫ x, |un (σ n) x - u x| * w x)
      atTop (𝓝 0) := by
    have h := weightedTailNorm_tendsto_zero_integral s (fun n x => un n x - u x)
      (fun n => (hun n).sub hu) hdiffFinite hconv
    simpa only [w, mul_one_div, Function.comp_def] using h.comp hσ.tendsto_atTop
  have hbound (n : ℕ) : ∀ᵐ x ∂volume, |Fn n x| ≤ C * w x :=
    Filter.Eventually.of_forall fun x => by
      simpa only [Fn, w, mul_one_div] using
        (hdecay lower hlower hlowerupper (Kn (σ n)) (hK (σ n))).2 x |>.2
  have hpoint : ∀ᵐ x ∂volume, Tendsto (fun n => Fn n x) atTop (𝓝 (F x)) :=
    Filter.Eventually.of_forall fun x => (hop φ hφ hcompact x).2.2
  exact integrable_pairings_and_tendsto_of_weightedL1 hC hw
    hu.aestronglyMeasurable (fun n => (hun (σ n)).aestronglyMeasurable)
    hF.aestronglyMeasurable (fun n => (hFn n).aestronglyMeasurable)
    huintegrable hdiffIntegrable hdiffConv hbound hpoint

end MathLeanDirichletHeatKernelBounds.Internal
