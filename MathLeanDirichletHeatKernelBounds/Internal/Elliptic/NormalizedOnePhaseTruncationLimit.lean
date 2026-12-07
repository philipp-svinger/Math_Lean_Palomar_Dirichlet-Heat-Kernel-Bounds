/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseNormalizedBudgets
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumLocalization
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RegionalUnforcedTruncationLimit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Regional truncation and passage to the limit for a normalized sequence of one-phase
interaction-lift minima. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- An actual normalized one-phase minimum supplies its own local energy,
square-mass, and weighted-tail budgets. Localization gives the relative
comparison on the separated `C¹,α` domain; regional truncation then produces
the actual forcing and aligned function, forcing, and kernel limits. The
truncation radius is `3/4`, and its forcing is twice the exterior integral.
The domain and separation data are explicit geometric inputs. -/
theorem normalized_onePhase_truncation_limit
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d,
      Kn n (x + a) (y + a) = Kn n x y)
    (vn : ℕ → Variational.InteractionLift d s (ball (0 : Space d) 2))
    (hnonneg : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (vn n : Space d → ℝ) x)
    (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) (hMle : ∀ n, M n ≤ 1)
    (hMt : Tendsto M atTop (𝓝 0))
    (hminimum : ∀ n, ∀ z : Variational.InteractionLift d s
        (ball (0 : Space d) 2),
      (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict
        (ball (0 : Space d) 2)ᶜ] (vn n : Space d → ℝ) →
      (∫ y in ((ball (0 : Space d) 2)ᶜ ×ˢ
          (ball (0 : Space d) 2)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn n) 0
          (vn n : Space d → ℝ) (vn n : Space d → ℝ) y) +
          M n * (volume ((ball (0 : Space d) 2) ∩
            {x | 0 < (vn n : Space d → ℝ) x})).toReal ≤
        (∫ y in ((ball (0 : Space d) 2)ᶜ ×ˢ
            (ball (0 : Space d) 2)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Kn n) 0
            (z : Space d → ℝ) (z : Space d → ℝ) y) +
          M n * (volume ((ball (0 : Space d) 2) ∩
            {x | 0 < (z : Space d → ℝ) x})).toReal)
    (H : ℝ) (hH : 0 ≤ H)
    (hlocal : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)).restrict
        (ball (0 : Space d) 2),
      |(vn n : Space d → ℝ) x| ≤ H)
    (α : ℝ) (D : Set (Space d))
    (hD : IsC1AlphaDomain α D) (hα : α ∈ Ioo 0 1)
    (hDbounded : Bornology.IsBounded D)
    (hDclosure : closure D ⊆ ball (0 : Space d) (3 / 4 : ℝ))
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ (ball (0 : Space d) (3 / 4 : ℝ))ᶜ,
      δ ≤ ‖x - y‖) :
    let forcing : ℕ → Space d → ℝ := fun n x =>
      2 * ∫ y in (ball (0 : Space d) (3 / 4 : ℝ))ᶜ,
        (vn n : Space d → ℝ) y * (Kn n x y).toReal
    ∃ Cbudget : ℝ, 0 < Cbudget ∧
      ∃ A : ℝ, A = Cbudget * (1 + H) ∧ 0 ≤ A ∧
        ∃ Cforce : ℝ, 0 < Cforce ∧
          ∃ (f : ℕ → Lp ℝ 2 (volume.restrict D))
            (uInf : Space d → ℝ)
            (fInf : Lp ℝ 2 (volume.restrict D))
            (Kinf : Space d → Space d → ℝ≥0∞)
            (σ : ℕ → ℕ),
            (∀ n, MemLp (forcing n) 2 (volume.restrict D)) ∧
            (∀ n, ((f n : Space d → ℝ) =ᵐ[volume.restrict D] forcing n) ∧
              ∀ᵐ x ∂(volume.restrict D),
                0 ≤ f n x ∧ f n x ≤ Cforce * A) ∧
            StrictMono σ ∧
            AEMeasurable uInf (volume : Measure (Space d)) ∧
            (∀ᵐ x ∂((volume : Measure (Space d)).restrict
              (ball (0 : Space d) (3 / 4 : ℝ))ᶜ), uInf x = 0) ∧
            weightedTailNorm s uInf < ⊤ ∧
            (∀ᵐ x ∂(volume.restrict D),
              0 ≤ fInf x ∧ fInf x ≤ Cforce * A) ∧
            IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
            (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
            (∀ᵐ x ∂(volume : Measure (Space d)),
              Tendsto (fun n =>
                ((ball (0 : Space d) (3 / 4 : ℝ)).indicator
                  (fun y => (vn (σ n) : Space d → ℝ) y)) x)
                atTop (𝓝 (uInf x))) ∧
            Tendsto (fun n => weightedTailNorm s
              (fun x =>
                ((ball (0 : Space d) (3 / 4 : ℝ)).indicator
                  (fun y => (vn (σ n) : Space d → ℝ) y)) x - uInf x))
              atTop (𝓝 0) ∧
            (∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
              Tendsto (fun n => ℓ (f (σ n))) atTop (𝓝 (ℓ fInf))) ∧
            MemLocalEnergy s D (ball (0 : Space d) (3 / 4 : ℝ)) uInf ∧
            ∀ w : HsZero d s D,
              Integrable (energyIntegrand (fun _ : ℝ => Kinf) 0 uInf
                (Hs.toL2 s (w : Hs d s))) volume ∧
              Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
                (volume.restrict D) ∧
              4 * energyForm (fun _ : ℝ => Kinf) 0 uInf
                (Hs.toL2 s (w : Hs d s)) =
                2 * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := by
  classical
  dsimp only
  let B1 : Set (Space d) := ball (0 : Space d) 1
  let B2 : Set (Space d) := ball (0 : Space d) 2
  let U : Set (Space d) := ball (0 : Space d) (3 / 4 : ℝ)
  let raw : ℕ → Space d → ℝ := fun n x => (vn n : Space d → ℝ) x
  obtain ⟨Cbudget, hCbudget, hBudget⟩ :=
    exists_onePhase_normalized_energy_tail_budgets
      hd hs0 hs1 hlower hupper
  have hB1B2 : B1 ⊆ B2 := by
    dsimp [B1, B2]
    exact ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2)
  have hUtoB2 : U ⊆ B2 := by
    dsimp [U, B2]
    exact ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 2)
  have hDclosureB2 : closure D ⊆ B2 := by
    exact hDclosure.trans (by simpa only [U] using hUtoB2)
  have hDb2 : D ⊆ B2 := subset_closure.trans hDclosureB2
  have hUmeas : MeasurableSet U := by
    dsimp [U]
    exact measurableSet_ball
  have hDU : closure D ⊆ U := by
    simpa only [U] using hDclosure
  have hUT : U ⊆ ball (0 : Space d) (3 / 4 : ℝ) := by
    exact Set.Subset.rfl
  have hbudgets (n : ℕ) :=
    hBudget (Kn n) (hK n) B2 isOpen_ball isBounded_ball
      (Set.Subset.rfl) (M n) (hM n) (hMle n) (vn n) (hnonneg n)
      (hminimum n) H hH (hlocal n)
  have hlocalB1 (n : ℕ) : MemLocalEnergy s B1 B1 (raw n) := by
    simpa only [raw] using
      (vn n).localEnergy.mono hB1B2 (Set.subset_univ B1)
  have htwoR : (2 : ℝ) * (1 / 2 : ℝ) = 1 := by norm_num
  have hlocalR (n : ℕ) :
      MemLocalEnergy s (ball (0 : Space d) (2 * (1 / 2 : ℝ)))
        (ball (0 : Space d) (2 * (1 / 2 : ℝ))) (raw n) := by
    simpa only [htwoR] using hlocalB1 n
  let Bnorm : ℝ := Real.sqrt Cbudget * H
  let Ebound : ℝ := Cbudget * (1 + H ^ 2)
  let Abound : ℝ := Cbudget * (1 + H)
  have hBnormNonneg : 0 ≤ Bnorm := by
    dsimp [Bnorm]
    positivity
  have hBnormSq : Bnorm ^ 2 = Cbudget * H ^ 2 := by
    dsimp [Bnorm]
    rw [mul_pow, Real.sq_sqrt hCbudget.le]
  have hB1Norm (n : ℕ) :
      ‖(hlocalB1 n).2.1.toLp (raw n)‖ ≤ Bnorm := by
    have hnormSq : ‖(hlocalB1 n).2.1.toLp (raw n)‖ ^ 2 ≤
        Cbudget * H ^ 2 := by
      calc
        _ = ∫ x in B1, (raw n x) ^ 2 :=
          (regional_l2_integral_sq B1 (raw n) (hlocalB1 n).2.1).symm
        _ ≤ Cbudget * H ^ 2 := by
          simpa only [raw] using (hbudgets n).2.1.2
    have hnormSq' : ‖(hlocalB1 n).2.1.toLp (raw n)‖ ^ 2 ≤ Bnorm ^ 2 := by
      rw [hBnormSq]
      exact hnormSq
    exact (sq_le_sq₀ (norm_nonneg _) hBnormNonneg).1 hnormSq'
  have hB : ∀ n,
      ‖(hlocalR n).2.1.toLp (raw n)‖ ≤ Bnorm := by
    intro n
    simpa only [Lp.norm_toLp, htwoR, B1] using hB1Norm n
  have hE : ∀ n,
      (fractionalEnergy s (ball (0 : Space d) (2 * (1 / 2 : ℝ)))
        (ball (0 : Space d) (2 * (1 / 2 : ℝ))) (raw n)).toReal ≤ Ebound := by
    intro n
    simpa only [htwoR, raw] using (hbudgets n).1.2
  have hbound : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)).restrict U,
      |raw n x| ≤ H := by
    intro n
    exact ae_restrict_of_ae_restrict_of_subset hUtoB2 (hlocal n)
  have hglobal : ∀ n, AEMeasurable (raw n) (volume : Measure (Space d)) := by
    intro n
    simpa only [raw, Measure.restrict_univ] using (vn n).localEnergy.1
  have hAboundNonneg : 0 ≤ Abound := by
    dsimp [Abound]
    positivity
  have hTailBudget (n : ℕ) : weightedTailNorm s (raw n) ≤ ENNReal.ofReal Abound := by
    have ⟨hfinite, hreal⟩ := (hbudgets n).2.2.2
    rw [← ENNReal.ofReal_toReal (show weightedTailNorm s (raw n) ≠ ∞ from hfinite.ne)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hnonnegExt (n : ℕ) : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ,
      0 ≤ raw n y := ae_restrict_of_ae (hnonneg n)
  have hcomparison : ∀ n, ∀ w : HsZero d s D, ∀ c : ℝ,
      0 ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Kn n) 0
            (fun x => raw n x + c * Hs.toL2 s (w : Hs d s) x)
            (fun x => raw n x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand (fun _ : ℝ => Kn n) 0 (raw n) (raw n) z) +
        M n * ((volume (D ∩ {x | 0 < raw n x +
          c * Hs.toL2 s (w : Hs d s) x})).toReal -
          (volume (D ∩ {x | 0 < raw n x})).toReal) + 0 := by
    intro n w c
    simpa only [add_zero] using
      (interactionLift_relative_onePhase_comparison_on_subset_of_minimum
        hd hs0 (hK n) hlower hupper 0 B2 D isOpen_ball isBounded_ball
        hD.1.measurableSet hDb2 (M n) (vn n) (hminimum n) w c).2.2
  have hε : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds
  have hregional :=
    regional_bounded_truncation_unforced_onePhase_limit
      hd hs0 hs1 hlower hupper Kn hK htrans (0 : Space d) (1 / 2 : ℝ)
      (by norm_num) (3 / 4 : ℝ) (by norm_num)
      (by norm_num : (3 / 4 : ℝ) < 2 * (1 / 2 : ℝ)) raw hlocalR
      Bnorm Ebound hB hE H hH hbound hglobal Abound hAboundNonneg
      hTailBudget hnonnegExt α D U hD hα hDbounded hUmeas hDU δ hδ hsep hUT
      (fun _ : ℕ => (0 : ℝ)) M hε hM hMt hcomparison
  refine ⟨Cbudget, hCbudget, Abound, rfl, hAboundNonneg, ?_⟩
  simpa only [raw] using hregional

end MathLeanDirichletHeatKernelBounds.Internal
