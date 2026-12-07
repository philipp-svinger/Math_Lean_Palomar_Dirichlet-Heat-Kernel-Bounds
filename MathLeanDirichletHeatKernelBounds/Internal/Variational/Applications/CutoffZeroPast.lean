/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.CutoffSourceEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroPastRepresentative

/-! Cutoff-source solutions with zero past and prescribed parabolic exterior values. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak
open scoped ENNReal Topology

/-- The exterior-indicator cutoff solution can be chosen literally zero at
and before the initial time, with the same original-tail energy bound. -/
theorem indicatorCutoffSource_uniform_energy_bound_with_zero_past
    {d : ℕ} (hd : 0 < d) {s lambdaOrig LambdaOrig lambdaT : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambdaOrig : 0 < lambdaOrig) (hLambdaOrig : lambdaOrig ≤ LambdaOrig)
    (hlambdaT : 0 < lambdaT) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (a b : ℝ), a < b → b - a ≤ 1 →
            ∀ (K : Kernel d), IsEllipticKernel s lambdaOrig LambdaOrig K →
              ∀ (LambdaT : ℝ), lambdaT ≤ LambdaT →
                ∀ (Ktilde : Kernel d),
                  IsEllipticKernel s lambdaT LambdaT Ktilde →
                    ∀ (u f : SpaceTime d → ℝ),
                      IsWeakSolution s K (Ioo a b)
                        (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
                      tailTimeNorm p (Ioo a b) s (1 / 2 : ℝ) 0 u < ∞ →
                      let I : Set ℝ := Ioo a b
                      let E : Set (Space d) :=
                        Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
                      let F : SpaceTime d → ℝ := fun z =>
                        exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
                          (fun _ : Space d => (0 : ℝ)) u z.1 z.2
                      ∃ (w : SpaceTime d → ℝ)
                        (h : ℝ → Lp ℝ 2 (volume.restrict E)),
                        IsWeakSolution s Ktilde I E w F ∧
                        (∀ t x, x ∉ E → w (t, x) = 0) ∧
                        ContinuousOn h (Icc a b) ∧ h a = 0 ∧
                        (∀ t ∈ Icc a b,
                          ∃ hm : MemLp (fun x => w (t, x)) 2
                            (volume.restrict E),
                            hm.toLp (fun x => w (t, x)) = h t) ∧
                        (∀ A : Set (Space d), A ⊆ E →
                          Tendsto
                            (fun t => eLpNorm (fun x => w (t, x)) 2
                              (volume.restrict A))
                            (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
                        (∫⁻ t in I,
                          fractionalEnergy s univ univ (fun x => w (t, x)))
                          < ∞ ∧
                        (∀ t ∈ Icc a b,
                          ‖h t‖ ^ 2 +
                            (∫⁻ τ in I,
                              fractionalEnergy s univ univ
                                (fun x => w (τ, x))).toReal ≤
                            C * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2) ∧
                        (∀ t x, t ≤ a → w (t, x) = 0) ∧
                        (∀ J : Set ℝ, J ⊆ Iio b →
                          ∀ z : SpaceTime d,
                            z ∈ (J ×ˢ (Set.univ : Set (Space d))) \
                              (I ×ˢ E) →
                            w z = 0) := by
  obtain ⟨C, hC, hparent⟩ :=
    indicatorCutoffSource_uniform_energy_bound hd hs0 hs1
      hlambdaOrig hLambdaOrig hlambdaT
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ a b hab hba K hK LambdaT hLambdaT Ktilde hKtilde
    u f hsol htail
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
      (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  have hresult := hparent p hp Ω hΩ a b hab hba K hK LambdaT hLambdaT
    Ktilde hKtilde u f hsol htail
  dsimp only at hresult
  obtain ⟨w, h, hw, hwzero, hcont, hinit, hsections, _htrace,
    henergyFinite, henergyBound⟩ := hresult
  obtain ⟨hwPast, hwzeroPast, hcontPast, hinitPast, hsectionsPast,
      htracePast, henergyEq, hpast, _hfuture, hparabolicExterior⟩ :=
    publicSolution_zeroPastRepresentative (s := s) (a := a) (b := b)
      (hab := hab) (D := E) (K := Ktilde) (f := F) (w := w) (h := h)
      hw hwzero hcont hinit hsections
  refine ⟨zeroPastRepresentative a w, h, hwPast, hwzeroPast, hcontPast,
    hinitPast, hsectionsPast, (by simpa only [sub_zero] using htracePast), ?_, ?_, hpast,
      hparabolicExterior⟩
  · rw [henergyEq]
    exact henergyFinite
  · intro t ht
    rw [henergyEq]
    exact henergyBound t ht

/-- The patched-kernel cutoff solution can be chosen literally zero at and
before the initial time, with the same original product-supremum bound. -/
theorem patchedCutoff_f2_uniform_energy_bound_with_zero_past
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (a b : ℝ), a < b → b - a ≤ 1 →
            ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
              ∀ (u f : SpaceTime d → ℝ),
                IsWeakSolution s K (Ioo a b)
                  (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
                eLpNorm u ∞
                  (volume.restrict
                    (Ioo a b ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ)))) < ∞ →
                let I : Set ℝ := Ioo a b
                let E : Set (Space d) :=
                  Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
                let Kpatch : Kernel d :=
                  patchedKernel K s lambda Lambda hlambda hLambda
                let F : SpaceTime d → ℝ := fun z =>
                  u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
                    (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
                ∃ (w : SpaceTime d → ℝ)
                  (h : ℝ → Lp ℝ 2 (volume.restrict E)),
                  IsWeakSolution s Kpatch I E w F ∧
                  (∀ t x, x ∉ E → w (t, x) = 0) ∧
                  ContinuousOn h (Icc a b) ∧ h a = 0 ∧
                  (∀ t ∈ Icc a b,
                    ∃ hm : MemLp (fun x => w (t, x)) 2
                      (volume.restrict E),
                      hm.toLp (fun x => w (t, x)) = h t) ∧
                  (∀ A : Set (Space d), A ⊆ E →
                    Tendsto
                      (fun t => eLpNorm (fun x => w (t, x)) 2
                        (volume.restrict A))
                      (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
                  (∫⁻ t in I,
                    fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
                  (∀ t ∈ Icc a b,
                    ‖h t‖ ^ 2 +
                      (∫⁻ τ in I,
                        fractionalEnergy s univ univ
                          (fun x => w (τ, x))).toReal ≤
                      C * (eLpNorm u ∞
                        (volume.restrict
                          (I ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ))))).toReal ^ 2) ∧
                  (∀ t x, t ≤ a → w (t, x) = 0) ∧
                  (∀ J : Set ℝ, J ⊆ Iio b →
                    ∀ z : SpaceTime d,
                      z ∈ (J ×ˢ (Set.univ : Set (Space d))) \
                        (I ×ˢ E) →
                      w z = 0) := by
  obtain ⟨C, hC, hparent⟩ :=
    patchedCutoff_f2_uniform_energy_bound hd hs0 hs1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ a b hab hba K hK u f hsol hproductSup
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
  let F : SpaceTime d → ℝ := fun z =>
    u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
      (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
  have hresult := hparent p hp Ω hΩ a b hab hba K hK u f hsol hproductSup
  dsimp only at hresult
  obtain ⟨w, h, hw, hwzero, hcont, hinit, hsections, _htrace,
    henergyFinite, henergyBound⟩ := hresult
  obtain ⟨hwPast, hwzeroPast, hcontPast, hinitPast, hsectionsPast,
      htracePast, henergyEq, hpast, _hfuture, hparabolicExterior⟩ :=
    publicSolution_zeroPastRepresentative (s := s) (a := a) (b := b)
      (hab := hab) (D := E) (K := Kpatch) (f := F) (w := w) (h := h)
      hw hwzero hcont hinit hsections
  refine ⟨zeroPastRepresentative a w, h, hwPast, hwzeroPast, hcontPast,
    hinitPast, hsectionsPast, (by simpa only [sub_zero] using htracePast), ?_, ?_, hpast,
      hparabolicExterior⟩
  · rw [henergyEq]
    exact henergyFinite
  · intro t ht
    rw [henergyEq]
    exact henergyBound t ht

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
