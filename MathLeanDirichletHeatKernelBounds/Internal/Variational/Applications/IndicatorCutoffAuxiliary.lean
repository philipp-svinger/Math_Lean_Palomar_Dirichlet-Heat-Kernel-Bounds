/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.DimensionSafeLpSource

/-! The dimension-safe public auxiliary solution for the literal sharp
exterior-indicator source in the cutoff argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- The separated indicator source gives a unique zero-data weak solution on `Ω ∩ B(0,6/9)` for
each elliptic comparison kernel. Its finite mixed norm follows from the half-radius tail. The
solution has a continuous L² trace and finite global fractional energy. -/
theorem indicatorCutoffSource_dimensionSafe_publicSolution_exists
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 2 ≤ p)
    {lambdaOrig LambdaOrig : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambdaOrig LambdaOrig K)
    (hlambdaOrig : 0 < lambdaOrig) (hLambdaOrig : lambdaOrig ≤ LambdaOrig)
    {lambdaT LambdaT : ℝ} {Ktilde : Kernel d}
    (hKtilde : IsEllipticKernel s lambdaT LambdaT Ktilde)
    (hlambdaT : 0 < lambdaT) (hLambdaT : lambdaT ≤ LambdaT)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (htail : tailTimeNorm p (Ioo a b) s (1 / 2 : ℝ) 0 u < ∞) :
    let I : Set ℝ := Ioo a b
    let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
    let F : SpaceTime d → ℝ := fun z =>
      exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
        (fun _ : Space d => (0 : ℝ)) u z.1 z.2
    ∃ w : SpaceTime d → ℝ,
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      IsWeakSolution s Ktilde I E w F ∧
      (∀ t x, x ∉ E → w (t, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧
      h a = 0 ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict E),
          hm.toLp (fun x => w (t, x)) = h t) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => w (t, x)) 2
          (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      ∀ v : SpaceTime d → ℝ,
        IsWeakSolution s Ktilde I E v F →
        v =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 →
        (∀ A : Set (Space d), IsCompact A → A ⊆ E →
          Tendsto (fun t => eLpNorm
            (fun x => v (t, x) - (fun _ : Space d => (0 : ℝ)) x) 2
            (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) →
        v =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))] w := by
  dsimp only
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
      (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hΩ.inter Metric.isOpen_ball
  have hEbounded : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset inter_subset_right
  have hnormBound := indicatorCutoffSource_mixedLpNorm_le
    hd hs0 hK hlambdaOrig hLambdaOrig p I Ω hΩ u f hsol
  have hnormBound' : mixedLpNorm p ∞ I E F ≤
      ENNReal.ofReal
        (LambdaOrig * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)) *
        tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    simpa only [I, E, F] using hnormBound
  have hsourceFinite : mixedLpNorm p ∞ I E F < ∞ :=
    lt_of_le_of_lt hnormBound'
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)
  have hFmeas : AEMeasurable F (volume.restrict (I ×ˢ E)) := by
    dsimp [F]
    exact exteriorCutoffSource_aemeasurable hK I E
      (Metric.ball 0 (7 / 9 : ℝ)) (fun _ : Space d => (0 : ℝ))
      measurable_const u hsol.2.2.2.1.aemeasurable
  have hFstrong : AEStronglyMeasurable F (volume.restrict (I ×ˢ E)) :=
    hFmeas.aestronglyMeasurable
  have hz : MemLp (fun _ : Space d => (0 : ℝ)) 2 (volume.restrict E) :=
    MemLp.zero
  have hsolution := finiteLpTimeSup_publicSolution_exists
    hd hs0 hs1 hab E hEopen hEbounded hKtilde hlambdaT hLambdaT hp F
    hFstrong hsourceFinite (fun _ : Space d => (0 : ℝ)) hz
  obtain ⟨w, h, hw, hwzero, hh, hinit, hsections, _, htrace, henergy⟩ :=
    hsolution
  have hzLp : hz.toLp (fun _ : Space d => (0 : ℝ)) = 0 := hz.toLp_zero
  have hinit0 : h a = 0 := hinit.trans hzLp
  have htraceZero : ∀ A : Set (Space d), A ⊆ E →
      Tendsto (fun t => eLpNorm (fun x => w (t, x)) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A hAE
    simpa only [sub_zero] using htrace A hAE
  have hwzeroAE : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod hEopen.measurableSet.compl)] with z hz'
    exact hwzero z.1 z.2 hz'.2
  have hwInitial : ∀ A : Set (Space d), IsCompact A → A ⊆ E →
      Tendsto (fun t => eLpNorm
        (fun x => w (t, x) - (fun _ : Space d => (0 : ℝ)) x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A _ hAE
    simpa only [sub_zero] using htraceZero A hAE
  refine ⟨w, h, hw, hwzero, hh, hinit0, hsections, htraceZero, henergy, ?_⟩
  intro v hv hvzero hvinitial
  exact finiteLpTimeSup_publicSolution_unique hd hs0 hs1 hab hKtilde
    hlambdaT hLambdaT (fun _ : Space d => (0 : ℝ)) hz
    hw hwzeroAE hwInitial hv hvzero hvinitial

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
