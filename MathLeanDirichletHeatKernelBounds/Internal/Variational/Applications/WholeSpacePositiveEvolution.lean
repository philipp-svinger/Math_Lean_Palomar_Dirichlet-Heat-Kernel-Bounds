/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.WholeSpacePositivity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpacePublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ConcreteEvolution

/-! Positive homogeneous physical evolutions from the actual full and
short-jump Gårding solvers, retaining their canonical continuous traces. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal InnerProductSpace

private theorem positiveEvolution_trace_data {d : ℕ} {s a b : ℝ}
    (T : HilbertTriple (Hs d s) (Lp ℝ 2 (volume : Measure (Space d))))
    (A : MeasurableEnergyForm T) (hT : T.inclusion = Hs.toL2CLM s)
    {h₀ : Lp ℝ 2 (volume : Measure (Space d))}
    {U : Lp (Hs d s) 2 (timeAverageMeasure a b)}
    {G : Lp (Hs d s →L[ℝ] ℝ) 2 (timeAverageMeasure a b)}
    {h : ℝ → Lp ℝ 2 (volume : Measure (Space d))}
    (hs : IsParabolicSolution T A a b 0 h₀ U G h) :
    (∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : Hs d s,
      -(∫ t, deriv η t * ⟪Hs.toL2 s (U t), Hs.toL2 s v⟫_ℝ
        ∂timeAverageMeasure a b) = ∫ t, η t * G t v ∂timeAverageMeasure a b) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[timeAverageMeasure a b] (fun t => Hs.toL2 s (U t)) ∧ h a = h₀ := by
  refine ⟨?_, hs.2.2.1, ?_, hs.2.2.2.2⟩
  · intro η hη hc hsupport v
    simpa only [HilbertTriple.pivot_apply, hT, Hs.toL2CLM_apply] using
      hs.1 η hη hc hsupport v
  · simpa only [hT, Hs.toL2CLM_apply] using hs.2.2.2.1

/-- Nonnegative global L² data produce a positive whole-space
physical evolution. Positivity comes from kernel Markov testing of the same
Gårding solution that supplies the public representative and initial trace. -/
theorem wholeSpace_positive_evolution_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hab : a < b) (g : Space d → ℝ) (hg : MemLp g 2 volume)
    (hgpos : 0 ≤ᵐ[volume] g) :
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      ContinuousOn h (Icc a b) ∧ h a = hg.toLp g ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ E : Set (Space d), E ⊆ univ →
        Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E))
          (𝓝[>] a) (𝓝 0)) ∧
      (∀ t ∈ Icc a b, 0 ≤ᵐ[volume] (h t : Space d → ℝ)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ ∧
      IsLocalWeakSolution s K (Ioo a b) univ u 0 := by
  have h₀pos : 0 ≤ᵐ[volume] (hg.toLp g : Space d → ℝ) := by
    filter_upwards [hg.coeFn_toLp, hgpos] with x hx hpx
    rw [hx]
    exact hpx
  have hex {μ : Measure ℝ} (hμ : μ = timeAverageMeasure a b) : ∃ (U : Lp (Hs d s) 2 (μ))
      (G : Lp (Hs d s →L[ℝ] ℝ) 2 (μ))
      (h : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      (∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
        HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : Hs d s,
        -(∫ t, deriv η t * ⟪Hs.toL2 s (U t), Hs.toL2 s v⟫_ℝ
          ∂μ) = ∫ t, η t * G t v ∂μ) ∧
      (∀ᵐ t ∂μ, ∀ v : Hs d s,
        G t v + energyForm K t (Hs.toL2 s (U t)) (Hs.toL2 s v) = 0) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[μ] (fun t => Hs.toL2 s (U t)) ∧
      h a = hg.toLp g ∧
      (∀ t ∈ Icc a b, 0 ≤ᵐ[volume] (h t : Space d → ℝ)) := by
    subst μ
    have naturalExists := ConcreteEvolution.wholeSpace_kernel_garding_parabolic_exists
      hd hs0 hs1 hK hlambda hLambda hab 0 (hg.toLp g)
    refine naturalExists.elim ?_
    intro U afterU
    refine afterU.elim ?_
    intro G afterG
    refine afterG.elim ?_
    intro h data
    have raw := positiveEvolution_trace_data (wholeSpaceEnergyTriple hd s hs0 hs1)
      (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) rfl data.1
    have hpositive := wholeSpace_kernel_solution_nonnegative hd hs0 hs1 hab
      (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) K
      (fun t v w => hsKernelBilin_apply hd hK hlambda hLambda t v w) data.1 h₀pos
    refine ⟨U, G, h, raw.1, ?_, raw.2.1, raw.2.2.1, raw.2.2.2, hpositive⟩
    filter_upwards [data.2.1, Lp.coeFn_zero (E := Hs d s →L[ℝ] ℝ)
      (p := 2) (μ := timeAverageMeasure a b)] with t ht hz
    intro v
    exact (ht v).trans (congrArg (fun L : Hs d s →L[ℝ] ℝ => L v) hz)
  refine (hex (timeAverageMeasure_eq_open a b).symm).elim ?_
  intro U afterU
  refine afterU.elim ?_
  intro G afterG
  refine afterG.elim ?_
  intro h data
  have publicExists := wholeSpace_energyPath_localWeak_representative hd hs0 hs1 hab
    K (hlambda.le.trans hLambda) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
    U G h data.2.2.1 data.2.2.2.1 data.1 data.2.1
  refine publicExists.elim ?_
  intro u publicData
  have hsections := publicData.2.1
  refine ⟨u, h, data.2.2.1, data.2.2.2.2.1, hsections, ?_,
    data.2.2.2.2.2, publicData.2.2.1, publicData.2.2.2⟩
  intro E hE
  exact wholeSpace_initialTrace_of_sections hab u h data.2.2.1 hsections
    g hg data.2.2.2.2.1.symm E

/-- Nonnegative global L² data produce a positive short-jump
physical evolution. Positivity comes from kernel Markov testing of the same
Gårding solution that supplies the public representative and initial trace. -/
theorem wholeSpace_jumpTruncated_positive_evolution_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hab : a < b) (g : Space d → ℝ) (hg : MemLp g 2 volume)
    (hgpos : 0 ≤ᵐ[volume] g) :
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      ContinuousOn h (Icc a b) ∧ h a = hg.toLp g ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ E : Set (Space d), E ⊆ univ →
        Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E))
          (𝓝[>] a) (𝓝 0)) ∧
      (∀ t ∈ Icc a b, 0 ≤ᵐ[volume] (h t : Space d → ℝ)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ ∧
      IsLocalWeakSolution s (jumpTruncatedKernel K ρ) (Ioo a b) univ u 0 := by
  have h₀pos : 0 ≤ᵐ[volume] (hg.toLp g : Space d → ℝ) := by
    filter_upwards [hg.coeFn_toLp, hgpos] with x hx hpx
    rw [hx]
    exact hpx
  have hex {μ : Measure ℝ} (hμ : μ = timeAverageMeasure a b) : ∃ (U : Lp (Hs d s) 2 (μ))
      (G : Lp (Hs d s →L[ℝ] ℝ) 2 (μ))
      (h : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      (∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
        HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : Hs d s,
        -(∫ t, deriv η t * ⟪Hs.toL2 s (U t), Hs.toL2 s v⟫_ℝ
          ∂μ) = ∫ t, η t * G t v ∂μ) ∧
      (∀ᵐ t ∂μ, ∀ v : Hs d s,
        G t v + energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s (U t)) (Hs.toL2 s v) = 0) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[μ] (fun t => Hs.toL2 s (U t)) ∧
      h a = hg.toLp g ∧
      (∀ t ∈ Icc a b, 0 ≤ᵐ[volume] (h t : Space d → ℝ)) := by
    subst μ
    have naturalExists := ConcreteEvolution.wholeSpace_jumpTruncated_garding_parabolic_exists
      hd hs0 hs1 hK hlambda hLambda hρ hab 0 (hg.toLp g)
    refine naturalExists.elim ?_
    intro U afterU
    refine afterU.elim ?_
    intro G afterG
    refine afterG.elim ?_
    intro h data
    have raw := positiveEvolution_trace_data (wholeSpaceEnergyTriple hd s hs0 hs1)
      (jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ) rfl data.1
    have hpositive := wholeSpace_kernel_solution_nonnegative hd hs0 hs1 hab
      (jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ) (jumpTruncatedKernel K ρ)
      (jumpTruncatedForm_apply hd hs0 hs1 hK hlambda hLambda hρ) data.1 h₀pos
    refine ⟨U, G, h, raw.1, ?_, raw.2.1, raw.2.2.1, raw.2.2.2, hpositive⟩
    filter_upwards [data.2.1, Lp.coeFn_zero (E := Hs d s →L[ℝ] ℝ)
      (p := 2) (μ := timeAverageMeasure a b)] with t ht hz
    intro v
    exact (ht v).trans (congrArg (fun L : Hs d s →L[ℝ] ℝ => L v) hz)
  refine (hex (timeAverageMeasure_eq_open a b).symm).elim ?_
  intro U afterU
  refine afterU.elim ?_
  intro G afterG
  refine afterG.elim ?_
  intro h data
  have publicExists := wholeSpace_energyPath_localWeak_representative hd hs0 hs1 hab
    (jumpTruncatedKernel K ρ) (hlambda.le.trans hLambda) (jumpTruncatedKernel_measurable hK ρ)
      (fun t x y hxy => jumpTruncatedKernel_upper hK ρ t hxy)
    U G h data.2.2.1 data.2.2.2.1 data.1 data.2.1
  refine publicExists.elim ?_
  intro u publicData
  have hsections := publicData.2.1
  refine ⟨u, h, data.2.2.1, data.2.2.2.2.1, hsections, ?_,
    data.2.2.2.2.2, publicData.2.2.1, publicData.2.2.2⟩
  intro E hE
  exact wholeSpace_initialTrace_of_sections hab u h data.2.2.1 hsections
    g hg data.2.2.2.2.1.symm E

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
