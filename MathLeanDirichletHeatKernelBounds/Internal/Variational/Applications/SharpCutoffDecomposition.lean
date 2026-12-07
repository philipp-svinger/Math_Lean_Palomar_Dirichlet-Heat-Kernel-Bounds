/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffAuxiliary
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffAuxiliary
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity

/-! The actual sharp-indicator decomposition for the patched kernel. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

variable {d : ℕ}

private theorem sharp_cutoff_zero_exterior
    {d : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {Ω U B : Set (Space d)}
    (hΩ : MeasurableSet Ω) (hB : MeasurableSet B) (hUB : U ⊆ B)
    {u v : SpaceTime d → ℝ} (hu : u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0)
    (hin : ∀ z, z.2 ∈ U → z.2 ∉ Ω → v z = u z)
    (hout : ∀ z, z.2 ∉ U → v z = 0) :
    v =ᵐ[volume.restrict (I ×ˢ Ωᶜ)] 0 := by
  apply (ae_restrict_iff' (hI.prod hΩ.compl)).mpr
  filter_upwards [(ae_restrict_iff' (hI.prod (hB.diff hΩ))).mp hu] with z hz hExt
  by_cases hU : z.2 ∈ U
  · exact (hin z hU hExt.2).trans (hz ⟨hExt.1, hUB hU, hExt.2⟩)
  · exact hout z hU

/-- Subtract the two zero-data cutoff solutions to recover the original-source equation on `Ω ∩
B(0,6/9)`. Outside that region the remainder agrees with the sharp cutoff and vanishes outside
`B(0,7/9)`. -/
theorem sharpCutoff_decomposition
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b) (hba : b - a ≤ 1)
    (p : ℝ≥0∞) (hp : (2 : ℝ≥0∞) ≤ p)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    {lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (htail : tailTimeNorm p (Ioo a b) s (1 / 2 : ℝ) 0 u < ∞)
    (hproductSup : eLpNorm u ∞
      (volume.restrict
        (Ioo a b ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ)))) < ∞)
    (hlocalZero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball 0 (1 : ℝ) \ Ω))] 0) :
    let I : Set ℝ := Ioo a b
    let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
    let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
    let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
    let uCut : SpaceTime d → ℝ := fun z =>
      U.indicator (fun x => u (z.1, x)) z.2
    let F1 : SpaceTime d → ℝ := fun z =>
      exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
    let F2 : SpaceTime d → ℝ := fun z => u z *
      (∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
    ∃ w1 : SpaceTime d → ℝ,
    ∃ h1 : ℝ → Lp ℝ 2 (volume.restrict E),
    ∃ w2 : SpaceTime d → ℝ,
    ∃ h2 : ℝ → Lp ℝ 2 (volume.restrict E),
      IsWeakSolution s Kpatch I E w1 F1 ∧
      (∀ t x, x ∉ E → w1 (t, x) = 0) ∧
      ContinuousOn h1 (Icc a b) ∧
      h1 a = 0 ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => w1 (t, x)) 2 (volume.restrict E),
          hm.toLp (fun x => w1 (t, x)) = h1 t) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => w1 (t, x)) 2
          (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w1 (t, x))) < ∞ ∧
      (∀ w : SpaceTime d → ℝ,
        IsWeakSolution s Kpatch I E w F1 →
        w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 →
        (∀ A : Set (Space d), IsCompact A → A ⊆ E →
          Tendsto (fun t => eLpNorm
            (fun x => w (t, x) - (fun _ : Space d => (0 : ℝ)) x) 2
            (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) →
        w =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))] w1) ∧
      IsWeakSolution s Kpatch I E w2 F2 ∧
      (∀ t x, x ∉ E → w2 (t, x) = 0) ∧
      ContinuousOn h2 (Icc a b) ∧
      h2 a = 0 ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => w2 (t, x)) 2 (volume.restrict E),
          hm.toLp (fun x => w2 (t, x)) = h2 t) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm (fun x => w2 (t, x)) 2
          (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w2 (t, x))) < ∞ ∧
      (∀ w : SpaceTime d → ℝ,
        IsWeakSolution s Kpatch I E w F2 →
        w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 →
        (∀ A : Set (Space d), IsCompact A → A ⊆ E →
          Tendsto (fun t => eLpNorm
            (fun x => w (t, x) - (fun _ : Space d => (0 : ℝ)) x) 2
            (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) →
        w =ᵐ[volume.restrict (I ×ˢ (Set.univ : Set (Space d)))] w2) ∧
      IsWeakSolution s Kpatch I E
        (fun z => (uCut z - w1 z) - w2 z) f ∧
      (∀ t x, x ∉ E →
        (uCut (t, x) - w1 (t, x)) - w2 (t, x) = uCut (t, x)) ∧
      (∀ t x, x ∉ U →
        (uCut (t, x) - w1 (t, x)) - w2 (t, x) = 0) ∧
      (fun z => (uCut z - w1 z) - w2 z) =ᵐ[
        volume.restrict (I ×ˢ Ωᶜ)] 0 ∧
      IsWeakSolution s Kpatch I E
        (fun z => w1 z + w2 z) (fun z => F1 z + F2 z) ∧
      (∀ t x, x ∉ E → w1 (t, x) + w2 (t, x) = 0) ∧
      ContinuousOn (fun t => h1 t + h2 t) (Icc a b) ∧
      h1 a + h2 a = 0 ∧
      (∀ t ∈ Icc a b,
        ∃ hm : MemLp (fun x => w1 (t, x) + w2 (t, x)) 2
          (volume.restrict E),
          hm.toLp (fun x => w1 (t, x) + w2 (t, x)) = h1 t + h2 t) ∧
      (∀ A : Set (Space d), A ⊆ E →
        Tendsto (fun t => eLpNorm
          (fun x => w1 (t, x) + w2 (t, x) -
            (fun _ : Space d => (0 : ℝ)) x) 2 (volume.restrict A))
          (nhdsWithin a (Ioi a)) (𝓝 0)) := by
  classical
  dsimp only
  let I : Set ℝ := Ioo a b
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
  let uCut : SpaceTime d → ℝ := fun z =>
    U.indicator (fun x => u (z.1, x)) z.2
  let F1 : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  let F2 : SpaceTime d → ℝ := fun z => u z *
    (∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
  have hIfin : (volume : Measure ℝ) I < ∞ := measure_Ioo_lt_top
  have hKpatch : IsEllipticKernel s lambda Lambda Kpatch := by
    dsimp [Kpatch]
    exact patchedKernel_isElliptic hs0 hlambda hLambda hK
  have haux1 :=
    indicatorCutoffSource_dimensionSafe_publicSolution_exists
      hd hs0 hs1 hab Ω hΩ (p := p) hp hK hlambda hLambda hKpatch hlambda hLambda
      u f hsol htail
  dsimp only [I, E, U, F1] at haux1
  obtain ⟨w1, h1, hw1, hw1zero, hcont1, hinit1, hsections1,
    htrace1, henergy1, hunique1⟩ := haux1
  have haux2 :=
    patchedCutoff_f2_dimensionSafe_publicSolution_exists
      hd hs0 hs1 hab hba Ω hΩ (p := p) hp hK hlambda hLambda u f hsol hproductSup
  dsimp only [I, E, U, Kpatch, F2] at haux2
  obtain ⟨w2, h2, hw2, hw2zero, hcont2, hinit2, hsections2,
    htrace2, henergy2, hunique2⟩ := haux2
  have hcut := IsWeakSolution.patchedCutoff_indicator_equation
    hd hs0 hs1 hK hlambda hLambda p hp I hIfin Ω hΩ u f hsol htail
  dsimp only [I, U, E, Kpatch, uCut, F1, F2] at hcut
  have hsource1 : (fun z => (f z + F1 z + F2 z) - F1 z) = (fun z => f z + F2 z) := by
    funext z
    ring
  have hstep := hsource1 ▸ publicWeakSolution_sub_sources hcut hw1
  have hsource2 : (fun z => (f z + F2 z) - F2 z) = f := by
    funext z
    ring
  have hv := hsource2 ▸ publicWeakSolution_sub_sources hstep hw2
  have hEU : E ⊆ U := by
    intro x hx
    exact Metric.ball_subset_ball (by norm_num : (6 / 9 : ℝ) ≤ 7 / 9) hx.2
  have hU1 : U ⊆ Metric.ball (0 : Space d) (1 : ℝ) :=
    Metric.ball_subset_ball (by norm_num : (7 / 9 : ℝ) ≤ 1)
  have hvOutside (t : ℝ) (x : Space d) (hx : x ∉ E) :
      (uCut (t, x) - w1 (t, x)) - w2 (t, x) = uCut (t, x) := by
    rw [hw1zero t x hx, hw2zero t x hx]
    ring
  have hvZeroOutsideU (t : ℝ) (x : Space d) (hx : x ∉ U) :
      (uCut (t, x) - w1 (t, x)) - w2 (t, x) = 0 := by
    rw [hvOutside t x (fun h => hx (hEU h))]
    exact indicator_of_notMem hx _
  have hvGlobalZero :
      (fun z => (uCut z - w1 z) - w2 z) =ᵐ[volume.restrict (I ×ˢ Ωᶜ)] 0 := by
    refine sharp_cutoff_zero_exterior measurableSet_Ioo hΩ.measurableSet
      Metric.isOpen_ball.measurableSet hU1 hlocalZero ?_ (fun z => hvZeroOutsideU z.1 z.2)
    intro z hzU hzΩ
    exact (hvOutside z.1 z.2 (fun h => hzΩ h.1)).trans (indicator_of_mem hzU _)
  have hsumSolution : IsWeakSolution s Kpatch I E
      (fun z => w1 z + w2 z) (fun z => F1 z + F2 z) := by
    simpa only [one_mul] using publicWeakSolution_linear_sources hw1 hw2 1 1
  have hsumOutside (t : ℝ) (x : Space d) (hx : x ∉ E) :
      w1 (t, x) + w2 (t, x) = 0 := by
    rw [hw1zero t x hx, hw2zero t x hx]
    norm_num
  have hsumCont : ContinuousOn (fun t => h1 t + h2 t) (Icc a b) :=
    hcont1.add hcont2
  have hsumInit : h1 a + h2 a = 0 := by
    simp only [hinit1, hinit2, add_zero]
  have hsumSections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => w1 (t, x) + w2 (t, x)) 2
        (volume.restrict E),
        hm.toLp (fun x => w1 (t, x) + w2 (t, x)) = h1 t + h2 t := by
    intro t ht
    obtain ⟨hm1, hsection1⟩ := hsections1 t ht
    obtain ⟨hm2, hsection2⟩ := hsections2 t ht
    exact ⟨hm1.add hm2, (MemLp.toLp_add hm1 hm2).trans (congrArg₂ (· + ·) hsection1 hsection2)⟩
  have hzeroLp : MemLp (fun _ : Space d => (0 : ℝ)) 2
      (volume.restrict E) := MemLp.zero
  have hzeroPath : hzeroLp.toLp (fun _ : Space d => (0 : ℝ)) =
      h1 a + h2 a := by
    rw [hsumInit]
    exact hzeroLp.toLp_zero
  have hsumTrace : ∀ A : Set (Space d), A ⊆ E →
      Tendsto (fun t => eLpNorm
        (fun x => w1 (t, x) + w2 (t, x) -
          (fun _ : Space d => (0 : ℝ)) x) 2 (volume.restrict A))
        (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A hAE
    exact energyRepresentative_shiftedInitialTrace E hab
      (fun z => w1 z + w2 z) (fun t => h1 t + h2 t)
      hsumCont hsumSections (fun _ : Space d => (0 : ℝ)) hzeroLp hzeroPath A hAE
  refine ⟨w1, h1, w2, h2,
    hw1, hw1zero, hcont1, hinit1, hsections1, htrace1, henergy1, hunique1,
    hw2, hw2zero, hcont2, hinit2, hsections2, htrace2, henergy2, hunique2,
    hv, hvOutside, hvZeroOutsideU, hvGlobalZero,
    hsumSolution, hsumOutside, hsumCont, hsumInit, hsumSections, hsumTrace⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
