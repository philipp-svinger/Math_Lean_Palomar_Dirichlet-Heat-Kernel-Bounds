/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedLpSourceBound
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IndicatorLpSourceBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Reconstruct the original-source equation by subtracting the two actual
zero-data auxiliaries from the sharp patched cutoff. The original finite
product supremum remains a scoped input of the f₂ construction. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

private theorem reconstruction_source_cancel {α : Type*} (f F1 F2 : α → ℝ) :
    (fun z => (f z + F1 z + F2 z) - F1 z - F2 z) = f := by
  funext z
  ring

/-- The sharp cutoff is bounded globally by the original interior product
supremum when the original function vanishes between the domain and the
larger spatial set. No global measurability of the original function is used. -/
private theorem reconstruction_sharp_sup_le {d : ℕ}
    (I : Set ℝ) (hI : MeasurableSet I)
    (Ω U V : Set (Space d)) (hΩ : MeasurableSet Ω) (hU : MeasurableSet U)
    (hUV : U ⊆ V) (u : SpaceTime d → ℝ)
    (hzero : u =ᵐ[volume.restrict (I ×ˢ (V \ Ω))] 0)
    (hfinite : eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U))) < ∞)
    (hcutm : AEStronglyMeasurable
      (fun z : SpaceTime d => U.indicator (fun x => u (z.1, x)) z.2)
      (volume.restrict (I ×ˢ (univ : Set (Space d))))) :
    eLpNorm (fun z : SpaceTime d => U.indicator (fun x => u (z.1, x)) z.2) ∞
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
      eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U))) := by
  classical
  let A : ℝ := (eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U)))).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hbound := Interior.ae_abs_le_eLpNorm_top_toReal
    (volume.restrict (I ×ˢ (Ω ∩ U))) u hfinite
  have hin : ∀ᵐ z ∂volume.restrict (I ×ˢ (Ω ∩ U)),
      |U.indicator (fun x => u (z.1, x)) z.2| ≤ A := by
    filter_upwards [hbound, ae_restrict_mem (hI.prod (hΩ.inter hU))] with z hz hmem
    rw [Set.indicator_of_mem hmem.2.2]
    exact hz
  have hBadSubset : I ×ˢ (U \ Ω) ⊆ I ×ˢ (V \ Ω) := by
    apply Set.prod_mono (subset_rfl : I ⊆ I)
    intro x hx
    exact ⟨hUV hx.1, hx.2⟩
  have hzSmall : u =ᵐ[volume.restrict (I ×ˢ (U \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hBadSubset hzero
  have hgap : ∀ᵐ z ∂volume.restrict (I ×ˢ (U \ Ω)),
      |U.indicator (fun x => u (z.1, x)) z.2| ≤ A := by
    filter_upwards [hzSmall, ae_restrict_mem (hI.prod (hU.diff hΩ))] with z hz hmem
    simpa only [Set.indicator_of_mem hmem.2.1, hz, Pi.zero_apply, abs_zero] using hA
  have hUcover : (Ω ∩ U) ∪ (U \ Ω) = U := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have hcoverIn : (I ×ˢ (Ω ∩ U)) ∪ (I ×ˢ (U \ Ω)) = I ×ˢ U := by
    rw [← Set.prod_union, hUcover]
  have hsmall : ∀ᵐ z ∂volume.restrict (I ×ˢ U),
      |U.indicator (fun x => u (z.1, x)) z.2| ≤ A := by
    rw [← hcoverIn]
    exact (ae_restrict_union_iff _ _ _).2 ⟨hin, hgap⟩
  have hout : ∀ᵐ z ∂volume.restrict (I ×ˢ Uᶜ),
      |U.indicator (fun x => u (z.1, x)) z.2| ≤ A := by
    filter_upwards [ae_restrict_mem (hI.prod hU.compl)] with z hz
    simpa only [Set.indicator_of_notMem hz.2, abs_zero] using hA
  have hcover : (I ×ˢ U) ∪ (I ×ˢ Uᶜ) = I ×ˢ (univ : Set (Space d)) := by
    rw [← Set.prod_union, union_compl_self]
  have hall : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))),
      |U.indicator (fun x => u (z.1, x)) z.2| ≤ A := by
    rw [← hcover]
    exact (ae_restrict_union_iff _ _ _).2 ⟨hsmall, hout⟩
  calc
    _ = eLpNormEssSup
        (fun z : SpaceTime d => U.indicator (fun x => u (z.1, x)) z.2)
        (volume.restrict (I ×ˢ (univ : Set (Space d)))) := eLpNorm_exponent_top hcutm
    _ ≤ ENNReal.ofReal A := eLpNormEssSup_le_of_ae_bound
      (hall.mono fun _ hz => by simpa only [Real.norm_eq_abs] using hz)
    _ = _ := ENNReal.ofReal_toReal hfinite.ne

/-- The two literal cutoff auxiliaries reconstruct an actual original-source
public solution for the literal patched kernel on Ω ∩ B(0,6/9). Their actual
zero-initial paths, closed sections, full energies and quantitative global
suprema are retained. The resulting v is globally bounded, conditional on
the explicitly supplied finite original interior product supremum. -/
theorem patchedCutoff_reconstruction_publicSolution_exists
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b) (hba : b - a ≤ 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 2 ≤ p) {lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0)
    (htail : tailTimeNorm p (Ioo a b) s (1 / 2 : ℝ) 0 u < ∞)
    (hproductSup : eLpNorm u ∞ (volume.restrict
      (Ioo a b ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ)))) < ∞) :
    let I : Set ℝ := Ioo a b
    let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
    let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
    let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
    let uCut : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2
    let F1 : SpaceTime d → ℝ := fun z =>
      exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
    let F2 : SpaceTime d → ℝ := fun z => u z *
      (∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
    let Ccut : ℝ := Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)
    let C2 : ℝ := 2 * Lambda *
      (((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
    ∃ (w1 : SpaceTime d → ℝ) (h1 : ℝ → Lp ℝ 2 (volume.restrict E))
      (w2 : SpaceTime d → ℝ) (h2 : ℝ → Lp ℝ 2 (volume.restrict E)),
      let v : SpaceTime d → ℝ := fun z => uCut z - w1 z - w2 z
      (IsWeakSolution s Kpatch I E w1 F1 ∧
        (∀ t x, x ∉ E → w1 (t, x) = 0) ∧
        ContinuousOn h1 (Icc a b) ∧ h1 a = 0 ∧
        (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w1 (t, x)) 2 (volume.restrict E),
          hm.toLp (fun x => w1 (t, x)) = h1 t) ∧
        (∀ᵐ t ∂volume.restrict I, (h1 t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => w1 (t, x))) ∧
        (∀ A : Set (Space d), A ⊆ E → Tendsto
          (fun t => eLpNorm (fun x => w1 (t, x)) 2 (volume.restrict A))
          (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w1 (t, x))) < ∞ ∧
        eLpNorm w1 ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
          ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * Ccut *
            (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal)) ∧
      (IsWeakSolution s Kpatch I E w2 F2 ∧
        (∀ t x, x ∉ E → w2 (t, x) = 0) ∧
        ContinuousOn h2 (Icc a b) ∧ h2 a = 0 ∧
        (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w2 (t, x)) 2 (volume.restrict E),
          hm.toLp (fun x => w2 (t, x)) = h2 t) ∧
        (∀ᵐ t ∂volume.restrict I, (h2 t : Space d → ℝ) =ᵐ[volume.restrict E]
          (fun x => w2 (t, x))) ∧
        (∀ A : Set (Space d), A ⊆ E → Tendsto
          (fun t => eLpNorm (fun x => w2 (t, x)) 2 (volume.restrict A))
          (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w2 (t, x))) < ∞ ∧
        eLpNorm w2 ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
          ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * C2 *
            (eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U)))).toReal)) ∧
      IsWeakSolution s Kpatch I E v f ∧
      (∀ t x, x ∈ U → v (t, x) = u (t, x) - w1 (t, x) - w2 (t, x)) ∧
      eLpNorm v ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
        eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U))) +
        ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * Ccut *
          (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal) +
        ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * C2 *
          (eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U)))).toReal) ∧
      eLpNorm v ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) < ∞ := by
  dsimp only
  let I : Set ℝ := Ioo a b
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
  let uCut : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2
  let F1 : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K U (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  let F2 : SpaceTime d → ℝ := fun z => u z *
    (∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
  let Ccut : ℝ := Lambda * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)
  let C2 : ℝ := 2 * Lambda *
    (((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ (univ : Set (Space d)))
  have hKpatch : IsEllipticKernel s lambda Lambda Kpatch :=
    patchedKernel_isElliptic hs0 hlambda hLambda hK
  have hcutWeak : IsWeakSolution s Kpatch I E uCut (fun z => f z + F1 z + F2 z) :=
    IsWeakSolution.patchedCutoff_indicator_equation hd hs0 hs1 hK hlambda hLambda
      p hp I measure_Ioo_lt_top Ω hΩ u f hsol htail
  have hcutNorm : eLpNorm uCut ∞ μ ≤
      eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U))) :=
    reconstruction_sharp_sup_le I measurableSet_Ioo Ω U (Metric.ball 0 1)
      hΩ.measurableSet Metric.isOpen_ball.measurableSet (Metric.ball_subset_ball (by norm_num))
      u hzero hproductSup hcutWeak.2.2.2.1
  have factory := Interior.indicatorCutoffSource_zeroData_mixedLp_bound
    hd hs0 hs1 hlambda hLambda hlambda
  refine factory.elim ?_
  intro C hC
  have first := hC.2 p hp Ω hΩ a b hab hba K hK Lambda hLambda Kpatch hKpatch
    u f hsol htail
  refine first.elim ?_
  intro w1 hw1
  refine hw1.elim ?_
  intro h1 data1
  have second := patchedCutoff_f2_dimensionSafe_bounded_publicSolution_exists
    hd hs0 hs1 hab hba Ω hΩ hp hK hlambda hLambda u f hsol hproductSup
  refine second.elim ?_
  intro w2 hw2
  refine hw2.elim ?_
  intro h2 data2
  let v : SpaceTime d → ℝ := fun z => uCut z - w1 z - w2 z
  let R1 : ℝ := (b - a) ^ (1 - invExponent p) * Ccut *
    (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal
  let R2 : ℝ := (b - a) ^ (1 - invExponent p) * C2 *
    (eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U)))).toReal
  have hN1 : eLpNorm w1 ∞ μ ≤ ENNReal.ofReal R1 := data1.2.2.2.2.2.2.2.2.2.2.2
  have hN2 : eLpNorm w2 ∞ μ ≤ ENNReal.ofReal R2 := data2.2.2.2.2.2.2.2.1
  have htrace2 : ∀ᵐ t ∂volume.restrict I,
      (h2 t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => w2 (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsectionData := data2.2.2.2.2.1 t (Ioo_subset_Icc_self ht)
    refine hsectionData.elim ?_
    intro hm heq
    have hClassEq : h2 t = hm.toLp (fun x => w2 (t, x)) := heq.symm
    have hClassAE : (h2 t : Space d → ℝ) =ᵐ[volume.restrict E]
        (hm.toLp (fun x => w2 (t, x)) : Space d → ℝ) := (congrArg
      (fun q : Lp ℝ 2 (volume.restrict E) => (q : Space d → ℝ)) hClassEq).eventuallyEq
    exact hClassAE.trans hm.coeFn_toLp
  have hsub1 := publicWeakSolution_sub_sources hcutWeak data1.1
  have hsub2 := publicWeakSolution_sub_sources hsub1 data2.1
  have hsourceEq := reconstruction_source_cancel f F1 F2
  have hweakv : IsWeakSolution s Kpatch I E v f :=
    Eq.mp (congrArg (fun q : SpaceTime d → ℝ => IsWeakSolution s Kpatch I E v q)
      hsourceEq) hsub2
  have hpoint : ∀ t x, x ∈ U → v (t, x) = u (t, x) - w1 (t, x) - w2 (t, x) := by
    intro t x hx
    exact congrArg (fun q : ℝ => q - w1 (t, x) - w2 (t, x))
      (Set.indicator_of_mem hx (fun y => u (t, y)))
  have htri1 : eLpNorm (fun z => uCut z - w1 z) ∞ μ ≤
      eLpNorm uCut ∞ μ + eLpNorm w1 ∞ μ :=
    eLpNorm_sub_le (f := uCut) (g := w1) (μ := μ) le_top
  have htri2 : eLpNorm v ∞ μ ≤
      eLpNorm (fun z => uCut z - w1 z) ∞ μ + eLpNorm w2 ∞ μ :=
    eLpNorm_sub_le (f := fun z => uCut z - w1 z) (g := w2) (μ := μ) le_top
  have hquant : eLpNorm v ∞ μ ≤
      eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U))) +
        ENNReal.ofReal R1 + ENNReal.ofReal R2 :=
    (htri2.trans (add_le_add htri1 le_rfl)).trans
      (add_le_add (add_le_add hcutNorm hN1) hN2)
  have hfinite : eLpNorm v ∞ μ < ∞ := hquant.trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr
      ⟨hproductSup, ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩)
  refine ⟨w1, h1, w2, h2, ?_, ?_, hweakv, hpoint, hquant, hfinite⟩
  · exact ⟨data1.1,
      data1.2.1,
      data1.2.2.1,
      data1.2.2.2.1,
      data1.2.2.2.2.1,
      data1.2.2.2.2.2.1,
      data1.2.2.2.2.2.2.1,
      data1.2.2.2.2.2.2.2.1,
      hN1⟩
  · exact ⟨data2.1,
      data2.2.1,
      data2.2.2.1,
      data2.2.2.2.1,
      data2.2.2.2.2.1,
      htrace2,
      data2.2.2.2.2.2.1,
      data2.2.2.2.2.2.2.1,
      hN2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
