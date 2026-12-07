/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InnerFiniteLpFiniteness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffReconstruction
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Apply the literal patched-cutoff reconstruction to actual unit data with
finite ordinary-tail Lᵖ control. The required interior product supremum is
derived from finite-tail local finiteness on Q(0,0,7/9). -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal Topology

/-- Reconstruct the same actual patched-kernel solution and cutoff
auxiliaries from unit public data with a finite ordinary-tail Lᵖ norm. The
original product supremum required by the auxiliary construction is obtained
from the finite-tail theorem on the larger 7/9 cylinder, then restricted to
the reconstruction interval and domain. -/
theorem patchedCutoff_reconstruction_finiteLp_tail_unit_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d)
    (hK : IsEllipticKernel s lambda Lambda K)
    (u f : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s K (Ioo (-1) 0)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (hzero : u =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0)
    (hsource : mixedLpNorm q r (Ioo (-1) 0)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) f < ∞)
    (htail : tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u < ∞) :
    let a : ℝ := -((6 / 9 : ℝ) ^ (2 * s))
    let b : ℝ := 0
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
  let a : ℝ := -((6 / 9 : ℝ) ^ (2 * s))
  let b : ℝ := 0
  let Iparent : Set ℝ := Ioo a b
  let Bunit : Set (Space d) := Metric.ball 0 (1 : ℝ)
  let U : Set (Space d) := Metric.ball 0 (7 / 9 : ℝ)
  have hpow : (6 / 9 : ℝ) ^ (2 * s) ≤ (7 / 9 : ℝ) ^ (2 * s) :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
  have hpow_lt : (6 / 9 : ℝ) ^ (2 * s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hab : a < b := by
    dsimp [a, b]
    exact neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hba : b - a ≤ 1 := by
    simpa [a, b] using hpow_lt.le
  have hparentUnit : Iparent ⊆ Ioo (-1) 0 := by
    intro t ht
    change t ∈ Ioo (-((6 / 9 : ℝ) ^ (2 * s))) 0 at ht
    constructor
    · have hleft : (-1 : ℝ) < -((6 / 9 : ℝ) ^ (2 * s)) := by
        linarith [hpow_lt]
      exact hleft.trans ht.1
    · exact ht.2
  have hweakParent : IsWeakSolution s K Iparent
      (Ω ∩ Bunit) u f :=
    IsWeakSolution.restrict_time s K (Ioo (-1) 0) Iparent
      (Ω ∩ Bunit) u f hweak isOpen_Ioo hparentUnit
  have hzeroParent : u =ᵐ[volume.restrict
      (Iparent ×ˢ (Bunit \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hparentUnit (Subset.rfl : (Bunit \ Ω) ⊆ (Bunit \ Ω))) hzero
  have htailParent : tailTimeNorm p Iparent s (1 / 2 : ℝ) 0 u < ∞ := by
    apply lt_of_le_of_lt _ htail
    exact eLpNorm_mono_measure _ (Measure.restrict_mono hparentUnit le_rfl)
  have htheta := publicWeak_finiteLp_tail_unit_theta_finite
    (d := d) hd (s := s) hs0 hs1 hds q r qprime rprime hq hr hgap
    p hp lambda Lambda hlambda hLambda Ω hΩ K hK u f hweak hzero hsource htail
  have hQ7 : eLpNorm u ∞ (volume.restrict
      (centeredCylinder s (univ : Set (Space d)) 0 0 (7 / 9 : ℝ))) < ∞ :=
    htheta (7 / 9 : ℝ) (by norm_num) (by norm_num)
  have hprodSubset : Iparent ×ˢ (Ω ∩ U) ⊆
      centeredCylinder s (univ : Set (Space d)) 0 0 (7 / 9 : ℝ) := by
    intro z hz
    rcases z with ⟨t, x⟩
    rcases hz with ⟨ht, hx⟩
    change t ∈ Ioo (-((6 / 9 : ℝ) ^ (2 * s))) 0 at ht
    change x ∈ Ω ∩ Metric.ball 0 (7 / 9 : ℝ) at hx
    change t ∈ backwardInterval s 0 (7 / 9 : ℝ) ∧
      x ∈ (univ : Set (Space d)) ∩ Metric.ball 0 (7 / 9 : ℝ)
    constructor
    · simp only [backwardInterval, zero_sub]
      exact ⟨(neg_le_neg hpow).trans_lt ht.1, ht.2⟩
    · exact ⟨Set.mem_univ x, hx.2⟩
  have hproductSup : eLpNorm u ∞ (volume.restrict
      (Iparent ×ˢ (Ω ∩ U))) < ∞ := by
    apply (eLpNorm_mono_measure u
      (Measure.restrict_mono_set volume hprodSubset)).trans_lt
    exact hQ7
  exact patchedCutoff_reconstruction_publicSolution_exists
    (d := d) hd (s := s) (a := a) (b := b) hs0 hs1 hab hba Ω hΩ
    (p := p) hp (lambda := lambda) (Lambda := Lambda) (K := K) hK
    hlambda hLambda u f hweakParent hzeroParent htailParent hproductSup

end MathLeanDirichletHeatKernelBounds.Internal.Interior
