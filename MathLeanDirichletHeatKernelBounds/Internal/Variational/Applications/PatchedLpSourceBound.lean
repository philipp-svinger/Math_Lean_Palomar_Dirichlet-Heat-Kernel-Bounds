/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffAuxiliary
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LpZeroDataSourceBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! A global supremum bound for the actual second patched-cutoff auxiliary.
The finite original product supremum is an input for this f₂ adapter; it is
not inferred here from the original equation or a finite-Lᵖ tail. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- Retain the entire natural zero-data auxiliary output for the literal
patched-kernel difference source and add its actual global L∞ estimate.
The coefficient is independent of p, including p = ∞. No restriction 2s < d
is used, and no global measurability of the original solution is imposed. -/
theorem patchedCutoff_f2_dimensionSafe_bounded_publicSolution_exists
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (hba : b - a ≤ 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    {p : ℝ≥0∞} (hp : 2 ≤ p)
    {lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball 0 (1 : ℝ)) u f)
    (hproductSup : eLpNorm u ∞
      (volume.restrict
        (Ioo a b ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ)))) < ∞) :
    let I : Set ℝ := Ioo a b
    let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
    let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
    let F : SpaceTime d → ℝ := fun z =>
      u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
        (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
    let C2 : ℝ := 2 * Lambda *
      (((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
    ∃ w : SpaceTime d → ℝ,
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict E),
      IsWeakSolution s Kpatch I E w F ∧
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
      eLpNorm w ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
        ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * C2 *
          (eLpNorm u ∞ (volume.restrict
            (I ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ))))).toReal) ∧
      ∀ v : SpaceTime d → ℝ,
        IsWeakSolution s Kpatch I E v F →
        v =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 →
        (∀ A : Set (Space d), IsCompact A → A ⊆ E →
          Tendsto (fun t => eLpNorm
            (fun x => v (t, x) - (fun _ : Space d => (0 : ℝ)) x) 2
            (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) →
        v =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] w := by
  dsimp only
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let D : Set (Space d) := Ω ∩ Metric.ball 0 (7 / 9 : ℝ)
  let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
  let F : SpaceTime d → ℝ := fun z =>
    u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
      (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
  let C2 : ℝ := 2 * Lambda *
    (((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hC2 : 0 ≤ C2 := by
    dsimp [C2]
    positivity
  have hIvolume : (volume : Measure ℝ) I ≤ 1 := by
    dsimp [I]
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_le_ofReal hba).trans_eq ENNReal.ofReal_one
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEbounded : Bornology.IsBounded E :=
    Metric.isBounded_ball.subset inter_subset_right
  have hID : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hsol.2.2.2.1.mono_measure (Measure.restrict_mono_set _
      (Set.prod_mono (subset_refl I) (subset_univ D)))
  have hsourceBound : mixedLpNorm p ∞ I E F ≤ ENNReal.ofReal C2 *
      eLpNorm u ∞ (volume.restrict (I ×ˢ D)) :=
    patchedCutoff_f2_mixedLpNorm_le_productSup hd hs0 hK hlambda hLambda
      p (le_trans (by norm_num) hp) I hIvolume Ω hΩ u hID
  have hsourceRhsFinite : ENNReal.ofReal C2 *
      eLpNorm u ∞ (volume.restrict (I ×ˢ D)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hproductSup
  have hsourceFinite : mixedLpNorm p ∞ I E F < ∞ :=
    hsourceBound.trans_lt hsourceRhsFinite
  have hsourceReal : (mixedLpNorm p ∞ I E F).toReal ≤ C2 *
      (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal := by
    have hreal := ENNReal.toReal_mono hsourceRhsFinite.ne hsourceBound
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC2] at hreal
    exact hreal
  have hKpatch : IsEllipticKernel s lambda Lambda Kpatch :=
    patchedKernel_isElliptic hs0 hlambda hLambda hK
  have actual := patchedCutoff_f2_dimensionSafe_publicSolution_exists
    hd hs0 hs1 hab hba Ω hΩ hp hK hlambda hLambda u f hsol hproductSup
  refine actual.elim ?_
  intro w hw
  refine hw.elim ?_
  intro h data
  have hweak := data.1
  have hzero := data.2.1
  have hcont := data.2.2.1
  have hinitial := data.2.2.2.1
  have hsections := data.2.2.2.2.1
  have htraceZero := data.2.2.2.2.2.1
  have henergy := data.2.2.2.2.2.2.1
  have hunique := data.2.2.2.2.2.2.2
  have hzeroAE : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hEopen.measurableSet.compl)]
      with z hz
    exact hzero z.1 z.2 hz.2
  have htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => w (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hsectionData := hsections t (Ioo_subset_Icc_self ht)
    refine hsectionData.elim ?_
    intro hm heq
    have hClassEq : h t = hm.toLp (fun x => w (t, x)) := heq.symm
    have hClassAE : (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (hm.toLp (fun x => w (t, x)) : Space d → ℝ) := (congrArg
      (fun q : Lp ℝ 2 (volume.restrict E) => (q : Space d → ℝ)) hClassEq).eventuallyEq
    exact hClassAE.trans hm.coeFn_toLp
  have hLp := Interior.publicWeak_zeroData_mixedLp_source_bound hd hs0 hs1 hab
    E hEopen hEbounded lambda Lambda hlambda hLambda Kpatch hKpatch w F hweak
    hzeroAE h hcont htrace hinitial p hp hsourceFinite
  have htime0 : 0 ≤ (b - a) ^ (1 - invExponent p) :=
    Real.rpow_nonneg (sub_pos.mpr hab).le _
  have hquant : eLpNorm w ∞ (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
      ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * C2 *
        (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal) := by
    apply hLp.trans
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsourceReal htime0
  exact ⟨w, h, hweak, hzero, hcont, hinitial, hsections, htraceZero, henergy, hquant, hunique⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
