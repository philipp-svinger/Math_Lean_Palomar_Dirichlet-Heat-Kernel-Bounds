/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L2SlicePath
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedTruncationTimeConvergence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExteriorPaths

import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionPublicPairing
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic.NormNum

/-! Physical spacetime inputs generate the actual ordered positive-part paths
used by the temporal truncation convergence theorem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem orderedSpacetime_memLocalEnergy_ae {d : ℕ}
    (s : ℝ) (I : Set ℝ) (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞) :
    ∀ᵐ t ∂(volume.restrict I),
      MemLocalEnergy s D univ (fun x => u (t, x)) := by
  let V : SpaceTime d → ℝ := hu.mk u
  have hV : Measurable V := hu.measurable_mk
  have heq : u =ᵐ[volume.restrict (I ×ˢ univ)] V := hu.ae_eq_mk
  have hsec : ∀ᵐ t ∂(volume.restrict I),
      (fun x => u (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ D)) := hL2.ae_eq
    (heq.filter_mono (ae_mono (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)))
  have hL2sec : ∀ᵐ t ∂(volume.restrict I),
      MemLp (fun x => V (t, x)) 2 (volume.restrict D) := by
    have hi := hVL2.integrable_sq
    rw [spacetime_restrict_eq_prod I D] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht
  have hEm : Measurable (fun t : ℝ =>
      fractionalEnergy s D univ (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hm.lintegral_prod_right
  have hEEq : (fun t => fractionalEnergy s D univ
      (fun x => V (t, x))) =ᵐ[volume.restrict I]
      (fun t => fractionalEnergy s D univ (fun x => u (t, x))) := by
    filter_upwards [hsec] with t ht
    exact fractionalEnergy_congr_ae s D univ ht.symm
  have hVE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => V (t, x))) < ∞ := by
    rw [lintegral_congr_ae hEEq]
    exact hE
  have hVsection (t : ℝ) : Measurable (fun x : Space d => V (t, x)) :=
    hV.comp (measurable_const.prodMk measurable_id)
  filter_upwards [hsec, hL2sec, ae_lt_top hEm hVE.ne] with t ht hLt hEt
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using
      ((hVsection t).aestronglyMeasurable.congr ht.symm).aemeasurable
  · exact hLt.ae_eq (ae_restrict_of_ae ht.symm)
  · rw [fractionalEnergy_congr_ae s D univ ht]
    exact hEt

private theorem gagliardoDifference_sub_spacetime {d : ℕ} (s : ℝ)
    (u v : Space d → ℝ) :
    gagliardoDifference s (u - v) =
      gagliardoDifference s u - gagliardoDifference s v := by
  funext z
  simp only [gagliardoDifference, Pi.sub_apply]
  ring

/-- Physical spacetime L² convergence and integrated interaction convergence
produce the actual zero-exterior positive-part paths and their strong
L²-in-time Hˢ₀ convergence. No global L² or Hˢ assumption is made on the
untruncated functions. -/
theorem orderedExterior_positivePart_spacetime {d : ℕ}
    (s : ℝ) (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (u : ℕ → SpaceTime d → ℝ) (u₀ : SpaceTime d → ℝ)
    (hu : ∀ n, AEStronglyMeasurable (u n) (volume.restrict (I ×ˢ univ)))
    (hu₀ : AEStronglyMeasurable u₀ (volume.restrict (I ×ˢ univ)))
    (hL2 : ∀ n, MemLp (u n) 2 (volume.restrict (I ×ˢ D)))
    (hL2₀ : MemLp u₀ 2 (volume.restrict (I ×ˢ D)))
    (hEnergy : ∀ n, (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u n (t, x))) < ∞)
    (hEnergy₀ : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u₀ (t, x))) < ∞)
    (hExterior : ∀ n, u n ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0)
    (hExterior₀ : u₀ ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0)
    (hL2conv : Tendsto
      (fun n => eLpNorm (u n - u₀) 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
      atTop (𝓝 0))
    (hInteractionConv : Tendsto
      (fun n => eLpNorm
        (fun z : ℝ × (Space d × Space d) =>
          gagliardoDifference s
            (fun x => u n (z.1, x) - u₀ (z.1, x)) z.2)
        2 ((volume : Measure (ℝ × (Space d × Space d))).restrict
          (I ×ˢ energyInteraction D univ)))
      atTop (𝓝 0)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ P : ℕ → Lp (HsZero d s D) 2 (volume.restrict I),
      ∃ P₀ : Lp (HsZero d s D) 2 (volume.restrict I),
        (∀ n, ∀ᵐ t ∂(volume.restrict I),
          (Hs.toL2 s ((P n t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => positivePart (u n (t, x)))) ∧
        (∀ᵐ t ∂(volume.restrict I),
          (Hs.toL2 s ((P₀ t : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => positivePart (u₀ (t, x)))) ∧
        Tendsto P atTop (𝓝 P₀) := by
  classical
  let μ : Measure ℝ := volume.restrict I
  let νD : Measure (Space d) := volume.restrict D
  let νDc : Measure (Space d) := volume.restrict Dᶜ
  let νE : Measure (Space d × Space d) :=
    volume.restrict (energyInteraction D univ)
  have hμD : (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) = μ.prod νD := by
    dsimp [μ, νD]
    exact spacetime_restrict_eq_prod I D
  have hμDc : (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ) = μ.prod νDc := by
    dsimp [μ, νDc]
    exact spacetime_restrict_eq_prod I Dᶜ
  have hμE : (volume : Measure (ℝ × (Space d × Space d))).restrict
      (I ×ˢ energyInteraction D univ) = μ.prod νE := by
    dsimp [μ, νE]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : MeasurableSpace.CountablyGenerated (Space d × Space d) := inferInstance
  have : SFinite νE := inferInstance
  have : SecondCountableTopology (Lp ℝ 2 νD) := inferInstance
  have : SecondCountableTopology (Lp ℝ 2 νE) := inferInstance
  have hUmem (n : ℕ) : MemLp (u n) 2 (μ.prod νD) := by
    rw [← hμD]
    exact hL2 n
  have hU₀mem : MemLp u₀ 2 (μ.prod νD) := by
    rw [← hμD]
    exact hL2₀
  have hUexists (n : ℕ) :
      ∃ U : Lp (Lp ℝ 2 νD) 2 μ,
        ∀ᵐ t ∂μ, (U t : Space d → ℝ) =ᵐ[νD]
          (fun x => u n (t, x)) := by
    exact exists_l2SlicePath_of_memLp μ νD (u n) (hUmem n)
  have hU₀exists :
      ∃ U : Lp (Lp ℝ 2 νD) 2 μ,
        ∀ᵐ t ∂μ, (U t : Space d → ℝ) =ᵐ[νD]
          (fun x => u₀ (t, x)) := by
    exact exists_l2SlicePath_of_memLp μ νD u₀ hU₀mem
  let U : ℕ → Lp (Lp ℝ 2 νD) 2 μ := fun n => Classical.choose (hUexists n)
  let U₀ : Lp (Lp ℝ 2 νD) 2 μ := Classical.choose hU₀exists
  have hUrep (n : ℕ) : ∀ᵐ t ∂μ,
      (U n t : Space d → ℝ) =ᵐ[νD] (fun x => u n (t, x)) :=
    Classical.choose_spec (hUexists n)
  have hU₀rep : ∀ᵐ t ∂μ,
      (U₀ t : Space d → ℝ) =ᵐ[νD] (fun x => u₀ (t, x)) :=
    Classical.choose_spec hU₀exists
  let g : ℕ → ℝ × (Space d × Space d) → ℝ := fun n z =>
    gagliardoDifference s (fun x => u n (z.1, x)) z.2
  let g₀ : ℝ × (Space d × Space d) → ℝ := fun z =>
    gagliardoDifference s (fun x => u₀ (z.1, x)) z.2
  have hGmem (n : ℕ) : MemLp (g n) 2 (μ.prod νE) := by
    rw [← hμE]
    exact memLp_spacetime_interaction_gagliardo s I D (u n) (hu n) (hEnergy n)
  have hG₀mem : MemLp g₀ 2 (μ.prod νE) := by
    rw [← hμE]
    exact memLp_spacetime_interaction_gagliardo s I D u₀ hu₀ hEnergy₀
  have hGexists (n : ℕ) :
      ∃ G : Lp (Lp ℝ 2 νE) 2 μ,
        ∀ᵐ t ∂μ, (G t : Space d × Space d → ℝ) =ᵐ[νE]
          (fun z => gagliardoDifference s (fun x => u n (t, x)) z) := by
    exact exists_l2SlicePath_of_memLp μ νE (g n) (hGmem n)
  have hG₀exists :
      ∃ G : Lp (Lp ℝ 2 νE) 2 μ,
        ∀ᵐ t ∂μ, (G t : Space d × Space d → ℝ) =ᵐ[νE]
          (fun z => gagliardoDifference s (fun x => u₀ (t, x)) z) := by
    exact exists_l2SlicePath_of_memLp μ νE g₀ hG₀mem
  let G : ℕ → Lp (Lp ℝ 2 νE) 2 μ := fun n => Classical.choose (hGexists n)
  let G₀ : Lp (Lp ℝ 2 νE) 2 μ := Classical.choose hG₀exists
  have hGrep (n : ℕ) : ∀ᵐ t ∂μ,
      (G n t : Space d × Space d → ℝ) =ᵐ[νE]
        (fun z => gagliardoDifference s (fun x => u n (t, x)) z) :=
    Classical.choose_spec (hGexists n)
  have hG₀rep : ∀ᵐ t ∂μ,
      (G₀ t : Space d × Space d → ℝ) =ᵐ[νE]
        (fun z => gagliardoDifference s (fun x => u₀ (t, x)) z) :=
    Classical.choose_spec hG₀exists
  have hUlinear : Tendsto
      (fun n => eLpNorm (u n - u₀) 2 (μ.prod νD)) atTop (𝓝 0) := by
    have h := hL2conv
    rw [hμD] at h
    exact h
  have hUtoLp : Tendsto (fun n => (hUmem n).toLp (u n)) atTop
      (𝓝 (hU₀mem.toLp u₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 hUlinear
  have hUconv : Tendsto U atTop (𝓝 U₀) :=
    l2SlicePath_tendsto μ νD U U₀ u u₀ hUmem hU₀mem hUrep hU₀rep hUtoLp
  let gDiff : ℕ → ℝ × (Space d × Space d) → ℝ := fun n z =>
    gagliardoDifference s
      (fun x => u n (z.1, x) - u₀ (z.1, x)) z.2
  have hGlinear : Tendsto
      (fun n => eLpNorm (gDiff n) 2 (μ.prod νE)) atTop (𝓝 0) := by
    have h := hInteractionConv
    rw [hμE] at h
    simpa only [gDiff] using h
  have hgEq (n : ℕ) : gDiff n = g n - g₀ := by
    funext z
    exact congrFun
      (gagliardoDifference_sub_spacetime s
        (fun x => u n (z.1, x)) (fun x => u₀ (z.1, x))) z.2
  have hGnormEq : (fun n => eLpNorm (gDiff n) 2 (μ.prod νE)) =
      (fun n => eLpNorm (g n - g₀) 2 (μ.prod νE)) := by
    funext n
    exact eLpNorm_congr_ae
      (Filter.Eventually.of_forall (fun z => congrFun (hgEq n) z))
  have hGlinear' : Tendsto
      (fun n => eLpNorm (g n - g₀) 2 (μ.prod νE)) atTop (𝓝 0) := by
    rw [← hGnormEq]
    exact hGlinear
  have hGtoLp : Tendsto (fun n => (hGmem n).toLp (g n)) atTop
      (𝓝 (hG₀mem.toLp g₀)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ _ _ _).2 hGlinear'
  have hGconv : Tendsto G atTop (𝓝 G₀) :=
    l2SlicePath_tendsto μ νE G G₀ g g₀ hGmem hG₀mem hGrep hG₀rep hGtoLp
  have hlocal : ∀ n, ∀ᵐ t ∂μ,
      MemLocalEnergy s D univ (fun x => u n (t, x)) := by
    intro n
    exact orderedSpacetime_memLocalEnergy_ae s I D (u n) (hu n) (hL2 n)
      (hEnergy n)
  have hlocal₀ : ∀ᵐ t ∂μ,
      MemLocalEnergy s D univ (fun x => u₀ (t, x)) :=
    orderedSpacetime_memLocalEnergy_ae s I D u₀ hu₀ hL2₀ hEnergy₀
  have hExteriorSlice (n : ℕ) :
      ∀ᵐ t ∂μ, ∀ᵐ x ∂νDc, u n (t, x) ≤ 0 := by
    have hp : ∀ᵐ z ∂μ.prod νDc, u n z ≤ 0 := by
      rw [← hμDc]
      exact hExterior n
    exact Measure.ae_ae_of_ae_prod hp
  have hExterior₀Slice : ∀ᵐ t ∂μ, ∀ᵐ x ∂νDc, u₀ (t, x) ≤ 0 := by
    have hp : ∀ᵐ z ∂μ.prod νDc, u₀ z ≤ 0 := by
      rw [← hμDc]
      exact hExterior₀
    exact Measure.ae_ae_of_ae_prod hp
  have hzeroAEStrong : AEStronglyMeasurable
      (fun _ : SpaceTime d => (0 : ℝ))
      (volume.restrict (I ×ˢ univ)) := measurable_const.aestronglyMeasurable
  have hzeroL2 : MemLp (fun _ : SpaceTime d => (0 : ℝ)) 2
      (volume.restrict (I ×ˢ D)) := by
    simp
  have hzeroEnergy : (∫⁻ t in I, fractionalEnergy s D univ
      (fun _ : Space d => (0 : ℝ))) < ∞ := by
    simp [fractionalEnergy]
  have hPexists (v : SpaceTime d → ℝ)
      (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
      (hvL2 : MemLp v 2 (volume.restrict (I ×ˢ D)))
      (hvE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => v (t, x))) < ∞)
      (hvExt : ∀ᵐ z ∂volume.restrict (I ×ˢ Dᶜ), v z ≤ 0) :
      ∃ P : Lp (HsZero d s D) 2 μ,
        ∀ᵐ t ∂μ,
          (Hs.toL2 s (P t : Hs d s) : Space d → ℝ) =ᵐ[volume]
            (fun x => positivePart (v (t, x))) := by
    obtain ⟨_, P, hP⟩ := orderedExterior_positivePart_energyPath s I D hD v
      (fun _ : SpaceTime d => (0 : ℝ)) hv hzeroAEStrong hvL2 hzeroL2
      hvE hzeroEnergy hvExt
    exact ⟨P, by simpa only [sub_zero] using hP⟩
  have hpaths (n : ℕ) := hPexists (u n) (hu n) (hL2 n) (hEnergy n) (hExterior n)
  let P : ℕ → Lp (HsZero d s D) 2 μ := fun n => Classical.choose (hpaths n)
  have hPrep (n : ℕ) := Classical.choose_spec (hpaths n)
  obtain ⟨P₀, hP₀rep⟩ := hPexists u₀ hu₀ hL2₀ hEnergy₀ hExterior₀
  have hconv := orderedExterior_positivePart_time_tendsto_of_graph D hD μ
    (fun n t x => u n (t, x)) (fun t x => u₀ (t, x))
    hlocal hlocal₀ hExteriorSlice hExterior₀Slice P P₀ hPrep hP₀rep
    U U₀ hUrep hU₀rep G G₀ hGrep hG₀rep hUconv hGconv
  exact ⟨P, P₀, hPrep, hP₀rep, hconv⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
