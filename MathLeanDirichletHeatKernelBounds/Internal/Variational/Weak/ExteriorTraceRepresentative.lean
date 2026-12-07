/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! A continuous interior trace representative that keeps the original exterior data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped ENNReal

/-- Replace a jointly measurable spacetime representative inside `D` by the
all-time representative of its continuous interior `L²` trace. The resulting
function has the same spacetime a.e. class, preserves the original values
pointwise outside `D`, and has the prescribed interior `L²` section at every
time. -/
theorem continuousL2_exterior_spacetime_representative
    {d : ℕ} {a b : ℝ} (D : Set (Space d)) (hD : MeasurableSet D)
    (g : SpaceTime d → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hh : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => g (t, x))) :
    ∃ gtilde : SpaceTime d → ℝ,
      AEStronglyMeasurable gtilde
        (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) ∧
      gtilde =ᵐ[volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] g ∧
      (∀ t x, x ∉ D → gtilde (t, x) = g (t, x)) ∧
      ∀ t, ∃ hm : MemLp (fun x => gtilde (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => gtilde (t, x)) = h t := by
  classical
  let I : Set ℝ := Ioo a b
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Space d) := volume
  let νD : Measure (Space d) := ν.restrict D
  obtain ⟨_, ψ, _, _, hψ, hψzero, hsections⟩ :=
    continuousL2_zeroExterior_spacetime_representative ν D hD h hh
  let S : Set (SpaceTime d) := univ ×ˢ Dᶜ
  let B : Set (SpaceTime d) := univ ×ˢ D
  let gtilde : SpaceTime d → ℝ := fun z => ψ z + S.indicator g z
  have hS : MeasurableSet S := MeasurableSet.univ.prod hD.compl
  have hB : MeasurableSet B := MeasurableSet.univ.prod hD
  have hgProd : AEStronglyMeasurable g (μ.prod ν) := by
    simpa only [μ, I, spacetime_restrict_eq_prod, Measure.restrict_univ] using hg
  have htilde : AEStronglyMeasurable gtilde (μ.prod ν) := by
    dsimp [gtilde]
    exact hψ.add (hgProd.indicator hS)
  have hslice : ∀ᵐ t ∂μ,
      (fun x => ψ (t, x)) =ᵐ[νD] (fun x => g (t, x)) := by
    filter_upwards [htrace] with t ht
    obtain ⟨hm, he⟩ := hsections t
    have he' : (hm.toLp (fun x => ψ (t, x)) : Space d → ℝ) =
        (h t : Space d → ℝ) :=
      congrArg (fun v : Lp ℝ 2 νD => (v : Space d → ℝ)) he
    exact hm.coeFn_toLp.symm.trans ((EventuallyEq.of_eq he').trans ht)
  have hle : μ.prod νD ≤ μ.prod ν := Measure.prod_mono le_rfl Measure.restrict_le_self
  have hψD : AEStronglyMeasurable ψ (μ.prod νD) := hψ.mono_measure hle
  have hgD : AEStronglyMeasurable g (μ.prod νD) := hgProd.mono_measure hle
  have hψs : ∀ᵐ t ∂μ,
      (fun x => ψ (t, x)) =ᵐ[νD] (fun x => hψD.mk ψ (t, x)) :=
    Measure.ae_ae_of_ae_prod hψD.ae_eq_mk
  have hgs : ∀ᵐ t ∂μ,
      (fun x => g (t, x)) =ᵐ[νD] (fun x => hgD.mk g (t, x)) :=
    Measure.ae_ae_of_ae_prod hgD.ae_eq_mk
  have hsliceMk : ∀ᵐ t ∂μ,
      (fun x => hψD.mk ψ (t, x)) =ᵐ[νD] (fun x => hgD.mk g (t, x)) := by
    filter_upwards [hslice, hψs, hgs] with t ht hψt hgt
    filter_upwards [ht, hψt, hgt] with x htx hx hxg
    exact hx.symm.trans (htx.trans hxg)
  have hmkEq : hψD.mk ψ =ᵐ[μ.prod νD] hgD.mk g := by
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun z : SpaceTime d => hψD.mk ψ z = hgD.mk g z)
      (measurableSet_eq_fun hψD.measurable_mk hgD.measurable_mk)).mpr
    filter_upwards [hsliceMk] with t ht
    filter_upwards [ht] with x hx
    exact hx
  have hinside : ψ =ᵐ[μ.prod νD] g :=
    hψD.ae_eq_mk.trans (hmkEq.trans hgD.ae_eq_mk.symm)
  have hDmem : ∀ᵐ z ∂μ.prod νD, z.2 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae
      (p := fun z : SpaceTime d => z.2 ∈ D)
      (hD.preimage measurable_snd)).mpr
    filter_upwards [] with t
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hx
  have hglueD : gtilde =ᵐ[μ.prod νD] ψ := by
    filter_upwards [hDmem] with z hz
    have hnot : z ∉ S := by simp [S, hz]
    simp only [gtilde, indicator_of_notMem hnot, add_zero]
  have hinsideTilde : gtilde =ᵐ[μ.prod νD] g := hglueD.trans hinside
  have hmeasure : (μ.prod ν).restrict B = μ.prod νD := by
    simpa only [Measure.restrict_univ] using
      (Measure.prod_restrict (μ := μ) (ν := ν) univ D).symm
  have hDcond : ∀ᵐ z ∂μ.prod ν, z.2 ∈ D → gtilde z = g z := by
    have hr : ∀ᵐ z ∂(μ.prod ν).restrict B, gtilde z = g z := by
      rw [hmeasure]
      exact hinsideTilde
    filter_upwards [(ae_restrict_iff' (μ := μ.prod ν) hB).1 hr] with z hz
    intro hx
    exact hz ⟨mem_univ z.1, hx⟩
  have hfull : gtilde =ᵐ[μ.prod ν] g := by
    filter_upwards [hDcond] with z hz
    by_cases hx : z.2 ∈ D
    · exact hz hx
    · have hzero := hψzero z.1 z.2 hx
      have hmem : z ∈ S := by simp [S, hx]
      dsimp [gtilde]
      rw [hzero, indicator_of_mem hmem]
      exact zero_add _
  have htilde' : AEStronglyMeasurable gtilde
      (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) := by
    simpa only [μ, I, ν, spacetime_restrict_eq_prod, Measure.restrict_univ] using htilde
  have hfull' : gtilde =ᵐ[
      volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] g := by
    simpa only [μ, I, ν, spacetime_restrict_eq_prod, Measure.restrict_univ] using hfull
  refine ⟨gtilde, htilde', hfull', ?_, ?_⟩
  · intro t x hx
    have hzero := hψzero t x hx
    have hmem : (t, x) ∈ S := by simp [S, hx]
    dsimp [gtilde]
    rw [hzero, indicator_of_mem hmem]
    exact zero_add _
  · intro t
    obtain ⟨hm, he⟩ := hsections t
    have he' : (fun x => gtilde (t, x)) =ᵐ[νD] (fun x => ψ (t, x)) := by
      filter_upwards [ae_restrict_mem hD] with x hx
      have hnot : (t, x) ∉ S := by simp [S, hx]
      simp [gtilde, hnot]
    have hm' := (memLp_congr_ae he').mpr hm
    exact ⟨hm', (MemLp.toLp_congr hm' hm he').trans he⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
