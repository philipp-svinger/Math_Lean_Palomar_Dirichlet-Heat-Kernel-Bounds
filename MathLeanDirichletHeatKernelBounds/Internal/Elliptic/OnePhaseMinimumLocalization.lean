/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.TruncationOnePhaseComparison

/-! Localization of a finite interaction-lift one-phase minimum to a
measurable subdomain. The phase term is localized by splitting its measure
across the zero-exterior set; the energy term is localized through the
relative-increment identity. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A supported perturbation changes the phase-volume increment only on its
support. Positivity sets need not be measurable: measurability of the cut
domain is enough for the measure split. -/
private theorem onePhase_phase_increment_localize
    {Ω D : Set (Space d)} (hΩbounded : Bornology.IsBounded Ω)
    (hDmeas : MeasurableSet D) (hDΩ : D ⊆ Ω)
    {u v : Space d → ℝ}
    (hEq : v =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] u) :
    ((volume (Ω ∩ {x | 0 < v x})).toReal -
        (volume (Ω ∩ {x | 0 < u x})).toReal) =
      ((volume (D ∩ {x | 0 < v x})).toReal -
        (volume (D ∩ {x | 0 < u x})).toReal) := by
  have hEq' : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ Dᶜ → v x = u x :=
    (ae_restrict_iff' hDmeas.compl).1 hEq
  have houtside : ((Ω \ D) ∩ {x | 0 < v x}) =ᵐ[volume]
      ((Ω \ D) ∩ {x | 0 < u x}) := by
    filter_upwards [hEq'] with x hEqx
    constructor
    · rintro ⟨hxΩD, hxv⟩
      refine ⟨hxΩD, ?_⟩
      change 0 < v x at hxv
      change 0 < u x
      rw [hEqx hxΩD.2] at hxv
      exact hxv
    · rintro ⟨hxΩD, hxu⟩
      refine ⟨hxΩD, ?_⟩
      change 0 < u x at hxu
      change 0 < v x
      rw [← hEqx hxΩD.2] at hxu
      exact hxu
  have hinsideV : ((Ω ∩ {x | 0 < v x}) ∩ D) =
      D ∩ {x | 0 < v x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxΩ, hxv⟩, hxD⟩
      exact ⟨hxD, hxv⟩
    · rintro ⟨hxD, hxv⟩
      exact ⟨⟨hDΩ hxD, hxv⟩, hxD⟩
  have houtsideV : (Ω ∩ {x | 0 < v x}) \ D =
      (Ω \ D) ∩ {x | 0 < v x} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxΩ, hxv⟩, hxD⟩
      exact ⟨⟨hxΩ, hxD⟩, hxv⟩
    · rintro ⟨⟨hxΩ, hxD⟩, hxv⟩
      exact ⟨⟨hxΩ, hxv⟩, hxD⟩
  have hinsideU : ((Ω ∩ {x | 0 < u x}) ∩ D) =
      D ∩ {x | 0 < u x} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxΩ, hxu⟩, hxD⟩
      exact ⟨hxD, hxu⟩
    · rintro ⟨hxD, hxu⟩
      exact ⟨⟨hDΩ hxD, hxu⟩, hxD⟩
  have houtsideU : (Ω ∩ {x | 0 < u x}) \ D =
      (Ω \ D) ∩ {x | 0 < u x} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hxΩ, hxu⟩, hxD⟩
      exact ⟨⟨hxΩ, hxD⟩, hxu⟩
    · rintro ⟨⟨hxΩ, hxD⟩, hxu⟩
      exact ⟨⟨hxΩ, hxu⟩, hxD⟩
  have hsplitV :
      volume (D ∩ {x | 0 < v x}) +
          volume ((Ω \ D) ∩ {x | 0 < v x}) =
        volume (Ω ∩ {x | 0 < v x}) := by
    simpa only [hinsideV, houtsideV] using
      (measure_inter_add_sdiff (μ := (volume : Measure (Space d)))
        (Ω ∩ {x | 0 < v x}) hDmeas)
  have hsplitU :
      volume (D ∩ {x | 0 < u x}) +
          volume ((Ω \ D) ∩ {x | 0 < u x}) =
        volume (Ω ∩ {x | 0 < u x}) := by
    simpa only [hinsideU, houtsideU] using
      (measure_inter_add_sdiff (μ := (volume : Measure (Space d)))
        (Ω ∩ {x | 0 < u x}) hDmeas)
  have hmeasureOutside :
      volume ((Ω \ D) ∩ {x | 0 < v x}) =
        volume ((Ω \ D) ∩ {x | 0 < u x}) :=
    measure_congr houtside
  have hΩfinite : (volume : Measure (Space d)) Ω < ⊤ :=
    hΩbounded.measure_lt_top
  have hfinite : ∀ A : Set (Space d), A ⊆ Ω → volume A ≠ ⊤ := by
    intro A hA
    exact (measure_lt_top_of_subset hA hΩfinite.ne).ne
  have hVreal : (volume (Ω ∩ {x | 0 < v x})).toReal =
      (volume (D ∩ {x | 0 < v x})).toReal +
        (volume ((Ω \ D) ∩ {x | 0 < v x})).toReal := by
    calc
      _ = (volume (D ∩ {x | 0 < v x}) +
          volume ((Ω \ D) ∩ {x | 0 < v x})).toReal :=
            congrArg ENNReal.toReal hsplitV.symm
      _ = _ := ENNReal.toReal_add
        (hfinite _ (fun _ hx => hDΩ hx.1))
        (hfinite _ (fun _ hx => hx.1.1))
  have hUreal : (volume (Ω ∩ {x | 0 < u x})).toReal =
      (volume (D ∩ {x | 0 < u x})).toReal +
        (volume ((Ω \ D) ∩ {x | 0 < u x})).toReal := by
    calc
      _ = (volume (D ∩ {x | 0 < u x}) +
          volume ((Ω \ D) ∩ {x | 0 < u x})).toReal :=
            congrArg ENNReal.toReal hsplitU.symm
      _ = _ := ENNReal.toReal_add
        (hfinite _ (fun _ hx => hDΩ hx.1))
        (hfinite _ (fun _ hx => hx.1.1))
  calc
    _ = ((volume (D ∩ {x | 0 < v x})).toReal +
        (volume ((Ω \ D) ∩ {x | 0 < v x})).toReal) -
        ((volume (D ∩ {x | 0 < u x})).toReal +
        (volume ((Ω \ D) ∩ {x | 0 < u x})).toReal) := by
          rw [hVreal, hUreal]
    _ = _ := by
          rw [hmeasureOutside]
          ring

/-- A finite active-energy interaction-lift minimum on an open bounded
domain implies the literal one-phase comparison on every measurable subset.
The correction is the same global `Hs` vector, viewed in the larger
zero-exterior space. -/
theorem interactionLift_relative_onePhase_comparison_on_subset_of_minimum
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (Ω D : Set (Space d)) (hΩ : IsOpen Ω)
    (hΩbounded : Bornology.IsBounded Ω)
    (hDmeas : MeasurableSet D) (hDΩ : D ⊆ Ω)
    (M : ℝ) (u : Variational.InteractionLift d s Ω)
    (hminimum : ∀ v : Variational.InteractionLift d s Ω,
      (v : Space d → ℝ) =ᵐ[volume.restrict Ωᶜ] (u : Space d → ℝ) →
      (∫ z in (Ωᶜ ×ˢ Ωᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (Ω ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Ωᶜ ×ˢ Ωᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (Ω ∩ {x | 0 < v x})).toReal)
    (w : HsZero d s D) :
    ∀ c : ℝ,
      Integrable (fun z =>
        energyIntegrand K t
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand K t u u z)
        (volume : Measure (Space d × Space d)) ∧
      Integrable (fun z =>
        energyIntegrand K t
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand K t u u z)
        ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) ∧
      0 ≤ (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand K t u u z) +
        M * ((volume (D ∩ {x | 0 < u x +
          c * Hs.toL2 s (w : Hs d s) x})).toReal -
          (volume (D ∩ {x | 0 < u x})).toReal) := by
  intro c
  let wfun : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  have hΩzero : (wfun : Space d → ℝ) =ᵐ[
      (volume : Measure (Space d)).restrict Ωᶜ] 0 := by
    exact ae_restrict_of_ae_restrict_of_subset
      (compl_subset_compl.mpr hDΩ)
      (HsZero.exterior_ae_zero s D w)
  have hwΩmem : (w : Hs d s) ∈ HsZero d s Ω := by
    apply Lp.ext
    have hz : wfun =ᵐ[(volume : Measure (Space d)).restrict Ωᶜ] 0 := hΩzero
    exact (LpToLpRestrictCLM_coeFn ℝ Ωᶜ
      (Hs.toL2 s (w : Hs d s))).trans
        (hz.trans (Lp.coeFn_zero (E := ℝ) (p := 2)
          (μ := (volume : Measure (Space d)).restrict Ωᶜ)).symm)
  let wΩ : HsZero d s Ω := ⟨(w : Hs d s), hwΩmem⟩
  have hDbounded : Bornology.IsBounded D :=
    Bornology.IsBounded.subset hΩbounded hDΩ
  have huD : MemLocalEnergy s D Set.univ (u : Space d → ℝ) := by
    refine ⟨u.localEnergy.1, ?_, ?_⟩
    · exact u.localEnergy.2.1.mono_measure
        (Measure.restrict_mono hDΩ le_rfl)
    · exact (fractionalEnergy_mono s (u : Space d → ℝ)
        hDΩ (Set.Subset.rfl)).trans_lt u.localEnergy.2.2
  have hext : AEMeasurable (u : Space d → ℝ)
      ((volume : Measure (Space d)).restrict Set.univᶜ) :=
    u.localEnergy.1.mono_measure
      (Measure.restrict_mono (by simp : Set.univᶜ ⊆ (Set.univ : Set (Space d)))
        le_rfl)
  have hw : MemHs s wfun := Hs.memHs_rep s (w : Hs d s)
  have hwzeroD : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      wfun x = 0 := HsZero.exterior_ae_zero s D w
  have hUmeas : MeasurableSet (Set.univ : Set (Space d)) :=
    MeasurableSet.univ
  have hDU : closure D ⊆ (Set.univ : Set (Space d)) := subset_univ _
  have hsepD : ∀ x ∈ D, ∀ y ∈ (Set.univ : Set (Space d))ᶜ,
      (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    simp at hy
  have hincD := localEnergy_relative_increment hd hs hK hlower hupper t
    D Set.univ hDbounded hDmeas hUmeas hDU 1 zero_lt_one hsepD
    (u : Space d → ℝ) wfun huD hext u.tail hw hwzeroD c
  have hΩmeas : MeasurableSet Ω := hΩ.measurableSet
  have hΩsep : ∀ x ∈ Ω, ∀ y ∈ (Set.univ : Set (Space d))ᶜ,
      (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    simp at hy
  have hincΩ := localEnergy_relative_increment hd hs hK hlower hupper t
    Ω Set.univ hΩbounded hΩmeas hUmeas (subset_univ _)
    1 zero_lt_one hΩsep (u : Space d → ℝ) wfun u.localEnergy hext
    u.tail hw hΩzero c
  have hcomparison :=
    interactionLift_relative_onePhase_comparison_of_minimum
      hd hs hK hlower hupper t Ω hΩ hΩbounded M u hminimum wΩ
  have henergy :
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand K t u u z) =
      (∫ z in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
        energyIntegrand K t
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x)
          (fun x => u x + c * Hs.toL2 s (w : Hs d s) x) z -
          energyIntegrand K t u u z) := by
    exact hincD.2.2.2.trans hincΩ.2.2.2.symm
  have hphase :
      ((volume (Ω ∩ {x | 0 < u x + c * Hs.toL2 s (w : Hs d s) x})).toReal -
        (volume (Ω ∩ {x | 0 < u x})).toReal) =
      ((volume (D ∩ {x | 0 < u x + c * Hs.toL2 s (w : Hs d s) x})).toReal -
        (volume (D ∩ {x | 0 < u x})).toReal) := by
    apply onePhase_phase_increment_localize hΩbounded hDmeas hDΩ
    filter_upwards [hwzeroD] with x hx
    simp [wfun, hx]
  refine ⟨hincD.1, hincD.2.1, ?_⟩
  have hminΩ := (hcomparison c).2
  rw [← henergy, hphase] at hminΩ
  exact hminΩ

end MathLeanDirichletHeatKernelBounds.Internal
