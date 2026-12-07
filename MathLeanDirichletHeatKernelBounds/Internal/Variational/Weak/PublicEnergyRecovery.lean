/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyDerivative
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! Global energy paths, distribution derivatives and traces recovered from public solutions. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem measurableForm_timeAction_rep
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (I : Set ℝ)
    (w : Lp V 2 (volume.restrict I)) :
    ∃ B : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ v : V, B t v = A.formOperator t (w t) v := by
  refine ⟨A.timeAction (volume.restrict I) w, ?_⟩
  filter_upwards [A.timeAction_apply_ae w] with t ht
  intro v
  exact congrArg (fun q : V →L[ℝ] ℝ => q v) ht

section PublicEnergyRecovery

set_option maxHeartbeats 1600000 in
-- Fubini and the graph-section Lp conversion require reducing the concrete HsZero instances.
/-- An arbitrary public zero-exterior solution defines an actual L² path in
HsZero. The missing far interactions are recovered from the supplied buffer,
rather than assumed as additional regularity of the solution. -/
theorem publicZeroExterior_energyClass {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {I : Set ℝ} {D : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K I D u f)
    (hz : u =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ w : Lp (HsZero d s D) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => u (t, x)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨hL2, hE⟩ := publicZeroExterior_fullEnergy
    (d := d) (s := s) (I := I) (D := D) (K := K) (u := u) (f := f) hd hs hu hz
  have hm : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hL2.aestronglyMeasurable
  let U := hm.mk u
  have hU : Measurable U := hm.measurable_mk
  have heq : u =ᵐ[volume.restrict (I ×ˢ univ)] U := hm.ae_eq_mk
  have hUL2 : MemLp U 2 (volume.restrict (I ×ˢ univ)) := hL2.ae_eq heq
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict (d := d) (I := I) (D := univ) heq
  have hUE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => U (t, x))) < ∞ := by
    convert hE using 1
    apply lintegral_congr_ae
    filter_upwards [hslices] with t ht
    exact (fractionalEnergy_congr_ae s univ univ ht).symm
  have hUz : U =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    have hle : (volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ) ≤
        volume.restrict (I ×ˢ univ) :=
      Measure.restrict_mono (prod_mono_right (subset_univ Dᶜ)) le_rfl
    exact (heq.filter_mono (ae_mono hle)).symm.trans hz
  have hw := memLp_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D U hU hUL2.eLpNorm_lt_top hUE hUz
  have hr := (measurable_zeroExteriorEnergyGraphSection_of_product_L2_and_energy
    s I D U hU hUL2.eLpNorm_lt_top hUE hUz).2
  refine ⟨hw.toLp _, ?_⟩
  filter_upwards [hw.coeFn_toLp, hr, hslices] with t ht hr hs
  rw [ht]
  exact hr.trans hs.symm

set_option maxHeartbeats 400000 in
-- The concrete graph-space and continuous-dual instances require additional reductions.
set_option synthInstance.maxHeartbeats 200000 in
/-- Recover the L² energy path and its distributional derivative from the exact
public predicate and zero exterior, for a represented L²-dual source. -/
theorem publicZeroExterior_energyTimeDerivative {d : ℕ} (hd : 0 < d) {s : ℝ}
    (hs : 0 < s) {I : Set ℝ} {D : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K I D u f)
    (hz : u =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t v z, A.formOperator t v z =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)))
      (F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
      (_hF : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        F t v = ∫ x in D, f (t, x) * energyTestRep v x),
      ∃ (w : Lp (HsZero d s D) 2 (volume.restrict I))
        (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)),
        (∀ᵐ t ∂volume.restrict I,
          (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x))) ∧
        HasEnergyTimeDerivative T I w g ∧
        (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
          g t v + energyForm K t (fun x => u (t, x)) (energyTestRep v) = F t v) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT A hA F hF
  have hW : ∃ w : Lp (HsZero d s D) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) :=
    publicZeroExterior_energyClass
      (d := d) (s := s) (I := I) (D := D) (K := K) (u := u) (f := f) hd hs hu hz
  obtain ⟨w, hw⟩ := hW
  have hBdata : ∃ B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        B t v = A.formOperator t (w t) v := measurableForm_timeAction_rep T A I w
  obtain ⟨B, hB0⟩ := hBdata
  have hB : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      B t v = energyForm K t (fun x => u (t, x)) (energyTestRep v) := by
    filter_upwards [hB0, hw] with t ht hr
    intro v
    exact (ht v).trans
      ((hA t (w t) v).trans
        (energyForm_congr_ae K t hr (energyTestRep_spec hu.2.1.measurableSet v).1.symm))
  have hGdata : ∃ g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      HasEnergyTimeDerivative T I w g ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D, g t v + B t v = F t v) :=
    publicWeak_energyTimeDerivative hu T hT w hw F B hF hB
  obtain ⟨g, hg, he⟩ := hGdata
  refine ⟨w, g, hw, hg, ?_⟩
  filter_upwards [he, hB] with t ht hb
  intro v
  exact (congrArg (fun r : ℝ => g t v + r) (hb v).symm).trans (ht v)

set_option maxHeartbeats 400000 in
-- The concrete graph-space and continuous-dual instances require additional reductions.
set_option synthInstance.maxHeartbeats 200000 in
/-- A public zero-exterior solution with represented L²-dual forcing has a
continuous domain-L² trace through both endpoints. -/
theorem publicZeroExterior_energyTrace {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs : 0 < s) (hab : a < b) {D : Set (Space d)} {K : Kernel d}
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t v z, A.formOperator t v z =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)))
      (F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (_hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        F t v = ∫ x in D, f (t, x) * energyTestRep v x),
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
        ContinuousOn h (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT A hA F hF
  have hRec : ∃ (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))),
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x))) ∧
      HasEnergyTimeDerivative T (Ioo a b) w g ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
        g t v + energyForm K t (fun x => u (t, x)) (energyTestRep v) = F t v) :=
    publicZeroExterior_energyTimeDerivative hd hs hu hz T hT A hA F hF
  obtain ⟨w, g, hw, hder, _⟩ := hRec
  have hTrace : ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (w t)) :=
    energy_timeTrace_ae T a b hab w g hder
  obtain ⟨h, hc, he⟩ := hTrace
  refine ⟨h, hc, ?_⟩
  filter_upwards [he, hw] with t ht hr
  have he := congrArg (fun q : Lp ℝ 2 (volume.restrict D) =>
    (q : Space d → ℝ)) ht
  have hi := congrArg (fun Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) =>
    (Q (w t) : Space d → ℝ)) hT
  exact (Filter.EventuallyEq.of_eq he).trans ((Filter.EventuallyEq.of_eq hi).trans
    ((LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (w t : Hs d s))).trans
      (hr.filter_mono (ae_mono Measure.restrict_le_self))))

set_option maxHeartbeats 400000 in
-- The concrete graph-space and continuous-dual instances require additional reductions.
set_option synthInstance.maxHeartbeats 200000 in
/-- Every public homogeneous zero-exterior competitor for an elliptic kernel
has a continuous H trace, regardless of how that competitor was obtained. -/
theorem publicHomogeneous_energyTrace {d : ℕ} (hd : 0 < d)
    {s «λ» Λ a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    {u : SpaceTime d → ℝ} (hu : IsWeakSolution s K (Ioo a b) D u 0)
    (hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0) :
    ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn h (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  generalize hTeq : energyTriple hd s hs0 hs1 D hu.2.1 = T
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := by rw [← hTeq]; rfl
  let A : MeasurableEnergyForm T :=
    hTeq ▸ kernelEnergyForm hd hs0 hs1 D hu.2.1 hu.2.2.1 hK hlambda hΛ
  have hA : ∀ t v z, A.formOperator t v z =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)) := by
    subst T
    exact kernelEnergyForm_apply hd hs0 hs1 D hu.2.1 hu.2.2.1 hK hlambda hΛ
  let F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) := 0
  have hF : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      F t v = ∫ x in D, (0 : SpaceTime d → ℝ) (t, x) * energyTestRep v x := by
    filter_upwards [Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))] with t ht
    intro v
    exact (congrArg (fun q : HsZero d s D →L[ℝ] ℝ => q v) ht).trans (by simp)
  exact publicZeroExterior_energyTrace hd hs0 hab hu hz T hT A hA F hF

end PublicEnergyRecovery

end MathLeanDirichletHeatKernelBounds.Internal.Variational
