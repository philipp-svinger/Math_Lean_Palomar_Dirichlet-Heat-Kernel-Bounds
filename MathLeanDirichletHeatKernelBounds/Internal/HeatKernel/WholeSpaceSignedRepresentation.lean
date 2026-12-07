/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.GlobalPointwiseComparison
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceShiftDensity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CanonicalWholeSpaceEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The signed row integral represents the physical whole-space Cauchy solution. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal Topology

/-- Every family of continuous densities of the actual whole-space evolution
gives a jointly continuous row-integral solution for each signed `L²` load.
The field `v` represents the canonical path `u` on the open time interval and
the same `L²` path `h` at every time of the half-closed slab. It has full
fractional energy, solves the original homogeneous equation on every bounded
open spatial domain, and attains the load strongly from the right. -/
theorem wholeSpace_signed_row_integral_representation
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) (hab : a < b)
    (ρ : ∀ (t : ℝ) (ht : t ∈ Ioc a b), ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a t ht.1.le))
    (f : WholeSpaceL2 d) :
    ∃ (u v : SpaceTime d → ℝ) (h : ℝ → WholeSpaceL2 d),
      (∀ (t : ℝ) (ht : t ∈ Ioc a b) (x : Space d),
        v (t, x) = ∫ y, (ρ t ht).density (x, y) * f y) ∧
      (∀ (t : ℝ) (ht : t ∈ Ioc a b) (x : Space d),
        Integrable (fun y => (ρ t ht).density (x, y) * f y) volume) ∧
      ContinuousOn v (Ioc a b ×ˢ univ) ∧
      u =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] v ∧
      AEStronglyMeasurable v (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ ∧
      (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
        IsWeakSolution s K (Ioo a b) D v 0) ∧
      ContinuousOn h (Icc a b) ∧ h a = f ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 volume,
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ (t : ℝ) (ht : t ∈ Icc a b),
        h t = wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a t ht.1 f) ∧
      (∀ t ∈ Ioc a b, ∃ hm : MemLp (fun x => v (t, x)) 2 volume,
        hm.toLp (fun x => v (t, x)) = h t) ∧
      Tendsto (fun t => eLpNorm (fun x => v (t, x) - f x) 2 volume) (𝓝[>] a) (𝓝 0) := by
  classical
  let S := Ioc a b ×ˢ (univ : Set (Space d))
  obtain ⟨_, _, he⟩ := wholeSpace_evolution_evaluations_exist hd hs hs₁ hlower hupper
  obtain ⟨ev, hev, hevRep, _⟩ := he a b hab K hK
  have hEvalCont : Continuous (fun z : S => ev z f) := hev.clm_apply continuous_const
  let v (z : SpaceTime d) := if hz : z ∈ S then ev ⟨z, hz⟩ f else 0
  have hvEval (t : ℝ) (ht : t ∈ Ioc a b) (x : Space d) :
      v (t, x) = ev ⟨(t, x), ⟨ht, mem_univ x⟩⟩ f :=
    dite_eq_left (show (t, x) ∈ S from ⟨ht, mem_univ x⟩)
  have hvMeas : Measurable v :=
    Measurable.dite hEvalCont.measurable measurable_const
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hvCont : ContinuousOn v S := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun z : S => v z.val)
    rw [show (fun z : S => v z.val) = (fun z : S => ev z f) from
      funext fun z => dite_eq_left z.property]
    exact hEvalCont
  have hRows (t : ℝ) (ht : t ∈ Ioc a b) (x : Space d) :
      v (t, x) = ∫ y, (ρ t ht).density (x, y) * f y := by
    obtain ⟨p, hp, hrow, _, _, hpRep⟩ :=
      wholeSpace_endpoint_density_exists hd hs hs₁ hlower hupper hK (a := a) (b := t) ht.1
    have hpRep' : ∀ g : WholeSpaceL2 d, ∀ᵐ x ∂volume,
        wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a t ht.1.le g x =
          ∫ y, p (x, y) * g y := fun g => (hpRep g).2
    let q : ContinuousL2OperatorDensity
        (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a t ht.1.le) :=
      ⟨p, hp, wholeSpace_endpoint_density_nonnegative hd hs hs₁ hlower hupper hK ht.1
        hp hpRep', hrow, hpRep'⟩
    have hEvalSlice : Continuous (fun x : Space d => ev ⟨(t, x), ⟨ht, mem_univ x⟩⟩ f) :=
      (continuous_wholeSpaceEvaluationSlice ev hev t ht).clm_apply continuous_const
    have hEqual : (fun x : Space d => ev ⟨(t, x), ⟨ht, mem_univ x⟩⟩ f) =ᵐ[volume]
        (fun x => ∫ y, p (x, y) * f y) := by
      filter_upwards [hevRep t ht f, hpRep' f] with x hx hy
      exact hx.trans hy
    calc
      v (t, x) = ev ⟨(t, x), ⟨ht, mem_univ x⟩⟩ f := hvEval t ht x
      _ = ∫ y, p (x, y) * f y :=
        congrFun (Measure.eq_of_ae_eq hEqual hEvalSlice (hpRep f).1) x
      _ = ∫ y, (ρ t ht).density (x, y) * f y := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact congrArg (fun r : ℝ => r * f y)
          (wholeSpace_density_eq_of_same_operator q (ρ t ht) x y)
  let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
  have hForm (t : ℝ) (v w : Hs d s) :
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w) :=
    hsKernelBilin_apply hd hK hlower hupper t v w
  obtain ⟨u, h, huMeas, huEnergy, huWeak, hCont, hInit, huSec, hEvo, _, hTrace⟩ :=
    canonical_wholeSpace_evolution_exists hd hs hs₁ hab K (hlower.le.trans hupper)
      hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2) A hForm f
  have hSections (t : ℝ) (ht : t ∈ Ioc a b) :
      (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    obtain ⟨hm, heq⟩ := huSec t
    have hPhys := hm.coeFn_toLp
    rw [heq, hEvo t (Ioc_subset_Icc_self ht)] at hPhys
    filter_upwards [hPhys, hevRep t ht f] with x hx hxEval
    exact hx.symm.trans (hxEval.symm.trans (hvEval t ht x).symm)
  have hAeSections : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hSections t (Ioo_subset_Ioc_self ht)
  have hAe : u =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] v := by
    apply spacetime_ae_eq_of_ae_spatial_sections huMeas hvMeas.aestronglyMeasurable
    simpa only [Measure.restrict_univ] using hAeSections
  have hvEnergy : (∫⁻ t in Ioo a b,
      fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ := by
    have hEnergyEq : ∀ᵐ t ∂volume.restrict (Ioo a b),
        fractionalEnergy s univ univ (fun x => u (t, x)) =
          fractionalEnergy s univ univ (fun x => v (t, x)) := by
      filter_upwards [hAeSections] with t ht
      exact fractionalEnergy_congr_ae s univ univ ht
    rwa [← lintegral_congr_ae hEnergyEq]
  have hvSec (t : ℝ) (ht : t ∈ Ioc a b) :
      ∃ hm : MemLp (fun x => v (t, x)) 2 volume,
        hm.toLp (fun x => v (t, x)) = h t := by
    obtain ⟨hm, heq⟩ := huSec t
    have hm' := MemLp.ae_eq (hSections t ht) hm
    exact ⟨hm', (MemLp.toLp_congr hm hm' (hSections t ht)).symm.trans heq⟩
  refine ⟨u, v, h, hRows, fun t ht x => ((ρ t ht).row_memLp x).integrable_mul (Lp.memLp f),
    hvCont, hAe, hvMeas.aestronglyMeasurable, hvEnergy, ?_, hCont, hInit, huSec, hEvo, hvSec, ?_⟩
  · intro D hD hBounded
    exact IsWeakSolution.congr_ae s K (Ioo a b) D u v 0 0 (huWeak D hD hBounded)
      hAe EventuallyEq.rfl
  · have hTraceGlobal := hTrace (univ : Set (Space d))
    rw [Measure.restrict_univ] at hTraceGlobal
    apply hTraceGlobal.congr'
    filter_upwards [Ioc_mem_nhdsGT hab] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [hSections t ht] with x hx
    exact congrArg (fun r : ℝ => r - f x) hx

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
