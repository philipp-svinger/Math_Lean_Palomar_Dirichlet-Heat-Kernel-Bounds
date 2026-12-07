/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalLevelData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalTensorEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperExteriorTimeFunctional
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Interaction and smooth time pairings for the actual constant cutoff shift. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem ballCutoffLevel_mul_sub (ξ u κ : ℝ) :
    ξ * (u - κ) = ξ * u + ξ * (0 - κ) := by ring

theorem ballCutoffLevel_memHs_of_ae
    {d : ℕ} {s : ℝ} {v w : Space d → ℝ}
    (hv : MemHs s v) (hvw : v =ᵐ[volume] w) : MemHs s w := by
  refine ⟨hv.1.ae_eq hvw, ?_⟩
  rw [← fractionalEnergy_congr_ae s univ univ hvw]
  exact hv.2

private theorem ballCutoffLevel_tensor_add (time form near far source shift : ℝ)
    (h : time + form = near + far + source) :
    time + (form + shift) = (near + shift) + far + source := by
  calc
    time + (form + shift) = (time + form) + shift := (add_assoc _ _ _).symm
    _ = (near + far + source) + shift :=
      congrArg (fun z : ℝ => z + shift) h
    _ = (near + shift) + far + source := by ring

private theorem ballCutoffLevel_dual_tensor_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure ℝ} (F : Lp (V →L[ℝ] ℝ) 2 μ)
    (η : ℝ → ℝ) (hη : MemLp η 2 μ) (v : V) :
    Integrable (fun t => η t * F t v) μ := by
  let ev : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact memLp_one_iff_integrable.mp
    (hη.mul (ev.comp_memLp' (Lp.memLp F)))

/-- The actual constant cutoff shift has an integrable regional interaction
functional, without assuming an exterior-zero trace. -/
theorem ballCutoffLevel_constant_form
    {d : ℕ} {s lambda Lambda : ℝ} (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (a b : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R) (κ : ℝ)
    (E : Set (Space d)) (hE : MeasurableSet E) :
    let I := Ioo a b
    let g : Space d → ℝ := fun x => ballCutoff x₀ R hR x * (0 - κ)
    MemHs s g ∧ ∃ B : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I),
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        B t v = energyForm K t g (Hs.toL2 s (v : Hs d s))) ∧
      (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
        Integrable (energyIntegrand K t g (Hs.toL2 s (v : Hs d s))) volume) := by
  intro I g
  have hgHs : MemHs s g := by
    have hgEq : g = (0 - κ) • ballCutoff x₀ R hR := by
      funext x
      exact mul_comm (ballCutoff x₀ R hR x) (0 - κ)
    rw [hgEq]
    exact (ballCutoff_memHs hd s hs0 hs1 x₀ R hR).smul s (0 - κ)
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hgMeas : AEStronglyMeasurable (fun z : SpaceTime d => g z.2)
      (volume.restrict (I ×ˢ univ)) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact (hgHs.1.comp_snd (volume.restrict I)).aestronglyMeasurable
  have hgL2 : MemLp (fun z : SpaceTime d => g z.2) 2 (volume.restrict (I ×ˢ E)) := by
    rw [spacetime_restrict_eq_prod]
    exact (hgHs.1.mono_measure Measure.restrict_le_self).comp_snd (volume.restrict I)
  have hgEnergy : (∫⁻ _t in I, fractionalEnergy s E univ g) < ∞ := by
    have hspace :=
      (fractionalEnergy_mono s g (subset_univ E) Subset.rfl).trans_lt hgHs.2
    have htime : volume I < ∞ := measure_Ioo_lt_top
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hspace (by simpa only [Measure.restrict_apply_univ] using htime)
  obtain ⟨Bκ, _, _, _, hBaction, _⟩ := interactionLift_timeFunctional_upper
    (le_trans hlambda.le hLambda) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
    I E hE (fun z => g z.2) hgMeas hgL2 hgEnergy
  exact ⟨hgHs, Bκ, hBaction.mono (fun _ ht => ht.1), hBaction.mono (fun _ ht => ht.2.1)⟩

/-- Relate the pointwise form of the shifted path to the original form
operator and the constant interaction functional. -/
theorem ballCutoffLevel_form_shift
    {d : ℕ} {s lambda Lambda : ℝ} (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {E : Set (Space d)} (hE : IsOpen E) (hbE : Bornology.IsBounded E)
    (I : Set ℝ) (ξ : Space d → ℝ) (κ : ℝ) (u : SpaceTime d → ℝ)
    (W : Lp (HsZero d s E) 2 (volume.restrict I))
    (Bκ : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
    (hgHs : MemHs s (fun x => ξ x * (0 - κ)))
    (hW : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume] fun x => ξ x * u (t, x))
    (hBform : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      Bκ t v = energyForm K t (fun x => ξ x * (0 - κ)) (Hs.toL2 s (v : Hs d s))) :
    let w : SpaceTime d → ℝ := fun z => ξ z.2 * (u z - κ)
    let A := kernelEnergyForm hd hs0 hs1 E hE hbE hK hlambda hLambda
    (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => w (t, x)) (energyTestRep v)) volume) ∧
    (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      energyForm K t (fun x => w (t, x)) (energyTestRep v) =
        A.formOperator t (W t) v + Bκ t v) := by
  intro w A
  let g : Space d → ℝ := fun x => ξ x * (0 - κ)
  have hEmeas := hE.measurableSet
  have hwSum (t : ℝ) : (fun x => w (t, x)) = (fun x => ξ x * u (t, x)) + g := by
    funext x
    exact ballCutoffLevel_mul_sub (ξ x) (u (t, x)) κ
  have hcutMem : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => ξ x * u (t, x)) := by
    filter_upwards [hW] with t ht
    exact ballCutoffLevel_memHs_of_ae (Hs.memHs_rep s (W t : Hs d s)) ht
  have hphysicalPair : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      Integrable (energyIntegrand K t (fun x => w (t, x))
        (energyTestRep v)) volume := by
    filter_upwards [hcutMem] with t ht
    intro v
    have htest := energyTestRep_spec hEmeas v
    have hsumMem : MemHs s (fun x => w (t, x)) := by
      rw [hwSum t]
      exact ht.add s hgHs
    exact energyIntegrand_integrable hd hK hlambda hLambda t
      (fun x => w (t, x)) (energyTestRep v) hsumMem htest.2.1
  have hformShift : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      energyForm K t (fun x => w (t, x)) (energyTestRep v) =
        A.formOperator t (W t) v + Bκ t v := by
    filter_upwards [hW, hcutMem, hBform] with t hWt ht hBt
    intro v
    have htest := energyTestRep_spec hEmeas v
    let uHs : Hs d s := (W t : HsZero d s E)
    have hformAdd := energyForm_add_left hd hK hlambda hLambda t
      (fun x => ξ x * u (t, x)) g (energyTestRep v) ht hgHs htest.2.1
    have hAform : A.formOperator t (W t) v =
        energyForm K t (fun x => ξ x * u (t, x)) (energyTestRep v) := by
      calc
        A.formOperator t (W t) v = energyForm K t
            (Hs.toL2 s uHs : Space d → ℝ)
            (Hs.toL2 s (v : Hs d s)) :=
          kernelEnergyForm_apply hd hs0 hs1 E hE hbE hK hlambda hLambda
            t (W t) v
        _ = energyForm K t (fun x => ξ x * u (t, x)) (energyTestRep v) :=
          energyForm_congr_ae K t hWt htest.1.symm
    have hBformTest : Bκ t v =
        energyForm K t (fun x => ξ x * (0 - κ)) (energyTestRep v) := by
      calc
        Bκ t v = energyForm K t (fun x => ξ x * (0 - κ))
            (Hs.toL2 s (v : Hs d s)) := hBt v
        _ = _ := energyForm_congr_ae K t Filter.EventuallyEq.rfl htest.1.symm
    calc
      energyForm K t (fun x => w (t, x)) (energyTestRep v) =
          energyForm K t
            ((fun x => ξ x * u (t, x)) + g) (energyTestRep v) :=
        congrArg (fun F : Space d → ℝ => energyForm K t F (energyTestRep v))
          (hwSum t)
      _ = energyForm K t (fun x => ξ x * u (t, x))
            (energyTestRep v) + energyForm K t g (energyTestRep v) := hformAdd
      _ = A.formOperator t (W t) v + Bκ t v :=
        congrArg₂ (fun x y : ℝ => x + y) hAform.symm hBformTest.symm
  exact ⟨hphysicalPair, hformShift⟩

/-- Pass the cutoff representative of the energy path to its L² trace. -/
theorem ballCutoffLevel_trace_of_path
    {d : ℕ} {s : ℝ} {E : Set (Space d)} {I : Set ℝ}
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s E)
    (W : Lp (HsZero d s E) 2 (volume.restrict I))
    (hbig : ℝ → Lp ℝ 2 (volume.restrict E)) (v : SpaceTime d → ℝ)
    (hbigAe : hbig =ᵐ[volume.restrict I] fun t => T.inclusion (W t))
    (hW : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume] fun x => v (t, x)) :
    ∀ᵐ t ∂volume.restrict I, (hbig t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => v (t, x) := by
  filter_upwards [hbigAe, hW] with t htbig hwt
  change hbig t = T.inclusion (W t) at htbig
  rw [htbig, hT, HsZero.toL2DomainCLM_apply]
  exact (LpToLpRestrictCLM_coeFn ℝ E (Hs.toL2 s (W t : Hs d s))).trans (ae_restrict_of_ae hwt)

/-- Add the time pairing of the constant shift to both sides of the
unshifted tensor equation. -/
theorem ballCutoffLevel_shift_tensor_pair
    {d : ℕ} {s : ℝ} {E : Set (Space d)} {I : Set ℝ}
    (T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)))
    (A : MeasurableEnergyForm T) {K : Kernel d}
    (W : Lp (HsZero d s E) 2 (volume.restrict I))
    (Gnear Bκ : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
    (kfar hbig hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (w : SpaceTime d → ℝ)
    (hbigAe : hbig =ᵐ[volume.restrict I] fun t => T.inclusion (W t))
    (hformShift : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      energyForm K t (fun x => w (t, x)) (energyTestRep v) =
        A.formOperator t (W t) v + Bκ t v)
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η)
    (v : HsZero d s E) (source : ℝ)
    (hderivShift : -(∫ t in I, deriv η t * T.pivot (hlevel t) v) =
      -(∫ t in I, deriv η t * T.pivot (hbig t) v))
    (hrawEq : -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) +
        (∫ t in I, η t * A.formOperator t (W t) v) =
      (∫ t in I, η t * Gnear t v) + (∫ t in I, η t * T.pivot (kfar t) v) + source) :
    -(∫ t in I, deriv η t * T.pivot (hlevel t) v) +
        (∫ t in I, η t * energyForm K t (fun x => w (t, x)) (energyTestRep v)) =
      (∫ t in I, η t * (Gnear + Bκ) t v) + (∫ t in I, η t * T.pivot (kfar t) v) + source := by
  let μ := volume.restrict I
  have hη₂ : MemLp η 2 μ :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure
      Measure.restrict_le_self
  have hdualInt (F : Lp (HsZero d s E →L[ℝ] ℝ) 2 μ) :
      Integrable (fun t => η t * F t v) μ :=
    ballCutoffLevel_dual_tensor_integrable F η hη₂ v
  let hAction : Lp (HsZero d s E →L[ℝ] ℝ) 2 μ := A.timeAction μ W
  have hActionInt := hdualInt hAction
  have hGint := hdualInt Gnear
  have hBint := hdualInt Bκ
  have hActionAe : ∀ᵐ t ∂μ, hAction t = A.formOperator t (W t) :=
    A.timeAction_apply_ae W
  have hOperatorInt : Integrable
      (fun t => η t * A.formOperator t (W t) v) μ :=
    hActionInt.congr (by
      filter_upwards [hActionAe] with t ht
      exact congrArg (fun F : HsZero d s E →L[ℝ] ℝ => η t * F v) ht)
  have hformAe : (fun t => η t * energyForm K t
      (fun x => w (t, x)) (energyTestRep v)) =ᵐ[μ]
      (fun t => η t * A.formOperator t (W t) v + η t * Bκ t v) := by
    filter_upwards [hformShift] with t ht
    exact (congrArg (fun z : ℝ => η t * z) (ht v)).trans (mul_add _ _ _)
  have hformIntegral :
      (∫ t in I, η t * energyForm K t
        (fun x => w (t, x)) (energyTestRep v)) =
        (∫ t in I, η t * A.formOperator t (W t) v) +
          (∫ t in I, η t * Bκ t v) := by
    calc
      _ = ∫ t in I,
          (η t * A.formOperator t (W t) v + η t * Bκ t v) :=
        integral_congr_ae hformAe
      _ = _ := integral_add hOperatorInt hBint
  have hsumAe : (fun t => η t * (Gnear + Bκ) t v) =ᵐ[μ]
      (fun t => η t * Gnear t v + η t * Bκ t v) := by
    filter_upwards [Lp.coeFn_add Gnear Bκ] with t ht
    have hpoint : (Gnear + Bκ) t v = Gnear t v + Bκ t v := by
      exact congrArg (fun F : HsZero d s E →L[ℝ] ℝ => F v) ht
    exact (congrArg (fun z : ℝ => η t * z) hpoint).trans (mul_add _ _ _)
  have hsumIntegral :
      (∫ t in I, η t * (Gnear + Bκ) t v) =
        (∫ t in I, η t * Gnear t v) +
          (∫ t in I, η t * Bκ t v) := by
    calc
      _ = ∫ t in I, (η t * Gnear t v + η t * Bκ t v) :=
        integral_congr_ae hsumAe
      _ = _ := integral_add hGint hBint
  have hderivPath : (∫ t in I, deriv η t * T.pivot (hbig t) v) =
      ∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v := by
    apply integral_congr_ae
    filter_upwards [hbigAe] with t ht
    exact congrArg (fun z : ℝ => deriv η t * z)
      (congrArg (fun z : Lp ℝ 2 (volume.restrict E) => T.pivot z v) ht)
  have hderiv : -(∫ t in I, deriv η t * T.pivot (hlevel t) v) =
      -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) :=
    hderivShift.trans (congrArg (fun z : ℝ => -z) hderivPath)
  calc
    _ = -(∫ t in I, deriv η t * T.pivot (T.inclusion (W t)) v) +
        ((∫ t in I, η t * A.formOperator t (W t) v) +
          (∫ t in I, η t * Bκ t v)) :=
      congrArg₂ (fun x y : ℝ => x + y) hderiv hformIntegral
    _ = ((∫ t in I, η t * Gnear t v) + (∫ t in I, η t * Bκ t v)) +
          (∫ t in I, η t * T.pivot (kfar t) v) +
          source :=
      ballCutoffLevel_tensor_add _ _ _ _ _ _ hrawEq
    _ = (∫ t in I, η t * (Gnear + Bκ) t v) +
          (∫ t in I, η t * T.pivot (kfar t) v) +
          source :=
      congrArg (fun z : ℝ => z +
        (∫ t in I, η t * T.pivot (kfar t) v) +
        source) hsumIntegral.symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
