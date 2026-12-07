/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ForcingCompatibility
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedSolver

/-! The concrete L² space-time plus L¹-time L²-space common source acts on
every represented parabolic-energy test by its actual space-time integral. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem commonSource_domain_coe {d : ℕ} {s : ℝ} {D : Set (Space d)}
    {T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))}
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (v : HsZero d s D) :
    (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict D]
      (parabolicEnergyInclusion d s D v : Space d → ℝ) := by
  have he : T.inclusion v = HsZero.toL2Domain s D v :=
    (congrArg (fun L : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) => L v) hT).trans
      (HsZero.toL2DomainCLM_apply s D v)
  rw [he]
  exact LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))

/-- For an actual common source `f₀ + g`, construct its temporal L² dual
component and L¹(H) component, with the exact original mixed norm of `g`.
Their sum has an absolutely integrable concrete pairing against every
represented parabolic-energy test, and that pairing is the integral of the
actual source function. -/
theorem commonSource_L2_L1_energy_pairing {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (_hab : a < b)
    {D : Set (Space d)} (hD : IsOpen D) (_hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
      energyTriple hd s hs0 hs1 D hD
    ∀ {f₀ g : SpaceTime d → ℝ},
      MemLp f₀ 2 (volume.restrict (Ioo a b ×ˢ D)) →
      AEStronglyMeasurable g (volume.restrict (Ioo a b ×ˢ D)) →
      mixedLpNorm 1 2 (Ioo a b) D g < ∞ →
      ∃ F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)),
      ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
        Integrable k (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (k t : Space d → ℝ) =ᵐ[volume.restrict D]
            (fun x => g (t, x))) ∧
        ENNReal.ofReal (∫ t in Ioo a b, ‖k t‖) =
          mixedLpNorm 1 2 (Ioo a b) D g ∧
        ∀ (W : ParabolicEnergy d s D (Ioo a b))
          (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents W w →
          Integrable (fun z => (f₀ z + g z) * w z)
            (volume.restrict (Ioo a b ×ˢ D)) ∧
          Integrable (fun t => F₀ t (W.val.1 t))
            (volume.restrict (Ioo a b)) ∧
          Integrable (fun t => T.pivot (k t) (W.val.1 t))
            (volume.restrict (Ioo a b)) ∧
          (∫ t in Ioo a b, F₀ t (W.val.1 t)) +
              (∫ t in Ioo a b, T.pivot (k t) (W.val.1 t)) =
            ∫ z in Ioo a b ×ˢ D, (f₀ z + g z) * w z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  intro f₀ g hf₀ hg hN
  have hF₀ex := spacetimeL2_pivotForcing
    (V := HsZero d s D) (d := d) (I := Ioo a b) (D := D) (f := f₀)
    T hD.measurableSet hf₀
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hF₀ex
  have hF₀ : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      F₀ t v = ∫ x in D, f₀ (t, x) * (T.inclusion v) x :=
    Classical.choose_spec hF₀ex
  have hkex :=
    mixedSource_L1L2_sections (I := Ioo a b) (D := D) g hg hN
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hkex
  have hk : Integrable k (volume.restrict (Ioo a b)) :=
    (Classical.choose_spec hkex).1
  have hkrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => g (t, x)) :=
    (Classical.choose_spec hkex).2.1
  have hknorm : ENNReal.ofReal (∫ t in Ioo a b, ‖k t‖) =
      mixedLpNorm 1 2 (Ioo a b) D g := (Classical.choose_spec hkex).2.2
  refine ⟨F₀, k, hk, hkrep, hknorm, ?_⟩
  intro W w hW
  change EnergyIntersection.Represents (parabolicEnergyInclusion d s D) W w at hW
  have hID : Ioo a b ×ˢ D ⊆ Ioo a b ×ˢ univ :=
    Set.prod_mono (Subset.refl (Ioo a b)) (subset_univ D)
  have hRestr :
      (volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D) ≤
        (volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ) :=
    Measure.restrict_mono hID le_rfl
  have hwsmD : AEStronglyMeasurable w
      (volume.restrict (Ioo a b ×ˢ D)) := hW.1.mono_measure hRestr
  have hrepD : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (T.inclusion (W.val.1 t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => w (t, x)) := by
    filter_upwards [hW.2] with t ht
    exact (commonSource_domain_coe hT (W.val.1 t)).trans
      (ht.filter_mono (ae_mono Measure.restrict_le_self))
  have hwLp := representedL2Test_memLp T W.val.1 w hwsmD hrepD
  have hf₀wMem : MemLp (fun z => f₀ z * w z) 1
      (volume.restrict (Ioo a b ×ˢ D)) := hf₀.smul hwLp
  have hf₀w : Integrable (fun z => f₀ z * w z)
      (volume.restrict (Ioo a b ×ˢ D)) :=
    memLp_one_iff_integrable.mp hf₀wMem
  let gₘ := hg.mk g
  let wₘ := hW.1.mk w
  have hgₘN : mixedLpNorm 1 2 (Ioo a b) D gₘ < ∞ := by
    rw [mixedLpNorm_congr_ae 1 2 (Ioo a b) D hg.ae_eq_mk.symm]
    exact hN
  have hwₘFull : mixedLpNorm ∞ 2 (Ioo a b) univ wₘ = ‖W.val.2‖ₑ := by
    calc
      _ = mixedLpNorm ∞ 2 (Ioo a b) univ w :=
        mixedLpNorm_congr_ae ∞ 2 (Ioo a b) univ hW.1.ae_eq_mk.symm
      _ = ‖W.val.2‖ₑ := EnergyIntersection.mixedNorm_eq
        (parabolicEnergyInclusion d s D) W hW
  have hwₘSmall : mixedLpNorm ∞ 2 (Ioo a b) D wₘ < ∞ := by
    apply lt_of_le_of_lt
      (mixedLpNorm_mono_space ∞ 2 (Ioo a b) (subset_univ D) wₘ
        hW.1.measurable_mk)
    rw [hwₘFull]
    exact eNorm_lt_top
  have hgwₘ : IntegrableOn (fun z => gₘ z * wₘ z)
      (Ioo a b ×ˢ D) volume :=
    integrableOn_mul_of_mixedLpNorm 1 ∞ 2 2 (Ioo a b) D gₘ wₘ
      hg.measurable_mk hW.1.measurable_mk hgₘN hwₘSmall
  have hwAE_D : w =ᵐ[volume.restrict (Ioo a b ×ˢ D)] wₘ :=
    hW.1.ae_eq_mk.filter_mono (ae_mono hRestr)
  have hgwAE : (fun z => gₘ z * wₘ z) =ᵐ[
      volume.restrict (Ioo a b ×ˢ D)] (fun z => g z * w z) :=
    (hg.ae_eq_mk.mul hwAE_D).symm
  have hgw : Integrable (fun z => g z * w z)
      (volume.restrict (Ioo a b ×ˢ D)) := hgwₘ.congr hgwAE
  have hF₀domain : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      F₀ t v = ∫ x in D,
        f₀ (t, x) * (HsZero.toL2DomainCLM s D v) x := by
    filter_upwards [hF₀] with t ht
    intro v
    simpa only [hT] using ht v
  have hF₀pair := parabolicEnergy_dualPair_eq_spacetime_restrict
    (d := d) (s := s) (D := D) (I := Ioo a b) (S := Ioo a b)
    (Subset.refl (Ioo a b)) F₀ f₀ hF₀domain W w hW hf₀w
  have hsectionPair : ∀ᵐ t ∂volume.restrict (Ioo a b),
      T.pivot (k t) (W.val.1 t) = ∫ x in D, g (t, x) * w (t, x) := by
    filter_upwards [hkrep, hrepD] with t hkt hwt
    rw [HilbertTriple.pivot_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hkt, hwt] with x hx hkx
    simp only [RCLike.inner_apply, conj_trivial, hx, hkx, mul_comm]
  have hgwProd : Integrable (fun z : ℝ × Space d => g z * w z)
      ((volume.restrict (Ioo a b)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod (Ioo a b) D]
    exact hgw
  have hsectionInt : Integrable (fun t => ∫ x in D, g (t, x) * w (t, x))
      (volume.restrict (Ioo a b)) := hgwProd.integral_prod_left
  have hkpivotInt : Integrable (fun t => T.pivot (k t) (W.val.1 t))
      (volume.restrict (Ioo a b)) :=
    hsectionInt.congr (Filter.EventuallyEq.symm hsectionPair)
  have hkpivotPair : (∫ t in Ioo a b, T.pivot (k t) (W.val.1 t)) =
      ∫ z in Ioo a b ×ˢ D, g z * w z := by
    calc
      _ = ∫ t in Ioo a b, ∫ x in D, g (t, x) * w (t, x) :=
        integral_congr_ae hsectionPair
      _ = ∫ z, g z * w z ∂
          ((volume.restrict (Ioo a b)).prod (volume.restrict D)) :=
        (integral_prod _ hgwProd).symm
      _ = _ := by rw [spacetime_restrict_eq_prod (Ioo a b) D]
  have htotal : Integrable (fun z => (f₀ z + g z) * w z)
      (volume.restrict (Ioo a b ×ˢ D)) := by
    have hsum := hf₀w.add hgw
    apply hsum.congr
    filter_upwards [] with z
    exact (add_mul (f₀ z) (g z) (w z)).symm
  refine ⟨htotal, dualPairFunctional_integrable F₀ W.val.1,
    hkpivotInt, ?_⟩
  calc
    _ = (∫ z in Ioo a b ×ˢ D, f₀ z * w z) +
        (∫ z in Ioo a b ×ˢ D, g z * w z) :=
      congrArg₂ (fun x y : ℝ => x + y) hF₀pair hkpivotPair
    _ = ∫ z in Ioo a b ×ˢ D, (f₀ z + g z) * w z := by
      rw [← integral_add hf₀w hgw]
      apply integral_congr_ae
      filter_upwards [] with z
      exact (add_mul (f₀ z) (g z) (w z)).symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
