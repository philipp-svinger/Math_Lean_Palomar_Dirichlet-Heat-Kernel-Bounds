/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm

/-! Physical form action of an energy correction plus an interaction-energy lift. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem affine_energyForm_add_of_integrable {d : ℕ} (K : Kernel d) (t : ℝ)
    (u g v : Space d → ℝ)
    (hu : Integrable (energyIntegrand K t u v) volume)
    (hg : Integrable (energyIntegrand K t g v) volume) :
    energyForm K t (fun x => u x + g x) v =
      energyForm K t u v + energyForm K t g v := by
  have hsum : energyIntegrand K t (fun x => u x + g x) v =
      (energyIntegrand K t u v) + (energyIntegrand K t g v) := by
    funext z
    simp only [energyIntegrand, Pi.add_apply]
    ring
  have hi : Integrable (energyIntegrand K t (fun x => u x + g x) v) volume := by
    rw [hsum]
    exact hu.add hg
  have he (w : Space d → ℝ) (hw : Integrable (energyIntegrand K t w v) volume) :
      energyForm K t w v = (1 / 2 : ℝ) * ∫ z, energyIntegrand K t w v z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hw]
    rfl
  rw [he _ hi, he _ hu, he _ hg, hsum]
  simp only [Pi.add_apply]
  rw [integral_add hu hg, mul_add]

/-- The sum of the canonical form action on the correction and the actual lift
functional represents the physical action on `u`. Only the correction is a
full-space energy path. The lift pairing is required on one common a.e. time
set, as supplied by `interactionLift_timeFunctional`. -/
theorem affine_energyAction_represents
    {d : ℕ} {s lambda Lambda : ℝ} (hd : 0 < d) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (I : Set ℝ) (D : Set (Space d)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t v w, A.formOperator t v w =
        energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)))
      (W : Lp (HsZero d s D) 2 (volume.restrict I))
      (Ag : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
      (u g : SpaceTime d → ℝ)
      (_hrep : ∀ᵐ t ∂volume.restrict I,
        (fun x => u (t, x) - g (t, x)) =ᵐ[volume] (Hs.toL2 s (W t : Hs d s)))
      (_hg : ∀ᵐ t ∂volume.restrict I,
        (∀ v : HsZero d s D, Ag t v =
          energyForm K t (fun x => g (t, x)) (Hs.toL2 s (v : Hs d s))) ∧
        (∀ v : HsZero d s D, Integrable
          (energyIntegrand K t (fun x => g (t, x)) (Hs.toL2 s (v : Hs d s))) volume)),
      ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        (A.timeAction (volume.restrict I) W + Ag) t v =
          energyForm K t (fun x => u (t, x)) (Hs.toL2 s (v : Hs d s)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T A hA W Ag u g hrep hg
  filter_upwards [hrep, hg, A.timeAction_apply_ae W,
    Lp.coeFn_add (A.timeAction (volume.restrict I) W) Ag] with t ht hgt hAt hsum
  intro v
  have hclass := congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hsum
  have hAtv := congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hAt
  have hu : (fun x => Hs.toL2 s (W t : Hs d s) x + g (t, x)) =ᵐ[volume]
      (fun x => u (t, x)) := by
    filter_upwards [ht] with x hx
    exact (eq_sub_iff_add_eq.mp hx.symm)
  have hWi := energyIntegrand_integrable hd hK hlambda hLambda t _ _
    (Hs.memHs_rep s (W t : Hs d s)) (Hs.memHs_rep s (v : Hs d s))
  calc
    _ = A.formOperator t (W t) v + Ag t v := by
      simpa only [Pi.add_apply, add_apply, hAtv] using hclass
    _ = energyForm K t (Hs.toL2 s (W t : Hs d s)) (Hs.toL2 s (v : Hs d s)) +
        energyForm K t (fun x => g (t, x)) (Hs.toL2 s (v : Hs d s)) := by
      exact congrArg₂ (fun x y : ℝ => x + y) (hA t (W t) v) (hgt.1 v)
    _ = energyForm K t (fun x => Hs.toL2 s (W t : Hs d s) x + g (t, x))
        (Hs.toL2 s (v : Hs d s)) :=
      (affine_energyForm_add_of_integrable K t _ _ _ hWi (hgt.2 v)).symm
    _ = _ := energyForm_congr_ae K t hu (EventuallyEq.rfl)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
