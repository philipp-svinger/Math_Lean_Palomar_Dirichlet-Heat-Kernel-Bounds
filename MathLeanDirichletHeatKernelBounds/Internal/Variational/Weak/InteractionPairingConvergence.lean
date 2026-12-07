/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTimeFunctional
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.MollificationLp
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.RestrictedPairingConvergence

/-! Limits of averaged physical interaction-energy actions against strong tests. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- Construct the actual interaction-energy action of `u` and pass its literal
time averages against strongly convergent supported tests. Only the tests
belong to the full zero-exterior energy space. The kernel is kept inside the
action before averaging, so no commutation with a measurable-time form is used. -/
theorem interactionLift_mollified_pairing_tendsto
    {d : ℕ} {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d))
    (u p : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (huE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => u (t, x))) < ∞) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (P : ℕ → Lp (HsZero d s D) 2 (volume.restrict I))
      (P₀ : Lp (HsZero d s D) 2 (volume.restrict I))
      (_hP : Tendsto P atTop (𝓝 P₀))
      (_hp : ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (P₀ t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => p (t, x))),
      ∃ G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
        (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
          G t v = energyForm K t (fun x => u (t, x))
            (Hs.toL2 s (v : Hs d s))) ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => p (t, x))) (volume.restrict I) ∧
        ∀ S : Set ℝ,
          Tendsto (fun n => ∫ t in S,
            timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (I.indicator (G : ℝ → HsZero d s D →L[ℝ] ℝ)) t (P n t)
            ∂volume.restrict I) atTop
            (𝓝 (∫ t in S, energyForm K t (fun x => u (t, x))
              (fun x => p (t, x)) ∂volume.restrict I)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let : NormedSpace ℝ (HsZero d s D) := inferInstance
  intro P P₀ hP hp
  have hdata := interactionLift_timeFunctional hd hK hlambda hLambda I D u hu huL2 huE
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose hdata
  have hchar : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      G t v = energyForm K t (fun x => u (t, x))
        (Hs.toL2 s (v : Hs d s)) :=
    (Classical.choose_spec (Classical.choose_spec hdata)).2.2.1.mono
      (fun _ ht => ht.1)
  have hpair : (fun t => G t (P₀ t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => p (t, x))) := by
    filter_upwards [hchar, hp] with t ht hpt
    exact (ht (P₀ t)).trans (energyForm_congr_ae K t EventuallyEq.rfl hpt)
  refine ⟨G, hchar, (dualPair_integrable G P₀).congr hpair, ?_⟩
  let happrox := exists_timeMollify_L2_approximation I hI G
  let F : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) :=
    Classical.choose happrox
  have hF (n : ℕ) : (F n : ℝ → HsZero d s D →L[ℝ] ℝ) =ᵐ[volume.restrict I]
      timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (I.indicator (G : ℝ → HsZero d s D →L[ℝ] ℝ)) :=
    (Classical.choose_spec happrox).1 n
  have hconv : Tendsto F atTop (𝓝 G) := (Classical.choose_spec happrox).2
  intro S
  have hlim := dualPair_setIntegral_tendsto S F P G P₀ hconv hP
  have hleft (n : ℕ) : (∫ t in S, F n t (P n t) ∂volume.restrict I) =
      ∫ t in S, timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (I.indicator (G : ℝ → HsZero d s D →L[ℝ] ℝ)) t (P n t)
        ∂volume.restrict I := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (hF n)] with t ht
    exact congrArg (fun f : HsZero d s D →L[ℝ] ℝ => f (P n t)) ht
  have hright : (∫ t in S, G t (P₀ t) ∂volume.restrict I) =
      ∫ t in S, energyForm K t (fun x => u (t, x))
        (fun x => p (t, x)) ∂volume.restrict I :=
    integral_congr_ae (ae_restrict_of_ae hpair)
  simpa only [hleft, hright] using hlim

end MathLeanDirichletHeatKernelBounds.Internal.Variational
