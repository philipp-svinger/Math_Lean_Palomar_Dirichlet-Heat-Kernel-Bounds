/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge

/-! Transport of mixed-equation test pairings to their actual public fields. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology InnerProductSpace

/-- The time pairing is the integral of the actual represented fields. This
uses the test derivative in H and does not assume a derivative of the solution. -/
theorem representedTest_timePair_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q)
    (w : Lp V 2 (volume.restrict I))
    (z : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
    (u φt : SpaceTime d → ℝ)
    (hu : ∀ᵐ t ∂volume.restrict I,
      (Q (w t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)))
    (hz : ∀ᵐ t ∂volume.restrict I,
      (z t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) :
    (∫ t in I, ⟪T.inclusion (w t), z t⟫_ℝ) =
      ∫ t in I, ∫ x in D, u (t, x) * φt (t, x) := by
  apply integral_congr_ae
  filter_upwards [hu, hz] with t hut hzt
  have hDom : (T.inclusion (w t) : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => u (t, x)) := by
    rw [hT]
    exact (LpToLpRestrictCLM_coeFn ℝ D (Q (w t))).trans
      (hut.filter_mono (ae_mono Measure.restrict_le_self))
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hDom, hzt] with x hx hxt
  simp only [RCLike.inner_apply, conj_trivial, hx, hxt, mul_comm]

/-- A represented measurable energy form agrees with the public spatial form,
and its time density is integrable by the L² dual pairing. -/
theorem representedTest_formPair_eq
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (A : MeasurableEnergyForm T)
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (K : Kernel d)
    (hA : ∀ t v w, A.formOperator t v w = energyForm K t (Q v) (Q w))
    (w v : Lp V 2 (volume.restrict I)) (u φ : SpaceTime d → ℝ)
    (hu : ∀ᵐ t ∂volume.restrict I,
      (Q (w t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)))
    (hv : ∀ᵐ t ∂volume.restrict I,
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x))) :
    Integrable (fun t => energyForm K t (fun x => u (t, x))
      (fun x => φ (t, x))) (volume.restrict I) ∧
    (∫ t in I, A.formOperator t (w t) (v t)) =
      ∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)) := by
  have heq : (fun t => A.formOperator t (w t) (v t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) := by
    filter_upwards [hu, hv] with t hut hvt
    rw [hA, energyForm_congr_ae K t hut hvt]
  have hi : Integrable (fun t => A.formOperator t (w t) (v t))
      (volume.restrict I) := by
    apply (dualPair_integrable (A.timeAction (volume.restrict I) w) v).congr
    filter_upwards [A.timeAction_apply_ae w] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => L (v t)) ht
  exact ⟨hi.congr heq, integral_congr_ae heq⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
