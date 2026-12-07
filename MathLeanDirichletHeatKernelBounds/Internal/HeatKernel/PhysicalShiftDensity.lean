/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.EvolutionTimeTranslate
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletReversedKernelColumns

/-! Pointwise covariance of bounded-open Dirichlet endpoint densities under
simultaneous physical-time translation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped InnerProductSpace

/-- The coefficient seen after moving the time origin forward by `c`. -/
def timeTranslateKernel {d : ℕ} (K : Kernel d) (c : ℝ) : Kernel d :=
  fun t x y => K (c + t) x y

/-- Ellipticity is preserved by a simultaneous translation of the time variable. -/
theorem IsEllipticKernel.timeTranslate {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (c : ℝ) :
    IsEllipticKernel s lower upper (timeTranslateKernel K c) := by
  rcases hK with ⟨hMeas, hSymm, hBounds⟩
  have hTime : Measurable (fun z : ℝ × Space d × Space d => c + z.1) :=
    measurable_const.add measurable_fst
  refine ⟨hMeas.comp (hTime.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd))), ?_, ?_⟩
  · intro t x y
    exact hSymm (c + t) x y
  · intro t x y hxy
    exact hBounds (c + t) x y hxy

/-- The canonical forward evolution is unchanged when both endpoint times and
the coefficient clock are translated by the same amount. The left side uses
the elapsed-time coefficient `r ↦ K (c + r)`. -/
theorem dirichlet_evolution_operator_time_translate
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (a b c : ℝ) (hab : a < b) :
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.timeTranslate hK c) hlower hupper a b hab.le =
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper (a + c) (b + c) (by linarith) := by
  let T := energyTriple hd s hs hs₁ Ω hΩ
  let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded
    (IsEllipticKernel.timeTranslate hK c) hlower hupper
  let B := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
  have hKTime (t : ℝ) : K (t + c) = timeTranslateKernel K c t := by
    funext x y
    change K (t + c) x y = K (c + t) x y
    exact congrArg (fun r : ℝ => K r x y) (by ring)
  have hForm (t : ℝ) (v w : HsZero d s Ω) :
      B.form (t + c) v w = A.form t v w := by
    calc
      _ = energyForm K (t + c)
          (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
        kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          (t + c) v w
      _ = energyForm (timeTranslateKernel K c) t
          (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) := by
        unfold energyForm
        rw [hKTime t]
      _ = _ := (kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.timeTranslate hK c) hlower hupper t v w).symm
  have hNonneg (t : ℝ) (v : HsZero d s Ω) : 0 ≤ B.form t v v := by
    have h := kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded hK hlower hupper t v v
    change B.form t v v = _ at h
    rw [h]
    unfold energyForm
    refine mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => ?_)
    rw [← sq]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  apply ContinuousLinearMap.ext
  intro f
  calc
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.timeTranslate hK c) hlower hupper a b hab.le f =
      evolution T A a b hab.le f :=
        dirichlet_evolution_operator_apply hd hs hs₁ Ω hΩ hBounded
          (IsEllipticKernel.timeTranslate hK c) hlower hupper a b hab.le f
    _ = evolution T B (a + c) (b + c) (by linarith) f :=
      (evolution_time_translate T A B hab c hForm hNonneg f).symm
    _ = dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper (a + c) (b + c) (by linarith) f :=
        (dirichlet_evolution_operator_apply hd hs hs₁ Ω hΩ hBounded hK
          hlower hupper (a + c) (b + c) (by linarith) f).symm

/-- Continuous endpoint densities are determined by their forward operators
alone. The backward operators carried by the two witnesses need not be equal. -/
theorem continuous_endpoint_density_eq_of_forward_operator_eq
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {P Q P' Q' : Lp ℝ 2 ((volume : Measure (Space d)).restrict Ω) →L[ℝ]
      Lp ℝ 2 ((volume : Measure (Space d)).restrict Ω)}
    (k : ContinuousEndpointKernel Ω P Q)
    (k' : ContinuousEndpointKernel Ω P' Q') (hP : P' = P) :
    ∀ x y : Ω, k'.density (x, y) = k.density (x, y) := by
  have hDensity := k'.density_eq_of_representative hΩ
    (fun x => k.row x) (fun f x => k.forward x f)
    (fun f => k.continuous_forward.clm_apply continuous_const)
    (fun f => by
      filter_upwards [k.forward_ae f] with x hx hxΩ
      exact (hx hxΩ).trans (congrArg (fun R => (R f) x) hP.symm))
    (fun x => ⟨k.continuousOn_row x, (k.row_data x).1,
      fun f => ((k.row_data x).2.2 f).2⟩)
  intro x y
  simpa only [ContinuousEndpointKernel.row, kernelSectionZero_of_mem _ y.property] using
    hDensity x y

/-- On an interval `[η,t]`, the physical adjoint operator is the forward
evolution for the reflected original coefficient on elapsed times `[0,t-η]`.
This is the checked reversed-column identity; it keeps the adjoint direction
explicit and is not used to assume equality of adjoints in the density proof. -/
theorem dirichlet_adjoint_evolution_start_zero_as_reversed_forward
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (η t : ℝ) (hηt : η < t)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper η t hηt.le =
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK 0 t) hlower hupper 0 (t - η) (by linarith) := by
  apply ContinuousLinearMap.ext
  intro g
  simpa only [sub_self] using
    (dirichlet_adjoint_evolution_eq_elapsed hd hs hs₁ hηt Ω hΩ hBounded
      hK hlower hupper (b := t) g)

/-- The physical density on `[η,t]` equals the start-zero density for the
translated coefficient `r ↦ K (η+r)`. This holds for every pair of continuous
endpoint witnesses for the canonical bounded-open operators. Only their
forward operators are compared; their adjoint operators remain independently
specified by their respective coefficient clocks. -/
theorem dirichlet_endpoint_density_start_zero_shift
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (η t : ℝ) (hηt : η < t)
    (kPhysical : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper η t hηt.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper η t hηt.le))
    (kElapsed : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.timeTranslate hK η) hlower hupper 0 (t - η) (by linarith))
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.timeTranslate hK η) hlower hupper 0 (t - η) (by linarith))) :
    ∀ x y : Ω, kPhysical.density (x, y) = kElapsed.density (x, y) := by
  have hElapsedPhysical := dirichlet_evolution_operator_time_translate
    hd hs hs₁ Ω hΩ hBounded hK hlower hupper 0 (t - η) η (by linarith)
  have hForward :
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
          hlower hupper η t hηt.le =
        dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
          (IsEllipticKernel.timeTranslate hK η) hlower hupper 0 (t - η) (by linarith) := by
    simpa only [zero_add, sub_add_cancel] using hElapsedPhysical.symm
  exact continuous_endpoint_density_eq_of_forward_operator_eq hΩ
    kElapsed kPhysical hForward

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
