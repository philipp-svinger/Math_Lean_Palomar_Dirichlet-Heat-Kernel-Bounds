/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.LaxMilgram
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Resolvent
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Elliptic
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal RealInnerProductSpace InnerProductSpace
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

namespace EllipticData

/-- The repaired operator evaluates like the original form at almost every time. -/
theorem ae_form_operator_representation {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {μ : Measure ℝ}
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M α ω : ℝ)
    (hM : 0 ≤ M) (hα : 0 < α) (hω : 0 ≤ ω)
    (S : Set ℝ) (hS : MeasurableSet S) (hfull : ∀ᵐ t ∂μ, t ∈ S)
    (hbound : ∀ t ∈ S, ∀ v w, |a t v w| ≤ M * ‖v‖ * ‖w‖)
    (hmeas : ∀ v w, Measurable (fun t => a t v w))
    (hgarding : ∀ t ∈ S, ∀ v,
      α * ‖v‖ ^ 2 - ω * ‖T.inclusion v‖ ^ 2 ≤ a t v v)
    (v w : V) :
    (fun t => (MeasurableEnergyForm.ofAE T a M α ω hM hα hω S hS
      hbound hmeas hgarding).formOperator t v w) =ᵐ[μ]
      (fun t => a t v w) := by
  have heq := MeasurableEnergyForm.ofAE_eq_ae T a M α ω hM hα hω S hS
    hfull hbound hmeas hgarding
  filter_upwards [heq] with t ht
  simpa only [MeasurableEnergyForm.formOperator_apply] using
    congrArg (fun b : V →L[ℝ] V →L[ℝ] ℝ => b v w) ht

set_option maxHeartbeats 800000 in
-- The elliptic solve uses the energy-space inclusions and coercive bilinear form.
/-- The bounded-domain elliptic kernel solves an arbitrary continuous-dual source,
with uniqueness and stability. -/
theorem boundedOpen_kernel_dual_solve {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
    ∃ u : HsZero d s D,
      (∀ w : HsZero d s D,
        energyForm K t (Hs.toL2 s (u : Hs d s))
          (Hs.toL2 s (w : Hs d s)) = F w) ∧
      (∀ v : HsZero d s D,
        (∀ w : HsZero d s D,
          energyForm K t (Hs.toL2 s (v : Hs d s))
            (Hs.toL2 s (w : Hs d s)) = F w) → v = u) ∧
      ‖u‖ ≤ E.α⁻¹ * ‖F‖ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs hs1 D hD
  let : CompleteSpace (HsZero d s D) := T.completeV
  let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
  have hco : ∀ v : HsZero d s D, E.α * ‖v‖ ^ 2 ≤ E.form t v v := by
    intro v
    have hω : E.ω = 0 := rfl
    simpa only [hω, zero_mul, sub_zero] using E.garding t v
  let S := coerciveForm_solve (E.form t) E.α E.α_pos hco
  refine ⟨S F, ?_, ?_, ?_⟩
  · intro w
    rw [← kernelEnergyForm_apply hd hs hs1 D hD hb hK hlambda hΛ t (S F) w]
    exact coerciveForm_solve_spec (E.form t) E.α E.α_pos hco F w
  · intro v hv
    apply coerciveForm_solve_unique (E.form t) E.α E.α_pos hco F
    intro w
    exact (kernelEnergyForm_apply hd hs hs1 D hD hb hK hlambda hΛ t v w).trans (hv w)
  · exact coerciveForm_solve_bound (E.form t) E.α E.α_pos hco F

-- Elaborating the concrete fractional-energy expression needs additional heartbeats.
/-- A genuinely nonzero exterior datum gives a concrete weak elliptic solution,
and its exterior values survive the zero-exterior correction. -/
theorem boundedOpen_elliptic_nonzero_exterior {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D)
    (hg : ¬ g =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] (0 : Space d → ℝ))
    (v : HsZero d s D) :
    energyForm K t (elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g)
      (Hs.toL2 s (v : Hs d s)) = F v ∧
    elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g
      =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] g ∧
    ¬ elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g
      =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] (0 : Space d → ℝ) := by
  have hext := elliptic_exterior_solution_exterior_ae hd hs hs1 D hD hb hK hlambda hΛ t F g
  refine ⟨elliptic_exterior_solution_equation hd hs hs1 D hD hb hK hlambda hΛ t F g v,
    hext, ?_⟩
  intro hz
  exact hg (hext.symm.trans hz)

/-- Solve with nonzero exterior data and compare two admissible lifts of the
same data through affine uniqueness. -/
theorem boundedOpen_elliptic_two_lifts {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g₁ g₂ : InteractionLift d s D)
    (hg : ¬ g₁ =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] (0 : Space d → ℝ))
    (hext : g₁ =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] g₂)
    (v : HsZero d s D) :
    ∃ u : Space d → ℝ,
      energyForm K t u (Hs.toL2 s (v : Hs d s)) = F v ∧
      u =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] g₁ ∧
      ¬ u =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] (0 : Space d → ℝ) ∧
      u =ᵐ[volume] elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ t F g₂ := by
  obtain ⟨u, huExt, huEq, huUnique⟩ :=
    elliptic_exterior_exists_unique hd hs hs1 D hD hb hK hlambda hΛ t F g₁
  refine ⟨u, huEq v, huExt, ?_, ?_⟩
  · intro hz
    exact hg (huExt.symm.trans hz)
  · have h := huUnique g₂ hext
      (elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g₂)
      (by intro z
          exact elliptic_exterior_solution_equation hd hs hs1 D hD hb hK hlambda hΛ t F g₂ z)
    exact h

/-- An actual kernel Euler step starts from arbitrary domain L² data and obeys the
resolvent equation and its discrete energy inequality. -/
theorem boundedOpen_kernel_euler_step {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t τ : ℝ) (hτ : 0 < τ)
    (F : (HsZero d s D) →L[ℝ] ℝ)
    (h : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    let T := energyTriple hd s hs hs1 D hD
    let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
    let u := eulerStep T (E.form t) E.α τ E.α_pos hτ
      (by intro v; have hg := E.garding t v; have hw : E.ω = 0 := rfl;
          simpa only [hw, zero_mul, sub_zero] using hg) F h
    (∀ v : HsZero d s D,
      τ⁻¹ * ⟪HsZero.toL2Domain s D u, HsZero.toL2Domain s D v⟫_ℝ +
        energyForm K t (Hs.toL2 s (u : Hs d s)) (Hs.toL2 s (v : Hs d s)) =
        F v + τ⁻¹ * ⟪h, HsZero.toL2Domain s D v⟫_ℝ) ∧
    ‖HsZero.toL2Domain s D u‖ ^ 2 +
      ‖HsZero.toL2Domain s D u - h‖ ^ 2 + 2 * τ * E.α * ‖u‖ ^ 2 ≤
      ‖h‖ ^ 2 + 2 * τ * F u := by
  let T := energyTriple hd s hs hs1 D hD
  let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
  have ha : ∀ v : HsZero d s D, E.α * ‖v‖ ^ 2 ≤ E.form t v v := by
    intro v
    have hg := E.garding t v
    have hw : E.ω = 0 := rfl
    simpa only [hw, zero_mul, sub_zero] using hg
  let u := eulerStep T (E.form t) E.α τ E.α_pos hτ ha F h
  change (∀ v : HsZero d s D,
      τ⁻¹ * ⟪HsZero.toL2Domain s D u, HsZero.toL2Domain s D v⟫_ℝ +
        energyForm K t (Hs.toL2 s (u : Hs d s)) (Hs.toL2 s (v : Hs d s)) =
        F v + τ⁻¹ * ⟪h, HsZero.toL2Domain s D v⟫_ℝ) ∧
    ‖HsZero.toL2Domain s D u‖ ^ 2 +
      ‖HsZero.toL2Domain s D u - h‖ ^ 2 + 2 * τ * E.α * ‖u‖ ^ 2 ≤
      ‖h‖ ^ 2 + 2 * τ * F u
  constructor
  · intro v
    have hstep := eulerStep_spec T (E.form t) E.α τ E.α_pos hτ ha F h v
    have hk : E.form t u v =
        energyForm K t (Hs.toL2 s (u : Hs d s))
          (Hs.toL2 s (v : Hs d s)) :=
      kernelEnergyForm_apply hd hs hs1 D hD hb hK hlambda hΛ t u v
    change τ⁻¹ * ⟪HsZero.toL2Domain s D u, HsZero.toL2Domain s D v⟫_ℝ +
      E.form t u v = F v + τ⁻¹ * ⟪h, HsZero.toL2Domain s D v⟫_ℝ at hstep
    rw [hk] at hstep
    exact hstep
  · have hs := eulerStep_energy T (E.form t) E.α τ E.α_pos hτ ha F h
    simpa only [T, energyTriple_inclusion_apply] using hs

/-- The concrete kernel resolvent has a summable energy recurrence and stability
for two arbitrary L² initial data and two full continuous-dual sources. -/
theorem boundedOpen_kernel_euler_stability {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t τ : ℝ) (hτ : 0 < τ)
    (F G : (HsZero d s D) →L[ℝ] ℝ)
    (h k : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    let T := energyTriple hd s hs hs1 D hD
    let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
    let step := eulerStep T (E.form t) E.α τ E.α_pos hτ
      (by intro v; have hg := E.garding t v; have hw : E.ω = 0 := rfl;
          simpa only [hw, zero_mul, sub_zero] using hg)
    let u := step F h
    let δ := u - step G k
    (‖HsZero.toL2Domain s D u‖ ^ 2 +
      ‖HsZero.toL2Domain s D u - h‖ ^ 2 + τ * E.α * ‖u‖ ^ 2 ≤
      ‖h‖ ^ 2 + τ * E.α⁻¹ * ‖F‖ ^ 2) ∧
    (‖HsZero.toL2Domain s D δ‖ ^ 2 +
      ‖HsZero.toL2Domain s D δ - (h - k)‖ ^ 2 + τ * E.α * ‖δ‖ ^ 2 ≤
      ‖h - k‖ ^ 2 + τ * E.α⁻¹ * ‖F - G‖ ^ 2) := by
  let T := energyTriple hd s hs hs1 D hD
  let E := kernelEnergyForm hd hs hs1 D hD hb hK hlambda hΛ
  have ha : ∀ v : HsZero d s D, E.α * ‖v‖ ^ 2 ≤ E.form t v v := by
    intro v
    have hg := E.garding t v
    have hw : E.ω = 0 := rfl
    simpa only [hw, zero_mul, sub_zero] using hg
  constructor
  · exact eulerStep_energy_bound T (E.form t) E.α τ E.α_pos hτ ha F h
  · exact eulerStep_difference_energy_bound T (E.form t) E.α τ E.α_pos hτ ha F G h k

end EllipticData

end MathLeanDirichletHeatKernelBounds.Internal.Variational
