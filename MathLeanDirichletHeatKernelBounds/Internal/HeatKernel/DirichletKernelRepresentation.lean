/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicUniqueness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The public kernel representation from the measurable point-evaluation density. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open Variational
open scoped ENNReal Topology

/-- A common positive point-evaluation density for the actual homogeneous
Dirichlet representatives yields the public kernel predicate. The all-time
section trace and the checked public uniqueness theorem apply to every
L² datum and every competing weak solution. -/
theorem dirichlet_kernel_representation_and_density_eq_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := Ioo (0 : ℝ) 1 ×ˢ Ω
    ∀ (U : H → SpaceTime d → ℝ) (k : Q → Space d → ℝ),
      (∀ g, IsWeakSolution s K (Ioo (0 : ℝ) 1) Ω (U g) 0) →
      (∀ g (z : SpaceTime d), z ∉ Q → U g z = 0) →
      (∀ g, HasInitialTrace Ω (U g) g) →
      Measurable (Function.uncurry k) → (∀ z x, 0 ≤ k z x) →
      (∀ (z : Q) (g : H), Integrable (fun x => k z x * g x) μ ∧
        U g z = ∫ x, k z x * g x ∂μ) →
      ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
        ∀ (z : Q) (y : Space d), y ∈ Ω → p z.val.1 z.val.2 y = k z y := by
  intro μ H Q U k hWeak hZero hInit hkMeas hkPos hkRep
  classical
  let p (t : ℝ) (x y : Space d) :=
    if h : (t, x) ∈ Q ∧ y ∈ Ω then k ⟨(t, x), h.1⟩ y else 0
  let S : Set (ℝ × Space d × Space d) := {z | (z.1, z.2.1) ∈ Q ∧ z.2.2 ∈ Ω}
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod hΩ.measurableSet
  have hS : MeasurableSet S := (hQ.preimage (measurable_fst.prodMk measurable_snd.fst)).inter
    (hΩ.measurableSet.preimage measurable_snd.snd)
  let F (z : S) : Q × Space d := (⟨(z.val.1, z.val.2.1), z.property.1⟩, z.val.2.2)
  have hF : Measurable F := by
    have ht := measurable_fst.comp (measurable_subtypeVal : Measurable (Subtype.val : S → _))
    have hx := measurable_snd.fst.comp (measurable_subtypeVal : Measurable (Subtype.val : S → _))
    have hy := measurable_snd.snd.comp (measurable_subtypeVal : Measurable (Subtype.val : S → _))
    exact ((ht.prodMk hx).subtype_mk (h := fun z : S => z.property.1)).prodMk hy
  have hpMeas : Measurable (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2) :=
    Measurable.dite (hkMeas.comp hF) measurable_const hS
  have hpPos (t : ℝ) (x y : Space d) : 0 ≤ p t x y := by
    by_cases h : (t, x) ∈ Q ∧ y ∈ Ω
    · simpa only [p, dite_eq_left h] using hkPos ⟨(t, x), h.1⟩ y
    · simp only [p, dite_eq_right h, le_rfl]
  have hpZero (t : ℝ) (x y : Space d) (h : x ∉ Ω ∨ y ∉ Ω) : p t x y = 0 := by
    have hNot : ¬ ((t, x) ∈ Q ∧ y ∈ Ω) :=
      fun hin => h.elim (fun hx => hx hin.1.2) (fun hy => hy hin.2)
    simp only [p, dite_eq_right hNot]
  have hpEq (z : Q) (y : Space d) (hy : y ∈ Ω) : p z.val.1 z.val.2 y = k z y := by
    simp only [p, dite_eq_left (show (z.val.1, z.val.2) ∈ Q ∧ y ∈ Ω from ⟨z.property, hy⟩)]
  refine ⟨p, ⟨hpMeas, fun t _ x y => hpPos t x y, fun t _ x y => hpZero t x y, ?_⟩, hpEq⟩
  intro g hg u
  let f : H := hg.toLp g
  have hRepresent (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space d) :
      Integrable (fun y => p t x y * g y) μ ∧ u (t, x) = U f (t, x) := by
    by_cases hx : x ∈ Ω
    · let z : Q := ⟨(t, x), ⟨ht, hx⟩⟩
      have hAE : (fun y => k z y * f y) =ᵐ[μ] fun y => p t x y * g y := by
        filter_upwards [hg.coeFn_toLp, ae_restrict_mem hΩ.measurableSet] with y hy hyΩ
        change f y = g y at hy
        simp only [p, dite_eq_left (show (t, x) ∈ Q ∧ y ∈ Ω from ⟨z.property, hyΩ⟩), hy, z]
      exact ⟨(hkRep z f).1.congr hAE,
        (integral_congr_ae hAE.symm).trans (hkRep z f).2.symm⟩
    · have hZero' : ∀ y, p t x y = 0 := fun y => hpZero t x y (Or.inl hx)
      have hU := hZero f (t, x) (fun hz => hx hz.2)
      refine ⟨?_, ?_⟩
      · exact (integrable_zero (Space d) ℝ μ).congr (ae_of_all _ fun y => by
          change (0 : ℝ) = p t x y * g y
          rw [hZero' y, zero_mul])
      · simp only [u, hZero', zero_mul, integral_zero, hU]
  have hAE : U f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ)] u := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
      MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Space d))))] with z hz
    exact (hRepresent z.1 hz.1 z.2).2.symm
  have huWeak : IsWeakSolution s K (Ioo (0 : ℝ) 1) Ω u 0 :=
    IsWeakSolution.congr_ae s K _ Ω (U f) u 0 0 (hWeak f) hAE EventuallyEq.rfl
  have huZero : u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ωᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet.compl)] with z hz
    exact (hRepresent z.1 hz.1 z.2).2.trans (hZero f z (fun hz' => hz.2 hz'.2))
  have huInit : HasInitialTrace Ω u g := by
    intro A hA hSub
    refine (hInit f A hA hSub).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one)] with t ht
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hSub hg.coeFn_toLp] with x hx
    change f x = g x at hx
    rw [(hRepresent t ht x).2, hx]
  refine ⟨fun t ht x => (hRepresent t ht x).1, huWeak, huInit, ?_⟩
  intro v hv hvZero hvInit
  exact public_dirichlet_unique hd hs hs₁ zero_lt_one hK hlower hupper hg
    huWeak huZero huInit hv hvZero hvInit

/-- A common positive point-evaluation density for the actual homogeneous
Dirichlet representatives yields the public kernel predicate. The all-time
section trace and the checked public uniqueness theorem apply to every
L² datum and every competing weak solution. -/
theorem dirichlet_kernel_representation_of_evaluation_density
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    let Q := Ioo (0 : ℝ) 1 ×ˢ Ω
    ∀ (U : H → SpaceTime d → ℝ) (k : Q → Space d → ℝ),
      (∀ g, IsWeakSolution s K (Ioo (0 : ℝ) 1) Ω (U g) 0) →
      (∀ g (z : SpaceTime d), z ∉ Q → U g z = 0) →
      (∀ g, HasInitialTrace Ω (U g) g) →
      Measurable (Function.uncurry k) → (∀ z x, 0 ≤ k z x) →
      (∀ (z : Q) (g : H), Integrable (fun x => k z x * g x) μ ∧
        U g z = ∫ x, k z x * g x ∂μ) →
      ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p := by
  intro μ H Q U k hWeak hZero hInit hkMeas hkPos hkRep
  obtain ⟨p, hPublic, _⟩ := dirichlet_kernel_representation_and_density_eq_exists
    hd hs hs₁ Ω hΩ hK hlower hupper U k hWeak hZero hInit hkMeas hkPos hkRep
  exact ⟨p, hPublic⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
