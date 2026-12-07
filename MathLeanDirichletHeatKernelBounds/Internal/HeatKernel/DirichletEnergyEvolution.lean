/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! The public Dirichlet equation for the canonical homogeneous L² evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set
open Variational
open scoped ENNReal Topology ContDiff

private theorem parabolicSolve_evolution_eq_trace
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b) (h₀ : H) (t : ℝ) (ht : t ∈ Icc a b) :
    (parabolicSolve T A a b hab 0 h₀).2.2 t = evolution T A a t ht.1 h₀ := by
  have hp := parabolicSolve_spec T A a b hab 0 h₀
  by_cases hat : a < t
  · have h := (evolution_restart hp a t le_rfl hat ht.2).2.2
    simp only [parabolicTimeRestrict_zero, hp.2.2.2.2] at h
    simpa only [evolution, dite_eq_left hat] using h (show t ∈ Icc a t from ⟨hat.le, le_rfl⟩)
  · have heq : t = a := le_antisymm (le_of_not_gt hat) ht.1
    subst t
    rw [evolution_self]
    exact hp.2.2.2.2

/-- The canonical homogeneous solve as an open energy path with its exact
closed-interval evolution trace. -/
theorem parabolicSolve_open_homogeneous_path
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b) (h₀ : H) :
    ∃ (p : energyTimeSubmodule T a b) (h : ℝ → H),
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
        p.val.2 t v + A.form t (p.val.1 t) v =
          (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) t v) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (p.val.1 t)) ∧ h a = h₀ ∧
      ∀ t, ∀ ht : t ∈ Icc a b, h t = evolution T A a t ht.1 h₀ := by
  have hPath :
      ∃ (w : Lp (V) 2 (timeAverageMeasure a b))
        (r : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
        (h : ℝ → H),
      (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
        ∀ v : V, -(∫ t, deriv η t * T.pivot (T.inclusion (w t)) v
          ∂timeAverageMeasure a b) = ∫ t, η t * r t v ∂timeAverageMeasure a b) ∧
      (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V,
        r t v + A.form t (w t) v = (0 : Lp (V →L[ℝ] ℝ) 2
          (timeAverageMeasure a b)) t v) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (w t)) ∧ h a = h₀ ∧
      ∀ t, ∀ ht : t ∈ Icc a b, h t = evolution T A a t ht.1 h₀ := by
    let p := parabolicSolve T A a b hab 0 h₀
    have hp := parabolicSolve_spec T A a b hab 0 h₀
    exact ⟨p.1, p.2.1, p.2.2, hp.1, hp.equation_ae, hp.2.2.1,
      hp.2.2.2.1, hp.2.2.2.2, parabolicSolve_evolution_eq_trace T A hab h₀⟩
  rw [timeAverageMeasure_eq_open a b] at hPath
  obtain ⟨w, r, h, hDerivative, hEquation, hCont, hInclusion, hInit, hEvolution⟩ := hPath
  exact ⟨⟨(w, r), hDerivative⟩, h, hEquation, hCont, hInclusion, hInit, hEvolution⟩

/-- The canonical zero-exterior evolution has one public weak representative
whose sections agree with the energy trace at every time. Its homogeneous
L² contraction is uniform over the entire closed evolution interval. -/
theorem dirichlet_energy_evolution_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (g : Space d → ℝ) (hg : MemLp g 2 (volume.restrict Ω)) :
    letI : NormedAddCommGroup (HsZero d s Ω) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s Ω) := inferInstance
    let T := energyTriple hd s hs hs₁ Ω hΩ
    let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict Ω)),
      IsWeakSolution s K (Ioo a b) Ω u 0 ∧
      (∀ t x, x ∉ Ω → u (t, x) = 0) ∧
      ContinuousOn h (Icc a b) ∧ h a = hg.toLp g ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict Ω),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ t, ∀ ht : t ∈ Icc a b, h t = evolution T A a t ht.1 (hg.toLp g)) ∧
      (∀ t ∈ Icc a b, ‖h t‖ ≤ ‖hg.toLp g‖) ∧
      ∀ E : Set (Space d), E ⊆ Ω →
        Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E))
          (𝓝[>] a) (𝓝 0) := by
  intro T A
  have hT : T.inclusion = HsZero.toL2DomainCLM s Ω := rfl
  have hForm (t : ℝ) (v w : HsZero d s Ω) :
      A.form t v w = energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
    kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded hK hlower hupper t v w
  have hNonneg (t : ℝ) (v : HsZero d s Ω) : 0 ≤ A.form t v v := by
    rw [hForm]
    unfold energyForm
    refine mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => ?_)
    rw [← sq]
    exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  let h₀ := hg.toLp g
  obtain ⟨p, h, hEquation, hCont, hInclusion, hInit, hEvolution⟩ :=
    parabolicSolve_open_homogeneous_path T A hab h₀
  let F : Lp (HsZero d s Ω →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) := 0
  have hSource : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s Ω,
      F t v = ∫ x in Ω, (0 : SpaceTime d → ℝ) (t, x) * (T.inclusion v) x := by
    filter_upwards [Lp.coeFn_zero (E := HsZero d s Ω →L[ℝ] ℝ)
      (p := 2) (μ := volume.restrict (Ioo a b))] with t ht v
    simp only [F, ht, _root_.zero_apply, Pi.zero_apply, zero_mul, integral_zero]
  have hEquation' : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s Ω,
      p.val.2 t v + energyForm K t (Hs.toL2 s (p.val.1 t : Hs d s))
        (Hs.toL2 s (v : Hs d s)) = F t v := by
    filter_upwards [hEquation] with t ht v
    exact (congrArg (fun x : ℝ => p.val.2 t v + x) (hForm t (p.val.1 t) v).symm).trans (ht v)
  have hPower : 0 ≤ (d : ℝ) + 2 * s := add_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two hs.le)
  have hZeroLp : MemLp (0 : SpaceTime d → ℝ) 2 (volume.restrict (Ioo a b ×ˢ Ω)) := MemLp.zero
  obtain ⟨u, hu, hZero, hSections⟩ :=
    energySolution_isWeakSolution (Λ := upper) hPower hab Ω hΩ hBounded
      T hT K (hlower.le.trans hupper) hK.1 (fun t x y hxy => (hK.2.2 t x y hxy).2)
      p F 0 hZeroLp hSource hEquation' h hCont hInclusion
  refine ⟨u, h, hu, hZero, hCont, hInit, hSections, hEvolution, ?_, ?_⟩
  · intro t ht
    have hContract := evolution_contraction T A hNonneg a t ht.1 h₀ 0
    rw [evolution_zero, sub_zero, sub_zero, ← hEvolution t ht] at hContract
    exact hContract
  · exact energyRepresentative_shiftedInitialTrace Ω hab u h hCont hSections g hg hInit.symm

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
