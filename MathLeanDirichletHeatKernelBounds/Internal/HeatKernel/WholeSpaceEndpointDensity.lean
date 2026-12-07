/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.GlobalEvolutionEvaluations
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.GlobalRieszDensity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceEvolutionAdjoint
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator

/-! The whole-space density of the canonical time-dependent energy evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped InnerProductSpace

/-- Evaluating both half-interval evolutions gives a continuous spatial density of
the actual full-space evolution. Both sections lie in L². Every row represents
all signed L² data and provides a continuous version of the evolved load. -/
theorem wholeSpace_endpoint_density_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) {a b : ℝ} (hab : a < b) :
    let H := WholeSpaceL2 d
    let T := wholeSpaceEnergyTriple hd s hs hs₁
    let A := wholeSpaceKernelForm hd hs hs₁ hK hlower hupper
    ∃ p : Space d × Space d → ℝ, Continuous p ∧
      (∀ x, MemLp (fun y => p (x, y)) 2 volume) ∧
      (∀ y, MemLp (fun x => p (x, y)) 2 volume) ∧
      (∀ (x : Space d) (f : H), Integrable (fun y => p (x, y) * f y) volume) ∧
      ∀ f : H, Continuous (fun x => ∫ y, p (x, y) * f y) ∧
        ∀ᵐ x ∂volume, evolution T A a b hab.le f x = ∫ y, p (x, y) * f y := by
  intro H T A
  let m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  have ht₁ : m ∈ Ioc a m := ⟨ham, le_rfl⟩
  have ht₂ : b ∈ Ioc m b := ⟨hmb, le_rfl⟩
  let Kᵣ := reverseKernel a m K
  have hKᵣ : IsEllipticKernel s lower upper Kᵣ := IsEllipticKernel.reverse hK a m
  let Aᵣ := wholeSpaceKernelForm hd hs hs₁ hKᵣ hlower hupper
  have hn {J : Kernel d} (hJ : IsEllipticKernel s lower upper J)
      (t : ℝ) (v : Hs d s) :
      0 ≤ (wholeSpaceKernelForm hd hs hs₁ hJ hlower hupper).form t v v := by
    change 0 ≤ hsEnergyForm J t v v
    exact (mul_nonneg (div_nonneg hlower.le zero_le_two) ENNReal.toReal_nonneg).trans
      (hsEnergyForm_lower_bound hd hJ hlower hupper t v)
  let E := homogeneous_evolution_operator T A (hn hK) a m ham.le
  let B := homogeneous_evolution_operator T Aᵣ (hn hKᵣ) a m ham.le
  let R := homogeneous_evolution_operator T A (hn hK) m b hmb.le
  obtain ⟨_, _, he⟩ := wholeSpace_evolution_evaluations_exist hd hs hs₁ hlower hupper
  obtain ⟨e₂, hc₂, hrep₂, _⟩ := he m b hmb K hK
  obtain ⟨e₁, hc₁, hrep₁, _⟩ := he a m ham Kᵣ hKᵣ
  let F := wholeSpaceEvaluationSlice e₂ b ht₂
  let D := wholeSpaceEvaluationSlice e₁ m ht₁
  have hF : Continuous F := continuous_wholeSpaceEvaluationSlice _ hc₂ _ _
  have hD : Continuous D := continuous_wholeSpaceEvaluationSlice _ hc₁ _ _
  have hAdj (g f : H) : ⟪g, E f⟫_ℝ = ⟪B g, f⟫_ℝ := by
    calc
      _ = ⟪E f, g⟫_ℝ := real_inner_comm _ _
      _ = ⟪f, B g⟫_ℝ := wholeSpace_evolution_reflected_adjoint hd hs hs₁ hK hlower hupper ham f g
      _ = _ := real_inner_comm _ _
  obtain ⟨p, hp, _, _, _, hcols, hrows, hop⟩ :=
    wholeSpace_midpoint_riesz_density_exists E B R hAdj F D hF hD
      (hrep₂ b ht₂) (hrep₁ m ht₁)
  refine ⟨p, hp, fun x => (hrows x).1, ?_, fun x f => ((hrows x).2 f).1, ?_⟩
  · intro y
    obtain ⟨v, _, hv⟩ := hcols y
    have heq : (fun x => p (x, y)) =ᵐ[volume] (R v : Space d → ℝ) := hv
    exact MemLp.ae_eq heq.symm (Lp.memLp (R v))
  · intro f
    have hInt : (fun x => ∫ y, p (x, y) * f y) = fun x => F x (E f) :=
      funext fun x => ((hrows x).2 f).2.symm
    refine ⟨hInt ▸ (hF.clm_apply continuous_const), ?_⟩
    have hcomp : R (E f) = evolution T A a b hab.le f :=
      evolution_compose T A a m b ham.le hmb.le f
    simpa only [hcomp] using hop f

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
