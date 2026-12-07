/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.WholeSpacePositivity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.AdjointL1Contraction
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionAdjoint
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling

/-! Whole-space positivity and L¹ contraction for the full and short-jump
homogeneous evolutions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Variational
open MathLeanDirichletHeatKernelBounds.Internal
open scoped InnerProductSpace

/-- The canonical evolution of a form given by a nonnegative whole-space
kernel preserves nonnegative L² data, including at coincident times. -/
theorem wholeSpace_evolution_nonnegative
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a ≤ b)
    (A : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs0 hs1))
    (K : Kernel d)
    (hA : ∀ t v w,
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : 0 ≤ᵐ[volume] (f : Space d → ℝ)) :
    0 ≤ᵐ[volume]
      (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1)
        A a b hab f : Space d → ℝ) := by
  by_cases hlt : a < b
  · let sol := parabolicSolve (wholeSpaceEnergyTriple hd s hs0 hs1) A a b hlt 0 f
    have hsolve : IsParabolicSolution (wholeSpaceEnergyTriple hd s hs0 hs1)
        A a b 0 f sol.1 sol.2.1 sol.2.2 := by
      exact parabolicSolve_spec (wholeSpaceEnergyTriple hd s hs0 hs1) A a b hlt 0 f
    have hpos := wholeSpace_kernel_solution_nonnegative hd hs0 hs1 hlt A K hA hsolve hf
    have hend : evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s
      hs0 hs1) A a b hab f =
        sol.2.2 b := by
      simp [evolution, sol, hlt]
    simpa only [hend] using hpos b ⟨hab, le_rfl⟩
  · have hba : b = a := le_antisymm (le_of_not_gt hlt) hab
    subst b
    have heq : evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s
      hs0 hs1) A a a hab f = f := by
      simp
    simpa only [heq] using hf

private theorem wholeSpace_evolution_le_const
    {d : ℕ} (hd : 0 < d) {s a b k : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a ≤ b) (hk : 0 ≤ k)
    (A : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs0 hs1))
    (K : Kernel d)
    (hA : ∀ t v w,
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : (f : Space d → ℝ) ≤ᵐ[volume] fun _ => k) :
    (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1) A
      a b hab f :
      Space d → ℝ) ≤ᵐ[volume] fun _ => k := by
  by_cases hlt : a < b
  · let sol := parabolicSolve (wholeSpaceEnergyTriple hd s hs0 hs1) A a b hlt 0 f
    have hsolve : IsParabolicSolution (wholeSpaceEnergyTriple hd s hs0 hs1)
        A a b 0 f sol.1 sol.2.1 sol.2.2 := by
      exact parabolicSolve_spec (wholeSpaceEnergyTriple hd s hs0 hs1) A a b hlt 0 f
    have hmax := wholeSpace_kernel_solution_le_const hd hs0 hs1 hlt hk A K hA hsolve hf
    have hend : evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s
      hs0 hs1) A a b hab f =
        sol.2.2 b := by
      simp [evolution, sol, hlt]
    simpa only [hend] using hmax b ⟨hab, le_rfl⟩
  · have hba : b = a := le_antisymm (le_of_not_gt hlt) hab
    subst b
    have heq : evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s
      hs0 hs1) A a a hab f = f := by
      simp
    simpa only [heq] using hf

@[simp] private theorem wholeSpaceEvolutionCLM_apply
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (hA : ∀ t v, 0 ≤ A.form t v v)
    (a b : ℝ) (hab : a ≤ b) (f : H) :
    homogeneous_evolution_operator T A hA a b hab f = evolution T A a b hab f := rfl

private theorem energyForm_self_nonneg {d : ℕ} (K : Kernel d) (t : ℝ)
    (f : Space d → ℝ) : 0 ≤ energyForm K t f f := by
  unfold energyForm
  refine mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => ?_)
  rw [← sq]
  exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

/-- Any whole-space pair of kernel forms related by time reflection gives an
L¹ contraction. Positivity and the adjoint upper bound are obtained from the
actual closed traces of `parabolicSolve`; no ellipticity of the second form
beyond its displayed kernel representation is needed. -/
theorem wholeSpace_evolution_l1_contraction_of_reflected_forms
    {d : ℕ} (hd : 0 < d) {s a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a ≤ b)
    (A B : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs0 hs1))
    (K L : Kernel d)
    (hA : ∀ t v w,
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    (hB : ∀ t v w,
      B.form t v w = energyForm L t (Hs.toL2 s v) (Hs.toL2 s w))
    (hForm : ∀ t v w, B.form (a + b - t) v w = A.form t w v)
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : Integrable (f : Space d → ℝ) volume)
    (hfpos : 0 ≤ᵐ[volume] (f : Space d → ℝ)) :
    0 ≤ᵐ[volume]
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0
          hs1) A a b hab f : Space d → ℝ) ∧
      Integrable
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0
          hs1) A a b hab f : Space d → ℝ)
        volume ∧
      (∫ x : Space d,
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0
          hs1) A a b hab f) x
          ∂(volume : Measure (Space d))) ≤
        ∫ x : Space d, f x ∂(volume : Measure (Space d)) := by
  by_cases hlt : a < b
  · let T := wholeSpaceEnergyTriple hd s hs0 hs1
    have hA_nonneg (t : ℝ) (v : Hs d s) : 0 ≤ A.form t v v := by
      exact (energyForm_self_nonneg K t (Hs.toL2 s v)).trans_eq (hA t v v).symm
    have hB_nonneg (t : ℝ) (v : Hs d s) : 0 ≤ B.form t v v := by
      exact (energyForm_self_nonneg L t (Hs.toL2 s v)).trans_eq (hB t v v).symm
    let P := homogeneous_evolution_operator T A hA_nonneg a b hab
    let Q := homogeneous_evolution_operator T B hB_nonneg a b hab
    have hAdj : ∀ u v : Lp ℝ 2 (volume : Measure (Space d)),
        ⟪P u, v⟫_ℝ = ⟪u, Q v⟫_ℝ := by
      intro u v
      simpa only [P, Q, wholeSpaceEvolutionCLM_apply] using
        homogeneous_evolution_reflected_adjoint T A B hlt hForm u v
    have hPpos : ∀ u : Lp ℝ 2 (volume : Measure (Space d)),
        (∀ᵐ x ∂volume, 0 ≤ u x) → ∀ᵐ x ∂volume, 0 ≤ (P u) x := by
      intro u hu
      filter_upwards [wholeSpace_evolution_nonnegative hd hs0 hs1 hab A K hA u hu] with x hx
      change 0 ≤ (evolution T A a b hab u) x at hx
      simpa only [P, wholeSpaceEvolutionCLM_apply] using hx
    have hQone : ∀ v : Lp ℝ 2 (volume : Measure (Space d)),
        (∀ᵐ x ∂volume, v x ≤ 1) → ∀ᵐ x ∂volume, (Q v) x ≤ 1 := by
      intro v hv
      filter_upwards [wholeSpace_evolution_le_const hd hs0 hs1 hab (by norm_num) B L hB v hv]
        with x hx
      change (evolution T B a b hab v) x ≤ 1 at hx
      simpa only [Q, wholeSpaceEvolutionCLM_apply] using hx
    have hmass := l1_contraction_of_adjoint_le_one
      (μ := (volume : Measure (Space d))) P Q hAdj hPpos hQone f hf hfpos
    refine ⟨?_, ?_, ?_⟩
    · exact wholeSpace_evolution_nonnegative hd hs0 hs1 hab A K hA f hfpos
    · simpa only [P, wholeSpaceEvolutionCLM_apply] using hmass.1
    · simpa only [P, wholeSpaceEvolutionCLM_apply] using hmass.2
  · have hba : b = a := le_antisymm (le_of_not_gt hlt) hab
    subst b
    have heq : evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s
      hs0 hs1) A a a hab f = f := by
      simp
    rw [heq]
    exact ⟨hfpos, hf, le_rfl⟩

/-- The literal short-jump form of the reflected kernel is the time
transpose of the forward form. -/
theorem jumpTruncatedForm_reverse_transpose
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b ρ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (hρ : 0 < ρ)
    (t : ℝ) (v w : Hs d s) :
    (jumpTruncatedForm hd hs0 hs1 (IsEllipticKernel.reverse hK a b) hlambda hLambda hρ).form
      (a + b - t) v w =
    (jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ).form t w v := by
  have hReverseTrunc : ∀ t,
      jumpTruncatedKernel (reverseKernel a b K) ρ (a + b - t) =
        jumpTruncatedKernel K ρ t := by
    intro t
    funext x y
    simp only [jumpTruncatedKernel, reverseKernel]
    rw [show a + b - (a + b - t) = t by ring]
  rw [jumpTruncatedForm_apply hd hs0 hs1 (IsEllipticKernel.reverse hK a b) hlambda hLambda hρ,
    jumpTruncatedForm_apply hd hs0 hs1 hK hlambda hLambda hρ]
  calc
    energyForm (jumpTruncatedKernel (reverseKernel a b K) ρ) (a + b - t)
        (Hs.toL2 s v) (Hs.toL2 s w) =
      energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s v) (Hs.toL2 s w) := by
        unfold energyForm
        rw [hReverseTrunc t]
    _ = _ := energyForm_symm _ _ _ _

/-- Exact endpoint adjoint identity for the actual short-jump evolution. -/
theorem wholeSpace_jumpTruncated_evolution_reflected_adjoint
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b ρ : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (hρ : 0 < ρ)
    (hab : a < b) (f g : Lp ℝ 2 (volume : Measure (Space d))) :
    let T := wholeSpaceEnergyTriple hd s hs0 hs1
    let A := jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ
    let B := jumpTruncatedForm hd hs0 hs1 (IsEllipticKernel.reverse hK a b) hlambda hLambda hρ
    ⟪evolution T A a b hab.le f, g⟫_ℝ = ⟪f, evolution T B a b hab.le g⟫_ℝ := by
  intro T A B
  exact homogeneous_evolution_reflected_adjoint T A B hab
    (fun t v w => jumpTruncatedForm_reverse_transpose hd hs0 hs1 hK hlambda hLambda hρ t v w)
    f g

/-- The actual whole-space short-jump evolution preserves positivity and is
L¹-contracting for every nonnegative L¹ ∩ L² datum. The reflected form is
the short-jump form of the time-reversed literal kernel. -/
theorem wholeSpace_jumpTruncated_evolution_l1_contraction
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {ρ : ℝ} (hρ : 0 < ρ) (hab : a ≤ b)
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : Integrable (f : Space d → ℝ) volume)
    (hfpos : 0 ≤ᵐ[volume] (f : Space d → ℝ)) :
    0 ≤ᵐ[volume]
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1)
          (jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ) a b hab f : Space d → ℝ) ∧
      Integrable
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1)
          (jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ) a b hab f : Space d → ℝ)
        volume ∧
      (∫ x : Space d,
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1)
          (jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ) a b hab f) x
          ∂(volume : Measure (Space d))) ≤
        ∫ x : Space d, f x ∂(volume : Measure (Space d)) := by
  let A := jumpTruncatedForm hd hs0 hs1 hK hlambda hLambda hρ
  let hKr := IsEllipticKernel.reverse hK a b
  let B := jumpTruncatedForm hd hs0 hs1 hKr hlambda hLambda hρ
  have hA : ∀ t v w,
      A.form t v w = energyForm (jumpTruncatedKernel K ρ) t
        (Hs.toL2 s v) (Hs.toL2 s w) := by
    intro t v w
    exact jumpTruncatedForm_apply hd hs0 hs1 hK hlambda hLambda hρ t v w
  have hB : ∀ t v w,
      B.form t v w = energyForm (jumpTruncatedKernel (reverseKernel a b K) ρ) t
        (Hs.toL2 s v) (Hs.toL2 s w) := by
    intro t v w
    exact jumpTruncatedForm_apply hd hs0 hs1 hKr hlambda hLambda hρ t v w
  have hForm : ∀ t v w, B.form (a + b - t) v w = A.form t w v :=
    jumpTruncatedForm_reverse_transpose hd hs0 hs1 hK hlambda hLambda hρ
  exact wholeSpace_evolution_l1_contraction_of_reflected_forms hd hs0 hs1 hab
    A B (jumpTruncatedKernel K ρ) (jumpTruncatedKernel (reverseKernel a b K) ρ)
    hA hB hForm f hf hfpos

/-- The full whole-space evolution also preserves positivity and is
L¹-contracting on nonnegative L¹ ∩ L² data. -/
theorem wholeSpace_full_evolution_l1_contraction
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (hab : a ≤ b)
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : Integrable (f : Space d → ℝ) volume)
    (hfpos : 0 ≤ᵐ[volume] (f : Space d → ℝ)) :
    0 ≤ᵐ[volume]
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1)
          (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) a b hab f : Space d → ℝ) ∧
      Integrable
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1)
          (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) a b hab f : Space d → ℝ)
        volume ∧
      (∫ x : Space d,
        (evolution (H := Lp ℝ 2 (volume : Measure (Space d))) (wholeSpaceEnergyTriple hd s hs0 hs1)
          (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) a b hab f) x
          ∂(volume : Measure (Space d))) ≤
        ∫ x : Space d, f x ∂(volume : Measure (Space d)) := by
  let A := wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda
  let hKr := IsEllipticKernel.reverse hK a b
  let B := wholeSpaceKernelForm hd hs0 hs1 hKr hlambda hLambda
  have hA : ∀ t v w,
      A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w) := by
    intro t v w
    change hsKernelBilin hd hK hlambda hLambda t v w = _
    exact hsKernelBilin_apply hd hK hlambda hLambda t v w
  have hB : ∀ t v w,
      B.form t v w = energyForm (reverseKernel a b K) t
        (Hs.toL2 s v) (Hs.toL2 s w) := by
    intro t v w
    change hsKernelBilin hd hKr hlambda hLambda t v w = _
    exact hsKernelBilin_apply hd hKr hlambda hLambda t v w
  have hReverse : ∀ t, reverseKernel a b K (a + b - t) = K t := by
    intro t
    funext x y
    change K (a + b - (a + b - t)) x y = K t x y
    rw [show a + b - (a + b - t) = t by ring]
  have hForm : ∀ t v w, B.form (a + b - t) v w = A.form t w v := by
    intro t v w
    calc
      B.form (a + b - t) v w =
          energyForm (reverseKernel a b K) (a + b - t)
            (Hs.toL2 s v) (Hs.toL2 s w) := hB (a + b - t) v w
      _ = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w) := by unfold energyForm; rw [hReverse t]
      _ = energyForm K t (Hs.toL2 s w) (Hs.toL2 s v) := energyForm_symm K t _ _
      _ = A.form t w v := (hA t w v).symm
  exact wholeSpace_evolution_l1_contraction_of_reflected_forms hd hs0 hs1 hab
    A B K (reverseKernel a b K) hA hB hForm f hf hfpos

/-- The full whole-space evolution preserves the upper bound one.  The
comparison is the public whole-space Markov theorem applied to the actual
canonical path returned by `parabolicSolve`. -/
theorem wholeSpace_full_evolution_le_one
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) (hab : a ≤ b)
    (f : Lp ℝ 2 (volume : Measure (Space d)))
    (hf : (f : Space d → ℝ) ≤ᵐ[volume] fun _ => 1) :
    (evolution (H := Lp ℝ 2 (volume : Measure (Space d)))
      (wholeSpaceEnergyTriple hd s hs0 hs1)
      (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) a b hab f :
        Space d → ℝ) ≤ᵐ[volume] fun _ => 1 := by
  exact wholeSpace_evolution_le_const hd hs0 hs1 hab zero_le_one
    (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hLambda) K
    (fun t v w => hsKernelBilin_apply hd hK hlambda hLambda t v w) f hf

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
