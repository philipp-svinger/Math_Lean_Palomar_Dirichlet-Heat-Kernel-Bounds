/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpacePublicBridge

/-! The canonical whole-space evolution and its full-time physical weak pieces. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped ENNReal Topology InnerProductSpace

private theorem open_homogeneous_path_components
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b) (f : H) :
    ∃ (U : Lp V 2 (volume.restrict (Ioo a b)))
      (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (h : ℝ → H),
      HasEnergyTimeDerivative T (Ioo a b) U G ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : V,
        G t w + A.form t (U t) w = 0) ∧
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (U t)) ∧ h a = f ∧
      ∀ t, ∀ ht : t ∈ Icc a b, h t = evolution T A a t ht.1 f := by
  obtain ⟨p, h, hEq, hCont, hRep, hInit, hEvo⟩ :=
    parabolicSolve_open_homogeneous_path T A hab f
  refine ⟨p.val.1, p.val.2, h, p.property, ?_, hCont, hRep, hInit, hEvo⟩
  filter_upwards [hEq, Lp.coeFn_zero (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))]
    with t ht hz
  intro w
  exact (ht w).trans (congrArg (fun L : V →L[ℝ] ℝ => L w) hz)

private theorem wholeSpace_path_inclusion {d : ℕ} {s a b : ℝ}
    (T : HilbertTriple (Hs d s) (Lp ℝ 2 (volume : Measure (Space d))))
    (hT : T.inclusion = Hs.toL2CLM s)
    (U : Lp (Hs d s) 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 (volume : Measure (Space d)))
    (hRep : h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (U t))) :
    h =ᵐ[volume.restrict (Ioo a b)] (fun t => Hs.toL2 s (U t)) := by
  simpa only [hT, Hs.toL2CLM_apply] using hRep

private theorem wholeSpace_path_derivative {d : ℕ} {s a b : ℝ}
    (T : HilbertTriple (Hs d s) (Lp ℝ 2 (volume : Measure (Space d))))
    (hT : T.inclusion = Hs.toL2CLM s)
    (U : Lp (Hs d s) 2 (volume.restrict (Ioo a b)))
    (G : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hTime : HasEnergyTimeDerivative T (Ioo a b) U G) :
    ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ w : Hs d s,
      -(∫ t in Ioo a b, deriv η t * ⟪Hs.toL2 s (U t), Hs.toL2 s w⟫_ℝ) =
        ∫ t in Ioo a b, η t * G t w := by
  intro η hη hCompact hSupp w
  simpa only [HilbertTriple.pivot_apply, hT, Hs.toL2CLM_apply] using
    hTime η hη hCompact hSupp w

private theorem wholeSpace_path_equation {d : ℕ} {s a b : ℝ}
    (T : HilbertTriple (Hs d s) (Lp ℝ 2 (volume : Measure (Space d))))
    (A : MeasurableEnergyForm T) (K : Kernel d)
    (hForm : ∀ t v w, A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    (U : Lp (Hs d s) 2 (volume.restrict (Ioo a b)))
    (G : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hEq : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : Hs d s,
      G t w + A.form t (U t) w = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ w : Hs d s,
      G t w + energyForm K t (Hs.toL2 s (U t)) (Hs.toL2 s w) = 0 := by
  filter_upwards [hEq] with t ht w
  exact (congrArg (fun y : ℝ => G t w + y) (hForm t (U t) w).symm).trans (ht w)

private theorem energyForm_self_nonneg {d : ℕ} (K : Kernel d) (t : ℝ)
    (v : Space d → ℝ) : 0 ≤ energyForm K t v v := by
  unfold energyForm
  refine mul_nonneg (by norm_num) (integral_nonneg fun _ => integral_nonneg fun _ => ?_)
  rw [← sq]
  exact mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

private theorem homogeneous_trace_norm_le
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (hNonneg : ∀ t v, 0 ≤ A.form t v v) {a b : ℝ} (f : H) (h : ℝ → H)
    (hEvo : ∀ t, ∀ ht : t ∈ Icc a b, h t = evolution T A a t ht.1 f) :
    ∀ t ∈ Icc a b, ‖h t‖ ≤ ‖f‖ := by
  intro t ht
  have he := evolution_contraction T A hNonneg a t ht.1 f 0
  rw [evolution_zero, sub_zero, sub_zero] at he
  exact (congrArg norm (hEvo t ht)).le.trans he

/-- An actual whole-space measurable form with the displayed kernel
has one physical representative of the canonical homogeneous evolution.
This formulation applies to the original and the short-jump forms. -/
theorem canonical_wholeSpace_evolution_exists
    {d : ℕ} (hd : 0 < d) {s upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (K : Kernel d) (hUpper : 0 ≤ upper)
    (hMeas : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hKU : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (A : MeasurableEnergyForm (wholeSpaceEnergyTriple hd s hs hs₁))
    (hForm : ∀ t v w, A.form t v w = energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    (f : Lp ℝ 2 (volume : Measure (Space d))) :
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume : Measure (Space d))),
      AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)) ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) < ∞ ∧
      (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
        IsWeakSolution s K (Ioo a b) D u 0) ∧
      ContinuousOn h (Icc a b) ∧ h a = f ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume : Measure (Space d)),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∀ t, ∀ ht : t ∈ Icc a b, h t = evolution (wholeSpaceEnergyTriple hd s hs hs₁)
        A a t ht.1 f) ∧
      (∀ t ∈ Icc a b, ‖h t‖ ≤ ‖f‖) ∧
      ∀ E : Set (Space d), Tendsto
        (fun t => eLpNorm (fun x => u (t, x) - f x) 2 (volume.restrict E))
        (𝓝[>] a) (𝓝 0) := by
  let T := wholeSpaceEnergyTriple hd s hs hs₁
  have hT : T.inclusion = Hs.toL2CLM s := rfl
  obtain ⟨U, G, h, hTime, hEq, hCont, hRep, hInit, hEvo⟩ :=
    open_homogeneous_path_components T A hab f
  have hDerivative := wholeSpace_path_derivative (a := a) (b := b) T hT U G hTime
  have hInclusion := wholeSpace_path_inclusion (a := a) (b := b) T hT U h hRep
  have hEquation := wholeSpace_path_equation (a := a) (b := b) T A K hForm U G hEq
  have publicExists := wholeSpace_energyPath_with_public_pieces hd hs hs₁ hab
    K hUpper hMeas hKU U G h hCont hInclusion hDerivative hEquation
  refine publicExists.elim ?_
  intro u publicData
  have hSec := publicData.2.1
  have hNonneg (t : ℝ) (v : Hs d s) : 0 ≤ A.form t v v :=
    (energyForm_self_nonneg K t (Hs.toL2 s v)).trans_eq (hForm t v v).symm
  have hContract := homogeneous_trace_norm_le T A hNonneg (b := b) f h hEvo
  refine ⟨u, h, publicData.1, publicData.2.2.1, publicData.2.2.2.1,
    hCont, hInit, hSec, hEvo, hContract, ?_⟩
  intro E
  have hf := Lp.memLp f
  exact wholeSpace_initialTrace_of_sections hab u h hCont hSec f hf
    (by simpa only [Lp.toLp_coeFn] using hInit.symm) E

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
