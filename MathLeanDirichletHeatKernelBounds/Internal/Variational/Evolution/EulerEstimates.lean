/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Euler

/-! Uniform discrete energy estimates. The mesh parameter counts `N + 1` steps. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open scoped RealInnerProductSpace InnerProductSpace ENNReal

private theorem lp_integral_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (f : Lp E 2 μ) :
    ∫ t, ‖f t‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have hi : 0 ≤ ∫ t, ‖f t‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hn : ‖f‖ = (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num)
      (by simp)]
    simp [ENNReal.toReal_ofReal, Real.rpow_nonneg hi]
  rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Jensen's bound summed over all cells, in the actual continuous dual norm. -/
theorem timeAverageForcing_sum_sq (T : HilbertTriple V H)
    {a b : ℝ} (hab : a < b) (N : ℕ)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) :
    ∑ k : Fin (N + 1), ((b - a) / (N + 1 : ℕ)) *
      ‖timeAverageForcing a b N k F‖ ^ 2 ≤ ‖F‖ ^ 2 := by
  let : CompleteSpace V := T.completeV
  let G := timeCellAverage a b N F
  have hint : Integrable (fun t => ‖G t‖ ^ 2) (timeAverageMeasure a b) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable G)).mp (Lp.memLp G)
  have hp := integral_iUnion_fintype (f := fun t => ‖G t‖ ^ 2)
    (μ := timeAverageMeasure a b) (fun _ => measurableSet_Ioc)
    (timeCell_disjoint hab N) (fun _ => hint.integrableOn)
  rw [timeCell_union hab N] at hp
  change (∫ t, ‖G t‖ ^ 2 ∂(volume.restrict (Ioc a b)).restrict (Ioc a b)) = _ at hp
  rw [restrict_restrict_of_subset (Subset.rfl)] at hp
  have hc (k : Fin (N + 1)) :
      ∫ t in timeCell a b N k, ‖G t‖ ^ 2 ∂timeAverageMeasure a b =
        ((b - a) / (N + 1 : ℕ)) * ‖timeAverageForcing a b N k F‖ ^ 2 := by
    rw [integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        (timeCellAverage_on_cell hab N F).filter_mono ae_restrict_le] with t ht h
      exact congrArg (fun z => ‖z‖ ^ 2) (h k ht))]
    rw [integral_const, Measure.real, Measure.restrict_apply_univ, timeCell_measure hab N]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (b - a) / (N + 1 : ℕ))]
    rfl
  simp_rw [hc] at hp
  rw [← hp]
  change (∫ t, ‖G t‖ ^ 2 ∂timeAverageMeasure a b) ≤ ‖F‖ ^ 2
  rw [lp_integral_sq]
  have h := timeCellAverage_dual_contraction hab N F
  change ‖G‖ ≤ ‖F‖ at h
  nlinarith [norm_nonneg G, norm_nonneg F]

private theorem discrete_sum_bound {m : ℕ} (x : Fin (m + 1) → ℝ)
    (c f : Fin m → ℝ)
    (hstep : ∀ k, x k.succ + c k ≤ x k.castSucc + f k) :
    x (Fin.last m) + ∑ k, c k ≤ x 0 + ∑ k, f k := by
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) => hstep k)
  simp only [Finset.sum_add_distrib] at hs
  have h0 := Fin.sum_univ_succ x
  have hm := Fin.sum_univ_castSucc x
  linarith

variable (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
  {a b : ℝ} (hab : a < b) (N : ℕ)
  (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)

/-- The summed estimate on every prefix, retaining all jumps from node zero. -/
theorem implicitEuler_prefix_energy_bound (m : ℕ) (hm : m ≤ N + 1) :
    let τ := (b - a) / (N + 1 : ℕ)
    let u := implicitEuler T A hω hab N F h₀
    let h := implicitEulerStateAux T A hω hab N F h₀
    ‖h m‖ ^ 2 + ∑ k : Fin m,
      (‖h (k.val + 1) - h k.val‖ ^ 2 +
        τ * A.α * ‖u ⟨k.val, by omega⟩‖ ^ 2) ≤
      ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2 := by
  dsimp only
  let τ := (b - a) / (N + 1 : ℕ)
  let u := implicitEuler T A hω hab N F h₀
  let h := implicitEulerStateAux T A hω hab N F h₀
  have hs := discrete_sum_bound (fun k : Fin (m + 1) => ‖h k.val‖ ^ 2)
    (fun k : Fin m => ‖h (k.val + 1) - h k.val‖ ^ 2 +
      τ * A.α * ‖u ⟨k.val, by omega⟩‖ ^ 2)
    (fun k : Fin m => τ * A.α⁻¹ * ‖timeAverageForcing a b N ⟨k.val, by omega⟩ F‖ ^ 2)
    (by
      intro k
      have hk : k.val < N + 1 := by omega
      have he := eulerStep_energy_bound T (A.timeAverageForm hab N ⟨k.val, hk⟩)
        A.α τ A.α_pos (by dsimp [τ]; positivity)
        (A.timeAverageForm_coercive hω hab N ⟨k.val, hk⟩)
        (timeAverageForcing a b N ⟨k.val, hk⟩ F) (h k.val)
      have hn : h (k.val + 1) = T.inclusion (u ⟨k.val, hk⟩) := by
        simp only [h, implicitEulerStateAux, dite_eq_left hk, u, implicitEuler]
      simpa only [Fin.val_succ, Fin.val_castSucc, hn, u, implicitEuler, τ,
        add_assoc] using he)
  have hf : (∑ k : Fin m, τ * ‖timeAverageForcing a b N ⟨k.val, by omega⟩ F‖ ^ 2) ≤
      ‖F‖ ^ 2 := by
    apply le_trans _ (timeAverageForcing_sum_sq T hab N F)
    let e : Fin m ↪ Fin (N + 1) :=
      ⟨fun k => ⟨k.val, by omega⟩,
        fun k l hkl => Fin.ext (congrArg (fun z : Fin (N + 1) => z.val) hkl)⟩
    calc
      _ = ∑ k ∈ Finset.univ.map e, τ * ‖timeAverageForcing a b N k F‖ ^ 2 :=
        (Finset.sum_map _ e _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => by dsimp [τ]; positivity)
  have hf' := mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr A.α_pos.le)
  rw [Finset.mul_sum] at hf'
  have hf'' : (∑ k : Fin m, τ * A.α⁻¹ *
      ‖timeAverageForcing a b N ⟨k.val, by omega⟩ F‖ ^ 2) ≤ A.α⁻¹ * ‖F‖ ^ 2 := by
    simpa only [mul_assoc, mul_comm τ A.α⁻¹] using hf'
  simpa only [Fin.val_last, Fin.val_zero, h, implicitEulerStateAux] using
    hs.trans (add_le_add_right hf'' (‖h₀‖ ^ 2))

private theorem total_energy :
    let τ := (b - a) / (N + 1 : ℕ)
    let u := implicitEuler T A hω hab N F h₀
    let h := implicitEulerState T A hω hab N F h₀
    ‖h (Fin.last (N + 1))‖ ^ 2 +
      (∑ k : Fin (N + 1), ‖h ⟨k.val + 1, by omega⟩ - h ⟨k.val, by omega⟩‖ ^ 2) +
      τ * A.α * (∑ k : Fin (N + 1), ‖u k‖ ^ 2) ≤
      ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2 := by
  have hp := implicitEuler_prefix_energy_bound T A hω hab N F h₀ (N + 1) le_rfl
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, implicitEulerState,
    Fin.val_last, add_assoc] using hp

/-- Uniform H-state and integrated V-energy bounds, with numerical constant one.
The interval dependence is exactly the cell width, and the right side is independent of N. -/
theorem implicitEuler_energy_bound :
    let τ := (b - a) / (N + 1 : ℕ)
    let u := implicitEuler T A hω hab N F h₀
    let h := implicitEulerState T A hω hab N F h₀
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    (∀ k : Fin (N + 2), ‖h k‖ ^ 2 ≤ R) ∧
      τ * (∑ k : Fin (N + 1), ‖u k‖ ^ 2) ≤ A.α⁻¹ * R := by
  have hα := A.α_pos
  dsimp only
  constructor
  · intro k
    have hp := implicitEuler_prefix_energy_bound T A hω hab N F h₀ k.val (by omega)
    have hc : 0 ≤ ∑ j : Fin k.val,
        (‖implicitEulerStateAux T A hω hab N F h₀ (j.val + 1) -
          implicitEulerStateAux T A hω hab N F h₀ j.val‖ ^ 2 +
          (b - a) / (N + 1 : ℕ) * A.α *
            ‖implicitEuler T A hω hab N F h₀ ⟨j.val, by omega⟩‖ ^ 2) := by
      apply Finset.sum_nonneg; intro j hj; positivity
    change ‖implicitEulerStateAux T A hω hab N F h₀ k.val‖ ^ 2 ≤ _
    dsimp only at hp
    linarith
  · have hp := total_energy T A hω hab N F h₀
    dsimp only at hp
    have hj : 0 ≤ ∑ k : Fin (N + 1),
        ‖implicitEulerState T A hω hab N F h₀ ⟨k.val + 1, by omega⟩ -
          implicitEulerState T A hω hab N F h₀ ⟨k.val, by omega⟩‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hv : (b - a) / (N + 1 : ℕ) * A.α *
        (∑ k : Fin (N + 1), ‖implicitEuler T A hω hab N F h₀ k‖ ^ 2) ≤
        ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2 := by
      nlinarith [sq_nonneg (‖implicitEulerState T A hω hab N F h₀ (Fin.last (N + 1))‖)]
    have hi := mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr A.α_pos.le)
    convert hi using 1
    field_simp [hα.ne']

/-- The entire unweighted jump sum is bounded, including the first jump from
the arbitrary H-valued initial datum. -/
theorem implicitEuler_jump_bound :
    let h := implicitEulerState T A hω hab N F h₀
    ∑ k : Fin (N + 1), ‖h ⟨k.val + 1, by omega⟩ - h ⟨k.val, by omega⟩‖ ^ 2 ≤
      ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2 := by
  have hα := A.α_pos
  have hp := total_energy T A hω hab N F h₀
  dsimp only at hp ⊢
  have hv : 0 ≤ (b - a) / (N + 1 : ℕ) * A.α *
      (∑ k : Fin (N + 1), ‖implicitEuler T A hω hab N F h₀ k‖ ^ 2) := by
    apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  nlinarith [sq_nonneg (‖implicitEulerState T A hω hab N F h₀ (Fin.last (N + 1))‖)]

/-- The discrete derivative in the actual continuous dual, defined by the
averaged forcing minus the averaged positive variational operator. -/
def implicitEulerDualDerivative (k : Fin (N + 1)) : V →L[ℝ] ℝ :=
  timeAverageForcing a b N k F -
    A.timeAverageForm hab N k (implicitEuler T A hω hab N F h₀ k)

/-- The tested recurrence identifies the dual derivative with the difference
of pivot states on every cell, including the first cell with arbitrary H data. -/
theorem implicitEuler_dualDerivative_eq (k : Fin (N + 1)) :
    implicitEulerDualDerivative T A hω hab N F h₀ k =
      ((b - a) / (N + 1 : ℕ))⁻¹ •
        (T.pivotCLM (implicitEulerState T A hω hab N F h₀ ⟨k.val + 1, by omega⟩) -
          T.pivotCLM (implicitEulerState T A hω hab N F h₀ ⟨k.val, by omega⟩)) := by
  ext v
  simp only [implicitEulerDualDerivative, _root_.sub_apply,
    _root_.smul_apply, HilbertTriple.pivotCLM_apply,
    HilbertTriple.pivot_apply, smul_eq_mul, implicitEulerState_succ]
  have he := implicitEuler_step_equation T A hω hab N F h₀ k v
  linarith

/-- Uniform squared L²V* bound for the cell derivatives. Only the H norm of
the initial datum occurs; the constant depends on the form bounds M and α,
and is independent of the mesh size. -/
theorem implicitEuler_dualDerivative_bound :
    let τ := (b - a) / (N + 1 : ℕ)
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∑ k : Fin (N + 1), τ * ‖implicitEulerDualDerivative T A hω hab N F h₀ k‖ ^ 2 ≤
      2 * ‖F‖ ^ 2 + 2 * A.M ^ 2 * A.α⁻¹ * R := by
  dsimp only
  let τ := (b - a) / (N + 1 : ℕ)
  let u := implicitEuler T A hω hab N F h₀
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hk (k : Fin (N + 1)) :
      ‖implicitEulerDualDerivative T A hω hab N F h₀ k‖ ^ 2 ≤
        2 * ‖timeAverageForcing a b N k F‖ ^ 2 + 2 * A.M ^ 2 * ‖u k‖ ^ 2 := by
    have hB : ‖A.timeAverageForm hab N k (u k)‖ ≤ A.M * ‖u k‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg A.M_nonneg (norm_nonneg _))
      intro v
      simpa only [Real.norm_eq_abs] using A.timeAverageForm_bound hab N k (u k) v
    have hn := norm_sub_le (timeAverageForcing a b N k F)
      (A.timeAverageForm hab N k (u k))
    have hd : ‖implicitEulerDualDerivative T A hω hab N F h₀ k‖ ≤
        ‖timeAverageForcing a b N k F‖ + A.M * ‖u k‖ :=
      hn.trans (add_le_add le_rfl hB)
    have hm : 0 ≤ A.M * ‖u k‖ := mul_nonneg A.M_nonneg (norm_nonneg _)
    nlinarith [norm_nonneg (implicitEulerDualDerivative T A hω hab N F h₀ k),
      norm_nonneg (timeAverageForcing a b N k F),
      sq_nonneg (‖timeAverageForcing a b N k F‖ - A.M * ‖u k‖)]
  have hs := Finset.sum_le_sum (fun k (_ : k ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hk k) hτ)
  have hf := timeAverageForcing_sum_sq T hab N F
  have hu := (implicitEuler_energy_bound T A hω hab N F h₀).2
  calc
    _ ≤ ∑ k : Fin (N + 1), τ *
        (2 * ‖timeAverageForcing a b N k F‖ ^ 2 + 2 * A.M ^ 2 * ‖u k‖ ^ 2) := hs
    _ = 2 * (∑ k : Fin (N + 1), τ * ‖timeAverageForcing a b N k F‖ ^ 2) +
        2 * A.M ^ 2 * (τ * ∑ k : Fin (N + 1), ‖u k‖ ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num))
      (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 2 * A.M ^ 2))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
