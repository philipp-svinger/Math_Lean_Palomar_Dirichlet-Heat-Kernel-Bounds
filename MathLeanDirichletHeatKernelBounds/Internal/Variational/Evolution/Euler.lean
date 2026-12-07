/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Resolvent
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.TimeAverages

/-! Finite implicit Euler evolution with scalar averaged coefficients. As in
`TimeAverages`, mesh parameter `N` means `N + 1` steps. Only the initial H state
is prescribed; no initial energy-space vector is required. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
  {a b : ℝ} (hab : a < b) (N : ℕ)
  (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)

/-- Uniqueness of a resolvent step against all energy tests. -/
theorem eulerStep_unique (B : V →L[ℝ] V →L[ℝ] ℝ) (α τ : ℝ)
    (hα : 0 < α) (hτ : 0 < τ) (hB : ∀ v, α * ‖v‖ ^ 2 ≤ B v v)
    (G : V →L[ℝ] ℝ) (h : H) {u : V}
    (hu : ∀ v, τ⁻¹ * ⟪T.inclusion u, T.inclusion v⟫_ℝ + B u v =
      G v + τ⁻¹ * ⟪h, T.inclusion v⟫_ℝ) :
    u = eulerStep T B α τ hα hτ hB G h := by
  let : CompleteSpace V := T.completeV
  apply coerciveForm_solve_unique (eulerForm T B τ) α hα
    (eulerForm_coercive T B α τ hα hτ hB) (eulerSource T G h τ)
  intro v
  simpa only [eulerForm, eulerSource, add_apply,
    smul_apply, smul_eq_mul, MeasurableEnergyForm.massForm_apply,
    HilbertTriple.pivot_apply, add_comm] using hu v

/-- Auxiliary pivot recursion; only indices through `N + 1` are used by the
finite evolution. Values beyond the final node are assigned the initial datum. -/
def implicitEulerStateAux : ℕ → H
  | 0 => h₀
  | k + 1 => if hk : k < N + 1 then
      T.inclusion (eulerStep T (A.timeAverageForm hab N ⟨k, hk⟩) A.α
        ((b - a) / (N + 1 : ℕ)) A.α_pos (by positivity)
        (A.timeAverageForm_coercive hω hab N ⟨k, hk⟩)
        (timeAverageForcing a b N ⟨k, hk⟩ F) (implicitEulerStateAux k))
    else h₀

/-- The `N + 1` energy vectors, computed successively by the resolvent. -/
def implicitEuler (k : Fin (N + 1)) : V :=
  eulerStep T (A.timeAverageForm hab N k) A.α ((b - a) / (N + 1 : ℕ))
    A.α_pos (by positivity) (A.timeAverageForm_coercive hω hab N k)
    (timeAverageForcing a b N k F) (implicitEulerStateAux T A hω hab N F h₀ k.val)

/-- The `N + 2` pivot states include the initial H datum at node zero. -/
def implicitEulerState (k : Fin (N + 2)) : H :=
  implicitEulerStateAux T A hω hab N F h₀ k.val

@[simp] theorem implicitEulerState_initial :
    implicitEulerState T A hω hab N F h₀ 0 = h₀ := rfl

/-- Every positive node is the inclusion of its corresponding energy vector. -/
theorem implicitEulerState_succ (k : Fin (N + 1)) :
    implicitEulerState T A hω hab N F h₀ ⟨k.val + 1, by omega⟩ =
      T.inclusion (implicitEuler T A hω hab N F h₀ k) := by
  simp only [implicitEulerState, implicitEulerStateAux, dite_eq_left k.isLt, implicitEuler]

/-- The previous state at the first step is H-valued, even when it has no V lift. -/
theorem implicitEuler_step_equation (k : Fin (N + 1)) (v : V) :
    ((b - a) / (N + 1 : ℕ))⁻¹ *
        ⟪T.inclusion (implicitEuler T A hω hab N F h₀ k), T.inclusion v⟫_ℝ +
      A.timeAverageForm hab N k (implicitEuler T A hω hab N F h₀ k) v =
      timeAverageForcing a b N k F v + ((b - a) / (N + 1 : ℕ))⁻¹ *
        ⟪implicitEulerState T A hω hab N F h₀ ⟨k.val, by omega⟩,
          T.inclusion v⟫_ℝ :=
  eulerStep_spec T (A.timeAverageForm hab N k) A.α ((b - a) / (N + 1 : ℕ))
    A.α_pos (by positivity) (A.timeAverageForm_coercive hω hab N k)
    (timeAverageForcing a b N k F) (implicitEulerStateAux T A hω hab N F h₀ k.val) v

/-- Uniqueness of both the energy sequence and its compatible H states.
The induction starts from equality of H data, not equality of V data. -/
theorem implicitEuler_unique (u : Fin (N + 1) → V) (h : Fin (N + 2) → H)
    (hinitial : h 0 = h₀)
    (hstate : ∀ k : Fin (N + 1), h ⟨k.val + 1, by omega⟩ = T.inclusion (u k))
    (heq : ∀ (k : Fin (N + 1)) (v : V),
      ((b - a) / (N + 1 : ℕ))⁻¹ * ⟪T.inclusion (u k), T.inclusion v⟫_ℝ +
        A.timeAverageForm hab N k (u k) v =
        timeAverageForcing a b N k F v + ((b - a) / (N + 1 : ℕ))⁻¹ *
          ⟪h ⟨k.val, by omega⟩, T.inclusion v⟫_ℝ) :
    u = implicitEuler T A hω hab N F h₀ ∧
      h = implicitEulerState T A hω hab N F h₀ := by
  have hu (k : Fin (N + 1))
      (hk : h ⟨k.val, by omega⟩ = implicitEulerState T A hω hab N F h₀
        ⟨k.val, by omega⟩) : u k = implicitEuler T A hω hab N F h₀ k := by
    apply eulerStep_unique T (A.timeAverageForm hab N k) A.α
      ((b - a) / (N + 1 : ℕ)) A.α_pos (by positivity)
      (A.timeAverageForm_coercive hω hab N k) (timeAverageForcing a b N k F)
      (implicitEulerStateAux T A hω hab N F h₀ k.val)
    intro v
    simpa only [hk, implicitEulerState] using heq k v
  have hh (n : ℕ) : ∀ hn : n < N + 2,
      h ⟨n, hn⟩ = implicitEulerState T A hω hab N F h₀ ⟨n, hn⟩ := by
    induction n with
    | zero => intro hn; exact hinitial
    | succ n ih =>
      intro hn
      let k : Fin (N + 1) := ⟨n, by omega⟩
      calc
        h ⟨n + 1, hn⟩ = T.inclusion (u k) := hstate k
        _ = T.inclusion (implicitEuler T A hω hab N F h₀ k) :=
          congrArg T.inclusion (hu k (ih (by omega)))
        _ = implicitEulerState T A hω hab N F h₀ ⟨n + 1, hn⟩ :=
          (implicitEulerState_succ T A hω hab N F h₀ k).symm
  exact ⟨funext fun k => hu k (hh k.val (by omega)),
    funext fun k => hh k.val k.isLt⟩

include hab in
/-- Positive mesh width, both endpoint identities, bounded node times and
strictly ordered endpoints for each of the finitely indexed steps. -/
theorem implicitEuler_time_bounds :
    0 < (b - a) / (N + 1 : ℕ) ∧
    timePartitionPoint a b N 0 = a ∧ timePartitionPoint a b N (N + 1) = b ∧
    (∀ k : Fin (N + 2), a ≤ timePartitionPoint a b N k.val ∧
      timePartitionPoint a b N k.val ≤ b) ∧
    (∀ k : Fin (N + 1), timePartitionPoint a b N k.val <
      timePartitionPoint a b N (k.val + 1)) := by
  have hw : 0 < (b - a) / (N + 1 : ℕ) := by positivity
  have hlast : timePartitionPoint a b N (N + 1) = b := by
    simp only [timePartitionPoint]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega : N + 1 ≠ 0))]
    ring
  refine ⟨hw, by simp [timePartitionPoint], hlast, ?_, ?_⟩
  · intro k
    have hk : (k.val : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast (by omega : k.val ≤ N + 1)
    have hk0 : (0 : ℝ) ≤ k.val := by positivity
    have hl := mul_le_mul_of_nonneg_right hk hw.le
    have hl' : a + (N + 1 : ℕ) * ((b - a) / (N + 1 : ℕ)) = b := hlast
    dsimp [timePartitionPoint]
    constructor <;> nlinarith [mul_nonneg hk0 hw.le]
  · intro k
    simp only [timePartitionPoint, Nat.cast_add, Nat.cast_one] at hw ⊢
    nlinarith

end MathLeanDirichletHeatKernelBounds.Internal.Variational
