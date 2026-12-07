/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.EulerEstimates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Constant energy-space and continuous affine pivot-space reconstructions.
The initial datum belongs only to H. In particular, the affine reconstruction
is not asserted to belong to L²V on the first cell. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped BigOperators

/-- A continuous ramp, zero before l and one after r. -/
def eulerRamp (l r t : ℝ) : ℝ := min (max (t - l) 0) (r - l) / (r - l)

theorem eulerRamp_continuous (l r : ℝ) : Continuous (eulerRamp l r) := by
  unfold eulerRamp
  fun_prop

theorem eulerRamp_before {l r t : ℝ} (hlr : l < r) (ht : t ≤ l) :
    eulerRamp l r t = 0 := by
  simp [eulerRamp, max_eq_right (sub_nonpos.mpr ht), min_eq_left (sub_pos.mpr hlr).le]

theorem eulerRamp_after {l r t : ℝ} (hlr : l < r) (ht : r ≤ t) :
    eulerRamp l r t = 1 := by
  have hlt : 0 ≤ t - l := sub_nonneg.mpr (hlr.le.trans ht)
  simp [eulerRamp, max_eq_left hlt, min_eq_right (sub_le_sub_right ht l),
    ne_of_gt (sub_pos.mpr hlr)]

theorem eulerRamp_inside {l r t : ℝ} (ht : t ∈ Icc l r) :
    eulerRamp l r t = (t - l) / (r - l) := by
  simp [eulerRamp, max_eq_left (sub_nonneg.mpr ht.1),
    min_eq_left (sub_le_sub_right ht.2 l)]

/-- Integration by parts for one ramp. The cell's right endpoint term
cancels the left endpoint term of the constant tail. -/
theorem eulerRamp_test {a b l r : ℝ} (hal : a ≤ l) (hlr : l < r) (hrb : r ≤ b)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) :
    (∫ t in a..b, eulerRamp l r t * deriv φ t) =
      φ b - (r - l)⁻¹ * ∫ t in l..r, φ t := by
  have hc : Continuous φ := hφ.continuous
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hi (x y : ℝ) : IntervalIntegrable
      (fun t => eulerRamp l r t * deriv φ t) volume x y :=
    ((eulerRamp_continuous l r).mul hd).intervalIntegrable x y
  have hleft : (∫ t in a..l, eulerRamp l r t * deriv φ t) = 0 := by
    calc
      _ = ∫ t in a..l, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hal]
        intro t ht
        dsimp only
        rw [eulerRamp_before hlr ht.2, zero_mul]
      _ = 0 := by simp
  have hright : (∫ t in r..b, eulerRamp l r t * deriv φ t) = φ b - φ r := by
    calc
      _ = ∫ t in r..b, deriv φ t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hrb]
        intro t ht
        dsimp only
        rw [eulerRamp_after hlr ht.1, one_mul]
      _ = φ b - φ r := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hφ.differentiable (by simp)).differentiableAt.hasDerivAt)
        (hd.intervalIntegrable r b)
  have hmid : (∫ t in l..r, eulerRamp l r t * deriv φ t) =
      φ r - (r - l)⁻¹ * ∫ t in l..r, φ t := by
    have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun t : ℝ => (t - l) / (r - l)) (u' := fun _ => (r - l)⁻¹)
      (v := φ) (v' := deriv φ) (a := l) (b := r)
      (by fun_prop) hc.continuousOn
      (fun t _ => by
        convert ((hasDerivAt_id t).sub_const l).div_const (r - l) using 1 <;> simp)
      (fun t _ => (hφ.differentiable (by simp)).differentiableAt.hasDerivAt)
      (intervalIntegrable_const) (hd.intervalIntegrable l r)
    calc
      _ = ∫ t in l..r, (t - l) / (r - l) * deriv φ t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hlr.le]
        intro t ht
        dsimp only
        rw [eulerRamp_inside ht]
      _ = _ := by
        simpa [ne_of_gt (sub_pos.mpr hlr), intervalIntegral.integral_const_mul] using he
  have hs := intervalIntegral.integral_add_adjacent_intervals (hi a l) (hi l r)
  have hs' := intervalIntegral.integral_add_adjacent_intervals (hi a r) (hi r b)
  linarith

private theorem cell_test_integrable {a b l r : ℝ} (hab : a ≤ b)
    (φ : ℝ → ℝ) (hc : Continuous φ) (c : ℝ) :
    IntervalIntegrable ((Ioc l r).indicator (fun t => c * φ t)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact ((continuous_const.mul hc).intervalIntegrable a b).1.indicator measurableSet_Ioc

private theorem cell_test_integral {a b l r : ℝ} (hal : a ≤ l) (hlr : l ≤ r)
    (hrb : r ≤ b) (φ : ℝ → ℝ) (c : ℝ) :
    (∫ t in a..b, (Ioc l r).indicator (fun t => c * φ t) t) =
      c * ∫ t in l..r, φ t := by
  rw [intervalIntegral.integral_of_le (hal.trans (hlr.trans hrb)),
    setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr (Ioc_subset_Ioc hal hrb),
    ← intervalIntegral.integral_of_le hlr, intervalIntegral.integral_const_mul]

private theorem ramp_sum_on_cell {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ → ℝ) (hp : Monotone p) (hs : StrictMono p) (h : ℕ → E)
    (m k : ℕ) (hk : k < m) {t : ℝ} (ht : t ∈ Icc (p k) (p (k + 1))) :
    (∑ j ∈ Finset.range m, eulerRamp (p j) (p (j + 1)) t • (h (j + 1) - h j)) =
      h k - h 0 + ((t - p k) / (p (k + 1) - p k)) • (h (k + 1) - h k) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hkm : k = m
    · subst k
      have he (j : ℕ) (hj : j ∈ Finset.range m) :
          eulerRamp (p j) (p (j + 1)) t = 1 :=
        eulerRamp_after (hs (Nat.lt_succ_self j))
          ((hp (by simpa using hj : j + 1 ≤ m)).trans ht.1)
      have he' : (∑ j ∈ Finset.range m,
          eulerRamp (p j) (p (j + 1)) t • (h (j + 1) - h j)) =
          ∑ j ∈ Finset.range m, (h (j + 1) - h j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [he j hj, one_smul]
      rw [he', Finset.sum_range_sub, eulerRamp_inside ht]
    · rw [ih (by omega), eulerRamp_before (hs (Nat.lt_succ_self m))
        (ht.2.trans (hp (by omega))), zero_smul, add_zero]

private theorem cellPath_memLp {E : Type*} [NormedAddCommGroup E]
    (a b : ℝ) (N : ℕ) (u : Fin (N + 1) → E) :
    MemLp (fun t => ∑ k : Fin (N + 1),
      (timeCell a b N k).indicator (fun _ => u k) t) 2 (timeAverageMeasure a b) := by
  classical
  exact memLp_finsetSum Finset.univ (fun k _ =>
    (memLp_const (p := 2) (μ := timeAverageMeasure a b) (u k)).indicator
      measurableSet_Ioc.nullMeasurableSet)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
  {a b : ℝ} (hab : a < b) (N : ℕ)
  (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)

/-- The energy vector on each half-open cell, zero outside (a,b]. -/
def eulerConstantPath (t : ℝ) : V :=
  ∑ k : Fin (N + 1), (timeCell a b N k).indicator
    (fun _ => implicitEuler T A hω hab N F h₀ k) t

theorem eulerConstantPath_memLp :
    MemLp (eulerConstantPath T A hω hab N F h₀) 2 (timeAverageMeasure a b) := by
  classical
  unfold eulerConstantPath
  exact cellPath_memLp a b N (implicitEuler T A hω hab N F h₀)

theorem eulerConstantPath_on_cell (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ timeCell a b N k) :
    eulerConstantPath T A hω hab N F h₀ t = implicitEuler T A hω hab N F h₀ k := by
  classical
  unfold eulerConstantPath
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem ht _
  · intro j _ hj
    apply indicator_of_notMem
    intro htj
    exact Set.disjoint_left.mp (timeCell_disjoint hab N hj) htj ht
  · simp

/-- The polygon through all pivot states, extended constantly outside [a,b]. -/
def eulerAffinePath (t : ℝ) : H :=
  h₀ + ∑ k : Fin (N + 1),
    eulerRamp (timePartitionPoint a b N k.val) (timePartitionPoint a b N (k.val + 1)) t •
      (implicitEulerState T A hω hab N F h₀ ⟨k.val + 1, by omega⟩ -
        implicitEulerState T A hω hab N F h₀ ⟨k.val, by omega⟩)

theorem eulerAffinePath_continuous :
    Continuous (eulerAffinePath T A hω hab N F h₀) := by
  unfold eulerAffinePath
  apply continuous_const.add
  apply continuous_finsetSum
  intro k _
  exact (eulerRamp_continuous _ _).smul continuous_const

@[simp] theorem eulerAffinePath_initial :
    eulerAffinePath T A hω hab N F h₀ a = h₀ := by
  classical
  have hbds := implicitEuler_time_bounds hab N
  unfold eulerAffinePath
  have hz : ∀ k : Fin (N + 1),
      eulerRamp (timePartitionPoint a b N k.val)
        (timePartitionPoint a b N (k.val + 1)) a = 0 := by
    intro k
    exact eulerRamp_before (hbds.2.2.2.2 k) (hbds.2.2.2.1 ⟨k.val, by omega⟩).1
  simp [hz]

/-- On each closed cell the reconstruction is precisely the affine segment
between its two pivot states. This also covers the first, merely H-valued cell. -/
theorem eulerAffinePath_on_cell (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ Icc (timePartitionPoint a b N k.val)
      (timePartitionPoint a b N (k.val + 1))) :
    eulerAffinePath T A hω hab N F h₀ t =
      implicitEulerState T A hω hab N F h₀ ⟨k.val, by omega⟩ +
        ((t - timePartitionPoint a b N k.val) / ((b - a) / (N + 1 : ℕ))) •
          (implicitEulerState T A hω hab N F h₀ ⟨k.val + 1, by omega⟩ -
            implicitEulerState T A hω hab N F h₀ ⟨k.val, by omega⟩) := by
  have hw : 0 < (b - a) / (N + 1 : ℕ) := by positivity
  have hp : Monotone (timePartitionPoint a b N) := by
    intro i j hij
    dsimp [timePartitionPoint]
    gcongr
  have hs : StrictMono (timePartitionPoint a b N) := by
    intro i j hij
    have hij' : (i : ℝ) < j := by exact_mod_cast hij
    dsimp [timePartitionPoint]
    exact add_lt_add_right (mul_lt_mul_of_pos_right hij' hw) a
  have hwidth : timePartitionPoint a b N (k.val + 1) -
      timePartitionPoint a b N k.val = (b - a) / (N + 1 : ℕ) := by
    simp only [timePartitionPoint, Nat.cast_add, Nat.cast_one]
    ring
  unfold eulerAffinePath implicitEulerState
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun j =>
      eulerRamp (timePartitionPoint a b N j) (timePartitionPoint a b N (j + 1)) t •
        (implicitEulerStateAux T A hω hab N F h₀ (j + 1) -
          implicitEulerStateAux T A hω hab N F h₀ j)) (N + 1),
    ramp_sum_on_cell (timePartitionPoint a b N) hp hs
      (implicitEulerStateAux T A hω hab N F h₀) (N + 1) k.val k.isLt ht, hwidth]
  have hi : implicitEulerStateAux T A hω hab N F h₀ 0 = h₀ := rfl
  rw [hi]
  abel

/-- The dual derivative is the same cellwise constant reconstruction as in
the discrete Euler equation, including its first difference from h₀. -/
def eulerDualDerivativePath (t : ℝ) : V →L[ℝ] ℝ :=
  ∑ k : Fin (N + 1), (timeCell a b N k).indicator
    (fun _ => implicitEulerDualDerivative T A hω hab N F h₀ k) t

theorem eulerDualDerivativePath_memLp :
    MemLp (eulerDualDerivativePath T A hω hab N F h₀) 2 (timeAverageMeasure a b) := by
  classical
  unfold eulerDualDerivativePath
  exact cellPath_memLp a b N (implicitEulerDualDerivative T A hω hab N F h₀)

/-- The distributional derivative identity for all C¹ tests vanishing at
the endpoints. All internal endpoint terms cancel in `eulerRamp_test`. -/
theorem eulerAffinePath_test (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφa : φ a = 0) (hφb : φ b = 0) (v : V) :
    (∫ t in a..b, T.pivotCLM (eulerAffinePath T A hω hab N F h₀ t) v * deriv φ t) =
      -(∫ t in a..b, eulerDualDerivativePath T A hω hab N F h₀ t v * φ t) := by
  classical
  let τ : ℝ := (b - a) / (N + 1 : ℕ)
  let h := implicitEulerState T A hω hab N F h₀
  let c : Fin (N + 1) → ℝ := fun k =>
    T.pivotCLM (h ⟨k.val + 1, by omega⟩ - h ⟨k.val, by omega⟩) v
  let r : Fin (N + 1) → ℝ → ℝ := fun k =>
    eulerRamp (timePartitionPoint a b N k.val) (timePartitionPoint a b N (k.val + 1))
  let d := implicitEulerDualDerivative T A hω hab N F h₀
  have hbds := implicitEuler_time_bounds hab N
  have hwidth (k : Fin (N + 1)) : timePartitionPoint a b N (k.val + 1) -
      timePartitionPoint a b N k.val = τ := by
    dsimp [timePartitionPoint, τ]
    push_cast
    ring
  have hcoeff (k : Fin (N + 1)) : d k v = τ⁻¹ * c k := by
    dsimp only [d]
    rw [implicitEuler_dualDerivative_eq]
    simp only [c, h, τ, map_sub, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  have hpath (t : ℝ) : T.pivotCLM (eulerAffinePath T A hω hab N F h₀ t) v =
      T.pivotCLM h₀ v + ∑ k : Fin (N + 1), r k t * c k := by
    simp only [eulerAffinePath, map_add, map_sum, map_smul, _root_.add_apply,
      _root_.sum_apply, _root_.smul_apply, smul_eq_mul, r, c, h]
  have hc : Continuous φ := hφ.continuous
  have hd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hri (k : Fin (N + 1)) :
      IntervalIntegrable (fun t => c k * (r k t * deriv φ t)) volume a b :=
    (continuous_const.mul ((eulerRamp_continuous _ _).mul hd)).intervalIntegrable a b
  have hrtest (k : Fin (N + 1)) : (∫ t in a..b, r k t * deriv φ t) =
      -τ⁻¹ * ∫ t in timePartitionPoint a b N k.val..
        timePartitionPoint a b N (k.val + 1), φ t := by
    have he := eulerRamp_test (hbds.2.2.2.1 ⟨k.val, by omega⟩).1
      (hbds.2.2.2.2 k) (hbds.2.2.2.1 ⟨k.val + 1, by omega⟩).2 φ hφ
    simpa only [r, hφb, hwidth, zero_sub, neg_mul] using he
  have hleft : (∫ t in a..b,
      T.pivotCLM (eulerAffinePath T A hω hab N F h₀ t) v * deriv φ t) =
      -∑ k : Fin (N + 1), d k v *
        ∫ t in timePartitionPoint a b N k.val..timePartitionPoint a b N (k.val + 1), φ t := by
    calc
      _ = ∫ t in a..b, (T.pivotCLM h₀ v * deriv φ t +
          ∑ k : Fin (N + 1), c k * (r k t * deriv φ t)) := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        rw [hpath, add_mul, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = T.pivotCLM h₀ v * (∫ t in a..b, deriv φ t) +
          ∑ k : Fin (N + 1), c k * (∫ t in a..b, r k t * deriv φ t) := by
        have hsumint : IntervalIntegrable
            (fun t => ∑ k : Fin (N + 1), c k * (r k t * deriv φ t)) volume a b := by
          convert IntervalIntegrable.sum Finset.univ (fun k _ => hri k) using 1
          ext t
          simp only [Finset.sum_apply]
        rw [intervalIntegral.integral_add ((hd.intervalIntegrable a b).const_mul _)
          hsumint,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        · simp only [intervalIntegral.integral_const_mul]
        · exact fun k _ => hri k
      _ = _ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => (hφ.differentiable (by simp)).differentiableAt.hasDerivAt)
          (hd.intervalIntegrable a b)]
        simp only [hφa, hφb, sub_self, mul_zero, zero_add, hrtest,
          ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro k _
        rw [hcoeff]
        ring
  have hright : (∫ t in a..b,
      eulerDualDerivativePath T A hω hab N F h₀ t v * φ t) =
      ∑ k : Fin (N + 1), d k v *
        ∫ t in timePartitionPoint a b N k.val..timePartitionPoint a b N (k.val + 1), φ t := by
    calc
      _ = ∫ t in a..b, ∑ k : Fin (N + 1),
          (timeCell a b N k).indicator (fun t => d k v * φ t) t := by
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only [eulerDualDerivativePath]
        rw [_root_.sum_apply, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        by_cases ht : t ∈ timeCell a b N k <;> simp [ht, d]
      _ = _ := by
        rw [intervalIntegral.integral_finsetSum
          (fun k _ => cell_test_integrable hab.le φ hc (d k v))]
        apply Finset.sum_congr rfl
        intro k _
        exact cell_test_integral (hbds.2.2.2.1 ⟨k.val, by omega⟩).1
          (hbds.2.2.2.2 k).le (hbds.2.2.2.1 ⟨k.val + 1, by omega⟩).2 φ (d k v)
  rw [hleft, hright]

/-- Against every smooth compact time test in (a,b), (j hhat)' equals
the constant dual path d_N. No V membership of the affine path is used. -/
theorem eulerAffinePath_derivative (φ : ℝ → ℝ) (hφ : ContDiff ℝ ⊤ φ)
    (hsupp : tsupport φ ⊆ Ioo a b) (v : V) :
    (∫ t in a..b, T.pivotCLM (eulerAffinePath T A hω hab N F h₀ t) v * deriv φ t) =
      -(∫ t in a..b, eulerDualDerivativePath T A hω hab N F h₀ t v * φ t) := by
  apply eulerAffinePath_test T A hω hab N F h₀ φ (hφ.of_le (by simp))
  · exact image_eq_zero_of_notMem_tsupport (fun ha => (hsupp ha).1.false)
  · exact image_eq_zero_of_notMem_tsupport (fun hb => (hsupp hb).2.false)

/-- The difference of the affine and right-constant reconstructions in H. -/
def eulerPivotGap (t : ℝ) : H :=
  eulerAffinePath T A hω hab N F h₀ t -
    T.inclusion (eulerConstantPath T A hω hab N F h₀ t)

/-- The reconstruction difference in the actual continuous dual V*. -/
def eulerDualGap (t : ℝ) : V →L[ℝ] ℝ :=
  T.pivotCLM (eulerPivotGap T A hω hab N F h₀ t)

private theorem continuous_memLp_time {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (timeAverageMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC t ⟨ht.1.le, ht.2⟩

theorem eulerPivotGap_memLp :
    MemLp (eulerPivotGap T A hω hab N F h₀) 2 (timeAverageMeasure a b) :=
  (continuous_memLp_time (eulerAffinePath_continuous T A hω hab N F h₀) a b).sub
    ((eulerConstantPath_memLp T A hω hab N F h₀).continuousLinearMap_comp T.inclusion)

theorem eulerDualGap_memLp :
    MemLp (eulerDualGap T A hω hab N F h₀) 2 (timeAverageMeasure a b) :=
  (eulerPivotGap_memLp T A hω hab N F h₀).continuousLinearMap_comp T.pivotCLM

/-- L²H reconstruction error; no energy-space regularity of the initial datum is used. -/
def eulerPivotGapLp : Lp H 2 (timeAverageMeasure a b) :=
  (eulerPivotGap_memLp T A hω hab N F h₀).toLp (eulerPivotGap T A hω hab N F h₀)

/-- L²V* reconstruction error. -/
def eulerDualGapLp : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) :=
  (eulerDualGap_memLp T A hω hab N F h₀).toLp (eulerDualGap T A hω hab N F h₀)

/-- The cellwise derivative as an element of L²V*. -/
def eulerDualDerivativeLp : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) :=
  (eulerDualDerivativePath_memLp T A hω hab N F h₀).toLp
    (eulerDualDerivativePath T A hω hab N F h₀)

private theorem cellPath_on_cell {E : Type*} [AddCommGroup E]
    {a b : ℝ} (hab : a < b) (N : ℕ) (u : Fin (N + 1) → E)
    (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ timeCell a b N k) :
    (∑ j : Fin (N + 1), (timeCell a b N j).indicator (fun _ => u j) t) = u k := by
  classical
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem ht _
  · intro j _ hj
    apply indicator_of_notMem
    intro htj
    exact Set.disjoint_left.mp (timeCell_disjoint hab N hj) htj ht
  · simp

/-- Exact H error on each cell, including the first cell from h₀. -/
theorem eulerPivotGap_on_cell (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ timeCell a b N k) :
    eulerPivotGap T A hω hab N F h₀ t =
      (((t - timePartitionPoint a b N k.val) / ((b - a) / (N + 1 : ℕ))) - 1) •
        (implicitEulerState T A hω hab N F h₀ ⟨k.val + 1, by omega⟩ -
          implicitEulerState T A hω hab N F h₀ ⟨k.val, by omega⟩) := by
  rw [eulerPivotGap, eulerAffinePath_on_cell T A hω hab N F h₀ k ⟨ht.1.le, ht.2⟩,
    eulerConstantPath_on_cell T A hω hab N F h₀ k ht,
    ← implicitEulerState_succ T A hω hab N F h₀ k]
  module

/-- Exact dual error: the remaining cell time times its dual derivative. -/
theorem eulerDualGap_on_cell (k : Fin (N + 1)) {t : ℝ}
    (ht : t ∈ timeCell a b N k) :
    eulerDualGap T A hω hab N F h₀ t =
      (t - timePartitionPoint a b N (k.val + 1)) •
        implicitEulerDualDerivative T A hω hab N F h₀ k := by
  rw [eulerDualGap, eulerPivotGap_on_cell T A hω hab N F h₀ k ht,
    map_smul, map_sub, implicitEuler_dualDerivative_eq, smul_smul]
  congr 1
  simp only [timePartitionPoint, Nat.cast_add, Nat.cast_one]
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring

private theorem eulerDualGap_pointwise {t : ℝ} (ht : t ∈ Ioc a b) :
    ‖eulerDualGap T A hω hab N F h₀ t‖ ≤
      ((b - a) / (N + 1 : ℕ)) * ‖eulerDualDerivativePath T A hω hab N F h₀ t‖ := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show t ∈ ⋃ k : Fin (N + 1), timeCell a b N k by
    rwa [timeCell_union hab N])
  rw [eulerDualGap_on_cell T A hω hab N F h₀ k hk, norm_smul,
    eulerDualDerivativePath, cellPath_on_cell hab N _ k hk]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hk.2)]
  have hw : timePartitionPoint a b N (k.val + 1) - timePartitionPoint a b N k.val =
      (b - a) / (N + 1 : ℕ) := by
    simp only [timePartitionPoint, Nat.cast_add, Nat.cast_one]
    ring
  linarith [hk.1]

/-- The dual L² error is at most τ times the L² norm of the dual derivative. -/
theorem euler_reconstruction_gap :
    ‖eulerDualGapLp T A hω hab N F h₀‖ ≤
      ((b - a) / (N + 1 : ℕ)) * ‖eulerDualDerivativeLp T A hω hab N F h₀‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(eulerDualGap_memLp T A hω hab N F h₀).coeFn_toLp,
    (eulerDualDerivativePath_memLp T A hω hab N F h₀).coeFn_toLp,
    ae_restrict_mem measurableSet_Ioc] with t hg hd ht
  change ‖(eulerDualGap_memLp T A hω hab N F h₀).toLp _ t‖ ≤
    _ * ‖(eulerDualDerivativePath_memLp T A hω hab N F h₀).toLp _ t‖
  rw [hg, hd]
  exact eulerDualGap_pointwise T A hω hab N F h₀ ht

private theorem norm_toLp_sq_integral {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {f : ℝ → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂μ := by
  have hi : 0 ≤ ∫ t, ‖f t‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hn : ‖hf.toLp f‖ = (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp [ENNReal.toReal_ofReal, Real.rpow_nonneg hi]
  rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

private theorem cellwise_norm_sq_bound {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a < b) (N : ℕ) {f : ℝ → E}
    (hf : MemLp f 2 (timeAverageMeasure a b)) (u : Fin (N + 1) → E)
    (hu : ∀ k t, t ∈ timeCell a b N k → ‖f t‖ ≤ ‖u k‖) :
    ‖hf.toLp f‖ ^ 2 ≤ ∑ k : Fin (N + 1), ((b - a) / (N + 1 : ℕ)) * ‖u k‖ ^ 2 := by
  have hint : Integrable (fun t => ‖f t‖ ^ 2) (timeAverageMeasure a b) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hp := integral_iUnion_fintype (f := fun t => ‖f t‖ ^ 2)
    (μ := timeAverageMeasure a b) (fun _ => measurableSet_Ioc)
    (timeCell_disjoint hab N) (fun _ => hint.integrableOn)
  rw [timeCell_union hab N] at hp
  change (∫ t, ‖f t‖ ^ 2 ∂(volume.restrict (Ioc a b)).restrict (Ioc a b)) = _ at hp
  rw [Measure.restrict_restrict_of_subset (Subset.rfl)] at hp
  change (∫ t, ‖f t‖ ^ 2 ∂timeAverageMeasure a b) = _ at hp
  rw [norm_toLp_sq_integral hf, hp]
  apply Finset.sum_le_sum
  intro k _
  calc
    (∫ t in timeCell a b N k, ‖f t‖ ^ 2 ∂timeAverageMeasure a b) ≤
        ∫ _t in timeCell a b N k, ‖u k‖ ^ 2 ∂timeAverageMeasure a b := by
      apply integral_mono_ae hint.integrableOn (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_le_pow_left₀ (norm_nonneg _) (hu k t ht) 2
    _ = _ := by
      rw [integral_const, Measure.real, Measure.restrict_apply_univ, timeCell_measure hab N,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ (b - a) / (N + 1 : ℕ))]
      rfl

/-- The existing discrete derivative estimate gives an N-independent L²V* bound. -/
theorem eulerDualDerivativeLp_bound :
    ‖eulerDualDerivativeLp T A hω hab N F h₀‖ ^ 2 ≤
      2 * ‖F‖ ^ 2 + 2 * A.M ^ 2 * A.α⁻¹ * (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2) := by
  apply (cellwise_norm_sq_bound hab N (eulerDualDerivativePath_memLp T A hω hab N F h₀)
    (implicitEulerDualDerivative T A hω hab N F h₀) ?_).trans
    (implicitEuler_dualDerivative_bound T A hω hab N F h₀)
  intro k t ht
  rw [eulerDualDerivativePath, cellPath_on_cell hab N _ k ht]

/-- The squared H reconstruction error has order τ, not τ². In particular this
estimate includes the first jump from arbitrary H initial data. -/
theorem euler_reconstruction_pivot_gap :
    ‖eulerPivotGapLp T A hω hab N F h₀‖ ^ 2 ≤
      ((b - a) / (N + 1 : ℕ)) * (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2) := by
  let h := implicitEulerState T A hω hab N F h₀
  have hb := cellwise_norm_sq_bound hab N (eulerPivotGap_memLp T A hω hab N F h₀)
    (fun k => h ⟨k.val + 1, by omega⟩ - h ⟨k.val, by omega⟩) (by
      intro k t ht
      rw [eulerPivotGap_on_cell T A hω hab N F h₀ k ht, norm_smul]
      apply mul_le_of_le_one_left (norm_nonneg _) _
      have hτ : 0 < (b - a) / (N + 1 : ℕ) := by positivity
      have hwidth : timePartitionPoint a b N (k.val + 1) - timePartitionPoint a b N k.val =
          (b - a) / (N + 1 : ℕ) := by
        simp only [timePartitionPoint, Nat.cast_add, Nat.cast_one]
        ring
      have hlo : 0 ≤ (t - timePartitionPoint a b N k.val) / ((b - a) / (N + 1 : ℕ)) :=
        div_nonneg (sub_nonneg.mpr ht.1.le) hτ.le
      have hhi : (t - timePartitionPoint a b N k.val) / ((b - a) / (N + 1 : ℕ)) ≤ 1 :=
        (div_le_one hτ).mpr (by linarith [ht.2])
      rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith)
  apply hb.trans
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (implicitEuler_jump_bound T A hω hab N F h₀)
    (le_of_lt (implicitEuler_time_bounds hab N).1)

/-- The uniform dual derivative bound forces the reconstruction error to zero
strongly in L²V*. This supplies the identification of the two reconstructions. -/
theorem euler_reconstruction_gap_tendsto :
    Filter.Tendsto (fun N => eulerDualGapLp T A hω hab N F h₀) Filter.atTop (nhds 0) := by
  let C := Real.sqrt (2 * ‖F‖ ^ 2 + 2 * A.M ^ 2 * A.α⁻¹ *
    (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2))
  have hw : Filter.Tendsto (fun N : ℕ => (b - a) / (N + 1 : ℕ)) Filter.atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b - a)
  have hlim : Filter.Tendsto (fun N : ℕ => ((b - a) / (N + 1 : ℕ)) * C)
      Filter.atTop (nhds 0) := by
    convert hw.mul_const C using 1
    simp
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  exact (euler_reconstruction_gap T A hω hab N F h₀).trans
    (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (eulerDualDerivativeLp_bound T A hω hab N F h₀))
      (le_of_lt (implicitEuler_time_bounds hab N).1))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
