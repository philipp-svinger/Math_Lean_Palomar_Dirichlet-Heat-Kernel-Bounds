/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Reconstruction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.WeakCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Trace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Common weak limits of the Euler energy path and its continuous-dual derivative.
The initial datum is only in H; the reconstruction gap uses the same subsequence. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
  {a b : ℝ} (hab : a < b)
  (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)

/-- The right-constant Euler reconstruction as an actual L²V element. -/
def eulerConstantPathLp (N : ℕ) : Lp V 2 (timeAverageMeasure a b) :=
  (eulerConstantPath_memLp T A hω hab N F h₀).toLp
    (eulerConstantPath T A hω hab N F h₀)

/-- The discrete energy estimate bounds the Bochner energy norm, uniformly in N. -/
theorem eulerConstantPathLp_bound (N : ℕ) :
    ‖eulerConstantPathLp T A hω hab F h₀ N‖ ^ 2 ≤
      A.α⁻¹ * (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2) := by
  let : CompleteSpace V := T.completeV
  let f := eulerConstantPath T A hω hab N F h₀
  have hf := eulerConstantPath_memLp T A hω hab N F h₀
  have hn : ‖eulerConstantPathLp T A hω hab F h₀ N‖ ^ 2 =
      ∫ t, ‖f t‖ ^ 2 ∂timeAverageMeasure a b := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    change ⟪hf.toLp f t, hf.toLp f t⟫_ℝ = ‖f t‖ ^ 2
    rw [ht, real_inner_self_eq_norm_sq]
  have hint : Integrable (fun t => ‖f t‖ ^ 2) (timeAverageMeasure a b) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hp := integral_iUnion_fintype (f := fun t => ‖f t‖ ^ 2)
    (μ := timeAverageMeasure a b) (fun _ => measurableSet_Ioc)
    (timeCell_disjoint hab N) (fun _ => hint.integrableOn)
  rw [timeCell_union hab N] at hp
  change (∫ t, ‖f t‖ ^ 2 ∂(volume.restrict (Ioc a b)).restrict (Ioc a b)) = _ at hp
  rw [Measure.restrict_restrict_of_subset (Subset.rfl)] at hp
  change (∫ t, ‖f t‖ ^ 2 ∂timeAverageMeasure a b) = _ at hp
  have heq : ‖eulerConstantPathLp T A hω hab F h₀ N‖ ^ 2 =
      ∑ k : Fin (N + 1), ((b - a) / (N + 1 : ℕ)) *
        ‖implicitEuler T A hω hab N F h₀ k‖ ^ 2 := by
    rw [hn, hp]
    apply Finset.sum_congr rfl
    intro k _
    have hc : (∫ t in timeCell a b N k, ‖f t‖ ^ 2 ∂timeAverageMeasure a b) =
        ∫ _t in timeCell a b N k,
          ‖implicitEuler T A hω hab N F h₀ k‖ ^ 2 ∂timeAverageMeasure a b := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      dsimp only [f]
      rw [eulerConstantPath_on_cell T A hω hab N F h₀ k ht]
    rw [hc, integral_const, Measure.real, Measure.restrict_apply_univ,
      timeCell_measure hab N,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (b - a) / (N + 1 : ℕ))]
    rfl
  rw [heq, ← Finset.mul_sum]
  exact (implicitEuler_energy_bound T A hω hab N F h₀).2

/-- Every weak limit of the Euler pair inherits the mesh-independent L² bounds
by weak lower semicontinuity; the real liminf bounds are retained as well. -/
theorem implicitEuler_limit_bounds
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (σ : ℕ → ℕ)
    (hu : ∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
        atTop (𝓝 (ℓ u)))
    (hg : ∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerDualDerivativeLp T A hω hab (σ n) F h₀))
        atTop (𝓝 (ℓ g))) :
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ‖u‖ ^ 2 ≤ A.α⁻¹ * R ∧
    ‖g‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * A.M ^ 2 * A.α⁻¹ * R ∧
    ‖u‖ ≤ liminf (fun n => ‖eulerConstantPathLp T A hω hab F h₀ (σ n)‖) atTop ∧
    ‖g‖ ≤ liminf (fun n => ‖eulerDualDerivativeLp T A hω hab (σ n) F h₀‖) atTop := by
  let : CompleteSpace V := T.completeV
  let C := A.α⁻¹ * (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2)
  let B := 2 * ‖F‖ ^ 2 + 2 * A.M ^ 2 * A.α⁻¹ *
    (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2)
  have hα := A.α_pos
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have huN : ∀ n, ‖eulerConstantPathLp T A hω hab F h₀ (σ n)‖ ≤ Real.sqrt C :=
    fun n => Real.le_sqrt_of_sq_le (eulerConstantPathLp_bound T A hω hab F h₀ (σ n))
  have hgN : ∀ n, ‖eulerDualDerivativeLp T A hω hab (σ n) F h₀‖ ≤ Real.sqrt B :=
    fun n => Real.le_sqrt_of_sq_le (eulerDualDerivativeLp_bound T A hω hab (σ n) F h₀)
  have huB := weakLimit_norm_le_of_bound _ u hu (Real.sqrt C) (Eventually.of_forall huN)
  have hgB := weakLimit_norm_le_of_bound _ g hg (Real.sqrt B) (Eventually.of_forall hgN)
  refine ⟨?_, ?_, weakLimit_norm_le _ u hu _ huN, weakLimit_norm_le _ g hg _ hgN⟩
  · exact (pow_le_pow_left₀ (norm_nonneg u) huB 2).trans_eq (Real.sq_sqrt hC)
  · exact (pow_le_pow_left₀ (norm_nonneg g) hgB 2).trans_eq (Real.sq_sqrt hB)

/-- Arbitrary H data and L²V* forcing yield common Euler weak limits, with their
energy/derivative bounds and strong dual reconstruction-gap convergence along
that very same strictly increasing subsequence. -/
theorem implicitEuler_weak_limits :
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
          atTop (𝓝 (ℓ u))) ∧
      (∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (eulerDualDerivativeLp T A hω hab (σ n) F h₀))
          atTop (𝓝 (ℓ g))) ∧
      (∀ ℓ : (Lp V 2 (timeAverageMeasure a b) ×
          Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n),
          eulerDualDerivativeLp T A hω hab (σ n) F h₀)) atTop (𝓝 (ℓ (u, g)))) ∧
      ‖u‖ ^ 2 ≤ A.α⁻¹ * R ∧
      ‖g‖ ^ 2 ≤ 2 * ‖F‖ ^ 2 + 2 * A.M ^ 2 * A.α⁻¹ * R ∧
      ‖u‖ ≤ liminf (fun n => ‖eulerConstantPathLp T A hω hab F h₀ (σ n)‖) atTop ∧
      ‖g‖ ≤ liminf (fun n => ‖eulerDualDerivativeLp T A hω hab (σ n) F h₀‖) atTop ∧
      Tendsto (fun n => eulerDualGapLp T A hω hab (σ n) F h₀) atTop (𝓝 0) := by
  let : CompleteSpace V := T.completeV
  let : SecondCountableTopology V := T.separableV
  let C := A.α⁻¹ * (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2)
  let B := 2 * ‖F‖ ^ 2 + 2 * A.M ^ 2 * A.α⁻¹ *
    (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2)
  obtain ⟨u, g, σ, hσ, _, _, hu, hg, hpair⟩ :=
    bochnerHilbert_weak_subsequence (timeAverageMeasure a b)
      (eulerConstantPathLp T A hω hab F h₀)
      (fun N => eulerDualDerivativeLp T A hω hab N F h₀) (Real.sqrt C) (Real.sqrt B)
      (fun N => Real.le_sqrt_of_sq_le (eulerConstantPathLp_bound T A hω hab F h₀ N))
      (fun N => Real.le_sqrt_of_sq_le (eulerDualDerivativeLp_bound T A hω hab N F h₀))
  obtain ⟨huB, hgB, huL, hgL⟩ := implicitEuler_limit_bounds T A hω hab F h₀ u g σ hu hg
  exact ⟨u, g, σ, hσ, hu, hg, hpair, huB, hgB, huL, hgL,
    (euler_reconstruction_gap_tendsto T A hω hab F h₀).comp hσ.tendsto_atTop⟩

section TestAveraging

variable [CompleteSpace V]

private theorem integral_timeCell_partition {a b : ℝ} (hab : a < b) (N : ℕ)
    (g : ℝ → ℝ)
    (hg : ∀ k : Fin (N + 1), IntegrableOn g (timeCell a b N k)
      (timeAverageMeasure a b)) :
    (∫ t, g t ∂timeAverageMeasure a b) =
      ∑ k : Fin (N + 1), ∫ t in timeCell a b N k, g t
        ∂timeAverageMeasure a b := by
  have h := integral_iUnion_fintype (f := g) (μ := timeAverageMeasure a b)
    (fun _ => measurableSet_Ioc) (timeCell_disjoint hab N) hg
  rw [timeCell_union hab N] at h
  change (∫ t, g t ∂(volume.restrict (Ioc a b)).restrict (Ioc a b)) = _ at h
  rw [Measure.restrict_restrict_of_subset (Subset.rfl)] at h
  exact h

private theorem cell_sum_on_cell {E : Type*} [AddCommGroup E]
    {a b : ℝ} (hab : a < b) (N : ℕ) (f : Fin (N + 1) → ℝ → E)
    (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ timeCell a b N k) :
    (∑ j : Fin (N + 1), (timeCell a b N j).indicator (f j) t) = f k t := by
  classical
  rw [Finset.sum_eq_single k]
  · exact indicator_of_mem ht _
  · intro j _ hj
    apply indicator_of_notMem
    intro htj
    exact Set.disjoint_left.mp (timeCell_disjoint hab N hj) htj ht
  · simp

/-- The scalar Fubini step on one cell. Both factors are Bochner integrable;
the product integrand is dominated by the product of their norms. -/
private theorem cellMean_test_interchange (a b : ℝ) (N : ℕ) (k : Fin (N + 1))
    (f : ℝ → V →L[ℝ] ℝ) (φ : ℝ → V)
    (hf : IntegrableOn f (timeCell a b N k) (timeAverageMeasure a b))
    (hφ : IntegrableOn φ (timeCell a b N k) (timeAverageMeasure a b)) :
    (∫ t in timeCell a b N k, timeCellMean a b N k f (φ t)
      ∂timeAverageMeasure a b) =
    ∫ t in timeCell a b N k, f t (timeCellMean a b N k φ)
      ∂timeAverageMeasure a b := by
  have hp : Integrable (fun z : ℝ × ℝ => f z.1 (φ z.2))
      (((timeAverageMeasure a b).restrict (timeCell a b N k)).prod
        ((timeAverageMeasure a b).restrict (timeCell a b N k))) :=
    hf.op_fst_snd (by fun_prop)
      ⟨1, fun x y => by simpa only [one_mul] using x.le_opNorm y⟩ hφ
  simp only [timeCellMean, setAverage_eq, _root_.smul_apply, smul_eq_mul]
  simp_rw [ContinuousLinearMap.integral_apply hf]
  rw [integral_const_mul, ← integral_integral_swap hp]
  simp_rw [ContinuousLinearMap.integral_comp_comm _ hφ]
  rw [← integral_const_mul]
  congr 1
  funext t
  simp only [map_smul, smul_eq_mul]

/-- Averaging arbitrary L² dual forcing can be moved onto an arbitrary L²V test,
on each individual half-open cell. -/
theorem averagedForcing_test_identity_cell {a b : ℝ} (hab : a < b) (N : ℕ)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (φ : Lp V 2 (timeAverageMeasure a b)) (k : Fin (N + 1)) :
    (∫ t in timeCell a b N k, timeCellAverage a b N F t (φ t)
      ∂timeAverageMeasure a b) =
    ∫ t in timeCell a b N k, F t (timeCellAverage a b N φ t)
      ∂timeAverageMeasure a b := by
  calc
    _ = ∫ t in timeCell a b N k, timeCellMean a b N k F (φ t)
        ∂timeAverageMeasure a b := by
      apply integral_congr_ae
      filter_upwards [(timeCellAverage_on_cell hab N F).filter_mono
        ae_restrict_le, ae_restrict_mem measurableSet_Ioc] with t ht htk
      rw [ht k htk]
    _ = ∫ t in timeCell a b N k, F t (timeCellMean a b N k φ)
        ∂timeAverageMeasure a b :=
      cellMean_test_interchange a b N k F φ
        (timeCell_integrable a b N k F) (timeCell_integrable a b N k φ)
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [(timeCellAverage_on_cell hab N φ).filter_mono
        ae_restrict_le, ae_restrict_mem measurableSet_Ioc] with t ht htk
      rw [ht k htk]

/-- Exact forcing averaging identity for general L²V tests. Integrability follows
from the L² dual pairing, and the finitely many disjoint cells cover the time measure. -/
theorem averagedForcing_test_identity {a b : ℝ} (hab : a < b) (N : ℕ)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (φ : Lp V 2 (timeAverageMeasure a b)) :
    (∫ t, timeCellAverage a b N F t (φ t) ∂timeAverageMeasure a b) =
    ∫ t, F t (timeCellAverage a b N φ t) ∂timeAverageMeasure a b := by
  rw [integral_timeCell_partition hab N _
      (fun _ => (dualPair_integrable (timeCellAverage a b N F) φ).integrableOn),
    integral_timeCell_partition hab N _
      (fun _ => (dualPair_integrable F (timeCellAverage a b N φ)).integrableOn)]
  exact Finset.sum_congr rfl fun k _ => averagedForcing_test_identity_cell hab N F φ k

/-- Scalar coefficient averaging moves onto any L²V test on one cell. The only
dual-valued Bochner integral is the action on the fixed vector `v`. -/
theorem averagedForm_test_identity_cell {T : HilbertTriple V H}
    (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b) (N : ℕ)
    (v : V) (φ : Lp V 2 (timeAverageMeasure a b)) (k : Fin (N + 1)) :
    (∫ t in timeCell a b N k, A.timeAverageForm hab N k v (φ t)
      ∂timeAverageMeasure a b) =
    ∫ t in timeCell a b N k, A.form t v (timeCellAverage a b N φ t)
      ∂timeAverageMeasure a b := by
  have hi : IntegrableOn (fun t => A.formOperator t v)
      (timeCell a b N k) (timeAverageMeasure a b) :=
    Integrable.of_bound (A.formOperator_fixed_stronglyMeasurable v).aestronglyMeasurable
      (A.M * ‖v‖) (ae_of_all _ fun t => A.formOperator_bound t v)
  simp_rw [A.timeAverageForm_dual hab N k v]
  rw [cellMean_test_interchange a b N k _ φ hi (timeCell_integrable a b N k φ)]
  apply integral_congr_ae
  filter_upwards [(timeCellAverage_on_cell hab N φ).filter_mono ae_restrict_le,
    ae_restrict_mem measurableSet_Ioc] with t ht htk
  rw [ht k htk, MeasurableEnergyForm.formOperator_apply]

/-- Exact coefficient averaging identity for every cell-constant energy path and
every L²V test. In particular the cell vectors can be the actual implicit Euler
iterates. Half-open indicators fix all nodes; changing endpoint conventions is a.e.
harmless by `timePartition_endpoints_null` and `timeAverageMeasure_eq_open`. -/
theorem averagedForm_test_identity {T : HilbertTriple V H}
    (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b) (N : ℕ)
    (u : Fin (N + 1) → V) (φ : Lp V 2 (timeAverageMeasure a b)) :
    (∫ t, ∑ k : Fin (N + 1), (timeCell a b N k).indicator
      (fun t => A.timeAverageForm hab N k (u k) (φ t)) t
      ∂timeAverageMeasure a b) =
    ∫ t, A.form t
      (∑ k : Fin (N + 1), (timeCell a b N k).indicator (fun _ => u k) t)
      (timeCellAverage a b N φ t) ∂timeAverageMeasure a b := by
  classical
  have hleft (k : Fin (N + 1)) :
      (fun t => ∑ j : Fin (N + 1), (timeCell a b N j).indicator
        (fun t => A.timeAverageForm hab N j (u j) (φ t)) t)
        =ᵐ[(timeAverageMeasure a b).restrict (timeCell a b N k)]
      (fun t => A.timeAverageForm hab N k (u k) (φ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact cell_sum_on_cell hab N _ k ht
  have hright (k : Fin (N + 1)) :
      (fun t => A.form t
        (∑ j : Fin (N + 1), (timeCell a b N j).indicator (fun _ => u j) t)
        (timeCellAverage a b N φ t))
        =ᵐ[(timeAverageMeasure a b).restrict (timeCell a b N k)]
      (fun t => A.form t (u k) (timeCellMean a b N k φ)) := by
    filter_upwards [(timeCellAverage_on_cell hab N φ).filter_mono ae_restrict_le,
      ae_restrict_mem measurableSet_Ioc] with t hφ ht
    rw [cell_sum_on_cell hab N _ k ht, hφ k ht]
  rw [integral_timeCell_partition hab N _ (fun k =>
      ((A.timeAverageForm hab N k (u k)).integrable_comp
        (timeCell_integrable a b N k φ)).congr (hleft k).symm),
    integral_timeCell_partition hab N _ (fun k =>
      (A.timeAverageForm_integrable a b N k (u k) (timeCellMean a b N k φ)).congr
        (hright k).symm)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_congr_ae (hleft k), averagedForm_test_identity_cell A hab N (u k) φ k]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [cell_sum_on_cell hab N _ k ht]

end TestAveraging

/-- Scalar-measurable averaged coefficients pass to the limit against every L²V
test. Only weak energy convergence and strong convergence of the cell averages
are used; no operator-norm convergence of the coefficients is required. -/
theorem implicitEuler_form_limit
    (u : Lp V 2 (timeAverageMeasure a b)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hu : ∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
        atTop (𝓝 (ℓ u))) (φ : Lp V 2 (timeAverageMeasure a b)) :
    Tendsto (fun n => ∫ t, ∑ k : Fin (σ n + 1),
      (timeCell a b (σ n) k).indicator
        (fun t => A.timeAverageForm hab (σ n) k
          (implicitEuler T A hω hab (σ n) F h₀ k) (φ t)) t
      ∂timeAverageMeasure a b) atTop
      (𝓝 (∫ t, A.form t (u t) (φ t) ∂timeAverageMeasure a b)) := by
  let : CompleteSpace V := T.completeV
  let μ := timeAverageMeasure a b
  let uN := fun n => eulerConstantPathLp T A hω hab F h₀ (σ n)
  let C := Real.sqrt (A.α⁻¹ * (‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2))
  have hbound (n : ℕ) : ‖uN n‖ ≤ C :=
    Real.le_sqrt_of_sq_le (eulerConstantPathLp_bound T A hω hab F h₀ (σ n))
  have htest := (timeCellAverage_tendsto hab φ).comp hσ.tendsto_atTop
  have herrnorm : Tendsto (fun n => ‖timeCellAverage a b (σ n) φ - φ‖)
      atTop (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, norm_zero] using
      (htest.sub (tendsto_const_nhds (x := φ))).norm
  have herr : Tendsto (fun n => A.integratedForm μ (uN n)
      (timeCellAverage a b (σ n) φ - φ)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_)
      (by simpa using herrnorm.const_mul (A.M * C))
    rw [Real.norm_eq_abs]
    exact (A.integratedForm_bound μ _ _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbound n) A.M_nonneg) (norm_nonneg _))
  have hweak := hu ((A.integratedForm μ).flip φ)
  have hconv : Tendsto (fun n => A.integratedForm μ (uN n)
      (timeCellAverage a b (σ n) φ)) atTop (𝓝 (A.integratedForm μ u φ)) := by
    have heq (n : ℕ) : A.integratedForm μ (uN n) (timeCellAverage a b (σ n) φ) =
        A.integratedForm μ (uN n) φ +
          A.integratedForm μ (uN n) (timeCellAverage a b (σ n) φ - φ) := by
      rw [map_sub]
      ring
    simpa only [heq, ContinuousLinearMap.flip_apply, add_zero] using hweak.add herr
  have heq (n : ℕ) : (∫ t, ∑ k : Fin (σ n + 1),
      (timeCell a b (σ n) k).indicator
        (fun t => A.timeAverageForm hab (σ n) k
          (implicitEuler T A hω hab (σ n) F h₀ k) (φ t)) t ∂μ) =
      A.integratedForm μ (uN n) (timeCellAverage a b (σ n) φ) := by
    rw [averagedForm_test_identity A hab (σ n), A.integratedForm_apply]
    apply integral_congr_ae
    filter_upwards [(eulerConstantPath_memLp T A hω hab (σ n) F h₀).coeFn_toLp]
      with t ht
    change A.form t (eulerConstantPath T A hω hab (σ n) F h₀ t) _ =
      A.form t (uN n t) _
    rw [show uN n t = eulerConstantPath T A hω hab (σ n) F h₀ t from ht]
  rw [← A.integratedForm_apply]
  exact hconv.congr' (Eventually.of_forall fun n => (heq n).symm)

private def dualTest {μ : Measure ℝ} (φ : Lp V 2 μ) :
    Lp (V →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t, f t (φ t) ∂μ
      map_add' := by
        intro f g
        have heq : (fun t => (f + g) t (φ t)) =ᵐ[μ]
            (fun t => f t (φ t) + g t (φ t)) := by
          filter_upwards [Lp.coeFn_add f g] with t ht
          simp only [ht, Pi.add_apply, _root_.add_apply]
        rw [integral_congr_ae heq,
          integral_add (dualPair_integrable f φ) (dualPair_integrable g φ)]
      map_smul' := by
        intro c f
        have heq : (fun t => (c • f) t (φ t)) =ᵐ[μ]
            (fun t => c • (f t (φ t))) := by
          filter_upwards [Lp.coeFn_smul c f] with t ht
          simp [ht]
        rw [integral_congr_ae heq, integral_smul]
        rfl }
    ‖φ‖ (fun f => by
      change ‖∫ t, f t (φ t) ∂μ‖ ≤ ‖φ‖ * ‖f‖
      simpa only [Real.norm_eq_abs, mul_comm] using dualPair_integral_bound f φ)

private theorem dualTest_separates [CompleteSpace V] {μ : Measure ℝ}
    (f : Lp (V →L[ℝ] ℝ) 2 μ)
    (hf : ∀ φ : Lp V 2 μ, dualTest φ f = 0) : f = 0 := by
  let R := (InnerProductSpace.toDual ℝ V).symm.toLinearIsometry.toContinuousLinearMap
  let q := R.compLp f
  have hi : ⟪q, q⟫_ℝ = dualTest q f := by
    rw [L2.inner_def]
    change (∫ t, ⟪q t, q t⟫_ℝ ∂μ) = ∫ t, f t (q t) ∂μ
    apply integral_congr_ae
    filter_upwards [R.coeFn_compLp f] with t ht
    rw [show q t = (InnerProductSpace.toDual ℝ V).symm (f t) from ht]
    exact InnerProductSpace.toDual_symm_apply
  have hq : q = 0 := inner_self_eq_zero.mp (hi.trans (hf q))
  apply Lp.ext
  filter_upwards [R.coeFn_compLp f, Lp.coeFn_zero V 2 μ,
    Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ] with t ht hzero hzero'
  rw [show R.compLp f = 0 from hq, hzero] at ht
  have hz : f t = 0 := (InnerProductSpace.toDual ℝ V).symm.injective
    (by
      rw [map_zero]
      change R (f t) = 0
      simpa only [Pi.zero_apply] using ht.symm)
  simp only [hz, hzero', Pi.zero_apply]

private theorem implicitEuler_discrete_pairing (N : ℕ)
    (φ : Lp V 2 (timeAverageMeasure a b)) :
    letI : CompleteSpace V := T.completeV
    dualTest φ (eulerDualDerivativeLp T A hω hab N F h₀) =
      dualTest φ (timeCellAverage a b N F) -
      ∫ t, ∑ k : Fin (N + 1), (timeCell a b N k).indicator
        (fun t => A.timeAverageForm hab N k
          (implicitEuler T A hω hab N F h₀ k) (φ t)) t
        ∂timeAverageMeasure a b := by
  let : CompleteSpace V := T.completeV
  classical
  have hint : Integrable (fun t => ∑ k : Fin (N + 1),
      (timeCell a b N k).indicator
        (fun t => A.timeAverageForm hab N k
          (implicitEuler T A hω hab N F h₀ k) (φ t)) t)
      (timeAverageMeasure a b) := by
    apply integrable_finsetSum
    intro k _
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    exact (A.timeAverageForm hab N k (implicitEuler T A hω hab N F h₀ k)).integrable_comp
      (timeCell_integrable a b N k φ)
  have hae : (fun t => eulerDualDerivativeLp T A hω hab N F h₀ t (φ t))
      =ᵐ[timeAverageMeasure a b]
      (fun t => timeCellAverage a b N F t (φ t) -
        ∑ k : Fin (N + 1), (timeCell a b N k).indicator
          (fun t => A.timeAverageForm hab N k
            (implicitEuler T A hω hab N F h₀ k) (φ t)) t) := by
    filter_upwards [(eulerDualDerivativePath_memLp T A hω hab N F h₀).coeFn_toLp,
      timeCellAverage_on_cell hab N F,
      (show ∀ᵐ t ∂timeAverageMeasure a b, t ∈ Ioc a b from
        ae_restrict_mem measurableSet_Ioc)] with t hd hF ht
    rw [← timeCell_union hab N] at ht
    obtain ⟨k, hk⟩ := mem_iUnion.mp ht
    change eulerDualDerivativeLp T A hω hab N F h₀ t = _ at hd
    rw [hd, eulerDualDerivativePath, cell_sum_on_cell hab N _ k hk,
      hF k hk, cell_sum_on_cell hab N _ k hk]
    rfl
  change (∫ t, eulerDualDerivativeLp T A hω hab N F h₀ t (φ t)
    ∂timeAverageMeasure a b) = _
  rw [integral_congr_ae hae,
    integral_sub (dualPair_integrable (timeCellAverage a b N F) φ) hint]
  rfl

/-- Every common Euler weak limit satisfies the measurable-time operator equation
against all L²V tests. Dual separation identifies the L²V* derivative candidate,
and the vector-valued a.e. identity supplies one common full-measure set. -/
theorem implicitEuler_limit_operator_equation
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hu : ∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
        atTop (𝓝 (ℓ u)))
    (hg : ∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerDualDerivativeLp T A hω hab (σ n) F h₀))
        atTop (𝓝 (ℓ g))) :
    g = F - A.timeAction (timeAverageMeasure a b) u ∧
    (∀ φ : Lp V 2 (timeAverageMeasure a b),
      (∫ t, g t (φ t) ∂timeAverageMeasure a b) +
        (∫ t, A.form t (u t) (φ t) ∂timeAverageMeasure a b) =
        ∫ t, F t (φ t) ∂timeAverageMeasure a b) ∧
    (∀ᵐ t ∂timeAverageMeasure a b, g t = F t - A.formOperator t (u t)) := by
  let : CompleteSpace V := T.completeV
  let μ := timeAverageMeasure a b
  have htest (φ : Lp V 2 μ) : dualTest φ g =
      dualTest φ F - A.integratedForm μ u φ := by
    have hF := ((dualTest φ).continuous.tendsto F).comp
      ((timeCellAverage_dual_tendsto hab F).comp hσ.tendsto_atTop)
    have hform := implicitEuler_form_limit T A hω hab F h₀ u σ hσ hu φ
    rw [← A.integratedForm_apply] at hform
    have hright := hF.sub hform
    have hright' : Tendsto (fun n => dualTest φ
        (eulerDualDerivativeLp T A hω hab (σ n) F h₀)) atTop
        (𝓝 (dualTest φ F - A.integratedForm μ u φ)) :=
      hright.congr' (Eventually.of_forall fun n =>
        (implicitEuler_discrete_pairing T A hω hab F h₀ (σ n) φ).symm)
    exact tendsto_nhds_unique (hg (dualTest φ)) hright'
  have heq : g = F - A.timeAction μ u := by
    apply sub_eq_zero.mp
    apply dualTest_separates
    intro φ
    rw [map_sub, map_sub, htest]
    have ha : dualTest φ (A.timeAction μ u) = A.integratedForm μ u φ := rfl
    rw [ha]
    ring
  refine ⟨heq, ?_, ?_⟩
  · intro φ
    have h := htest φ
    rw [A.integratedForm_apply] at h
    change (∫ t, g t (φ t) ∂μ) =
      (∫ t, F t (φ t) ∂μ) - (∫ t, A.form t (u t) (φ t) ∂μ) at h
    linarith
  · filter_upwards [Lp.coeFn_sub F (A.timeAction μ u), A.timeAction_apply_ae u] with t ht ha
    change (A.timeAction μ u) t = A.formOperator t (u t) at ha
    simp only [heq, ht, Pi.sub_apply, ha]

-- Abstract the measure equality before eliminating it. Rewriting concrete Lp
-- transports inside the long Euler proof makes kernel checking expand them
-- repeatedly and exhaust memory; these small lemmas keep the transports opaque.
open scoped ContDiff in
private theorem energyDerivative_transport {μ : Measure ℝ}
    (hμ : μ = volume.restrict (Ioo a b))
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ)
    (hw : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ v : V,
      -(∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂μ) =
        ∫ t, η t * g t v ∂μ) :
    HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g) := by
  subst μ
  exact hw

private theorem energyTrace_transport (hab : a < b) {μ : Measure ℝ}
    (hμ : μ = volume.restrict (Ioo a b))
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ)
    (hw : HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g)) :
    ∃ (h : ℝ → H) (G : ℝ → V →L[ℝ] ℝ),
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[μ] (fun t => T.inclusion (u t)) ∧
      AbsolutelyContinuousOnInterval G a b ∧
      (∀ t ∈ Icc a b, T.pivot (h t) = G t) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
        G t - G r = ∫ τ in r..t, g τ := by
  subst μ
  exact energy_timeTrace T a b hab u g hw

private theorem energyClass_of_derivative (I : Set ℝ)
    (u : Lp V 2 (volume.restrict I))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (hw : HasEnergyTimeDerivative T I u g) :
    (u, g) ∈ EnergyTimeClass T I := hw

-- The compact-test passage contains the full reconstruction calculation.
set_option maxHeartbeats 800000 in
-- The weak time-derivative limit requires elaborating the paired convergence results.
/-- Compact time tests pass through the Euler weak limits using the strongly
vanishing dual reconstruction gap. The initial value is not asserted here. -/
theorem implicitEuler_limit_timeDerivative
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hu : ∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
        atTop (𝓝 (ℓ u)))
    (hg : ∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerDualDerivativeLp T A hω hab (σ n) F h₀))
        atTop (𝓝 (ℓ g))) :
    HasEnergyTimeDerivative T (Ioo a b)
      ((timeAverageMeasure_eq_open a b) ▸ u)
      ((timeAverageMeasure_eq_open a b) ▸ g) := by
  apply energyDerivative_transport T (timeAverageMeasure_eq_open a b)
  intro η hη hηc hηI v
  let μ := timeAverageMeasure a b
  have hη₂ : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  have hdη₂ : MemLp (deriv η) 2 μ :=
    ((contDiff_infty_iff_deriv.mp hη).2.continuous.memLp_of_hasCompactSupport
      hηc.deriv).mono_measure Measure.restrict_le_self
  have hW : MemLp (fun t => η t • v) 2 μ := hη₂.smul (memLp_top_const v)
  have hdW : MemLp (fun t => deriv η t • v) 2 μ := hdη₂.smul (memLp_top_const v)
  let W := hW.toLp (fun t => η t • v)
  let dW := hdW.toLp (fun t => deriv η t • v)
  let L := (T.pivotCLM.comp T.inclusion).compLpL 2 μ
  have heval (f : Lp (V →L[ℝ] ℝ) 2 μ) :
      dualTest W f = ∫ t, η t * f t v ∂μ := by
    apply integral_congr_ae
    filter_upwards [hW.coeFn_toLp] with t ht
    simp [W, ht]
  have hdeval (f : Lp V 2 μ) :
      dualTest dW (L f) = ∫ t, deriv η t * T.pivot (T.inclusion (f t)) v ∂μ := by
    apply integral_congr_ae
    filter_upwards [hdW.coeFn_toLp,
      (T.pivotCLM.comp T.inclusion).coeFn_compLpL f] with t ht hf
    simp [dW, ht, L, hf]
  have hdiscrete (N : ℕ) :
      dualTest dW (L (eulerConstantPathLp T A hω hab F h₀ N)) +
        dualTest dW (eulerDualGapLp T A hω hab N F h₀) =
        -dualTest W (eulerDualDerivativeLp T A hω hab N F h₀) := by
    rw [← map_add]
    have hl : dualTest dW (L (eulerConstantPathLp T A hω hab F h₀ N) +
        eulerDualGapLp T A hω hab N F h₀) =
        ∫ t, T.pivotCLM (eulerAffinePath T A hω hab N F h₀ t) v * deriv η t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hdW.coeFn_toLp,
        Lp.coeFn_add (L (eulerConstantPathLp T A hω hab F h₀ N))
          (eulerDualGapLp T A hω hab N F h₀),
        (T.pivotCLM.comp T.inclusion).coeFn_compLpL
          (eulerConstantPathLp T A hω hab F h₀ N),
        (eulerConstantPath_memLp T A hω hab N F h₀).coeFn_toLp,
        (eulerDualGap_memLp T A hω hab N F h₀).coeFn_toLp] with t ht hadd hL huN hgap
      change (eulerConstantPathLp T A hω hab F h₀ N) t = _ at huN
      change (eulerDualGapLp T A hω hab N F h₀) t = _ at hgap
      change (L (eulerConstantPathLp T A hω hab F h₀ N)) t = _ at hL
      simp only [dW, ht, hadd, Pi.add_apply, _root_.add_apply, map_smul, smul_eq_mul]
      rw [hL, huN, hgap]
      simp only [ContinuousLinearMap.comp_apply, eulerDualGap, eulerPivotGap, map_sub,
        _root_.sub_apply]
      ring
    have hr : dualTest W (eulerDualDerivativeLp T A hω hab N F h₀) =
        ∫ t, eulerDualDerivativePath T A hω hab N F h₀ t v * η t ∂μ := by
      rw [heval]
      apply integral_congr_ae
      filter_upwards [(eulerDualDerivativePath_memLp T A hω hab N F h₀).coeFn_toLp]
        with t ht
      change (eulerDualDerivativeLp T A hω hab N F h₀) t = _ at ht
      rw [ht, mul_comm]
    rw [hl, hr]
    have ha : η a = 0 := image_eq_zero_of_notMem_tsupport
      (fun ha => (hηI ha).1.false)
    have hb : η b = 0 := image_eq_zero_of_notMem_tsupport
      (fun hb => (hηI hb).2.false)
    simpa only [intervalIntegral.integral_of_le hab.le, μ, timeAverageMeasure] using
      eulerAffinePath_test T A hω hab N F h₀ η (hη.of_le (by simp)) ha hb v
  have hleft := hu ((dualTest dW).comp L)
  have hgap := ((dualTest dW).continuous.tendsto 0).comp
    ((euler_reconstruction_gap_tendsto T A hω hab F h₀).comp hσ.tendsto_atTop)
  have hright := (hg (dualTest W)).neg
  have heq := tendsto_nhds_unique (hleft.add hgap)
    (hright.congr' (Eventually.of_forall fun n => (hdiscrete (σ n)).symm))
  simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at heq
  rw [heval, hdeval] at heq
  exact neg_eq_iff_eq_neg.mpr heq

/-- The actual Euler limit lies in W, solves the full variational equation,
and has a continuous H representative on the closed interval. -/
theorem implicitEuler_limit_energyClass
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hu : ∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
        atTop (𝓝 (ℓ u)))
    (hg : ∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerDualDerivativeLp T A hω hab (σ n) F h₀))
        atTop (𝓝 (ℓ g))) :
    (((timeAverageMeasure_eq_open a b) ▸ u),
      ((timeAverageMeasure_eq_open a b) ▸ g)) ∈ EnergyTimeClass T (Ioo a b) ∧
    g = F - A.timeAction (timeAverageMeasure a b) u ∧
    (∀ φ : Lp V 2 (timeAverageMeasure a b),
      (∫ t, g t (φ t) ∂timeAverageMeasure a b) +
        (∫ t, A.form t (u t) (φ t) ∂timeAverageMeasure a b) =
        ∫ t, F t (φ t) ∂timeAverageMeasure a b) ∧
    (∀ᵐ t ∂timeAverageMeasure a b, g t = F t - A.formOperator t (u t)) ∧
    ∃ (h : ℝ → H) (G : ℝ → V →L[ℝ] ℝ),
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (u t)) ∧
      AbsolutelyContinuousOnInterval G a b ∧
      (∀ t ∈ Icc a b, T.pivot (h t) = G t) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
        G t - G r = ∫ τ in r..t, g τ := by
  have hw := implicitEuler_limit_timeDerivative T A hω hab F h₀ u g σ hσ hu hg
  obtain ⟨heq, htest, hae⟩ :=
    implicitEuler_limit_operator_equation T A hω hab F h₀ u g σ hσ hu hg
  refine ⟨energyClass_of_derivative T (Ioo a b) _ _ hw, heq, htest, hae, ?_⟩
  exact energyTrace_transport T hab (timeAverageMeasure_eq_open a b) u g hw

end MathLeanDirichletHeatKernelBounds.Internal.Variational
