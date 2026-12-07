/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Pairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Order.Interval.Set.Union

/-! Uniform time partitions and Bochner cell averages. The index `N` denotes `N + 1`
cells, so every member of the approximation sequence has positive cell width. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal RealInnerProductSpace InnerProductSpace Function Topology
  BoundedContinuousFunction

/-- The nodes of the uniform partition into `N + 1` cells. -/
def timePartitionPoint (a b : ℝ) (N k : ℕ) : ℝ :=
  a + (k : ℝ) * ((b - a) / (N + 1 : ℕ))

/-- Half-open cells assign every internal node to its left cell. -/
abbrev timeCell (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) : Set ℝ :=
  Ioc (timePartitionPoint a b N k) (timePartitionPoint a b N (k + 1))

/-- The time measure; the right endpoint has zero mass. -/
def timeAverageMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioc a b)

private theorem width_pos {a b : ℝ} (hab : a < b) (N : ℕ) :
    0 < (b - a) / (N + 1 : ℕ) := by positivity

private theorem point_mono {a b : ℝ} (hab : a < b) (N : ℕ) :
    Monotone (timePartitionPoint a b N) := by
  intro i j hij
  dsimp [timePartitionPoint]
  gcongr

private theorem point_zero (a b : ℝ) (N : ℕ) : timePartitionPoint a b N 0 = a := by
  simp [timePartitionPoint]

private theorem point_last (a b : ℝ) (N : ℕ) : timePartitionPoint a b N (N + 1) = b := by
  simp only [timePartitionPoint]
  have hn : (N + 1 : ℕ) ≠ 0 := by omega
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
  ring

private theorem cell_subset {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1)) :
    timeCell a b N k ⊆ Ioc a b := by
  apply Ioc_subset_Ioc
  · simpa only [point_zero] using point_mono hab N (Nat.zero_le k)
  · simpa only [point_last] using point_mono hab N (show k.val + 1 ≤ N + 1 by omega)

/-- The finite uniform cells partition the time interval exactly. -/
theorem timeCell_union {a b : ℝ} (hab : a < b) (N : ℕ) :
    (⋃ k : Fin (N + 1), timeCell a b N k) = Ioc a b := by
  apply Subset.antisymm
  · exact iUnion_subset fun k => cell_subset hab N k
  · have h := Ioc_subset_biUnion_Ioc (N + 1) (timePartitionPoint a b N)
    rw [point_zero, point_last] at h
    intro t ht
    obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp (h ht)
    exact mem_iUnion.mpr ⟨⟨k, Finset.mem_range.mp hk⟩, htk⟩

/-- Distinct cells are disjoint, including at internal partition nodes. -/
theorem timeCell_disjoint {a b : ℝ} (hab : a < b) (N : ℕ) :
    Pairwise (Disjoint on (timeCell a b N)) := by
  intro i j hij
  have hordered : ∀ i j : Fin (N + 1), i < j →
      Disjoint (timeCell a b N i) (timeCell a b N j) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro t hi hj
    have hp := point_mono hab N (show i.val + 1 ≤ j.val by exact h)
    exact (not_lt_of_ge (hi.2.trans hp)) hj.1
  rcases lt_or_gt_of_ne hij with h | h
  · exact hordered i j h
  · exact (hordered j i h).symm

/-- Each cell has the prescribed width, also for the restricted time measure. -/
theorem timeCell_measure {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1)) :
    timeAverageMeasure a b (timeCell a b N k) =
      ENNReal.ofReal ((b - a) / (N + 1 : ℕ)) := by
  rw [timeAverageMeasure, Measure.restrict_apply (show MeasurableSet (timeCell a b N k)
    from measurableSet_Ioc), inter_eq_left.mpr (cell_subset hab N k)]
  rw [timeCell, Real.volume_Ioc]
  congr 1
  simp only [timePartitionPoint, Nat.cast_add, Nat.cast_one]
  ring

/-- Open and half-open interval endpoint conventions give the same time measure. -/
theorem timeAverageMeasure_eq_open (a b : ℝ) :
    timeAverageMeasure a b = volume.restrict (Ioo a b) := by
  exact restrict_Ioo_eq_restrict_Ioc.symm

/-- The finite set of partition endpoints is Lebesgue null. -/
theorem timePartition_endpoints_null (a b : ℝ) (N : ℕ) :
    volume (Set.range (fun k : Fin (N + 2) => timePartitionPoint a b N k)) = 0 :=
  (Set.finite_range _).measure_zero volume

instance instIsFiniteMeasureTimeAverageMeasure (a b : ℝ) :
    IsFiniteMeasure (timeAverageMeasure a b) := by
  dsimp [timeAverageMeasure]
  infer_instance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The Bochner mean of a path on a uniform cell. -/
def timeCellMean (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) (f : ℝ → E) : E :=
  ⨍ t in timeCell a b N k, f t ∂timeAverageMeasure a b

/-- The averaging operator as an actual element of the interval L² space. -/
def timeCellAverage (a b : ℝ) (N : ℕ)
    (f : Lp E 2 (timeAverageMeasure a b)) : Lp E 2 (timeAverageMeasure a b) :=
  ∑ k : Fin (N + 1), indicatorConstLp (s := timeCell a b N k)
    2 measurableSet_Ioc (measure_ne_top _ _)
    (timeCellMean a b N k f)

omit [CompleteSpace E] in
/-- Its representative is piecewise constant, with value zero outside the cells. -/
theorem timeCellAverage_coeFn [_completeE : CompleteSpace E]
    (a b : ℝ) (N : ℕ)
    (f : Lp E 2 (timeAverageMeasure a b)) :
    (timeCellAverage a b N f : ℝ → E) =ᵐ[timeAverageMeasure a b]
      fun t => ∑ k : Fin (N + 1), (timeCell a b N k).indicator
        (fun _ => timeCellMean a b N k f) t := by
  unfold timeCellAverage
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have h := (eventuallyEq_sum (s := Finset.univ) fun k _ =>
      (indicatorConstLp_coeFn (s := timeCell a b N k)
        (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _)
        (p := 2) (μ := timeAverageMeasure a b) (c := timeCellMean a b N k f)))
  filter_upwards [h] with t ht
  simpa only [Finset.sum_apply] using ht

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Every L² path is Bochner integrable on every cell. -/
theorem timeCell_integrable [_normedE : NormedSpace ℝ E] [_completeE : CompleteSpace E]
    (a b : ℝ) (N : ℕ) (k : Fin (N + 1))
    (f : Lp E 2 (timeAverageMeasure a b)) :
    IntegrableOn (f : ℝ → E) (timeCell a b N k) (timeAverageMeasure a b) :=
  integrableOn_Lp_of_measure_ne_top f (by norm_num) (measure_ne_top _ _)

omit [CompleteSpace E] in
/-- Each cell mean is the inverse width times the Bochner integral. -/
theorem timeCellMean_eq [_completeE : CompleteSpace E]
    {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1))
    (f : ℝ → E) :
    timeCellMean a b N k f = ((b - a) / (N + 1 : ℕ))⁻¹ •
      ∫ t in timeCell a b N k, f t ∂timeAverageMeasure a b := by
  rw [timeCellMean, setAverage_eq, measureReal_def, timeCell_measure hab,
    ENNReal.toReal_ofReal (width_pos hab N).le]

/-- The normalized cell integral uses the original Lebesgue measure, with no point sampling. -/
theorem timeCellMean_eq_volume {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1))
    (f : ℝ → E) :
    timeCellMean a b N k f = ((b - a) / (N + 1 : ℕ))⁻¹ •
      ∫ t in timeCell a b N k, f t := by
  rw [timeCellMean_eq hab, timeAverageMeasure,
    restrict_restrict_of_subset (cell_subset hab N k)]

omit [CompleteSpace E] in
/-- Removing both endpoints from an individual cell does not change its Bochner mean. -/
theorem timeCellMean_eq_openCell [_completeE : CompleteSpace E]
    (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) (f : ℝ → E) :
    timeCellMean a b N k f =
      ⨍ t in Ioo (timePartitionPoint a b N k) (timePartitionPoint a b N (k.val + 1)),
        f t ∂timeAverageMeasure a b := by
  unfold timeCellMean
  exact setAverage_congr ((Ioo_ae_eq_Ioc (μ := volume)).symm.filter_mono ae_restrict_le)

/-- Averaging preserves the Bochner integral on each individual cell. -/
theorem timeCellAverage_integral_cell {a b : ℝ} (hab : a < b) (N : ℕ)
    (f : Lp E 2 (timeAverageMeasure a b)) (j : Fin (N + 1)) :
    ∫ t in timeCell a b N j, timeCellAverage a b N f t ∂timeAverageMeasure a b =
      ∫ t in timeCell a b N j, f t ∂timeAverageMeasure a b := by
  unfold timeCellAverage
  rw [integral_congr_ae ((Lp.coeFn_fun_finsetSum _ _).filter_mono
    ae_restrict_le)]
  rw [integral_finsetSum _ (fun k _ => timeCell_integrable a b N j
    (indicatorConstLp (s := timeCell a b N k) 2 measurableSet_Ioc
      (measure_ne_top _ _) (timeCellMean a b N k f)))]
  simp_rw [setIntegral_indicatorConstLp measurableSet_Ioc measurableSet_Ioc]
  rw [Finset.sum_eq_single j]
  · rw [inter_self]
    exact measure_smul_setAverage _ (measure_ne_top _ _)
  · intro k _ hkj
    rw [Set.disjoint_iff_inter_eq_empty.mp (timeCell_disjoint hab N hkj)]
    simp
  · simp

/-- Summing the cell identities preserves the Bochner integral over the whole interval. -/
theorem timeCellAverage_integral {a b : ℝ} (hab : a < b) (N : ℕ)
    (f : Lp E 2 (timeAverageMeasure a b)) :
    ∫ t, timeCellAverage a b N f t ∂timeAverageMeasure a b =
      ∫ t, f t ∂timeAverageMeasure a b := by
  have hpartition (g : Lp E 2 (timeAverageMeasure a b)) :
      ∫ t, g t ∂timeAverageMeasure a b =
        ∑ k : Fin (N + 1), ∫ t in timeCell a b N k, g t ∂timeAverageMeasure a b := by
    have h := integral_iUnion_fintype (f := (g : ℝ → E))
      (μ := timeAverageMeasure a b) (fun _ => measurableSet_Ioc)
      (timeCell_disjoint hab N) (fun k => timeCell_integrable a b N k g)
    rw [timeCell_union hab N] at h
    change (∫ t, g t ∂(volume.restrict (Ioc a b)).restrict (Ioc a b)) = _ at h
    rw [restrict_restrict_of_subset (Subset.rfl)] at h
    exact h
  rw [hpartition, hpartition]
  exact Finset.sum_congr rfl fun k _ => timeCellAverage_integral_cell hab N f k

/-- The L² representative agrees almost everywhere with the mean on each cell. -/
theorem timeCellAverage_on_cell {a b : ℝ} (hab : a < b) (N : ℕ)
    (f : Lp E 2 (timeAverageMeasure a b)) :
    ∀ᵐ t ∂timeAverageMeasure a b, ∀ j : Fin (N + 1), t ∈ timeCell a b N j →
      timeCellAverage a b N f t = timeCellMean a b N j f := by
  filter_upwards [timeCellAverage_coeFn a b N f] with t ht j hj
  rw [ht, Finset.sum_eq_single j]
  · exact indicator_of_mem hj _
  · intro k _ hkj
    apply indicator_of_notMem
    intro hk
    exact Set.disjoint_left.mp (timeCell_disjoint hab N hkj) hk hj
  · simp

omit [CompleteSpace E] in
/-- Means depend only on the almost everywhere class of the input. -/
theorem timeCellMean_congr [_completeE : CompleteSpace E]
    (a b : ℝ) (N : ℕ) (k : Fin (N + 1)) {f g : ℝ → E}
    (hfg : f =ᵐ[timeAverageMeasure a b] g) :
    timeCellMean a b N k f = timeCellMean a b N k g :=
  average_congr (hfg.filter_mono ae_restrict_le)

/-- Averaging commutes with subtraction of arbitrary L² paths. -/
theorem timeCellAverage_sub (a b : ℝ) (N : ℕ)
    (f g : Lp E 2 (timeAverageMeasure a b)) :
    timeCellAverage a b N (f - g) = timeCellAverage a b N f - timeCellAverage a b N g := by
  unfold timeCellAverage
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [indicatorConstLp_sub]
  congr 1
  rw [timeCellMean_congr a b N k (Lp.coeFn_sub f g)]
  exact setAverage_sub (timeCell_integrable a b N k f) (timeCell_integrable a b N k g)

private theorem mean_norm_sub_le {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1))
    {f : ℝ → E} (hf : IntegrableOn f (timeCell a b N k) (timeAverageMeasure a b))
    (c : E) {ε : ℝ} (_hε : 0 ≤ ε)
    (hbound : ∀ t ∈ timeCell a b N k, ‖f t - c‖ ≤ ε) :
    ‖timeCellMean a b N k f - c‖ ≤ ε := by
  have hm : timeAverageMeasure a b (timeCell a b N k) ≠ 0 := by
    rw [timeCell_measure hab]
    exact (ENNReal.ofReal_pos.mpr (width_pos hab N)).ne'
  have hconst := setAverage_const (μ := timeAverageMeasure a b) hm (measure_ne_top _ _) c
  rw [timeCellMean, ← hconst, ← setAverage_sub hf (integrable_const c)]
  rw [setAverage_eq, norm_smul, Real.norm_eq_abs]
  simp only [Pi.sub_apply]
  have hreal : 0 < (timeAverageMeasure a b).real (timeCell a b N k) :=
    ENNReal.toReal_pos hm (measure_ne_top _ _)
  rw [abs_of_pos (inv_pos.mpr hreal)]
  have hb : ∀ᵐ t ∂(timeAverageMeasure a b).restrict (timeCell a b N k),
      ‖f t - c‖ ≤ ε := (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hbound t ht
  have hi := norm_integral_le_of_norm_le_const hb
  rw [measureReal_restrict_apply_univ] at hi
  calc
    _ ≤ ((timeAverageMeasure a b).real (timeCell a b N k))⁻¹ *
        (ε * (timeAverageMeasure a b).real (timeCell a b N k)) :=
      mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hreal.le)
    _ = ε := by field_simp

private theorem cell_dist_le {a b : ℝ} (_hab : a < b) (N : ℕ) (k : Fin (N + 1))
    {s t : ℝ} (hs : s ∈ timeCell a b N k) (ht : t ∈ timeCell a b N k) :
    dist s t ≤ (b - a) / (N + 1 : ℕ) := by
  rw [Real.dist_eq, abs_le]
  have hw : timePartitionPoint a b N (k.val + 1) - timePartitionPoint a b N k =
      (b - a) / (N + 1 : ℕ) := by
    simp only [timePartitionPoint, Nat.cast_add, Nat.cast_one]
    ring
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

section Hilbert

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]

/-- Cell averages are the L² orthogonal projection onto the cell-constant paths. -/
theorem timeCellAverage_inner {a b : ℝ} (hab : a < b) (N : ℕ)
    (f g : Lp B 2 (timeAverageMeasure a b)) :
    ⟪timeCellAverage a b N f, timeCellAverage a b N g⟫_ℝ =
      ⟪timeCellAverage a b N f, g⟫_ℝ := by
  unfold timeCellAverage at *
  rw [sum_inner, sum_inner]
  apply Finset.sum_congr rfl
  intro k _
  rw [L2.inner_indicatorConstLp_eq_inner_setIntegral,
    L2.inner_indicatorConstLp_eq_inner_setIntegral]
  congr 1
  exact timeCellAverage_integral_cell hab N g k

/-- Uniform-cell averaging is an L² contraction, for energy and dual Hilbert values alike. -/
theorem timeCellAverage_contraction {a b : ℝ} (hab : a < b) (N : ℕ)
    (f : Lp B 2 (timeAverageMeasure a b)) :
    ‖timeCellAverage a b N f‖ ≤ ‖f‖ := by
  have h := (real_inner_le_norm (timeCellAverage a b N f) f)
  rw [← timeCellAverage_inner hab N f f, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (timeCellAverage a b N f), norm_nonneg f]

private theorem continuous_average_tendsto {a b : ℝ} (hab : a < b)
    (c : ℝ →ᵇ B) :
    Tendsto (fun N => timeCellAverage a b N (BoundedContinuousFunction.toLp 2
      (timeAverageMeasure a b) ℝ c)) atTop
      (𝓝 (BoundedContinuousFunction.toLp 2 (timeAverageMeasure a b) ℝ c)) := by
  let f := BoundedContinuousFunction.toLp 2 (timeAverageMeasure a b) ℝ c
  have hcoe : (f : ℝ → B) =ᵐ[timeAverageMeasure a b] c :=
    BoundedContinuousFunction.coeFn_toLp 2 (timeAverageMeasure a b) ℝ c
  have huc : UniformContinuousOn c (Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous c.continuous.continuousOn
  have hw : Tendsto (fun N : ℕ => (b - a) / (N + 1 : ℕ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (b - a)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let C : ℝ := (measureUnivNNReal (timeAverageMeasure a b) : ℝ) ^ ((2 : ENNReal).toReal)⁻¹
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  let η := ε / (C + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp huc η hη
  filter_upwards [hw.eventually (gt_mem_nhds hδ)] with N hN
  rw [dist_eq_norm]
  have hbound : ∀ᵐ t ∂timeAverageMeasure a b, ‖(timeCellAverage a b N f - f) t‖ ≤ η := by
    filter_upwards [Lp.coeFn_sub (timeCellAverage a b N f) f, hcoe,
      timeCellAverage_on_cell hab N f, ae_restrict_mem (μ := volume) measurableSet_Ioc]
      with t hsub ht hf htJ
    have htU : t ∈ ⋃ k : Fin (N + 1), timeCell a b N k := by
      rwa [timeCell_union hab N]
    obtain ⟨k, htk⟩ := mem_iUnion.mp htU
    rw [hsub, Pi.sub_apply, hf k htk, ht, timeCellMean_congr a b N k hcoe]
    apply mean_norm_sub_le hab N k
      ((timeCell_integrable a b N k f).congr (hcoe.filter_mono ae_restrict_le)) (c t) hη.le
    intro s hs
    rw [← dist_eq_norm]
    exact (hosc s (Ioc_subset_Icc_self (cell_subset hab N k hs))
      t (Ioc_subset_Icc_self htJ) ((cell_dist_le hab N k hs htk).trans_lt hN)).le
  have hnorm : ‖timeCellAverage a b N f - f‖ ≤ C * η :=
    Lp.norm_le_of_ae_bound hη.le hbound
  have heq : (C + 1) * η = ε := by
    dsimp [η]
    field_simp
  exact hnorm.trans_lt (by nlinarith)

/-- The uniform-cell means converge strongly in L² to every energy or dual test path.
The proof first uses uniform continuity on the compact time interval, then continuous
function density and the contraction estimate. -/
theorem timeCellAverage_tendsto {a b : ℝ} (hab : a < b)
    (f : Lp B 2 (timeAverageMeasure a b)) :
    Tendsto (fun N => timeCellAverage a b N f) atTop (𝓝 f) := by
  let : (timeAverageMeasure a b).WeaklyRegular :=
    Measure.WeaklyRegular.restrict_of_measure_ne_top (by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_ne_top)
  have hdense := BoundedContinuousFunction.toLp_denseRange B
    (timeAverageMeasure a b) ℝ (p := 2) (by norm_num)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨c, hc⟩ := hdense.exists_dist_lt f (show 0 < ε / 3 by positivity)
  let g := BoundedContinuousFunction.toLp 2 (timeAverageMeasure a b) ℝ c
  have hg := continuous_average_tendsto hab c
  filter_upwards [Metric.tendsto_nhds.mp hg (ε / 3) (by positivity)] with N hN
  have hcontract : dist (timeCellAverage a b N f) (timeCellAverage a b N g) ≤ dist f g := by
    simp only [dist_eq_norm, ← timeCellAverage_sub]
    exact timeCellAverage_contraction hab N (f - g)
  have htri := dist_triangle (timeCellAverage a b N f) (timeCellAverage a b N g) f
  have htri' := dist_triangle (timeCellAverage a b N g) g f
  have hgf : dist g f < ε / 3 := by simpa only [dist_comm] using hc
  change dist (timeCellAverage a b N g) g < ε / 3 at hN
  nlinarith

@[instance_reducible] private def dualInnerProductSpace : InnerProductSpace ℝ (B →L[ℝ] ℝ) :=
  let r := (InnerProductSpace.toDual ℝ B).symm
  { toNormedSpace := inferInstance
    inner f g := ⟪r f, r g⟫_ℝ
    norm_sq_eq_re_inner f := by
      rw [← r.norm_map f]
      exact norm_sq_eq_re_inner (r f)
    conj_inner_symm f g := inner_conj_symm (r f) (r g)
    add_left f g h := by simp only [map_add, inner_add_left]
    smul_left f g c := by simp [map_smul, inner_smul_left] }

/-- The dual Hilbert-space norm obeys the same contraction, via the Riesz isometry. -/
theorem timeCellAverage_dual_contraction {a b : ℝ} (hab : a < b) (N : ℕ)
    (f : Lp (B →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) :
    ‖timeCellAverage a b N f‖ ≤ ‖f‖ := by
  let : InnerProductSpace ℝ (B →L[ℝ] ℝ) := dualInnerProductSpace
  exact timeCellAverage_contraction hab N f

/-- Strong L² convergence also holds for the actual continuous dual of the energy space. -/
theorem timeCellAverage_dual_tendsto {a b : ℝ} (hab : a < b)
    (f : Lp (B →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) :
    Tendsto (fun N => timeCellAverage a b N f) atTop (𝓝 f) := by
  let : InnerProductSpace ℝ (B →L[ℝ] ℝ) := dualInnerProductSpace
  exact timeCellAverage_tendsto hab f

end Hilbert

section AveragedForms

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : HilbertTriple V H}

private theorem cellMean_const {a b : ℝ} (hab : a < b) (N : ℕ)
    (k : Fin (N + 1)) (c : ℝ) : timeCellMean a b N k (fun _ => c) = c := by
  apply setAverage_const
  · rw [timeCell_measure hab]
    exact (ENNReal.ofReal_pos.mpr (width_pos hab N)).ne'
  · exact measure_ne_top _ _

private theorem cellMean_mono (a b : ℝ) (N : ℕ) (k : Fin (N + 1))
    {f g : ℝ → ℝ}
    (hf : IntegrableOn f (timeCell a b N k) (timeAverageMeasure a b))
    (hg : IntegrableOn g (timeCell a b N k) (timeAverageMeasure a b))
    (hfg : ∀ t, f t ≤ g t) : timeCellMean a b N k f ≤ timeCellMean a b N k g := by
  unfold timeCellMean
  simp only [setAverage_eq, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (integral_mono hf hg hfg)
    (inv_nonneg.mpr ENNReal.toReal_nonneg)

/-- Bochner averaging in the actual continuous dual commutes with every evaluation. -/
theorem timeCellMean_dual_apply (a b : ℝ) (N : ℕ) (k : Fin (N + 1))
    (f : ℝ → V →L[ℝ] ℝ)
    (hf : IntegrableOn f (timeCell a b N k) (timeAverageMeasure a b)) (w : V) :
    timeCellMean a b N k f w = timeCellMean a b N k (fun t => f t w) := by
  simp only [timeCellMean, setAverage_eq, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.integral_apply hf]

/-- The discrete forcing is the Bochner cell mean in `V*`, for arbitrary L² dual data. -/
def timeAverageForcing (a b : ℝ) (N : ℕ) (k : Fin (N + 1))
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) : V →L[ℝ] ℝ :=
  timeCellMean a b N k F

/-- The averaged forcing has exactly the scalar averaged evaluations. -/
theorem timeAverageForcing_apply (a b : ℝ) (N : ℕ) (k : Fin (N + 1))
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (w : V) :
    timeAverageForcing a b N k F w = timeCellMean a b N k (fun t => F t w) :=
  timeCellMean_dual_apply a b N k F (timeCell_integrable a b N k F) w

/-- In particular, dual forcing evaluations are normalized Lebesgue integrals. -/
theorem timeAverageForcing_eq_volume {a b : ℝ} (hab : a < b) (N : ℕ)
    (k : Fin (N + 1)) (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (w : V) :
    timeAverageForcing a b N k F w = ((b - a) / (N + 1 : ℕ))⁻¹ *
      ∫ t in timeCell a b N k, F t w := by
  rw [timeAverageForcing_apply, timeCellMean_eq_volume hab, smul_eq_mul]

namespace MeasurableEnergyForm

/-- Scalar integrability on each finite cell follows from scalar measurability and
the uniform form bound; no operator-valued integral is used. -/
theorem timeAverageForm_integrable (A : MeasurableEnergyForm T) (a b : ℝ) (N : ℕ)
    (k : Fin (N + 1)) (v w : V) :
    IntegrableOn (fun t => A.form t v w) (timeCell a b N k) (timeAverageMeasure a b) := by
  exact Integrable.of_bound (A.measurable v w).aestronglyMeasurable
    (A.M * ‖v‖ * ‖w‖) (ae_of_all _ fun t => by
      simpa only [Real.norm_eq_abs] using A.bound t v w)

private theorem scalar_mean_bound (A : MeasurableEnergyForm T) {a b : ℝ}
    (hab : a < b) (N : ℕ) (k : Fin (N + 1)) (v w : V) :
    |timeCellMean a b N k (fun t => A.form t v w)| ≤ A.M * ‖v‖ * ‖w‖ := by
  have hi := A.timeAverageForm_integrable a b N k v w
  apply abs_le.mpr
  constructor
  · have h := cellMean_mono a b N k (integrable_const (-(A.M * ‖v‖ * ‖w‖))) hi
      (fun t => (abs_le.mp (A.bound t v w)).1)
    simpa only [cellMean_const hab] using h
  · have h := cellMean_mono a b N k hi (integrable_const (A.M * ‖v‖ * ‖w‖))
      (fun t => (abs_le.mp (A.bound t v w)).2)
    simpa only [cellMean_const hab] using h

/-- The discrete form is constructed by scalar cell integration. Its bilinear
continuity uses exactly the original uniform constant. -/
def timeAverageForm (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (N : ℕ) (k : Fin (N + 1)) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun v w => timeCellMean a b N k (fun t => A.form t v w))
      (by
        intro v z w
        simp only [map_add]
        exact average_fun_add (A.timeAverageForm_integrable a b N k v w)
          (A.timeAverageForm_integrable a b N k z w))
      (by
        intro c v w
        simp only [map_smul, _root_.smul_apply]
        exact average_const_smul _ c _)
      (by
        intro v w z
        simp only [map_add]
        exact average_fun_add (A.timeAverageForm_integrable a b N k v w)
          (A.timeAverageForm_integrable a b N k v z))
      (by
        intro c v w
        simp only [map_smul]
        exact average_const_smul _ c _))
    A.M (fun v w => by
      simpa only [LinearMap.mk₂_apply, Real.norm_eq_abs] using A.scalar_mean_bound hab N k v w)

@[simp] theorem timeAverageForm_apply (A : MeasurableEnergyForm T) {a b : ℝ}
    (hab : a < b) (N : ℕ) (k : Fin (N + 1)) (v w : V) :
    A.timeAverageForm hab N k v w = timeCellMean a b N k (fun t => A.form t v w) := rfl

/-- The discrete form is the normalized scalar Lebesgue integral of the original form. -/
theorem timeAverageForm_eq_volume (A : MeasurableEnergyForm T) {a b : ℝ}
    (hab : a < b) (N : ℕ) (k : Fin (N + 1)) (v w : V) :
    A.timeAverageForm hab N k v w = ((b - a) / (N + 1 : ℕ))⁻¹ *
      ∫ t in timeCell a b N k, A.form t v w := by
  rw [timeAverageForm_apply, timeCellMean_eq_volume hab, smul_eq_mul]

/-- Only a fixed vector's dual-valued action is integrated. This identifies the
averaged form operator without integrating in the operator-norm space. -/
theorem timeAverageForm_dual (A : MeasurableEnergyForm T) {a b : ℝ}
    (hab : a < b) (N : ℕ) (k : Fin (N + 1)) (v : V) :
    A.timeAverageForm hab N k v =
      timeCellMean a b N k (fun t => A.formOperator t v) := by
  have hi : IntegrableOn (fun t => A.formOperator t v)
      (timeCell a b N k) (timeAverageMeasure a b) :=
    Integrable.of_bound (A.formOperator_fixed_stronglyMeasurable v).aestronglyMeasurable
      (A.M * ‖v‖) (ae_of_all _ fun t => A.formOperator_bound t v)
  ext w
  rw [timeCellMean_dual_apply a b N k _ hi w, timeAverageForm_apply]
  rfl

/-- The original boundedness constant is preserved on every cell. -/
theorem timeAverageForm_bound (A : MeasurableEnergyForm T) {a b : ℝ}
    (hab : a < b) (N : ℕ) (k : Fin (N + 1)) (v w : V) :
    |A.timeAverageForm hab N k v w| ≤ A.M * ‖v‖ * ‖w‖ :=
  A.scalar_mean_bound hab N k v w

/-- Averaging preserves the original Gårding constants. -/
theorem timeAverageForm_garding (A : MeasurableEnergyForm T) {a b : ℝ}
    (hab : a < b) (N : ℕ) (k : Fin (N + 1)) (v : V) :
    A.α * ‖v‖ ^ 2 - A.ω * ‖T.inclusion v‖ ^ 2 ≤ A.timeAverageForm hab N k v v := by
  have h := cellMean_mono a b N k
    (integrable_const (A.α * ‖v‖ ^ 2 - A.ω * ‖T.inclusion v‖ ^ 2))
    (A.timeAverageForm_integrable a b N k v v) (fun t => A.garding t v)
  simpa only [cellMean_const hab, timeAverageForm_apply] using h

/-- A coercive family retains its same coercivity constant. -/
theorem timeAverageForm_coercive (A : MeasurableEnergyForm T) (hω : A.ω = 0)
    {a b : ℝ} (hab : a < b) (N : ℕ) (k : Fin (N + 1)) (v : V) :
    A.α * ‖v‖ ^ 2 ≤ A.timeAverageForm hab N k v v := by
  simpa only [hω, zero_mul, sub_zero] using A.timeAverageForm_garding hab N k v

/-- Symmetry is preserved by scalar integration. -/
theorem timeAverageForm_symmetric (A : MeasurableEnergyForm T)
    (hA : ∀ t v w, A.form t v w = A.form t w v) {a b : ℝ} (hab : a < b)
    (N : ℕ) (k : Fin (N + 1)) (v w : V) :
    A.timeAverageForm hab N k v w = A.timeAverageForm hab N k w v := by
  simp only [timeAverageForm_apply, hA]

end MeasurableEnergyForm

end AveragedForms

end MathLeanDirichletHeatKernelBounds.Internal.Variational
