/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedParabolicEnergy

/-! Compact trace suprema and actual weighted tests for represented zero-exterior
parabolic energy paths. These are path-level ingredients; no equation or
forcing estimate is assumed here. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem unitInterval_sq_le_one (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ^ 2 ≤ 1 := by
  nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]

/-- The literal real supremum of a function on a closed interval. -/
def realSupOnIcc (a b : ℝ) (F : ℝ → ℝ) : ℝ :=
  sSup (F '' Icc a b)

/-- A continuous function on a nonempty compact interval has a finite,
characterized real supremum. -/
theorem realSupOnIcc_spec {a b : ℝ} {F : ℝ → ℝ}
    (hab : a ≤ b) (hF : ContinuousOn F (Icc a b))
    (hF_nonneg : ∀ t ∈ Icc a b, 0 ≤ F t) :
    0 ≤ realSupOnIcc a b F ∧
      (∀ t ∈ Icc a b, F t ≤ realSupOnIcc a b F) ∧
      ∃ t₀ ∈ Icc a b, realSupOnIcc a b F = F t₀ := by
  obtain ⟨t₀, ht₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hF
  have hset_nonempty : (F '' Icc a b).Nonempty :=
    ⟨F t₀, ⟨t₀, ht₀, rfl⟩⟩
  have hupper : ∀ y ∈ F '' Icc a b, y ≤ F t₀ := by
    rintro y ⟨t, ht, rfl⟩
    exact hmax ht
  have hbounded : BddAbove (F '' Icc a b) := ⟨F t₀, hupper⟩
  have hsup : realSupOnIcc a b F = F t₀ := by
    apply le_antisymm
    · exact csSup_le hset_nonempty hupper
    · exact le_csSup hbounded ⟨t₀, ht₀, rfl⟩
  refine ⟨?_, ?_, ⟨t₀, ht₀, hsup⟩⟩
  · rw [hsup]
    exact hF_nonneg t₀ ht₀
  · intro t ht
    rw [hsup]
    exact hmax ht

/-- The compact supremum of the actual weighted squared trace. -/
def traceWeightedSup {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (χ : ℝ → ℝ) (h : ℝ → H) : ℝ :=
  realSupOnIcc a b (fun t => (χ t) ^ 2 * ‖h t‖ ^ 2 / 2)

/-- The compact trace supremum is nonnegative, bounds every closed-interval
trace value, and is attained there. In particular its real value is finite. -/
theorem traceWeightedSup_spec {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} (hab : a ≤ b) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b)) :
    0 ≤ traceWeightedSup a b χ h ∧
      (∀ t ∈ Icc a b, (χ t) ^ 2 * ‖h t‖ ^ 2 / 2 ≤ traceWeightedSup a b χ h) ∧
      ∃ t₀ ∈ Icc a b,
        traceWeightedSup a b χ h = (χ t₀) ^ 2 * ‖h t₀‖ ^ 2 / 2 := by
  have hF : ContinuousOn (fun t => (χ t) ^ 2 * ‖h t‖ ^ 2 / 2) (Icc a b) := by
    exact ((hχ.continuousOn.pow 2).mul (hh.norm.pow 2)).div_const 2
  have hF_nonneg : ∀ t ∈ Icc a b,
      0 ≤ (χ t) ^ 2 * ‖h t‖ ^ 2 / 2 := by
    intro t ht
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
  exact realSupOnIcc_spec hab hF hF_nonneg

/-- The weighted trace itself is bounded by the square root of twice its
literal compact supremum. -/
theorem traceWeightedSup_smul_norm_le
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} (hab : a ≤ b) (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ‖(χ t) ^ 2 • h t‖ ≤ Real.sqrt (2 * traceWeightedSup a b χ h) := by
  have hspec := traceWeightedSup_spec hab χ hχ h hh
  have hX : 0 ≤ traceWeightedSup a b χ h := hspec.1
  have hχsq0 : 0 ≤ (χ t) ^ 2 := sq_nonneg _
  have hχsq1 : (χ t) ^ 2 ≤ 1 := unitInterval_sq_le_one (χ t) (hχ0 t) (hχ1 t)
  have hχfourth : (χ t) ^ 2 * (χ t) ^ 2 ≤ (χ t) ^ 2 := by
    calc
      (χ t) ^ 2 * (χ t) ^ 2 ≤ 1 * (χ t) ^ 2 :=
        mul_le_mul_of_nonneg_right hχsq1 hχsq0
      _ = (χ t) ^ 2 := one_mul _
  have hmul := mul_le_mul_of_nonneg_right hχfourth (sq_nonneg (‖h t‖))
  have hbase : (χ t) ^ 2 * ‖h t‖ ^ 2 / 2 ≤ traceWeightedSup a b χ h :=
    hspec.2.1 t ht
  have hbase' : (χ t) ^ 2 * ‖h t‖ ^ 2 ≤ 2 * traceWeightedSup a b χ h := by
    linarith only [hbase]
  have hraw : ((χ t) ^ 2 * ‖h t‖) ^ 2 ≤ 2 * traceWeightedSup a b χ h := by
    calc
      ((χ t) ^ 2 * ‖h t‖) ^ 2 = ((χ t) ^ 2 * (χ t) ^ 2) * ‖h t‖ ^ 2 := by ring
      _ ≤ (χ t) ^ 2 * ‖h t‖ ^ 2 := by simpa only [one_mul] using hmul
      _ ≤ 2 * traceWeightedSup a b χ h := hbase'
  have hnorm : ‖(χ t) ^ 2 • h t‖ = (χ t) ^ 2 * ‖h t‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχsq0]
  rw [hnorm]
  exact Real.le_sqrt_of_sq_le hraw

/-- Generic trace-to-pivot estimate for an arbitrary continuous inclusion into
full-space L². It only uses equality of the trace and pivot norms almost
everywhere, so it applies to any actual compatible energy intersection. -/
theorem EnergyIntersection.weighted_mixedLpNorm_le_of_trace_norm_bound
    {d : ℕ} {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) {I : Set ℝ}
    (U : EnergyIntersection Q I) (w : SpaceTime d → ℝ)
    (hw : EnergyIntersection.Represents Q U w)
    (h : ℝ → H)
    (htrace : ∀ᵐ t ∂volume.restrict I, ‖h t‖ = ‖U.val.2 t‖)
    (θ : ℝ → ℝ) (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1)
    (M : ℝ)
    (hbound : ∀ᵐ t ∂volume.restrict I, ‖θ t • h t‖ ≤ M) :
    mixedLpNorm ∞ 2 I univ (fun z => θ z.1 * w z) ≤ ENNReal.ofReal M := by
  let Uθ := EnergyIntersection.timeScalar U θ hθ hθb
  have hweighted : EnergyIntersection.Represents Q Uθ (fun z => θ z.1 * w z) :=
    EnergyIntersection.represents_timeScalar Q U w hw θ hθ hθb
  have hboundθ : ∀ᵐ t ∂volume.restrict I, ‖Uθ.val.2 t‖ ≤ M := by
    filter_upwards [EnergyIntersection.timeScalar_snd_ae U θ hθ hθb,
      htrace, hbound] with t hθt htr hb
    calc
      ‖Uθ.val.2 t‖ = ‖θ t • U.val.2 t‖ := congrArg norm hθt
      _ = |θ t| * ‖U.val.2 t‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ = |θ t| * ‖h t‖ := by rw [← htr]
      _ = ‖θ t • h t‖ := by simp only [norm_smul, Real.norm_eq_abs]
      _ ≤ M := hb
  have hnorm : ‖Uθ.val.2‖ₑ ≤ ENNReal.ofReal M := by
    rw [Lp.eNorm_def]
    have he := eLpNorm_le_of_ae_bound (p := ∞)
      (Lp.aestronglyMeasurable Uθ.val.2) hboundθ
    simpa only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] using he
  calc
    mixedLpNorm ∞ 2 I univ (fun z => θ z.1 * w z) = ‖Uθ.val.2‖ₑ :=
      EnergyIntersection.mixedNorm_eq Q Uθ hweighted
    _ ≤ ENNReal.ofReal M := hnorm

/-- The actual full-space mixed L∞L² norm of a time-weighted represented
parabolic path is controlled by its compact continuous L² trace supremum. -/
theorem parabolicEnergy_traceWeighted_mixedLpNorm_sq_le
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (hab : a ≤ b) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D (Ioo a b)) (v : SpaceTime d → ℝ)
    (_hv : ParabolicEnergy.Represents U v)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (_hh : ContinuousOn h (Icc a b))
    (_htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      HsZero.toL2Domain s D (U.val.1 t) = h t)
    (χ : ℝ → ℝ) (_hχ : Continuous χ)
    (_hχ0 : ∀ t, 0 ≤ χ t) (_hχ1 : ∀ t, χ t ≤ 1),
    (mixedLpNorm ∞ 2 (Ioo a b) univ (fun z => (χ z.1) ^ 2 * v z)) ^ 2 ≤
      ENNReal.ofReal (2 * traceWeightedSup a b χ h) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U v hv h hh htrace χ hχ hχ0 hχ1
  have hspec := traceWeightedSup_spec hab χ hχ h hh
  have hX : 0 ≤ traceWeightedSup a b χ h := hspec.1
  have hnormTrace : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖h t‖ = ‖U.val.2 t‖ := by
    filter_upwards [htrace, U.property] with t ht hU
    have hincl : parabolicEnergyInclusion d s D (U.val.1 t) =
        Hs.toL2 s (U.val.1 t : Hs d s) := rfl
    calc
      ‖h t‖ = ‖HsZero.toL2Domain s D (U.val.1 t)‖ := congrArg norm ht.symm
      _ = ‖Hs.toL2 s (U.val.1 t : Hs d s)‖ :=
        (HsZero.norm_toL2_eq_norm_toL2Domain s D hD (U.val.1 t)).symm
      _ = ‖parabolicEnergyInclusion d s D (U.val.1 t)‖ := congrArg norm hincl.symm
      _ = ‖U.val.2 t‖ := congrArg norm hU
  have hθ : Measurable (fun t => (χ t) ^ 2) := (hχ.pow 2).measurable
  have hθb : ∀ t, |(χ t) ^ 2| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (sq_nonneg _)]
    exact unitInterval_sq_le_one (χ t) (hχ0 t) (hχ1 t)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ‖(χ t) ^ 2 • h t‖ ≤ Real.sqrt (2 * traceWeightedSup a b χ h) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact traceWeightedSup_smul_norm_le hab χ hχ hχ0 hχ1 h hh
      (Ioo_subset_Icc_self ht)
  have hmixed := EnergyIntersection.weighted_mixedLpNorm_le_of_trace_norm_bound
    (parabolicEnergyInclusion d s D) U v hv h hnormTrace
    (fun t => (χ t) ^ 2) hθ hθb (Real.sqrt (2 * traceWeightedSup a b χ h))
    hbound
  calc
    (mixedLpNorm ∞ 2 (Ioo a b) univ (fun z => (χ z.1) ^ 2 * v z)) ^ 2 ≤
        (ENNReal.ofReal (Real.sqrt (2 * traceWeightedSup a b χ h))) ^ 2 := by
      gcongr
    _ = ENNReal.ofReal (2 * traceWeightedSup a b χ h) := by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (by norm_num) hX)]

/-- The actual time-indicated weighted representative, defined on all
spacetime points by the literal product-set indicator. -/
def traceWeightedTestRepresentative {d : ℕ} (a e : ℝ) (χ : ℝ → ℝ)
    (v : SpaceTime d → ℝ) : SpaceTime d → ℝ :=
  ((Ioo a e) ×ˢ univ).indicator (fun z => (χ z.1) ^ 2 * v z)

/-- Pointwise characterization of the literal time-indicated representative. -/
theorem traceWeightedTestRepresentative_apply {d : ℕ} {a e : ℝ}
    (χ : ℝ → ℝ) (v : SpaceTime d → ℝ) (t : ℝ) (x : Space d) :
    traceWeightedTestRepresentative a e χ v (t, x) =
      if t ∈ Ioo a e then (χ t) ^ 2 * v (t, x) else 0 := by
  by_cases ht : t ∈ Ioo a e <;> simp [traceWeightedTestRepresentative, ht]

/-- Multiplication by χ² and then by `1_(a,e)` preserves the actual represented
energy path and gives exactly the globally defined indicator representative. -/
theorem parabolicEnergy_represents_traceWeightedTestIndicator
    {d : ℕ} {s a b e : ℝ} {D : Set (Space d)} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D (Ioo a b)) (v : SpaceTime d → ℝ)
    (hv : ParabolicEnergy.Represents U v)
    (χ : ℝ → ℝ) (hχ : Continuous χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1),
    ParabolicEnergy.Represents
      (EnergyIntersection.timeIndicator
        (EnergyIntersection.timeScalar U (fun t => (χ t) ^ 2)
          (hχ.pow 2).measurable
          (fun t => by
            rw [abs_of_nonneg (sq_nonneg _)]
            exact unitInterval_sq_le_one (χ t) (hχ0 t) (hχ1 t)))
        (Ioo a e) measurableSet_Ioo)
      (traceWeightedTestRepresentative a e χ v) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U v hv χ hχ hχ0 hχ1
  have hθ : Measurable (fun t => (χ t) ^ 2) := (hχ.pow 2).measurable
  have hθb : ∀ t, |(χ t) ^ 2| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (sq_nonneg _)]
    exact unitInterval_sq_le_one (χ t) (hχ0 t) (hχ1 t)
  have hweighted : EnergyIntersection.Represents
      (parabolicEnergyInclusion d s D)
      (EnergyIntersection.timeScalar U (fun t => (χ t) ^ 2) hθ hθb)
      (fun z => (χ z.1) ^ 2 * v z) :=
    EnergyIntersection.represents_timeScalar
      (parabolicEnergyInclusion d s D) U v hv (fun t => (χ t) ^ 2) hθ hθb
  have htest : EnergyIntersection.Represents
      (parabolicEnergyInclusion d s D)
      (EnergyIntersection.timeIndicator
        (EnergyIntersection.timeScalar U (fun t => (χ t) ^ 2) hθ hθb)
        (Ioo a e) measurableSet_Ioo)
      (((Ioo a e) ×ˢ univ).indicator (fun z => (χ z.1) ^ 2 * v z)) :=
    EnergyIntersection.represents_timeIndicator
      (parabolicEnergyInclusion d s D) hweighted (Ioo a e) measurableSet_Ioo
  simpa only [ParabolicEnergy.Represents, traceWeightedTestRepresentative] using htest

/-- The integrated quadratic trace-weighted full fractional energy Y. -/
def traceWeightedEnergy {d : ℕ} (s a b : ℝ) (χ : ℝ → ℝ)
    (v : SpaceTime d → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b,
    ENNReal.ofReal ((χ t) ^ 2) * fractionalEnergy s univ univ (fun x => v (t, x))

/-- The weighted energy is nonnegative in ENNReal. -/
theorem traceWeightedEnergy_nonneg {d : ℕ} (s a b : ℝ) (χ : ℝ → ℝ)
    (v : SpaceTime d → ℝ) : 0 ≤ traceWeightedEnergy s a b χ v := zero_le

/-- A unit time weight can only decrease the full integrated fractional energy. -/
theorem traceWeightedEnergy_le_unweighted {d : ℕ} {s a b : ℝ}
    (χ : ℝ → ℝ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1)
    (v : SpaceTime d → ℝ) :
    traceWeightedEnergy s a b χ v ≤
      ∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => v (t, x)) := by
  apply lintegral_mono
  intro t
  have hχsq : (χ t) ^ 2 ≤ 1 := unitInterval_sq_le_one (χ t) (hχ0 t) (hχ1 t)
  have hcoeff : ENNReal.ofReal ((χ t) ^ 2) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hχsq
  change ENNReal.ofReal ((χ t) ^ 2) *
      fractionalEnergy s univ univ (fun x => v (t, x)) ≤ _
  calc
    _ ≤ 1 * fractionalEnergy s univ univ (fun x => v (t, x)) :=
      mul_le_mul' hcoeff le_rfl
    _ = fractionalEnergy s univ univ (fun x => v (t, x)) := one_mul _

/-- The actual represented path makes Y finite; this consumes only the
existing generic finite full-energy theorem. -/
theorem traceWeightedEnergy_lt_top_of_represents {d : ℕ} {s a b : ℝ}
    {D : Set (Space d)} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D (Ioo a b))
    (v : SpaceTime d → ℝ) (_hv : ParabolicEnergy.Represents U v)
    (χ : ℝ → ℝ) (_hχ0 : ∀ t, 0 ≤ χ t) (_hχ1 : ∀ t, χ t ≤ 1),
    traceWeightedEnergy s a b χ v < ∞ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U v hv χ hχ0 hχ1
  exact (traceWeightedEnergy_le_unweighted χ hχ0 hχ1 v).trans_lt
    (parabolicEnergy_fractionalEnergy_lintegral_lt_top U v hv)

/-- The literal time-indicated weighted test has full fractional energy at most
Y. The pointwise scaling identity is used before integrating, so infinite
sectional energies are preserved correctly. -/
theorem traceWeightedTestIndicator_fullEnergy_le {d : ℕ} {s a b e : ℝ}
    (χ : ℝ → ℝ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1)
    (v : SpaceTime d → ℝ) :
    (∫⁻ t in Ioo a b,
      fractionalEnergy s univ univ
        (fun x => traceWeightedTestRepresentative a e χ v (t, x))) ≤
      traceWeightedEnergy s a b χ v := by
  let c : ℝ → ℝ := fun t => if t ∈ Ioo a e then (χ t) ^ 2 else 0
  have hsection (t : ℝ) :
      (fun x => traceWeightedTestRepresentative a e χ v (t, x)) =
        (fun x => c t * v (t, x)) := by
    funext x
    rw [traceWeightedTestRepresentative_apply]
    change (if t ∈ Ioo a e then (χ t) ^ 2 * v (t, x) else 0) =
      (if t ∈ Ioo a e then (χ t) ^ 2 else 0) * v (t, x)
    by_cases ht : t ∈ Ioo a e <;> simp only [ht, ite_true, ite_false, zero_mul]
  have hcoeff (t : ℝ) : ENNReal.ofReal ((c t) ^ 2) ≤ ENNReal.ofReal ((χ t) ^ 2) := by
    by_cases ht : t ∈ Ioo a e
    · simp only [c, ite_eq_left ht]
      apply ENNReal.ofReal_le_ofReal
      have hχsq : (χ t) ^ 2 ≤ 1 := unitInterval_sq_le_one (χ t) (hχ0 t) (hχ1 t)
      nlinarith [sq_nonneg (χ t)]
    · simp only [c, ite_eq_right ht, zero_pow (by decide : (2 : ℕ) ≠ 0), ENNReal.ofReal_zero]
      exact zero_le
  calc
    _ = ∫⁻ t in Ioo a b,
        ENNReal.ofReal ((c t) ^ 2) * fractionalEnergy s univ univ
          (fun x => v (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [] with t
      rw [hsection t, fractionalEnergy_smul]
    _ ≤ traceWeightedEnergy s a b χ v := by
      apply lintegral_mono
      intro t
      change ENNReal.ofReal ((c t) ^ 2) *
          fractionalEnergy s univ univ (fun x => v (t, x)) ≤ _
      calc
        _ ≤ ENNReal.ofReal ((χ t) ^ 2) *
            fractionalEnergy s univ univ (fun x => v (t, x)) :=
          mul_le_mul' (hcoeff t) le_rfl
        _ = _ := rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
