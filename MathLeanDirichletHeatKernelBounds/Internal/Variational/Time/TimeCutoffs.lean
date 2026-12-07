/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! Subinterval energy testing for an actual dual-valued W equation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Interval RealInnerProductSpace InnerProductSpace ContDiff

/-- A bump centered on an interval, with a plateau on the interval. -/
def timeIntervalBump (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε) :
    ContDiffBump ((r + t) / 2) :=
  ⟨(t - r) / 2, (t - r) / 2 + ε, by linarith, by linarith⟩

/-- A smooth approximation to the indicator of an interior time interval.
It equals one on the entire closed interval and vanishes outside its
`ε`-enlargement. -/
def timeIntervalCutoff (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε) : ℝ → ℝ :=
  timeIntervalBump r t ε hrt hε

theorem timeIntervalCutoff_smooth (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε) :
    ContDiff ℝ ∞ (timeIntervalCutoff r t ε hrt hε) :=
  (timeIntervalBump r t ε hrt hε).contDiff

theorem timeIntervalCutoff_compact (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε) :
    HasCompactSupport (timeIntervalCutoff r t ε hrt hε) :=
  (timeIntervalBump r t ε hrt hε).hasCompactSupport

theorem timeIntervalCutoff_nonneg (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε)
    (s : ℝ) : 0 ≤ timeIntervalCutoff r t ε hrt hε s :=
  (timeIntervalBump r t ε hrt hε).nonneg

theorem timeIntervalCutoff_le_one (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε)
    (s : ℝ) : timeIntervalCutoff r t ε hrt hε s ≤ 1 :=
  (timeIntervalBump r t ε hrt hε).le_one

theorem timeIntervalCutoff_one (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ Icc r t) : timeIntervalCutoff r t ε hrt hε s = 1 := by
  apply (timeIntervalBump r t ε hrt hε).one_of_mem_closedBall
  change s ∈ Metric.closedBall ((r + t) / 2) ((t - r) / 2)
  rw [Metric.mem_closedBall, Real.dist_eq]
  apply abs_le.mpr
  constructor <;> linarith [hs.1, hs.2]

theorem timeIntervalCutoff_zero (r t ε : ℝ) (hrt : r < t) (hε : 0 < ε)
    {s : ℝ} (hs : s ≤ r - ε ∨ t + ε ≤ s) :
    timeIntervalCutoff r t ε hrt hε s = 0 := by
  apply (timeIntervalBump r t ε hrt hε).zero_of_le_dist
  change (t - r) / 2 + ε ≤ dist s ((r + t) / 2)
  rw [Real.dist_eq]
  rcases hs with hs | hs
  · apply le_trans (b := (r + t) / 2 - s)
    · linarith
    · convert neg_le_abs (s - (r + t) / 2) using 1; ring
  · apply le_trans (b := s - (r + t) / 2)
    · linarith
    · exact le_abs_self _

theorem timeIntervalCutoff_tsupport_subset (a b r t ε : ℝ)
    (hrt : r < t) (hε : 0 < ε)
    (hεr : ε < r - a) (hεt : ε < b - t) :
    tsupport (timeIntervalCutoff r t ε hrt hε) ⊆ Ioo a b := by
  intro s hs
  change s ∈ tsupport (timeIntervalBump r t ε hrt hε) at hs
  rw [(timeIntervalBump r t ε hrt hε).tsupport_eq] at hs
  change s ∈ Metric.closedBall ((r + t) / 2) ((t - r) / 2 + ε) at hs
  have hs' := hs
  rw [Metric.mem_closedBall, Real.dist_eq] at hs'
  have hb := (abs_le.mp hs')
  constructor <;> linarith [hb.1, hb.2]

/-- The amount by which endpoint cutoffs shrink the target interval. -/
def timeEndpointRadius (r t : ℝ) (n : ℕ) : ℝ :=
  (t - r) / 8 * timeMollifyRadius n

theorem timeEndpointRadius_pos (r t : ℝ) (hrt : r < t) (n : ℕ) :
    0 < timeEndpointRadius r t n := by
  unfold timeEndpointRadius
  exact mul_pos (by linarith) (timeMollifyRadius_pos n)

theorem timeEndpointRadius_le (r t : ℝ) (hrt : r < t) (n : ℕ) :
    timeEndpointRadius r t n ≤ (t - r) / 8 := by
  have hrad : timeMollifyRadius n ≤ 1 := by
    unfold timeMollifyRadius
    apply (div_le_iff₀ (by positivity)).2
    have hn : 0 ≤ (n : ℝ) := by positivity
    nlinarith
  change (t - r) / 8 * timeMollifyRadius n ≤ (t - r) / 8
  calc
    (t - r) / 8 * timeMollifyRadius n ≤ (t - r) / 8 * 1 :=
      mul_le_mul_of_nonneg_left hrad (by linarith)
    _ = (t - r) / 8 := mul_one _

theorem timeEndpointRadius_tendsto (r t : ℝ) :
    Filter.Tendsto (timeEndpointRadius r t) Filter.atTop (nhds (0 : ℝ)) := by
  change Filter.Tendsto (fun n => (t - r) / 8 * timeMollifyRadius n)
    Filter.atTop (nhds (0 : ℝ))
  simpa only [timeMollifyRadius, mul_zero] using
    (tendsto_const_nhds.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Filter.Tendsto timeMollifyRadius Filter.atTop (nhds (0 : ℝ))))

/-- Smooth cutoffs supported strictly inside the ambient time interval,
including when the target interval touches either outer endpoint. -/
def timeEndpointCutoffSeq (r t : ℝ) (hrt : r < t) (n : ℕ) : ℝ → ℝ :=
  let δ := timeEndpointRadius r t n
  timeIntervalCutoff (r + 2 * δ) (t - 2 * δ) δ
    (by have hδ := timeEndpointRadius_le r t hrt n
        dsimp [δ]
        linarith)
    (timeEndpointRadius_pos r t hrt n)

theorem timeEndpointCutoffSeq_tsupport_subset (a b r t : ℝ)
    (har : a ≤ r) (hrt : r < t) (htb : t ≤ b) (n : ℕ) :
    tsupport (timeEndpointCutoffSeq r t hrt n) ⊆ Ioo a b := by
  let δ := timeEndpointRadius r t n
  have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
  have hsmall : r + 2 * δ < t - 2 * δ := by
    have hle := timeEndpointRadius_le r t hrt n
    dsimp [δ]
    linarith
  change tsupport (timeIntervalCutoff (r + 2 * δ) (t - 2 * δ) δ hsmall hδ) ⊆ Ioo a b
  apply timeIntervalCutoff_tsupport_subset a b (r + 2 * δ) (t - 2 * δ) δ
    hsmall hδ
  · linarith
  · linarith

theorem timeEndpointCutoffSeq_smooth (r t : ℝ) (hrt : r < t) (n : ℕ) :
    ContDiff ℝ ∞ (timeEndpointCutoffSeq r t hrt n) := by
  let δ := timeEndpointRadius r t n
  have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
  have hsmall : r + 2 * δ < t - 2 * δ := by
    have hle := timeEndpointRadius_le r t hrt n
    dsimp [δ]
    linarith
  exact timeIntervalCutoff_smooth _ _ _ hsmall hδ

theorem timeEndpointCutoffSeq_compact (r t : ℝ) (hrt : r < t) (n : ℕ) :
    HasCompactSupport (timeEndpointCutoffSeq r t hrt n) := by
  let δ := timeEndpointRadius r t n
  have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
  have hsmall : r + 2 * δ < t - 2 * δ := by
    have hle := timeEndpointRadius_le r t hrt n
    dsimp [δ]
    linarith
  exact timeIntervalCutoff_compact _ _ _ hsmall hδ

theorem timeEndpointCutoffSeq_nonneg (r t : ℝ) (hrt : r < t) (n : ℕ) (s : ℝ) :
    0 ≤ timeEndpointCutoffSeq r t hrt n s := by
  let δ := timeEndpointRadius r t n
  have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
  have hsmall : r + 2 * δ < t - 2 * δ := by
    have hle := timeEndpointRadius_le r t hrt n
    dsimp [δ]
    linarith
  exact timeIntervalCutoff_nonneg _ _ _ hsmall hδ s

theorem timeEndpointCutoffSeq_le_one (r t : ℝ) (hrt : r < t) (n : ℕ) (s : ℝ) :
    timeEndpointCutoffSeq r t hrt n s ≤ 1 := by
  let δ := timeEndpointRadius r t n
  have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
  have hsmall : r + 2 * δ < t - 2 * δ := by
    have hle := timeEndpointRadius_le r t hrt n
    dsimp [δ]
    linarith
  exact timeIntervalCutoff_le_one _ _ _ hsmall hδ s

theorem timeEndpointCutoffSeq_tendsto_indicator (r t : ℝ) (hrt : r < t)
    (s : ℝ) : Filter.Tendsto (fun n => timeEndpointCutoffSeq r t hrt n s)
      Filter.atTop (nhds ((Ioo r t).indicator (fun _ => (1 : ℝ)) s)) := by
  have hrad := timeEndpointRadius_tendsto r t
  by_cases hs : s ∈ Ioo r t
  · rw [Set.indicator_of_mem hs]
    have hr : ∀ᶠ n : ℕ in Filter.atTop,
        timeEndpointRadius r t n < (s - r) / 2 :=
      hrad.eventually (eventually_lt_nhds (by linarith [hs.1]))
    have ht : ∀ᶠ n : ℕ in Filter.atTop,
        timeEndpointRadius r t n < (t - s) / 2 :=
      hrad.eventually (eventually_lt_nhds (by linarith [hs.2]))
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [hr, ht] with n hnr hnt
    let δ := timeEndpointRadius r t n
    have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
    have hsmall : r + 2 * δ < t - 2 * δ := by
      have hle := timeEndpointRadius_le r t hrt n
      dsimp [δ]
      linarith
    exact (timeIntervalCutoff_one _ _ _ hsmall hδ
      (show s ∈ Icc (r + 2 * δ) (t - 2 * δ) from ⟨by linarith, by linarith⟩)).symm
  · rw [Set.indicator_of_notMem hs]
    have hout : s ≤ r ∨ t ≤ s := by
      simpa only [Set.mem_Ioo, not_and_or, not_lt] using hs
    apply Filter.Tendsto.congr' _ tendsto_const_nhds
    apply Filter.Eventually.of_forall
    intro n
    let δ := timeEndpointRadius r t n
    have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
    have hsmall : r + 2 * δ < t - 2 * δ := by
      have hle := timeEndpointRadius_le r t hrt n
      dsimp [δ]
      linarith
    exact (timeIntervalCutoff_zero _ _ _ hsmall hδ
      (hout.elim (fun h => Or.inl (by linarith))
        (fun h => Or.inr (by linarith)))).symm

theorem timeEndpointCutoffSeq_integral_tendsto (μ : Measure ℝ)
    (r t : ℝ) (hrt : r < t) (f : ℝ → ℝ) (hf : Integrable f μ) :
    Filter.Tendsto
      (fun n : ℕ => ∫ s, timeEndpointCutoffSeq r t hrt n s * f s ∂μ)
      Filter.atTop (nhds (∫ s, (Ioo r t).indicator f s ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun s => ‖f s‖)
  · intro n
    exact ((timeEndpointCutoffSeq_smooth r t hrt n).continuous.aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  · exact hf.norm
  · intro n
    filter_upwards [] with s
    rw [norm_mul, Real.norm_eq_abs,
      abs_of_nonneg (timeEndpointCutoffSeq_nonneg r t hrt n s)]
    calc
      timeEndpointCutoffSeq r t hrt n s * ‖f s‖ ≤ 1 * ‖f s‖ :=
        mul_le_mul_of_nonneg_right (timeEndpointCutoffSeq_le_one r t hrt n s)
          (norm_nonneg _)
      _ = ‖f s‖ := one_mul _
  · filter_upwards [] with s
    have hlim := timeEndpointCutoffSeq_tendsto_indicator r t hrt s
    by_cases hs : s ∈ Ioo r t
    · simpa [Set.indicator_of_mem hs] using hlim.mul_const (f s)
    · simpa [Set.indicator_of_notMem hs] using hlim.mul_const (f s)

/-- The endpoint safe cutoff has the same integration by parts sign. -/
theorem timeEndpointCutoffSeq_derivative_integral (a b r t : ℝ)
    (har : a ≤ r) (hrt : r < t) (htb : t ≤ b)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo a b)) (n : ℕ) :
    (∫ s in a..b, deriv (timeEndpointCutoffSeq r t hrt n) s *
        (∫ x in a..s, f x)) =
      -(∫ s in a..b, timeEndpointCutoffSeq r t hrt n s * f s) := by
  have hab : a < b := by linarith
  have hfI : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf
  have hηAC : AbsolutelyContinuousOnInterval
      (timeEndpointCutoffSeq r t hrt n) a b :=
    ((timeEndpointCutoffSeq_smooth r t hrt n).of_le
      (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hFAC : AbsolutelyContinuousOnInterval
      (fun s => ∫ x in a..s, f x) a b :=
    hfI.absolutelyContinuousOnInterval_intervalIntegral (by simp [hab.le])
  have hparts := hηAC.integral_mul_deriv_eq_deriv_mul hFAC
  have hderiv : (∫ s in a..b,
        timeEndpointCutoffSeq r t hrt n s * deriv (fun y => ∫ x in a..y, f x) s) =
      ∫ s in a..b, timeEndpointCutoffSeq r t hrt n s * f s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hfI.ae_hasDerivAt_integral] with s hs hmem
    rw [(hs (uIoc_subset_uIcc hmem) a (by simp [hab.le])).deriv]
  let δ := timeEndpointRadius r t n
  have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
  have hsmall : r + 2 * δ < t - 2 * δ := by
    have hle := timeEndpointRadius_le r t hrt n
    dsimp [δ]
    linarith
  have ha : timeEndpointCutoffSeq r t hrt n a = 0 :=
    timeIntervalCutoff_zero _ _ _ hsmall hδ (Or.inl (by linarith))
  have hb : timeEndpointCutoffSeq r t hrt n b = 0 :=
    timeIntervalCutoff_zero _ _ _ hsmall hδ (Or.inr (by linarith))
  rw [hderiv, ha, hb] at hparts
  simp only [zero_mul, sub_zero] at hparts
  linarith

/-- The derivative of endpoint safe smooth cutoffs converges to
`δ_r - δ_t`, including when `r = a` or `t = b`. -/
theorem timeCutoff_endpoint_limit (a b r t : ℝ)
    (har : a ≤ r) (hrt : r < t) (htb : t ≤ b)
    (f : ℝ → ℝ) (hf : IntegrableOn f (Ioo a b)) :
    Filter.Tendsto
      (fun n : ℕ => ∫ s in a..b,
        deriv (timeEndpointCutoffSeq r t hrt n) s * (∫ x in a..s, f x))
      Filter.atTop
      (nhds ((∫ s in a..r, f s) - (∫ s in a..t, f s))) := by
  have hab : a < b := by linarith
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  have heq : ∀ n : ℕ,
      (∫ s in a..b, deriv (timeEndpointCutoffSeq r t hrt n) s *
        (∫ x in a..s, f x)) =
      -(∫ s, timeEndpointCutoffSeq r t hrt n s * f s ∂μ) := by
    intro n
    rw [timeEndpointCutoffSeq_derivative_integral a b r t har hrt htb f hf n,
      intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hlim := (timeEndpointCutoffSeq_integral_tendsto μ r t hrt f hf).neg
  have htarget : (∫ s, (Ioo r t).indicator f s ∂μ) = ∫ s in r..t, f s := by
    rw [integral_indicator measurableSet_Ioo]
    change ∫ s, f s ∂((volume : Measure ℝ).restrict (Ioo a b)).restrict (Ioo r t) = _
    rw [Measure.restrict_restrict measurableSet_Ioo]
    have hsub : Ioo r t ⊆ Ioo a b := by
      intro s hs
      exact ⟨lt_of_le_of_lt har hs.1, lt_of_lt_of_le hs.2 htb⟩
    rw [Set.inter_eq_left.mpr hsub,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hrt.le]
  have hprimitive : (∫ s in a..r, f s) - (∫ s in a..t, f s) =
      -(∫ s in r..t, f s) := by
    have hfI : IntervalIntegrable f volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf
    have hfat : IntervalIntegrable f volume a t := by
      apply IntervalIntegrable.mono_set' hfI
      grind [uIoc, uIcc]
    have hfar : IntervalIntegrable f volume a r := by
      apply IntervalIntegrable.mono_set' hfI
      grind [uIoc, uIcc]
    have h := intervalIntegral.integral_interval_sub_left hfat hfar
    linarith
  rw [htarget] at hlim
  rw [hprimitive]
  exact hlim.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The cutoff derivative acts on the actual squared H trace with the signed
endpoint limit. -/
theorem energyTime_cutoff_derivative_limit (T : HilbertTriple V H)
    (a b r t : ℝ) (hab : a < b) (har : a ≤ r) (hrt : r < t) (htb : t ≤ b)
    (p : energyTimeSubmodule T a b) :
    Filter.Tendsto
      (fun n : ℕ => ∫ s in a..b,
        deriv (timeEndpointCutoffSeq r t hrt n) s *
          ((1 / 2 : ℝ) * ‖energyTraceRep T a b hab p s‖ ^ 2))
      Filter.atTop
      (nhds ((1 / 2 : ℝ) * ‖energyTraceRep T a b hab p r‖ ^ 2 -
        (1 / 2 : ℝ) * ‖energyTraceRep T a b hab p t‖ ^ 2)) := by
  let f : ℝ → ℝ := fun s => p.val.2 s (p.val.1 s)
  let e : ℝ → ℝ := fun s => (1 / 2 : ℝ) * ‖energyTraceRep T a b hab p s‖ ^ 2
  let P : ℝ → ℝ := fun s => ∫ x in a..s, f x
  have hf : IntegrableOn f (Ioo a b) := dualPair_integrable p.val.2 p.val.1
  have hfI : IntervalIntegrable f volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hf
  have hPAC : AbsolutelyContinuousOnInterval P a b :=
    hfI.absolutelyContinuousOnInterval_intervalIntegral (by simp [hab.le])
  have hpath (s : ℝ) (hs : s ∈ Icc a b) : e s = e a + P s := by
    have h := energy_identity T a b hab p.val.1 p.val.2 p.property a s
      ⟨le_rfl, hab.le⟩ hs hs.1
    dsimp [e, P, f]
    linarith
  have hpoint (n : ℕ) :
      (∫ s in a..b, deriv (timeEndpointCutoffSeq r t hrt n) s * e s) =
      ∫ s in a..b, deriv (timeEndpointCutoffSeq r t hrt n) s * (e a + P s) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [] with s hs
    have hs' : s ∈ Icc a b := by
      have hsi : s ∈ Ioc a b := by simpa only [uIoc_of_le hab.le] using hs
      exact Ioc_subset_Icc_self hsi
    rw [hpath s hs']
  have hzero (n : ℕ) :
      (∫ s in a..b, deriv (timeEndpointCutoffSeq r t hrt n) s) = 0 := by
    let δ := timeEndpointRadius r t n
    have hδ : 0 < δ := timeEndpointRadius_pos r t hrt n
    have hsmall : r + 2 * δ < t - 2 * δ := by
      have hle := timeEndpointRadius_le r t hrt n
      dsimp [δ]
      linarith
    have ha : timeEndpointCutoffSeq r t hrt n a = 0 :=
      timeIntervalCutoff_zero _ _ _ hsmall hδ (Or.inl (by linarith))
    have hb : timeEndpointCutoffSeq r t hrt n b = 0 :=
      timeIntervalCutoff_zero _ _ _ hsmall hδ (Or.inr (by linarith))
    rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc
      ((timeEndpointCutoffSeq_smooth r t hrt n).of_le (by simp)).contDiffOn hab.le,
      ha, hb, sub_self]
  have heq (n : ℕ) :
      (∫ s in a..b, deriv (timeEndpointCutoffSeq r t hrt n) s * e s) =
      ∫ s in a..b, deriv (timeEndpointCutoffSeq r t hrt n) s * P s := by
    rw [hpoint]
    have hηAC : AbsolutelyContinuousOnInterval
        (timeEndpointCutoffSeq r t hrt n) a b :=
      ((timeEndpointCutoffSeq_smooth r t hrt n).of_le
        (by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hηI := hηAC.intervalIntegrable_deriv
    have hPI := hηI.mul_continuousOn hPAC.continuousOn
    simp_rw [mul_add]
    rw [intervalIntegral.integral_add (hηI.mul_const (e a)) hPI,
      intervalIntegral.integral_mul_const, hzero n]
    simp
  have hlim := timeCutoff_endpoint_limit a b r t har hrt htb f hf
  have hr := energy_identity T a b hab p.val.1 p.val.2 p.property a r
    ⟨le_rfl, hab.le⟩ ⟨har, by linarith⟩ har
  have ht := energy_identity T a b hab p.val.1 p.val.2 p.property a t
    ⟨le_rfl, hab.le⟩ ⟨by linarith, htb⟩ (by linarith)
  have htarget : P r - P t = e r - e t := by
    dsimp [P, f, e]
    rw [hr, ht]
    ring
  change Filter.Tendsto _ Filter.atTop (nhds (P r - P t)) at hlim
  rw [htarget] at hlim
  simpa only [e] using hlim.congr' (Filter.Eventually.of_forall fun n => (heq n).symm)

/-- The L²(V*) equation `g + A(t)u = F` and the W trace identity give final
energy plus the integrated form, with initial energy on the right. -/
theorem energy_test_on_subinterval (T : HilbertTriple V H)
    (E : MeasurableEnergyForm T) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) u = F)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, g), hw⟩ t‖ ^ 2 +
        (∫ s in r..t, E.form s (u s) (u s)) =
      (1 / 2 : ℝ) * ‖energyTraceRep T a b hab ⟨(u, g), hw⟩ r‖ ^ 2 +
        ∫ s in r..t, F s (u s) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  let A := E.timeAction μ u
  have hsub : Ioo r t ⊆ Ioo a b := by
    intro s hs
    exact ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have heq : (fun s => g s (u s) + A s (u s)) =ᵐ[
      (volume : Measure ℝ).restrict (Ioo r t)]
      (fun s => F s (u s)) := by
    have hpoint : (fun s => g s (u s) + A s (u s)) =ᵐ[μ]
        (fun s => F s (u s)) := by
      have h := Lp.coeFn_add g A
      rw [hsol] at h
      filter_upwards [h] with s hs
      simpa only [Pi.add_apply, add_apply] using congrArg (fun f : V →L[ℝ] ℝ => f (u s)) hs.symm
    exact ae_restrict_of_ae_restrict_of_subset hsub hpoint
  have hgI : IntegrableOn (fun s => g s (u s)) (Ioo r t) :=
    (show IntegrableOn (fun s => g s (u s)) (Ioo a b) (volume : Measure ℝ) from
      dualPair_integrable g u).mono_set hsub
  have hAI : IntegrableOn (fun s => A s (u s)) (Ioo r t) :=
    (show IntegrableOn (fun s => A s (u s)) (Ioo a b) (volume : Measure ℝ) from
      dualPair_integrable A u).mono_set hsub
  have hsum : (∫ s in r..t, g s (u s)) +
      (∫ s in r..t, A s (u s)) = ∫ s in r..t, F s (u s) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    rw [← integral_add hgI hAI]
    exact integral_congr_ae heq
  have henergy := energy_identity T a b hab u g hw r t hr ht hrt
  change (∫ s in r..t, g s (u s)) +
      (∫ s in r..t, A s (u s)) = ∫ s in r..t, F s (u s) at hsum
  have hform : (∫ s in r..t, A s (u s)) =
      ∫ s in r..t, E.form s (u s) (u s) := by
    rw [intervalIntegral.integral_of_le hrt,
      intervalIntegral.integral_of_le hrt]
    simp only [integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    have h := ae_restrict_of_ae_restrict_of_subset hsub (E.timeAction_apply_ae u)
    filter_upwards [h] with s hs
    simpa only [MeasurableEnergyForm.formOperator] using
      congrArg (fun f : V →L[ℝ] ℝ => f (u s)) hs
  rw [henergy, hform] at hsum
  linarith

end MathLeanDirichletHeatKernelBounds.Internal.Variational
