/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalAverage

/-! Smooth energy identities in a Hilbert triple. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped ContDiff RealInnerProductSpace InnerProductSpace Interval

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The time-integrated dual pairing varies continuously with both L² graph
components. This is the estimate used when passing smooth energy formulas to W. -/
theorem dualPair_integral_difference_bound
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (F G : Lp (V →L[ℝ] ℝ) 2 μ) (u v : Lp V 2 μ) :
    |(∫ x, F x (u x) ∂μ) - ∫ x, G x (v x) ∂μ| ≤
      ‖F - G‖ * ‖u‖ + ‖G‖ * ‖u - v‖ := by
  have hFu := dualPair_integrable F u
  have hGv := dualPair_integrable G v
  have hDiff := dualPair_integrable (F - G) u
  have hOther := dualPair_integrable G (u - v)
  have hpoint : (fun x => F x (u x) - G x (v x)) =ᵐ[μ]
      (fun x => (F - G) x (u x) + G x ((u - v) x)) := by
    filter_upwards [Lp.coeFn_sub F G, Lp.coeFn_sub u v] with x hFG huv
    rw [hFG, huv]
    simp [sub_apply]
  calc
    |(∫ x, F x (u x) ∂μ) - ∫ x, G x (v x) ∂μ|
        = |∫ x, (F x (u x) - G x (v x)) ∂μ| := by
            rw [integral_sub hFu hGv]
    _ = |(∫ x, (F - G) x (u x) ∂μ) +
          ∫ x, G x ((u - v) x) ∂μ| := by
            rw [integral_congr_ae hpoint, integral_add hDiff hOther]
    _ ≤ |∫ x, (F - G) x (u x) ∂μ| +
          |∫ x, G x ((u - v) x) ∂μ| := abs_add_le _ _
    _ ≤ ‖F - G‖ * ‖u‖ + ‖G‖ * ‖u - v‖ :=
      add_le_add (dualPair_integral_bound (F - G) u)
        (dualPair_integral_bound G (u - v))

/-- Strong L² convergence of both factors passes their integrated dual pairing
to the limit. -/
theorem dualPair_integral_tendsto
    {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} (F : ι → Lp (V →L[ℝ] ℝ) 2 μ)
    (U : ι → Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ) (u : Lp V 2 μ)
    (hF : Filter.Tendsto F l (nhds g)) (hU : Filter.Tendsto U l (nhds u)) :
    Filter.Tendsto (fun n => ∫ x, F n x (U n x) ∂μ) l
      (nhds (∫ x, g x (u x) ∂μ)) := by
  have hF0 : Filter.Tendsto (fun n => ‖F n - g‖) l (nhds 0) := by
    simpa using (hF.sub
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ι => g) l (nhds g))).norm
  have hU0 : Filter.Tendsto (fun n => ‖U n - u‖) l (nhds 0) := by
    simpa using (hU.sub
      (tendsto_const_nhds : Filter.Tendsto (fun _ : ι => u) l (nhds u))).norm
  have hbound : ∀ n,
      |(∫ x, F n x (U n x) ∂μ) - ∫ x, g x (u x) ∂μ| ≤
        ‖F n - g‖ * ‖U n‖ + ‖g‖ * ‖U n - u‖ := fun n =>
    dualPair_integral_difference_bound (F n) g (U n) u
  have hright : Filter.Tendsto
      (fun n => ‖F n - g‖ * ‖U n‖ + ‖g‖ * ‖U n - u‖)
      l (nhds 0) := by
    convert (hF0.mul hU.norm).add (tendsto_const_nhds.mul hU0) using 1; simp
  have habs : Filter.Tendsto
      (fun n => |(∫ x, F n x (U n x) ∂μ) - ∫ x, g x (u x) ∂μ|)
      l (nhds 0) :=
    squeeze_zero (fun _ => abs_nonneg _) hbound hright
  exact (tendsto_iff_norm_sub_tendsto_zero).2 (by simpa only [Real.norm_eq_abs] using habs)

/-- Two smooth energy paths satisfy the pointwise dual-pairing product rule and
its closed-subinterval integral, including both endpoint terms. -/
theorem smooth_energy_integration_by_parts (T : HilbertTriple V H)
    (u w : ℝ → V) (g k : ℝ → V →L[ℝ] ℝ)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hgu : ∀ t, HasDerivAt (fun s => T.pivot (T.inclusion (u s))) (g t) t)
    (hkw : ∀ t, HasDerivAt (fun s => T.pivot (T.inclusion (w s))) (k t) t)
    (r t : ℝ) :
    (∀ s, HasDerivAt (fun x => ⟪T.inclusion (u x), T.inclusion (w x)⟫_ℝ)
      (g s (w s) + k s (u s)) s) ∧
    (∫ s in r..t, (g s (w s) + k s (u s))) =
      ⟪T.inclusion (u t), T.inclusion (w t)⟫_ℝ -
        ⟪T.inclusion (u r), T.inclusion (w r)⟫_ℝ := by
  let : CompleteSpace V := T.completeV
  let L := T.pivotCLM.comp T.inclusion
  have hdu (s : ℝ) : L (deriv u s) = g s := by
    have h := L.hasFDerivAt.comp_hasDerivAt s
      ((hu.differentiable (by simp) s).hasDerivAt)
    exact h.deriv.symm.trans (hgu s).deriv
  have hdw (s : ℝ) : L (deriv w s) = k s := by
    have h := L.hasFDerivAt.comp_hasDerivAt s
      ((hw.differentiable (by simp) s).hasDerivAt)
    exact h.deriv.symm.trans (hkw s).deriv
  have hpoint (s : ℝ) :
      HasDerivAt (fun x => ⟪T.inclusion (u x), T.inclusion (w x)⟫_ℝ)
        (g s (w s) + k s (u s)) s := by
    have hu' := T.inclusion.hasFDerivAt.comp_hasDerivAt s
      ((hu.differentiable (by simp) s).hasDerivAt)
    have hw' := T.inclusion.hasFDerivAt.comp_hasDerivAt s
      ((hw.differentiable (by simp) s).hasDerivAt)
    have hp := hu'.inner ℝ hw'
    change HasDerivAt (fun x => ⟪T.inclusion (u x), T.inclusion (w x)⟫_ℝ)
      (⟪T.inclusion (u s), T.inclusion (deriv w s)⟫_ℝ +
        ⟪T.inclusion (deriv u s), T.inclusion (w s)⟫_ℝ) s at hp
    convert hp using 1
    simp only [L, ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply] at hdu hdw
    rw [← hdu s, ← hdw s]
    simp only [HilbertTriple.pivot_apply, real_inner_comm]
    abel
  refine ⟨hpoint, ?_⟩
  have hcont : Continuous (fun s => g s (w s) + k s (u s)) := by
    have hdu' : g = fun s => L (deriv u s) := funext fun s => (hdu s).symm
    have hdw' : k = fun s => L (deriv w s) := funext fun s => (hdw s).symm
    rw [hdu', hdw']
    have huc : Continuous (deriv u) := (contDiff_infty_iff_deriv.mp hu).2.continuous
    have hwc : Continuous (deriv w) := (contDiff_infty_iff_deriv.mp hw).2.continuous
    fun_prop
  have hderiv : deriv (fun x => ⟪T.inclusion (u x), T.inclusion (w x)⟫_ℝ) =
      fun s => g s (w s) + k s (u s) := funext fun s => (hpoint s).deriv
  exact intervalIntegral.integral_deriv_eq_sub'
    (fun x => ⟪T.inclusion (u x), T.inclusion (w x)⟫_ℝ)
    hderiv (fun s _ => (hpoint s).differentiableAt)
    hcont.continuousOn

/-- The derivative of half the squared H norm is the dual pairing, and its
integral has the final H energy minus the initial H energy. -/
theorem smooth_energy_identity (T : HilbertTriple V H)
    (u : ℝ → V) (g : ℝ → V →L[ℝ] ℝ)
    (hu : ContDiff ℝ ∞ u)
    (hgu : ∀ t, HasDerivAt (fun s => T.pivot (T.inclusion (u s))) (g t) t)
    (r t : ℝ) :
    (∀ s, HasDerivAt (fun x => (1 / 2 : ℝ) * ‖T.inclusion (u x)‖ ^ 2)
      (g s (u s)) s) ∧
    (∫ s in r..t, g s (u s)) =
      (1 / 2 : ℝ) * ‖T.inclusion (u t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (u r)‖ ^ 2 := by
  obtain ⟨hd, hi⟩ := smooth_energy_integration_by_parts T u u g g hu hu hgu hgu r t
  constructor
  · intro s
    convert ((hd s).const_mul (1 / 2 : ℝ)) using 1
    · ext x
      rw [real_inner_self_eq_norm_sq]
    · ring
  · have hint := congrArg (fun x : ℝ => (1 / 2 : ℝ) * x) hi
    rw [← intervalIntegral.integral_const_mul] at hint
    simp only [real_inner_self_eq_norm_sq] at hint
    convert hint using 1 <;> ring_nf

/-- The smooth energy identity needs the prescribed pivot derivative only on the
open interval. Its endpoint formula still holds on every closed subinterval. -/
theorem smooth_energy_identity_local (T : HilbertTriple V H)
    (a b : ℝ) (u : ℝ → V) (g : ℝ → V →L[ℝ] ℝ)
    (hu : ContDiff ℝ ∞ u) (hg : Continuous g)
    (hgu : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun x => T.pivot (T.inclusion (u x))) (g s) s)
    (r t : ℝ) (hr : r ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, g s (u s)) =
      (1 / 2 : ℝ) * ‖T.inclusion (u t)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖T.inclusion (u r)‖ ^ 2 := by
  let L := T.pivotCLM.comp T.inclusion
  have hglobal (s : ℝ) :
      HasDerivAt (fun x => T.pivot (T.inclusion (u x))) (L (deriv u s)) s := by
    exact L.hasFDerivAt.comp_hasDerivAt s
      ((hu.differentiable (by simp) s).hasDerivAt)
  have hpoint (s : ℝ) (hs : s ∈ Set.Ioo a b) :
      HasDerivAt (fun x => (1 / 2 : ℝ) * ‖T.inclusion (u x)‖ ^ 2)
        (g s (u s)) s := by
    have heq : L (deriv u s) = g s :=
      (hglobal s).deriv.symm.trans (hgu s hs).deriv
    simpa only [heq] using
      (smooth_energy_identity T u (fun x => L (deriv u x)) hu hglobal r t).1 s
  have hcont : Continuous (fun s => g s (u s)) := by
    fun_prop
  have henergyCont : Continuous
      (fun x => (1 / 2 : ℝ) * ‖T.inclusion (u x)‖ ^ 2) := by
    have hucont : Continuous u := hu.continuous
    fun_prop
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrt
    henergyCont.continuousOn _ (hcont.intervalIntegrable r t)
  intro s hs
  exact hpoint s ⟨lt_of_le_of_lt hr.1 hs.1, lt_of_lt_of_le hs.2 ht.2⟩

/-- A smooth path is uniformly controlled in the Hilbert pivot by its two
time-graph components. The positive interval length remains explicit. -/
theorem smooth_energy_sup_bound (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (g : ℝ → V →L[ℝ] ℝ)
    (hu : ContDiff ℝ ∞ u) (hg : Continuous g)
    (hgu : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun x => T.pivot (T.inclusion (u x))) (g s) s)
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    ‖T.inclusion (u t)‖ ^ 2 ≤
      ‖T.inclusion‖ ^ 2 *
        ((∫ s in a..b, ‖u s‖ ^ 2) / (b - a)) +
      (∫ s in a..b, ‖g s‖ ^ 2 + ‖u s‖ ^ 2) := by
  let F : ℝ → ℝ := fun s => (‖g s‖ ^ 2 + ‖u s‖ ^ 2) / 2
  have huc : Continuous u := hu.continuous
  have hpairc : Continuous (fun s => g s (u s)) := by fun_prop
  have hFc : Continuous F := by fun_prop
  have hnormuc : Continuous (fun s => ‖u s‖ ^ 2) := by fun_prop
  obtain ⟨c, hc, hmean⟩ :=
    exists_eq_interval_average hab.ne hnormuc.continuousOn
  have hcOpen : c ∈ Set.Ioo a b := by simpa [Set.uIoo_of_le hab.le] using hc
  have hc' : c ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hcOpen
  have hmean' : ‖u c‖ ^ 2 = (∫ s in a..b, ‖u s‖ ^ 2) / (b - a) := by
    simpa only [interval_average_eq_div] using hmean
  have hpair_le (s : ℝ) : ‖g s (u s)‖ ≤ F s := by
    calc
      ‖g s (u s)‖ ≤ ‖g s‖ * ‖u s‖ := (g s).le_opNorm (u s)
      _ ≤ F s := by
        dsimp [F]
        nlinarith [sq_nonneg (‖g s‖ - ‖u s‖)]
  have hFnonneg (s : ℝ) : 0 ≤ F s := by
    dsimp [F]
    positivity
  have hsegment (r q : ℝ) (hr : r ∈ Set.Icc a b)
      (hq : q ∈ Set.Icc a b) (hrq : r ≤ q) :
      |∫ s in r..q, g s (u s)| ≤ ∫ s in a..b, F s := by
    calc
      |∫ s in r..q, g s (u s)| = ‖∫ s in r..q, g s (u s)‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ s in r..q, ‖g s (u s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hrq
      _ ≤ ∫ s in r..q, F s :=
        intervalIntegral.integral_mono_on hrq
          (hpairc.norm.intervalIntegrable r q)
          (hFc.intervalIntegrable r q) (fun s _ => hpair_le s)
      _ ≤ ∫ s in a..b, F s :=
        intervalIntegral.integral_mono_interval hr.1 hrq hq.2
          (Filter.Eventually.of_forall (fun s => hFnonneg s))
          (hFc.intervalIntegrable a b)
  have hcEnergy : ‖T.inclusion (u c)‖ ^ 2 ≤
      ‖T.inclusion‖ ^ 2 * ((∫ s in a..b, ‖u s‖ ^ 2) / (b - a)) := by
    rw [← hmean']
    nlinarith [T.inclusion.le_opNorm (u c), norm_nonneg (T.inclusion (u c)),
      norm_nonneg T.inclusion, norm_nonneg (u c)]
  have henergy : ‖T.inclusion (u t)‖ ^ 2 ≤
      ‖T.inclusion (u c)‖ ^ 2 + 2 * ∫ s in a..b, F s := by
    rcases le_total c t with hct | htc
    · have hi := smooth_energy_identity_local T a b u g hu hg hgu c t hc' ht hct
      have hbnd := hsegment c t hc' ht hct
      nlinarith [le_abs_self (∫ s in c..t, g s (u s))]
    · have hi := smooth_energy_identity_local T a b u g hu hg hgu t c ht hc' htc
      have hbnd := hsegment t c ht hc' htc
      nlinarith [neg_le_abs (∫ s in t..c, g s (u s))]
  have hFint : (2 : ℝ) * (∫ s in a..b, F s) =
      ∫ s in a..b, ‖g s‖ ^ 2 + ‖u s‖ ^ 2 := by
    have hsumc : Continuous (fun s => ‖g s‖ ^ 2 + ‖u s‖ ^ 2) := by fun_prop
    have heq : F = fun s => (1 / 2 : ℝ) * (‖g s‖ ^ 2 + ‖u s‖ ^ 2) := by
      ext s
      dsimp [F]
      ring
    rw [heq, intervalIntegral.integral_const_mul]
    ring
  rw [← hFint]
  linarith

/-- The same uniform estimate applied to the difference of two smooth paths. -/
theorem smooth_energy_difference_sup_bound (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u w : ℝ → V) (g k : ℝ → V →L[ℝ] ℝ)
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hg : Continuous g) (hk : Continuous k)
    (hgu : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun x => T.pivot (T.inclusion (u x))) (g s) s)
    (hkw : ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun x => T.pivot (T.inclusion (w x))) (k s) s)
    (t : ℝ) (ht : t ∈ Set.Icc a b) :
    ‖T.inclusion (u t) - T.inclusion (w t)‖ ^ 2 ≤
      ‖T.inclusion‖ ^ 2 *
        ((∫ s in a..b, ‖u s - w s‖ ^ 2) / (b - a)) +
      (∫ s in a..b, ‖g s - k s‖ ^ 2 + ‖u s - w s‖ ^ 2) := by
  have hdiff (s : ℝ) (hs : s ∈ Set.Ioo a b) :
      HasDerivAt (fun x => T.pivot (T.inclusion (u x - w x)))
        (g s - k s) s := by
    convert (hgu s hs).sub (hkw s hs) using 1
    ext x
    simp [HilbertTriple.pivot, map_sub]
  have h := smooth_energy_sup_bound T a b hab
    (fun x => u x - w x) (fun x => g x - k x)
    (hu.sub hw) (hg.sub hk) hdiff t ht
  simpa only [map_sub] using h

/-- The elementary L² triangle estimate used to compare two graph
approximants through their common limit. -/
theorem integral_sq_norm_sub_le_two {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure ℝ) (f h q : ℝ → E)
    (hf : MemLp f 2 μ) (hh : MemLp h 2 μ) (hq : MemLp q 2 μ) :
    (∫ s, ‖f s - h s‖ ^ 2 ∂μ) ≤
      2 * (∫ s, ‖f s - q s‖ ^ 2 ∂μ) +
        2 * (∫ s, ‖h s - q s‖ ^ 2 ∂μ) := by
  have hfh := (hf.sub hh)
  have hfq := (hf.sub hq)
  have hhq := (hh.sub hq)
  have hfhInt : Integrable (fun s => ‖f s - h s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hfh.aestronglyMeasurable).1 hfh
  have hfqInt : Integrable (fun s => ‖f s - q s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hfq.aestronglyMeasurable).1 hfq
  have hhqInt : Integrable (fun s => ‖h s - q s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hhq.aestronglyMeasurable).1 hhq
  have hpoint (s : ℝ) : ‖f s - h s‖ ^ 2 ≤
      2 * ‖f s - q s‖ ^ 2 + 2 * ‖h s - q s‖ ^ 2 := by
    have htri : ‖f s - h s‖ ≤ ‖f s - q s‖ + ‖h s - q s‖ := by
      calc
        ‖f s - h s‖ = ‖(f s - q s) - (h s - q s)‖ := by congr 1; abel
        _ ≤ ‖f s - q s‖ + ‖h s - q s‖ := norm_sub_le _ _
    nlinarith [sq_nonneg (‖f s - q s‖ - ‖h s - q s‖),
      norm_nonneg (f s - h s), norm_nonneg (f s - q s),
      norm_nonneg (h s - q s)]
  calc
    _ ≤ ∫ s, (2 * ‖f s - q s‖ ^ 2 +
        2 * ‖h s - q s‖ ^ 2) ∂μ :=
      integral_mono hfhInt ((hfqInt.const_mul 2).add (hhqInt.const_mul 2)) hpoint
    _ = _ := by
      rw [integral_add (hfqInt.const_mul 2) (hhqInt.const_mul 2),
        integral_const_mul, integral_const_mul]

/-- The reflected smooth approximants of an interval W path form a uniform
Hilbert-space Cauchy sequence, including both endpoints. The same witnesses
retain their graph convergence, smoothness, and dual derivative properties. -/
theorem energyApprox_uniform_cauchy (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Set.Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)),
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)] (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      (∀ n : ℕ,
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) ∧
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ)) ∧
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) 2 ((volume : Measure ℝ).restrict (Set.Ioo a b)) ∧
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ)) 2
          ((volume : Measure ℝ).restrict (Set.Ioo a b))) ∧
      (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Set.Ioo a b,
        HasDerivAt
          (fun τ => T.pivot (T.inclusion
            (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V) τ)))
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ) t) t) ∧
      Filter.Tendsto
        (fun n : ℕ =>
          (∫ t in Set.Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V) t - u t‖ ^ 2) +
          (∫ t in Set.Ioo a b,
            ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (g₀ : ℝ → V →L[ℝ] ℝ) t - g t‖ ^ 2))
        Filter.atTop (nhds (0 : ℝ)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
        ∀ t ∈ Set.Icc a b,
          ‖T.inclusion
              (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
                (u₀ : ℝ → V) t) -
            T.inclusion
              (timeMollify (timeMollifyRadius m) (timeMollifyRadius_pos m)
                (u₀ : ℝ → V) t)‖ < ε := by
  let : CompleteSpace V := T.completeV
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo a b)
  obtain ⟨u₀, g₀, hu₀, hg₀, hs, hd, hconv⟩ :=
    energyTime_smooth_approximation T a b hab u g hw
  let U (n : ℕ) : ℝ → V :=
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) (u₀ : ℝ → V)
  let G (n : ℕ) : ℝ → V →L[ℝ] ℝ :=
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (g₀ : ℝ → V →L[ℝ] ℝ)
  let E (n : ℕ) : ℝ :=
    (∫ s in Set.Ioo a b, ‖U n s - u s‖ ^ 2) +
      (∫ s in Set.Ioo a b, ‖G n s - g s‖ ^ 2)
  have hE : Filter.Tendsto E Filter.atTop (nhds (0 : ℝ)) := hconv
  have hU (n : ℕ) : MemLp (U n) 2 μ := (hs n).2.2.1
  have hG (n : ℕ) : MemLp (G n) 2 μ := (hs n).2.2.2
  have hUErr_nonneg (n : ℕ) : 0 ≤ ∫ s in Set.Ioo a b, ‖U n s - u s‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hGErr_nonneg (n : ℕ) : 0 ≤ ∫ s in Set.Ioo a b, ‖G n s - g s‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hD : ∀ᶠ n : ℕ in Filter.atTop, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun τ => T.pivot (T.inclusion (U n τ))) (G n s) s := hd
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.1 hD
  refine ⟨u₀, g₀, hu₀, hg₀, hs, hd, hconv, ?_⟩
  intro ε hε
  let C : ℝ := ‖T.inclusion‖ ^ 2 / (b - a) + 1
  have hC : 0 < C := by
    dsimp [C]
    have : 0 ≤ ‖T.inclusion‖ ^ 2 / (b - a) :=
      div_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le)
    linarith
  let δ : ℝ := ε ^ 2 / (16 * C)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, E n < δ :=
    hE.eventually (eventually_lt_nhds hδ)
  obtain ⟨Ne, hNe⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨max Nd Ne, ?_⟩
  intro n m hn hm t ht
  have hdn := hNd n (le_trans (le_max_left _ _) hn)
  have hdm := hNd m (le_trans (le_max_left _ _) hm)
  have hen := hNe n (le_trans (le_max_right _ _) hn)
  have hem := hNe m (le_trans (le_max_right _ _) hm)
  have hPu := integral_sq_norm_sub_le_two μ (U n) (U m) u
    (hU n) (hU m) (Lp.memLp u)
  have hPg := integral_sq_norm_sub_le_two μ (G n) (G m) g
    (hG n) (hG m) (Lp.memLp g)
  let Pu : ℝ := ∫ s in Set.Ioo a b, ‖U n s - U m s‖ ^ 2
  let Pg : ℝ := ∫ s in Set.Ioo a b, ‖G n s - G m s‖ ^ 2
  have hPu0 : 0 ≤ Pu := integral_nonneg (fun _ => sq_nonneg _)
  have hPg0 : 0 ≤ Pg := integral_nonneg (fun _ => sq_nonneg _)
  have hPair : Pu + Pg ≤ 2 * E n + 2 * E m := by
    dsimp [Pu, Pg, E]
    linarith
  have hSmoothU (j : ℕ) : ContDiff ℝ ∞ (U j) := (hs j).1
  have hSmoothG (j : ℕ) : Continuous (G j) := (hs j).2.1.continuous
  have hsup := smooth_energy_difference_sup_bound T a b hab
    (U n) (U m) (G n) (G m)
    (hSmoothU n) (hSmoothU m) (hSmoothG n) (hSmoothG m)
    hdn hdm t ht
  have hsumInt : Integrable (fun s => ‖G n s - G m s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm ((hG n).sub (hG m)).aestronglyMeasurable).1
      ((hG n).sub (hG m))
  have hsumInt' : Integrable (fun s => ‖U n s - U m s‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm ((hU n).sub (hU m)).aestronglyMeasurable).1
      ((hU n).sub (hU m))
  simp only [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo] at hsup
  rw [integral_add hsumInt hsumInt'] at hsup
  change ‖T.inclusion (U n t) - T.inclusion (U m t)‖ ^ 2 ≤
    ‖T.inclusion‖ ^ 2 * (Pu / (b - a)) + (Pg + Pu) at hsup
  have hC1 : 1 ≤ C := by
    dsimp [C]
    have hlen : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have := div_nonneg (sq_nonneg ‖T.inclusion‖) hlen
    linarith
  have hsup' : ‖T.inclusion (U n t) - T.inclusion (U m t)‖ ^ 2 ≤
      C * (Pu + Pg) := by
    calc
      _ ≤ ‖T.inclusion‖ ^ 2 * (Pu / (b - a)) + (Pg + Pu) := hsup
      _ = C * Pu + Pg := by dsimp [C]; ring
      _ ≤ C * (Pu + Pg) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hC1) hPg0]
  have hsq : ‖T.inclusion (U n t) - T.inclusion (U m t)‖ ^ 2 < ε ^ 2 := by
    have hbound : C * (Pu + Pg) ≤ C * (2 * E n + 2 * E m) :=
      mul_le_mul_of_nonneg_left hPair hC.le
    have hδeq : C * (4 * δ) = ε ^ 2 / 4 := by
      dsimp [δ]
      field_simp
      ring
    nlinarith [sq_nonneg ε]
  nlinarith [norm_nonneg
    (T.inclusion (U n t) - T.inclusion (U m t))]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
