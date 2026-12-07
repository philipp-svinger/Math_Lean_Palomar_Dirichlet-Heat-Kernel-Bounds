/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentityCore

/-! Continuous pivot-space limits of time regularizations. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ContDiff RealInnerProductSpace InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Uniformly Cauchy smooth pivot paths have a continuous limit, with convergence
also at both endpoints. -/
theorem energyApprox_continuous_limit (T : HilbertTriple V H)
    (a b : ℝ) (U : ℕ → ℝ → V)
    (hU : ∀ n, Continuous (U n))
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ,
      N ≤ n → N ≤ m → ∀ t ∈ Icc a b,
      ‖T.inclusion (U n t) - T.inclusion (U m t)‖ < ε) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      TendstoUniformlyOn (fun n t => T.inclusion (U n t)) h atTop (Icc a b) := by
  let : CompleteSpace H := T.completeH
  let F : ℕ → ℝ → H := fun n t => T.inclusion (U n t)
  have hC : UniformCauchySeqOn F atTop (Icc a b) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hcauchy ε hε
    refine ⟨N, ?_⟩
    intro m hm n hn t ht
    simpa only [F, dist_eq_norm] using hN m n hm hn t ht
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ∃ y : H, Tendsto (fun n => F n t) atTop (nhds y) := by
    exact cauchySeq_tendsto_of_complete (hC.cauchySeq ht)
  choose h hh using hpoint
  let h' : ℝ → H := fun t => if ht : t ∈ Icc a b then h t ht else 0
  have hlim : ∀ t ∈ Icc a b, Tendsto (fun n => F n t) atTop (nhds (h' t)) := by
    intro t ht
    change Tendsto (fun n => F n t) atTop (nhds (if hmem : t ∈ Icc a b then h t hmem else 0))
    rw [dite_eq_left ht]
    exact hh t ht
  have hunif := hC.tendstoUniformlyOn_of_tendsto hlim
  refine ⟨h', ?_, hunif⟩
  apply hunif.continuousOn
  apply Filter.Frequently.of_forall
  intro n
  exact T.inclusion.continuous.comp (hU n) |>.continuousOn

/-- An actual W path has a continuous uniform limit of its reflected smooth
approximants on the closed time interval. -/
theorem energy_timeTrace_continuous (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
      (h : ℝ → H),
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      ContinuousOn h (Icc a b) ∧
      TendstoUniformlyOn
        (fun n t => T.inclusion
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (u₀ : ℝ → V) t)) h atTop (Icc a b) := by
  obtain ⟨u₀, g₀, hu₀, hg₀, hs, _, _, hcauchy⟩ :=
    energyApprox_uniform_cauchy T a b hab u g hw
  let U (n : ℕ) : ℝ → V :=
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) (u₀ : ℝ → V)
  obtain ⟨h, hcont, hunif⟩ := energyApprox_continuous_limit T a b U
    (fun n => (hs n).1.continuous) hcauchy
  exact ⟨u₀, g₀, h, hu₀, hg₀, hcont, hunif⟩

/-- The uniform limit of the reflected regularizations is the original pivot
path almost everywhere. -/
theorem energy_timeTrace_ae (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ h : ℝ → H, ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) := by
  let : CompleteSpace V := T.completeV
  obtain ⟨u₀, g₀, h, hu₀, _, hc, hlim⟩ :=
    energy_timeTrace_continuous T a b hab u g hw
  refine ⟨h, hc, ?_⟩
  have hae := ae_restrict_of_ae (s := Ioo a b) (timeMollify_ae_tendsto u₀)
  filter_upwards [hae, hu₀, ae_restrict_mem measurableSet_Ioo] with t ht htu htJ
  have hpt : Filter.Tendsto
      (fun n => T.inclusion
        (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V) t)) Filter.atTop (nhds (h t)) :=
    hlim.tendsto_at (Ioo_subset_Icc_self htJ)
  have hpt' := T.inclusion.continuous.tendsto (u₀ t) |>.comp ht
  exact (tendsto_nhds_unique hpt hpt').trans (congrArg T.inclusion htu)

/-- The canonical continuous pivot trace agrees at every time, including
endpoints, with the Bochner primitive in the dual space. -/
theorem energy_timeTrace (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (h : ℝ → H) (F : ℝ → V →L[ℝ] ℝ),
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun t => T.inclusion (u t)) ∧
      AbsolutelyContinuousOnInterval F a b ∧
      (∀ t ∈ Icc a b, T.pivot (h t) = F t) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
        F t - F r = ∫ τ in r..t, g τ := by
  obtain ⟨h, hc, hae⟩ := energy_timeTrace_ae T a b hab u g hw
  obtain ⟨F, hF, hFae, hinc⟩ :=
    HasEnergyTimeDerivative.dual_representative T a b hab.le u g hw
  refine ⟨h, F, hc, hae, hF, ?_, hinc⟩
  have hEq : (fun t => T.pivot (h t))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] F := by
    filter_upwards [hae, hFae] with t ht hFt
    exact (congrArg T.pivot ht).trans hFt
  have hEqOn : EqOn (fun t => T.pivot (h t)) F (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc hEq
    · exact T.pivotCLM.continuous.comp_continuousOn hc
    · simpa [uIcc_of_le hab.le] using hF.continuousOn
  exact hEqOn

/-- Two continuous H representatives of the same W path agree at every time,
including both endpoints. -/
theorem energyTrace_unique (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (h k : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (hk : ContinuousOn k (Icc a b))
    (hhu : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (u t)))
    (hku : k =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (u t))) :
    EqOn h k (Icc a b) := by
  apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
  · exact ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc (hhu.trans hku.symm)
  · exact hh
  · exact hk

/-- The canonical trace at every closed-interval time is controlled by the
two components of the energy graph norm. -/
theorem energyTrace_bound (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (u t)))
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖h t‖ ^ 2 ≤
      2 * (‖T.inclusion‖ ^ 2 / (b - a) + 1) *
        ((∫ s in Ioo a b, ‖u s‖ ^ 2) +
          ∫ s in Ioo a b, ‖g s‖ ^ 2) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  obtain ⟨u₀, g₀, hu₀, hg₀, hs, hd, hconv, hcauchy⟩ :=
    energyApprox_uniform_cauchy T a b hab u g hw
  let U (n : ℕ) : ℝ → V :=
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) (u₀ : ℝ → V)
  let G (n : ℕ) : ℝ → V →L[ℝ] ℝ :=
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (g₀ : ℝ → V →L[ℝ] ℝ)
  obtain ⟨h₀, hc₀, hlim⟩ := energyApprox_continuous_limit T a b U
    (fun n => (hs n).1.continuous) hcauchy
  have h₀ae : h₀ =ᵐ[μ] (fun s => T.inclusion (u s)) := by
    let : CompleteSpace V := T.completeV
    have hae₀ := ae_restrict_of_ae (s := Ioo a b) (timeMollify_ae_tendsto u₀)
    filter_upwards [hae₀, hu₀, ae_restrict_mem measurableSet_Ioo] with s hs₀ hsu hsI
    have hpt := hlim.tendsto_at (Ioo_subset_Icc_self hsI)
    have hpt' := T.inclusion.continuous.tendsto (u₀ s) |>.comp hs₀
    exact (tendsto_nhds_unique hpt hpt').trans (congrArg T.inclusion hsu)
  have hh₀ := energyTrace_unique T a b hab u h h₀ hc hc₀ hae h₀ae ht
  have hE : Tendsto
      (fun n : ℕ =>
        (∫ s in Ioo a b, ‖U n s - u s‖ ^ 2) +
          ∫ s in Ioo a b, ‖G n s - g s‖ ^ 2)
      atTop (nhds (0 : ℝ)) := hconv
  let C : ℝ := ‖T.inclusion‖ ^ 2 / (b - a) + 1
  have hC : 0 ≤ C := by
    dsimp [C]
    have := div_nonneg (sq_nonneg ‖T.inclusion‖) (sub_nonneg.mpr hab.le)
    linarith
  have hU (n : ℕ) : MemLp (U n) 2 μ := (hs n).2.2.1
  have hG (n : ℕ) : MemLp (G n) 2 μ := (hs n).2.2.2
  have hUerr (n : ℕ) :
      (∫ s in Ioo a b, ‖U n s‖ ^ 2) ≤
        2 * (∫ s in Ioo a b, ‖U n s - u s‖ ^ 2) +
          2 * (∫ s in Ioo a b, ‖u s‖ ^ 2) := by
    simpa [μ, sub_zero, norm_neg] using
      (integral_sq_norm_sub_le_two μ (U n) (0 : ℝ → V) u
        (hU n) MemLp.zero (Lp.memLp u))
  have hGerr (n : ℕ) :
      (∫ s in Ioo a b, ‖G n s‖ ^ 2) ≤
        2 * (∫ s in Ioo a b, ‖G n s - g s‖ ^ 2) +
          2 * (∫ s in Ioo a b, ‖g s‖ ^ 2) := by
    simpa [μ, sub_zero, norm_neg] using
      (integral_sq_norm_sub_le_two μ (G n) (0 : ℝ → V →L[ℝ] ℝ) g
        (hG n) MemLp.zero (Lp.memLp g))
  obtain ⟨Nd, hNd⟩ := Filter.eventually_atTop.1 hd
  have hpoint (n : ℕ) (hn : Nd ≤ n) :
      ‖T.inclusion (U n t)‖ ^ 2 ≤
        2 * C * ((∫ s in Ioo a b, ‖u s‖ ^ 2) +
          ∫ s in Ioo a b, ‖g s‖ ^ 2) +
          2 * C * ((∫ s in Ioo a b, ‖U n s - u s‖ ^ 2) +
            ∫ s in Ioo a b, ‖G n s - g s‖ ^ 2) := by
    have hiU : Integrable (fun s => ‖U n s‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hU n).aestronglyMeasurable).1 (hU n)
    have hiG : Integrable (fun s => ‖G n s‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm (hG n).aestronglyMeasurable).1 (hG n)
    have hsup := smooth_energy_sup_bound T a b hab (U n) (G n)
      (hs n).1 (hs n).2.1.continuous (hNd n hn) t ht
    simp only [intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo] at hsup
    rw [integral_add hiG hiU] at hsup
    have hbase : ‖T.inclusion (U n t)‖ ^ 2 ≤
        C * ((∫ s in Ioo a b, ‖U n s‖ ^ 2) +
          ∫ s in Ioo a b, ‖G n s‖ ^ 2) := by
      calc
        _ ≤ ‖T.inclusion‖ ^ 2 *
            ((∫ s in Ioo a b, ‖U n s‖ ^ 2) / (b - a)) +
          ((∫ s in Ioo a b, ‖G n s‖ ^ 2) +
            ∫ s in Ioo a b, ‖U n s‖ ^ 2) := hsup
        _ ≤ _ := by
          have hGnonneg : 0 ≤ ∫ s in Ioo a b, ‖G n s‖ ^ 2 :=
            integral_nonneg (fun _ => sq_nonneg _)
          have hcoef : 0 ≤ ‖T.inclusion‖ ^ 2 / (b - a) :=
            div_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le)
          have heq : ‖T.inclusion‖ ^ 2 *
                ((∫ s in Ioo a b, ‖U n s‖ ^ 2) / (b - a)) +
                ((∫ s in Ioo a b, ‖G n s‖ ^ 2) +
                  ∫ s in Ioo a b, ‖U n s‖ ^ 2) =
              C * ((∫ s in Ioo a b, ‖U n s‖ ^ 2) +
                ∫ s in Ioo a b, ‖G n s‖ ^ 2) -
                (‖T.inclusion‖ ^ 2 / (b - a)) *
                  (∫ s in Ioo a b, ‖G n s‖ ^ 2) := by
            dsimp [C]
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
          rw [heq]
          linarith [mul_nonneg hcoef hGnonneg]
    have hsum := add_le_add (hUerr n) (hGerr n)
    have hmul := mul_le_mul_of_nonneg_left hsum hC
    nlinarith
  have hlimNorm : Tendsto (fun n => ‖T.inclusion (U n t)‖ ^ 2)
      atTop (nhds (‖h₀ t‖ ^ 2)) :=
    ((hlim.tendsto_at ht).norm).pow 2
  have hlimBound : Tendsto
      (fun n : ℕ =>
        2 * C * ((∫ s in Ioo a b, ‖u s‖ ^ 2) +
          ∫ s in Ioo a b, ‖g s‖ ^ 2) +
          2 * C * ((∫ s in Ioo a b, ‖U n s - u s‖ ^ 2) +
            ∫ s in Ioo a b, ‖G n s - g s‖ ^ 2))
      atTop (nhds (2 * C * ((∫ s in Ioo a b, ‖u s‖ ^ 2) +
        ∫ s in Ioo a b, ‖g s‖ ^ 2))) := by
    convert tendsto_const_nhds.add (hE.const_mul (2 * C)) using 1; simp
  rw [hh₀]
  exact le_of_tendsto_of_tendsto hlimNorm hlimBound
    (Filter.eventually_atTop.2 ⟨Nd, fun n hn => hpoint n hn⟩)

/-- Trace evaluation is Lipschitz with respect to the two L² graph components. -/
theorem energyTrace_difference_bound (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u w : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g k : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hu : HasEnergyTimeDerivative T (Ioo a b) u g)
    (hw : HasEnergyTimeDerivative T (Ioo a b) w k)
    (h j : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (hj : ContinuousOn j (Icc a b))
    (hhu : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (u t)))
    (hjw : j =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (w t)))
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖h t - j t‖ ^ 2 ≤
      2 * (‖T.inclusion‖ ^ 2 / (b - a) + 1) *
        ((∫ s in Ioo a b, ‖(u - w) s‖ ^ 2) +
          ∫ s in Ioo a b, ‖(g - k) s‖ ^ 2) := by
  have hdiff : HasEnergyTimeDerivative T (Ioo a b) (u - w) (g - k) := by
    simpa [sub_eq_add_neg] using
      (HasEnergyTimeDerivative.add T (Ioo a b) hu
        (HasEnergyTimeDerivative.smul T (Ioo a b) hw (-1)))
  have hae : (fun s => h s - j s) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion ((u - w) s)) := by
    filter_upwards [hhu, hjw, Lp.coeFn_sub u w] with s hs hj' hsub
    have hsub' : (u - w) s = u s - w s := by
      simpa only [Pi.sub_apply] using hsub
    simp only [hsub', map_sub, hs, hj']
  exact energyTrace_bound T a b hab (u - w) (g - k) hdiff
    (fun s => h s - j s) (hh.sub hj) hae t ht

/-- The distributional derivative condition defines the linear graph domain. -/
def energyTimeSubmodule (T : HilbertTriple V H) (a b : ℝ) :
    Submodule ℝ
      (Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)) ×
        Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b))) where
  carrier := EnergyTimeClass T (Ioo a b)
  zero_mem' := by
    let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
    let U : Lp V 2 μ := 0
    let G : Lp (V →L[ℝ] ℝ) 2 μ := 0
    change HasEnergyTimeDerivative T (Ioo a b) U G
    intro η hη hηc hηI v
    have hu : (U : ℝ → V) =ᵐ[μ] 0 := Lp.coeFn_zero V 2 μ
    have hg : (G : ℝ → V →L[ℝ] ℝ) =ᵐ[μ] 0 :=
      Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ
    have hiu : (∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (U t)) v) = 0 := by
      calc
        _ = ∫ t in Ioo a b, (0 : ℝ) :=
          integral_congr_ae (hu.mono fun t ht => by simp [ht])
        _ = 0 := by simp
    have hig : (∫ t in Ioo a b, η t * G t v) = 0 := by
      calc
        _ = ∫ t in Ioo a b, (0 : ℝ) :=
          integral_congr_ae (hg.mono fun t ht => by simp [ht])
        _ = 0 := by simp
    rw [hiu, hig]
    simp
  add_mem' := by
    intro p q hp hq
    change HasEnergyTimeDerivative T (Ioo a b)
      (p.1 + q.1) (p.2 + q.2)
    exact HasEnergyTimeDerivative.add T (Ioo a b) hp hq
  smul_mem' := by
    intro c p hp
    change HasEnergyTimeDerivative T (Ioo a b)
      (c • p.1) (c • p.2)
    exact HasEnergyTimeDerivative.smul T (Ioo a b) hp c

/-- The squared L² norm is the integral of the squared pointwise norm. -/
theorem energyTrace_integral_sq_norm {E : Type*}
    [NormedAddCommGroup E]
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp E 2 μ) : (∫ x, ‖f x‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hf := MemLp.eLpNorm_eq_integral_rpow_norm (p := (2 : ENNReal))
    (by norm_num) (by norm_num) (Lp.memLp f)
  have hnorm : ‖f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    rw [Lp.norm_def, hf]
    norm_num [Real.sqrt_eq_rpow]
    positivity
  rw [hnorm, Real.sq_sqrt hnonneg]

/-- Squared-error convergence of smooth representatives gives strong convergence
of both components of the time graph in their actual L² spaces. -/
theorem energyApprox_graph_tendsto (_T : HilbertTriple V H)
    (a b : ℝ)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (U : ℕ → ℝ → V) (G : ℕ → ℝ → V →L[ℝ] ℝ)
    (hU : ∀ n, MemLp (U n) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hG : ∀ n, MemLp (G n) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hconv : Filter.Tendsto
      (fun n => (∫ t in Ioo a b, ‖U n t - u t‖ ^ 2) +
        (∫ t in Ioo a b, ‖G n t - g t‖ ^ 2))
      Filter.atTop (nhds (0 : ℝ))) :
    Filter.Tendsto (fun n => (hU n).toLp (U n)) Filter.atTop (nhds u) ∧
      Filter.Tendsto (fun n => (hG n).toLp (G n)) Filter.atTop (nhds g) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  have hUeq (n : ℕ) :
      (∫ t in Ioo a b, ‖U n t - u t‖ ^ 2) =
        ‖(hU n).toLp (U n) - u‖ ^ 2 := by
    rw [← energyTrace_integral_sq_norm ((hU n).toLp (U n) - u)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hU n).toLp (U n)) u,
      (hU n).coeFn_toLp] with t hsub hto
    rw [hsub, Pi.sub_apply, hto]
  have hGeq (n : ℕ) :
      (∫ t in Ioo a b, ‖G n t - g t‖ ^ 2) =
        ‖(hG n).toLp (G n) - g‖ ^ 2 := by
    rw [← energyTrace_integral_sq_norm ((hG n).toLp (G n) - g)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hG n).toLp (G n)) g,
      (hG n).coeFn_toLp] with t hsub hto
    rw [hsub, Pi.sub_apply, hto]
  have hboundU (n : ℕ) : ‖(hU n).toLp (U n) - u‖ ^ 2 ≤
      (∫ t in Ioo a b, ‖U n t - u t‖ ^ 2) +
        (∫ t in Ioo a b, ‖G n t - g t‖ ^ 2) := by
    rw [← hUeq n]
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
  have hboundG (n : ℕ) : ‖(hG n).toLp (G n) - g‖ ^ 2 ≤
      (∫ t in Ioo a b, ‖U n t - u t‖ ^ 2) +
        (∫ t in Ioo a b, ‖G n t - g t‖ ^ 2) := by
    rw [← hGeq n]
    exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))
  have hU0 : Filter.Tendsto
      (fun n => ‖(hU n).toLp (U n) - u‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) :=
    squeeze_zero (fun n => sq_nonneg _) hboundU hconv
  have hG0 : Filter.Tendsto
      (fun n => ‖(hG n).toLp (G n) - g‖ ^ 2)
      Filter.atTop (nhds (0 : ℝ)) :=
    squeeze_zero (fun n => sq_nonneg _) hboundG hconv
  constructor
  · apply (tendsto_iff_norm_sub_tendsto_zero).2
    convert hU0.sqrt using 1 <;> simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]
  · apply (tendsto_iff_norm_sub_tendsto_zero).2
    convert hG0.sqrt using 1 <;> simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero]

/-- Every W pair admits smooth reflected representatives converging strongly in
both L² graph components. The representatives are the ones with the interior
pivot derivative from the time-mollification theorem. -/
theorem energyTime_smooth_graph_approximation (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)),
      (∀ n : ℕ,
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) ∧
        ContDiff ℝ ∞ (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ))) ∧
      (∀ᶠ n : ℕ in Filter.atTop, ∀ t ∈ Ioo a b,
        HasDerivAt
          (fun τ => T.pivot (T.inclusion
            (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V) τ)))
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ) t) t) ∧
      ∃ (hu : ∀ n : ℕ,
          MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (u₀ : ℝ → V)) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
        (hg : ∀ n : ℕ,
          MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ)) 2
            ((volume : Measure ℝ).restrict (Ioo a b))),
        Filter.Tendsto
          (fun n => (hu n).toLp
            (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (u₀ : ℝ → V))) Filter.atTop (nhds u) ∧
        Filter.Tendsto
          (fun n => (hg n).toLp
            (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
              (g₀ : ℝ → V →L[ℝ] ℝ))) Filter.atTop (nhds g) := by
  let : CompleteSpace V := T.completeV
  obtain ⟨u₀, g₀, _, _, hs, hd, hc⟩ :=
    energyTime_smooth_approximation T a b hab u g hw
  refine ⟨u₀, g₀, (fun n => ⟨(hs n).1, (hs n).2.1⟩), hd,
    (fun n => (hs n).2.2.1), (fun n => (hs n).2.2.2), ?_⟩
  exact energyApprox_graph_tendsto T a b u g
    (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (u₀ : ℝ → V))
    (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (g₀ : ℝ → V →L[ℝ] ℝ))
    (fun n => (hs n).2.2.1) (fun n => (hs n).2.2.2) hc

/-- A chosen continuous H representative of a graph pair. Uniqueness makes
all evaluations independent of the choice. -/
noncomputable def energyTraceRep (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b) (p : energyTimeSubmodule T a b) : ℝ → H :=
  Classical.choose (energy_timeTrace T a b hab p.val.1 p.val.2 p.property)

theorem energyTraceRep_spec (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b) (p : energyTimeSubmodule T a b) :
    ContinuousOn (energyTraceRep T a b hab p) (Icc a b) ∧
      energyTraceRep T a b hab p
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
          (fun s => T.inclusion (p.val.1 s)) := by
  obtain ⟨F, hc, hae, _, _, _⟩ :=
    Classical.choose_spec (energy_timeTrace T a b hab p.val.1 p.val.2 p.property)
  exact ⟨hc, hae⟩

/-- Restricting a W pair preserves its canonical trace on the entire closed
subinterval, including its two endpoints. -/
theorem energyTrace_restrict (T : HilbertTriple V H)
    (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g) :
    ∃ (u' : Lp V 2 ((volume : Measure ℝ).restrict (Ioo c d)))
      (g' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo c d))),
      ∃ hw' : HasEnergyTimeDerivative T (Ioo c d) u' g',
        (u' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)] (u : ℝ → V) ∧
        (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
          (g : ℝ → V →L[ℝ] ℝ) ∧
        EqOn (energyTraceRep T a b hab ⟨(u, g), hw⟩)
          (energyTraceRep T c d hcd ⟨(u', g'), hw'⟩) (Icc c d) := by
  obtain ⟨u', g', hw', hue, hge⟩ :=
    HasEnergyTimeDerivative.restrict T a b c d hac hcd hdb u g hw
  refine ⟨u', g', hw', hue, hge, ?_⟩
  have hsub : Ioo c d ⊆ Ioo a b := by
    intro t ht
    exact ⟨lt_of_le_of_lt hac ht.1, lt_of_lt_of_le ht.2 hdb⟩
  have hclosed : Icc c d ⊆ Icc a b := by
    intro t ht
    exact ⟨hac.trans ht.1, ht.2.trans hdb⟩
  obtain ⟨hc, hae⟩ := energyTraceRep_spec T a b hab
    (⟨(u, g), hw⟩ : energyTimeSubmodule T a b)
  obtain ⟨hc', hae'⟩ := energyTraceRep_spec T c d hcd
    (⟨(u', g'), hw'⟩ : energyTimeSubmodule T c d)
  have haeSub : energyTraceRep T a b hab ⟨(u, g), hw⟩
      =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
        (fun t => T.inclusion (u' t)) := by
    have h := ae_restrict_of_ae_restrict_of_subset hsub hae
    filter_upwards [h, hue] with t ht hu't
    exact ht.trans (congrArg T.inclusion hu't.symm)
  exact energyTrace_unique T c d hcd u'
    (energyTraceRep T a b hab ⟨(u, g), hw⟩)
    (energyTraceRep T c d hcd ⟨(u', g'), hw'⟩)
    (hc.mono hclosed) hc' haeSub hae'

/-- Evaluation of the continuous trace is linear on the energy graph. -/
noncomputable def energyTraceAtLinear (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b) (t : ℝ) (ht : t ∈ Icc a b) :
    energyTimeSubmodule T a b →ₗ[ℝ] H where
  toFun := fun p => energyTraceRep T a b hab p t
  map_add' := by
    intro p q
    obtain ⟨hpc, hpae⟩ := energyTraceRep_spec T a b hab p
    obtain ⟨hqc, hqae⟩ := energyTraceRep_spec T a b hab q
    obtain ⟨hpqc, hpqae⟩ := energyTraceRep_spec T a b hab (p + q)
    have hpqae' : energyTraceRep T a b hab (p + q)
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
          (fun s => T.inclusion ((p.val.1 + q.val.1) s)) := by
      simpa only [Submodule.coe_add, Prod.fst_add] using hpqae
    have hsumAe : (fun s => energyTraceRep T a b hab p s +
        energyTraceRep T a b hab q s)
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
          (fun s => T.inclusion ((p.val.1 + q.val.1) s)) := by
      filter_upwards [hpae, hqae, Lp.coeFn_add p.val.1 q.val.1] with s hp hq hsum
      have hsum' : (p.val.1 + q.val.1) s = p.val.1 s + q.val.1 s := by
        simpa only [Pi.add_apply] using hsum
      simp only [hsum', map_add, hp, hq]
    have heq := energyTrace_unique T a b hab (p.val.1 + q.val.1)
      (energyTraceRep T a b hab (p + q))
      (fun s => energyTraceRep T a b hab p s +
        energyTraceRep T a b hab q s)
      hpqc (hpc.add hqc) hpqae' hsumAe
    exact heq ht
  map_smul' := by
    intro c p
    obtain ⟨hpc, hpae⟩ := energyTraceRep_spec T a b hab p
    obtain ⟨hcpc, hcpae⟩ := energyTraceRep_spec T a b hab (c • p)
    have hcpae' : energyTraceRep T a b hab (c • p)
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
          (fun s => T.inclusion ((c • p.val.1) s)) := by
      simpa only [Submodule.coe_smul, Prod.smul_fst] using hcpae
    have hsmulAe : (fun s => c • energyTraceRep T a b hab p s)
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
          (fun s => T.inclusion ((c • p.val.1) s)) := by
      filter_upwards [hpae, Lp.coeFn_smul c p.val.1] with s hp hsmul
      have hsmul' : (c • p.val.1) s = c • p.val.1 s := by
        simpa only [Pi.smul_apply] using hsmul
      simp only [hsmul', map_smul, hp]
    have heq := energyTrace_unique T a b hab (c • p.val.1)
      (energyTraceRep T a b hab (c • p))
      (fun s => c • energyTraceRep T a b hab p s)
      hcpc (hpc.const_smul c) hcpae' hsmulAe
    exact heq ht

/-- At every time, evaluation of the canonical trace is a bounded linear map
on the energy graph with its inherited product L² norm. -/
noncomputable def energyTraceAt (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b) (t : ℝ) (ht : t ∈ Icc a b) :
    energyTimeSubmodule T a b →L[ℝ] H :=
  let C : ℝ := ‖T.inclusion‖ ^ 2 / (b - a) + 1
  let K : ℝ := 4 * C + 1
  (energyTraceAtLinear T a b hab t ht).mkContinuous K (by
    intro p
    have hC : 0 ≤ C := by
      dsimp [C]
      have := div_nonneg (sq_nonneg ‖T.inclusion‖) (sub_nonneg.mpr hab.le)
      linarith
    obtain ⟨hc, hae⟩ := energyTraceRep_spec T a b hab p
    have hb := energyTrace_bound T a b hab p.val.1 p.val.2 p.property
      (energyTraceRep T a b hab p) hc hae t ht
    have hb' : ‖energyTraceAtLinear T a b hab t ht p‖ ^ 2 ≤
        2 * C * (‖p.val.1‖ ^ 2 + ‖p.val.2‖ ^ 2) := by
      simpa only [energyTraceAtLinear, LinearMap.coe_mk, AddHom.coe_mk,
        energyTrace_integral_sq_norm] using hb
    have hnormU : ‖p.val.1‖ ≤ ‖p‖ := by
      simpa using (norm_fst_le p.val)
    have hnormG : ‖p.val.2‖ ≤ ‖p‖ := by
      simpa using (norm_snd_le p.val)
    have hU2 : ‖p.val.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnormU)
        (add_nonneg (norm_nonneg p) (norm_nonneg p.val.1))]
    have hG2 : ‖p.val.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnormG)
        (add_nonneg (norm_nonneg p) (norm_nonneg p.val.2))]
    have hsq : ‖energyTraceAtLinear T a b hab t ht p‖ ^ 2 ≤
        4 * C * ‖p‖ ^ 2 := by
      calc
        _ ≤ 2 * C * (‖p.val.1‖ ^ 2 + ‖p.val.2‖ ^ 2) := hb'
        _ ≤ 2 * C * (2 * ‖p‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
        _ = 4 * C * ‖p‖ ^ 2 := by ring
    have hK : 0 ≤ K := by dsimp [K]; linarith
    have hcoef : 4 * C ≤ K ^ 2 := by
      dsimp [K]
      nlinarith [sq_nonneg C]
    have hq : ‖energyTraceAtLinear T a b hab t ht p‖ ^ 2 ≤
        (K * ‖p‖) ^ 2 := by
      calc
        _ ≤ 4 * C * ‖p‖ ^ 2 := hsq
        _ ≤ K ^ 2 * ‖p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
        _ = (K * ‖p‖) ^ 2 := by ring
    nlinarith [norm_nonneg (energyTraceAtLinear T a b hab t ht p),
      mul_nonneg hK (norm_nonneg p)])

/-- A time-independent operator bound for every trace evaluation. -/
theorem energyTraceAt_norm_le (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖energyTraceAt T a b hab t ht‖ ≤
      4 * (‖T.inclusion‖ ^ 2 / (b - a) + 1) + 1 := by
  unfold energyTraceAt
  apply LinearMap.mkContinuous_norm_le
  have : 0 ≤ ‖T.inclusion‖ ^ 2 / (b - a) :=
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le)
  linarith

/-- The continuous representative depends uniformly on its graph pair. -/
theorem energyTrace_graph_lipschitz (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b)
    (p q : energyTimeSubmodule T a b) (t : ℝ) (ht : t ∈ Icc a b) :
    ‖energyTraceRep T a b hab p t - energyTraceRep T a b hab q t‖ ≤
      (4 * (‖T.inclusion‖ ^ 2 / (b - a) + 1) + 1) * ‖p - q‖ := by
  let L := energyTraceAt T a b hab t ht
  let K : ℝ := 4 * (‖T.inclusion‖ ^ 2 / (b - a) + 1) + 1
  have hL : ‖L‖ ≤ K := energyTraceAt_norm_le T a b hab t ht
  have heval (r : energyTimeSubmodule T a b) :
      L r = energyTraceRep T a b hab r t := rfl
  calc
    _ = ‖L (p - q)‖ := by rw [map_sub, heval, heval]
    _ ≤ ‖L‖ * ‖p - q‖ := L.le_opNorm (p - q)
    _ ≤ K * ‖p - q‖ :=
      mul_le_mul_of_nonneg_right hL (norm_nonneg _)

/-- The whole representative is continuous in the graph norm uniformly on
the closed time interval. -/
theorem energyTrace_graph_continuous (T : HilbertTriple V H)
    (a b : ℝ) (hab : a < b) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ p q : energyTimeSubmodule T a b, ‖p - q‖ < δ →
        ∀ t ∈ Icc a b,
          ‖energyTraceRep T a b hab p t - energyTraceRep T a b hab q t‖ < ε := by
  let K : ℝ := 4 * (‖T.inclusion‖ ^ 2 / (b - a) + 1) + 1
  have hK : 0 < K := by
    dsimp [K]
    have : 0 ≤ ‖T.inclusion‖ ^ 2 / (b - a) :=
      div_nonneg (sq_nonneg _) (sub_nonneg.mpr hab.le)
    linarith
  intro ε hε
  refine ⟨ε / K, div_pos hε hK, ?_⟩
  intro p q hpq t ht
  have hbound := energyTrace_graph_lipschitz T a b hab p q t ht
  have hlt : K * ‖p - q‖ < K * (ε / K) :=
    mul_lt_mul_of_pos_left hpq hK
  have hright : K * (ε / K) = ε := by field_simp
  exact lt_of_le_of_lt hbound (hright ▸ hlt)
end MathLeanDirichletHeatKernelBounds.Internal.Variational
