/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Limit

/-! Initial H trace of the implicit Euler weak limit. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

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

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
  {a b : ℝ} (hab : a < b)
  (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)

/-- Discrete integration by parts retains the arbitrary H initial datum.
The scalar C¹ test vanishes only at the final endpoint. -/
theorem implicitEuler_initial_ibp (N : ℕ) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hφb : φ b = 0) (v : V) :
    (∫ t in a..b, T.pivotCLM (eulerAffinePath T A hω hab N F h₀ t) v * deriv φ t) =
      -(∫ t in a..b, eulerDualDerivativePath T A hω hab N F h₀ t v * φ t) -
        φ a * T.pivotCLM h₀ v := by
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
      -φ a * T.pivotCLM h₀ v - ∑ k : Fin (N + 1), d k v *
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
        simp only [hφb, zero_sub, hrtest]
        have hs : (∑ k : Fin (N + 1), c k * (-τ⁻¹ *
            ∫ t in timePartitionPoint a b N k.val..
              timePartitionPoint a b N (k.val + 1), φ t)) =
            -∑ k : Fin (N + 1), d k v *
            ∫ t in timePartitionPoint a b N k.val..
              timePartitionPoint a b N (k.val + 1), φ t := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro k _
          rw [hcoeff]
          ring
        rw [hs]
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
  ring


private theorem continuous_timeAverage_memLp {a b : ℝ} (f : ℝ → ℝ)
    (hf : Continuous f) : MemLp f 2 (timeAverageMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hf.norm.continuousOn
  apply (memLp_const C).mono' hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact hC (mem_image_of_mem _ ⟨ht.1.le, ht.2⟩)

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

set_option maxHeartbeats 800000 in
-- The scalar endpoint passage elaborates both L² reconstructions and their dual pairings.
/-- Weak Euler limits retain the initial boundary term for every scalar C¹ test
vanishing at b, without any convergence assumption on the initial time slice. -/
theorem implicitEuler_limit_initial_ibp
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hu : ∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
        atTop (𝓝 (ℓ u)))
    (hg : ∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerDualDerivativeLp T A hω hab (σ n) F h₀))
        atTop (𝓝 (ℓ g)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηb : η b = 0) (v : V) :
    (∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂timeAverageMeasure a b) =
      -(∫ t, η t * g t v ∂timeAverageMeasure a b) - η a * T.pivot h₀ v := by
  let μ := timeAverageMeasure a b
  have hη₂ : MemLp η 2 μ :=
    continuous_timeAverage_memLp η hη.continuous
  have hdη₂ : MemLp (deriv η) 2 μ :=
    continuous_timeAverage_memLp (deriv η) (hη.continuous_deriv (by simp))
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
        -dualTest W (eulerDualDerivativeLp T A hω hab N F h₀) -
          η a * T.pivot h₀ v := by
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
    simpa only [intervalIntegral.integral_of_le hab.le, μ, timeAverageMeasure,
      HilbertTriple.pivotCLM_apply] using
      implicitEuler_initial_ibp T A hω hab F h₀ N η hη hηb v
  have hleft := hu ((dualTest dW).comp L)
  have hgap := ((dualTest dW).continuous.tendsto 0).comp
    ((euler_reconstruction_gap_tendsto T A hω hab F h₀).comp hσ.tendsto_atTop)
  have hright := (hg (dualTest W)).neg.sub
    (tendsto_const_nhds (x := η a * T.pivot h₀ v))
  have heq := tendsto_nhds_unique (hleft.add hgap)
    (hright.congr' (Eventually.of_forall fun n => (hdiscrete (σ n)).symm))
  simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at heq
  rw [heval, hdeval] at heq
  exact heq


private theorem trace_initial_ibp (hab : a < b)
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h : ℝ → H) (G : ℝ → V →L[ℝ] ℝ)
    (hmatch : ∀ t ∈ Icc a b, T.pivot (h t) = G t)
    (hinc : ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
      G t - G r = ∫ τ in r..t, g τ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hηb : η b = 0) (v : V) :
    (∫ t, deriv η t * T.pivot (h t) v ∂timeAverageMeasure a b) =
      -(∫ t, η t * g t v ∂timeAverageMeasure a b) - η a * T.pivot (h a) v := by
  let := T.completeV
  have hgI : IntervalIntegrable (g : ℝ → V →L[ℝ] ℝ) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    exact memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent (by norm_num))
  let q : ℝ → ℝ := fun t => T.pivot (h a) v + dualPrimitive a (g : ℝ → V →L[ℝ] ℝ) t v
  have hcDiff : ContDiffOn ℝ 1 (fun _ : ℝ => T.pivot (h a) v) (uIcc a b) :=
    contDiff_const.contDiffOn
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => T.pivot (h a) v) a b :=
    hcDiff.absolutelyContinuousOnInterval
  have hq : AbsolutelyContinuousOnInterval q a b :=
    hc.add (dualPrimitive_eval_absolutelyContinuousOnInterval a b g hgI v)
  have hηAC : AbsolutelyContinuousOnInterval η a b :=
    hη.contDiffOn.absolutelyContinuousOnInterval
  have hparts := hq.integral_mul_deriv_eq_deriv_mul hηAC
  have hd : (∫ t in a..b, deriv q t * η t) = ∫ t in a..b, g t v * η t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ae_imp_of_ae_restrict
      (dualPrimitive_eval_ae_hasDerivAt a b hab.le g hgI v),
      Measure.ae_ne volume b] with t ht htb hmem
    have ht' : t ∈ Ioo a b := by
      have hm : t ∈ Ioc a b := by simpa [uIoc_of_le hab.le] using hmem
      exact ⟨hm.1, lt_of_le_of_ne hm.2 htb⟩
    rw [((ht ht').const_add (T.pivot (h a) v)).deriv]
  have hqa : q a = T.pivot (h a) v := by simp [q, dualPrimitive]
  rw [hd, hηb, hqa] at hparts
  have hqt (t : ℝ) (ht : t ∈ Icc a b) : q t = T.pivot (h t) v := by
    have hi := hinc a ⟨le_rfl, hab.le⟩ t ht
    have he := congrArg (fun L : V →L[ℝ] ℝ => L v) hi
    simp only [_root_.sub_apply, ← hmatch t ht, ← hmatch a ⟨le_rfl, hab.le⟩] at he
    dsimp only [q, dualPrimitive]
    rw [ContinuousLinearMap.intervalIntegral_apply
      (hgI.mono_set (by
        rw [uIcc_of_le hab.le, uIcc_of_le ht.1]
        exact Icc_subset_Icc le_rfl ht.2))] at he ⊢
    linarith only [he]
  have hl : (∫ t in a..b, q t * deriv η t) =
      ∫ t, deriv η t * T.pivot (h t) v ∂timeAverageMeasure a b := by
    rw [intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [hqt t ⟨ht.1.le, ht.2⟩, mul_comm]
  have hr : (∫ t in a..b, g t v * η t) =
      ∫ t, η t * g t v ∂timeAverageMeasure a b := by
    rw [intervalIntegral.integral_of_le hab.le]
    apply integral_congr_ae
    filter_upwards with t
    exact mul_comm _ _
  rw [hl, hr] at hparts
  simp only [mul_zero, zero_sub] at hparts
  linarith only [hparts]

/-- Every continuous H representative of the actual Euler weak limit recovers
its arbitrary H initial datum. Density of V in H is used through pivot injectivity;
no V norm of h₀ or pointwise convergence of the discrete energy paths is needed. -/
theorem implicitEuler_limit_initial_trace
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hu : ∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerConstantPathLp T A hω hab F h₀ (σ n)))
        atTop (𝓝 (ℓ u)))
    (hg : ∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (eulerDualDerivativeLp T A hω hab (σ n) F h₀))
        atTop (𝓝 (ℓ g)))
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (u t))) :
    h a = h₀ := by
  obtain ⟨_, _, _, _, k, G, hk, hku, _, hmatch, hinc⟩ :=
    implicitEuler_limit_energyClass T A hω hab F h₀ u g σ hσ hu hg
  have hkinit : k a = h₀ := by
    apply T.pivot_injective
    ext v
    let η : ℝ → ℝ := fun t => b - t
    have hη : ContDiff ℝ 1 η := contDiff_const.sub contDiff_id
    have hηb : η b = 0 := sub_self b
    have hi := implicitEuler_limit_initial_ibp T A hω hab F h₀ u g σ hσ hu hg η hη hηb v
    have hc := trace_initial_ibp T hab g k G hmatch hinc η hη hηb v
    have hl : (∫ t, deriv η t * T.pivot (k t) v ∂timeAverageMeasure a b) =
        ∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂timeAverageMeasure a b := by
      apply integral_congr_ae
      filter_upwards [hku] with t ht
      rw [ht]
    rw [hl] at hc
    have hbnd : (b - a) * T.pivot (k a) v = (b - a) * T.pivot h₀ v := by
      dsimp only [η] at hi hc
      linarith only [hi, hc]
    exact mul_left_cancel₀ (sub_ne_zero.mpr hab.ne.symm) hbnd
  have hhk : EqOn h k (Icc a b) := by
    apply Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hab.ne
    · exact ae_restrict_of_ae_eq_of_ae_restrict Ioc_ae_eq_Icc (hae.trans hku.symm)
    · exact hh
    · exact hk
  exact (hhk ⟨le_rfl, hab.le⟩).trans hkinit

end MathLeanDirichletHeatKernelBounds.Internal.Variational
