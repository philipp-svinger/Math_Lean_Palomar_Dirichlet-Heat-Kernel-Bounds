/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.Topology.Order.LiminfLimsup

/-! Weak sequential compactness for the energy/dual Bochner pair. Riesz is used
only in the proof; the limiting derivative remains in the continuous dual. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace

local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V]

/-- Transport the Hilbert inner product through Riesz, retaining the dual norm. -/
instance instInnerProductSpaceHilbertDual : InnerProductSpace ℝ (V →L[ℝ] ℝ) where
  inner f g := ⟪(InnerProductSpace.toDual ℝ V).symm f,
    (InnerProductSpace.toDual ℝ V).symm g⟫_ℝ
  norm_sq_eq_re_inner f := by
    simpa only [(InnerProductSpace.toDual ℝ V).symm.norm_map] using
      norm_sq_eq_re_inner (𝕜 := ℝ) ((InnerProductSpace.toDual ℝ V).symm f)
  conj_inner_symm f g := inner_conj_symm _ _
  add_left f g h := by rw [map_add, inner_add_left]
  smul_left f g r := by rw [map_smul, inner_smul_left]

/-- The continuous dual of a separable Hilbert space is separable by Riesz. -/
instance instSecondCountableTopologyHilbertDual [SecondCountableTopology V] :
    SecondCountableTopology (V →L[ℝ] ℝ) :=
  (InnerProductSpace.toDual ℝ V).symm.toHomeomorph.secondCountableTopology

/-- A bounded sequence in a separable real Hilbert space has a weak subsequence. -/
theorem hilbert_weak_subsequence [SecondCountableTopology V]
    (u : ℕ → V) (C : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ v : V, ‖v‖ ≤ C ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun n => ℓ (u (σ n))) atTop (𝓝 (ℓ v)) := by
  let R := InnerProductSpace.toDual ℝ V
  let w : ℕ → WeakDual ℝ V := fun n => (R (u n)).toWeakDual
  have hw : ∀ n, w n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : V →L[ℝ] ℝ) C := by
    intro n
    simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right, w,
      StrongDual.toStrongDual_toWeakDual, R.norm_map] using hu n
  obtain ⟨f, hf, σ, hσ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := V) 0 C) hw
  refine ⟨R.symm f.toStrongDual, ?_, σ, hσ, ?_⟩
  · simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right,
      R.symm.norm_map] using hf
  · intro ℓ
    have hEval : Continuous (fun g : WeakDual ℝ V => g (R.symm ℓ)) :=
      WeakDual.continuous_eval continuous_id (R.symm ℓ)
    have h := (hEval.tendsto f).comp hlim
    have heval (g : WeakDual ℝ V) : g (R.symm ℓ) = ℓ (R.symm g.toStrongDual) := by
      calc
        g (R.symm ℓ) = ⟪R.symm g.toStrongDual, R.symm ℓ⟫_ℝ :=
          (InnerProductSpace.toDual_symm_apply).symm
        _ = ⟪R.symm ℓ, R.symm g.toStrongDual⟫_ℝ := real_inner_comm _ _
        _ = ℓ (R.symm g.toStrongDual) := InnerProductSpace.toDual_symm_apply
    simpa only [Function.comp_def, heval, w, StrongDual.toStrongDual_toWeakDual,
      R.symm_apply_apply] using h

omit [CompleteSpace V] in
/-- Weak convergence retains every eventual uniform norm bound. -/
theorem weakLimit_norm_le_of_bound (u : ℕ → V) (v : V)
    (hweak : ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (C : ℝ) (hu : ∀ᶠ n in atTop, ‖u n‖ ≤ C) : ‖v‖ ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨n, hn⟩ := hu.exists
    exact (norm_nonneg (u n)).trans hn
  by_cases hv : v = 0
  · simpa [hv] using hC
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlim := (hweak (innerSL ℝ v)).norm
  have hle : ‖(innerSL ℝ v) v‖ ≤ ‖v‖ * C :=
    le_of_tendsto hlim (hu.mono fun n h =>
      (norm_inner_le_norm v (u n)).trans (mul_le_mul_of_nonneg_left h (norm_nonneg v)))
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hle
  nlinarith

omit [CompleteSpace V] in
/-- Weak lower semicontinuity of the norm for a bounded Hilbert sequence. -/
theorem weakLimit_norm_le (u : ℕ → V) (v : V)
    (hweak : ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v)))
    (C : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) :
    ‖v‖ ≤ liminf (fun n => ‖u n‖) atTop := by
  have hb' : atTop.IsBoundedUnder (· ≤ ·) (fun n => ‖u n‖) :=
    ⟨C, (show ∀ᶠ n : ℕ in atTop, ‖u n‖ ≤ C from Eventually.of_forall hu)⟩
  have hb := hb'.isCoboundedUnder_ge
  have hl : atTop.IsBoundedUnder (· ≥ ·) (fun n => ‖u n‖) :=
    ⟨0, (show ∀ᶠ n : ℕ in atTop, 0 ≤ ‖u n‖ from
      Eventually.of_forall (fun n => norm_nonneg (u n)))⟩
  apply (le_liminf_iff hb hl).2
  intro r hr
  by_cases hv : v = 0
  · exact Eventually.of_forall (fun n => lt_of_lt_of_le (by simpa [hv] using hr)
      (norm_nonneg (u n)))
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hlim := (hweak (innerSL ℝ v)).norm
  have hlt : ‖v‖ * r < ‖(innerSL ℝ v) v‖ := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖v‖)]
    nlinarith
  filter_upwards [hlim.eventually (eventually_gt_nhds hlt)] with n hn'
  have hi := norm_inner_le_norm (𝕜 := ℝ) v (u n)
  change ‖v‖ * r < ‖⟪v, u n⟫_ℝ‖ at hn'
  nlinarith

omit [CompleteSpace V] in
/-- The general lower semicontinuity statement, with no boundedness assumption.
Extended norms permit an infinite liminf as well as a finite one. -/
theorem weakLimit_enorm_le (u : ℕ → V) (v : V)
    (hweak : ∀ ℓ : V →L[ℝ] ℝ, Tendsto (fun n => ℓ (u n)) atTop (𝓝 (ℓ v))) :
    ENNReal.ofReal ‖v‖ ≤ liminf (fun n => ENNReal.ofReal ‖u n‖) atTop := by
  apply (le_liminf_iff).2
  intro r hr
  by_cases hv : v = 0
  · simp [hv] at hr
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hrfin : r ≠ ⊤ := ne_top_of_lt hr
  have hrr : r.toReal < ‖v‖ := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg v)] using
      (ENNReal.toReal_lt_toReal hrfin ENNReal.ofReal_ne_top).2 hr
  have hlim := (hweak (innerSL ℝ v)).norm
  have hlt : ‖v‖ * r.toReal < ‖(innerSL ℝ v) v‖ := by
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖v‖)]
    nlinarith
  filter_upwards [hlim.eventually (eventually_gt_nhds hlt)] with n hn'
  apply (ENNReal.toReal_lt_toReal hrfin ENNReal.ofReal_ne_top).1
  rw [ENNReal.toReal_ofReal (norm_nonneg (u n))]
  have hi := norm_inner_le_norm (𝕜 := ℝ) v (u n)
  change ‖v‖ * r.toReal < ‖⟪v, u n⟫_ℝ‖ at hn'
  nlinarith

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsSeparable μ]
  [SecondCountableTopology V]

/-- Both Bochner spaces and their product are complete and separable. The `WithLp 2`
product also carries the Hilbert inner product inherited from the two factors. -/
theorem bochnerHilbert_complete_separable :
    (CompleteSpace (Lp V 2 μ) ∧ SecondCountableTopology (Lp V 2 μ)) ∧
    (CompleteSpace (Lp (V →L[ℝ] ℝ) 2 μ) ∧
      SecondCountableTopology (Lp (V →L[ℝ] ℝ) 2 μ)) ∧
    (CompleteSpace (Lp V 2 μ × Lp (V →L[ℝ] ℝ) 2 μ) ∧
      SecondCountableTopology (Lp V 2 μ × Lp (V →L[ℝ] ℝ) 2 μ)) ∧
    (CompleteSpace (WithLp 2 (Lp V 2 μ × Lp (V →L[ℝ] ℝ) 2 μ)) ∧
      SecondCountableTopology (WithLp 2 (Lp V 2 μ × Lp (V →L[ℝ] ℝ) 2 μ))) := by
  exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩

/-- A common weak subsequence for bounded energy and continuous-dual Bochner paths.
The last clause includes all scalar continuous linear functionals on the product. -/
theorem bochnerHilbert_weak_subsequence
    (u : ℕ → Lp V 2 μ) (g : ℕ → Lp (V →L[ℝ] ℝ) 2 μ)
    (C D : ℝ) (hu : ∀ n, ‖u n‖ ≤ C) (hg : ∀ n, ‖g n‖ ≤ D) :
    ∃ v : Lp V 2 μ, ∃ f : Lp (V →L[ℝ] ℝ) 2 μ,
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ‖v‖ ≤ C ∧ ‖f‖ ≤ D ∧
      (∀ ℓ : Lp V 2 μ →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (u (σ n))) atTop (𝓝 (ℓ v))) ∧
      (∀ ℓ : Lp (V →L[ℝ] ℝ) 2 μ →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (g (σ n))) atTop (𝓝 (ℓ f))) ∧
      (∀ ℓ : (Lp V 2 μ × Lp (V →L[ℝ] ℝ) 2 μ) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (u (σ n), g (σ n))) atTop (𝓝 (ℓ (v, f)))) := by
  obtain ⟨v, hv, σ, hσ, hvlim⟩ := hilbert_weak_subsequence u C hu
  obtain ⟨f, hf, ρ, hρ, hflim⟩ :=
    hilbert_weak_subsequence (fun n => g (σ n)) D (fun n => hg (σ n))
  have hvl : ∀ ℓ : Lp V 2 μ →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (u ((σ ∘ ρ) n))) atTop (𝓝 (ℓ v)) :=
    fun ℓ => (hvlim ℓ).comp hρ.tendsto_atTop
  refine ⟨v, f, σ ∘ ρ, hσ.comp hρ, hv, hf, hvl, hflim, ?_⟩
  intro ℓ
  have h := (hvl (ℓ.comp (ContinuousLinearMap.inl ℝ _ _))).add
    (hflim (ℓ.comp (ContinuousLinearMap.inr ℝ _ _)))
  have heq (x : Lp V 2 μ) (y : Lp (V →L[ℝ] ℝ) 2 μ) :
      ℓ (x, 0) + ℓ (0, y) = ℓ (x, y) := by
    rw [← map_add]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, Function.comp_apply, heq] using h

end MathLeanDirichletHeatKernelBounds.Internal.Variational
