/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.TimeCutoffs
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.TraceConsequences

open MeasureTheory
open Set
open scoped Interval
open scoped RealInnerProductSpace InnerProductSpace
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ContDiff
open scoped Convolution

/-- An arbitrary integrable Hilbert forcing on a finite interval can be
zero-extended and averaged with L¹ contraction and convergence in its original
interval norm. No L² or uniform bound on the forcing is supplied. -/
theorem boundedOpen_mixed_timeMollify_L1 {d : ℕ}
    (D : Set (Space d)) (a b : ℝ)
    (k : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b))) :
    (∀ (ε : ℝ) (hε : 0 < ε),
      Integrable (timeMollify ε hε ((Ioo a b).indicator k)) volume ∧
      (∫ t, ‖timeMollify ε hε ((Ioo a b).indicator k) t‖) ≤
        ∫ t in Ioo a b, ‖k t‖) ∧
    Filter.Tendsto
      (fun n : ℕ => ∫ t in Ioo a b,
        ‖timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          ((Ioo a b).indicator k) t - k t‖)
      Filter.atTop (nhds (0 : ℝ)) := by
  have hzero : Integrable ((Ioo a b).indicator k) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hk
  refine ⟨?_, timeMollify_zeroExtend_L1_tendsto a b k hk⟩
  intro ε hε
  refine ⟨timeMollify_integrable ε hε _ hzero, ?_⟩
  simpa only [norm_indicator_eq_indicator_norm, integral_indicator measurableSet_Ioo] using
    timeMollify_L1_bound ε hε _ hzero

/-- Differences of arbitrary interval L¹ Hilbert forcings retain the contraction
after zero extension and mollification. -/
theorem boundedOpen_mixed_timeMollify_L1_difference {d : ℕ}
    (D : Set (Space d)) (a b ε : ℝ) (hε : 0 < ε)
    (k l : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D))
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b))) :
    (∫ t, ‖timeMollify ε hε ((Ioo a b).indicator k) t -
      timeMollify ε hε ((Ioo a b).indicator l) t‖) ≤
      ∫ t in Ioo a b, ‖k t - l t‖ := by
  have hkzero : Integrable ((Ioo a b).indicator k) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hk
  have hlzero : Integrable ((Ioo a b).indicator l) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 hl
  have hb := timeMollify_L1_sub_bound ε hε _ _ hkzero hlzero
  have hnorm (t : ℝ) :
      ‖(Ioo a b).indicator k t - (Ioo a b).indicator l t‖ =
      (Ioo a b).indicator (fun t => ‖k t - l t‖) t := by
    by_cases ht : t ∈ Ioo a b <;> simp [ht]
  simpa only [hnorm, integral_indicator measurableSet_Ioo] using hb

/-- The canonical trace of an actual W path controls an integrable H-valued
perturbation by its L¹ norm. -/
theorem W_l1H_pairing {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p : energyTimeSubmodule T a b) (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b))) :
    ∃ M : ℝ,
      Integrable (fun t => ⟪k t,
        energyTraceRep T a b hab p t⟫_ℝ)
        ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      |∫ t in Ioo a b, ⟪k t,
        energyTraceRep T a b hab p t⟫_ℝ| ≤
        M * ∫ t in Ioo a b, ‖k t‖ := by
  let h := energyTraceRep T a b hab p
  have hc : ContinuousOn h (Icc a b) := (energyTraceRep_spec T a b hab p).1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hMb : ∀ t ∈ Icc a b, ‖h t‖ ≤ M := by
    intro t ht
    exact hM (h t) ⟨t, ht, rfl⟩
  have hMeas : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMae : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h t‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun t ht => hMb t (Ioo_subset_Icc_self ht))
  exact ⟨M, energy_l1H_pairing_bound _ k h hk hMeas M hMae⟩

/-- The L¹ forcing pairing remains stable for two actual W traces and
two integrable Hilbert forcings. -/
theorem W_l1H_pairing_stability {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p q : energyTimeSubmodule T a b) (k₁ k₂ : ℝ → H)
    (hk₁ : Integrable k₁ ((volume : Measure ℝ).restrict (Ioo a b)))
    (hk₂ : Integrable k₂ ((volume : Measure ℝ).restrict (Ioo a b))) :
    ∃ M N : ℝ,
      |(∫ s in Ioo a b, ⟪k₁ s, energyTraceRep T a b hab p s⟫_ℝ) -
        ∫ s in Ioo a b, ⟪k₂ s, energyTraceRep T a b hab q s⟫_ℝ| ≤
        M * (∫ s in Ioo a b, ‖k₁ s - k₂ s‖) +
          N * (∫ s in Ioo a b, ‖k₂ s‖) := by
  let h₁ := energyTraceRep T a b hab p
  let h₂ := energyTraceRep T a b hab q
  have hc₁ : ContinuousOn h₁ (Icc a b) := (energyTraceRep_spec T a b hab p).1
  have hc₂ : ContinuousOn h₂ (Icc a b) := (energyTraceRep_spec T a b hab q).1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc₁).isBounded
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn (hc₁.sub hc₂)).isBounded
  have hh₁ : AEStronglyMeasurable h₁
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc₁.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hh₂ : AEStronglyMeasurable h₂
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc₂.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h₁ s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hM (h₁ s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  have hNa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖h₁ s - h₂ s‖ ≤ N :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hN (h₁ s - h₂ s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  refine ⟨M, N, ?_⟩
  simpa only [h₁, h₂] using
    (energy_l1H_pairing_stability_bound _ k₁ k₂ h₁ h₂
      hk₁ hk₂ hh₁ hh₂ M N hMa hNa)

/-- The dual derivative of a W path and an actual L¹H perturbation
obey the joint L² dual and L¹H pairing bound on the time interval. -/
theorem W_l2Dual_l1H_pairing {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p : energyTimeSubmodule T a b) (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b))) :
    ∃ M : ℝ,
      Integrable (fun s => p.val.2 s (p.val.1 s) +
        ⟪k s, energyTraceRep T a b hab p s⟫_ℝ)
        ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      |∫ s in Ioo a b, (p.val.2 s (p.val.1 s) +
        ⟪k s, energyTraceRep T a b hab p s⟫_ℝ)| ≤
        ‖p.val.2‖ * ‖p.val.1‖ + M * ∫ s in Ioo a b, ‖k s‖ := by
  let h := energyTraceRep T a b hab p
  have hc : ContinuousOn h (Icc a b) := (energyTraceRep_spec T a b hab p).1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hM (h s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  refine ⟨M, ?_⟩
  simpa only [h] using
    (energy_l2Dual_l1H_pairing_bound _ p.val.2 p.val.1 k h hk hh M hMa)

/-- The mixed pairing of an actual W path and L¹ Hilbert forcing has an
absolute-integral estimate, allowing restriction to later time intervals. -/
theorem W_l2Dual_l1H_pairing_abs {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p : energyTimeSubmodule T a b) (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b))) :
    ∃ M : ℝ,
      Integrable (fun s => p.val.2 s (p.val.1 s) +
        ⟪k s, energyTraceRep T a b hab p s⟫_ℝ)
        ((volume : Measure ℝ).restrict (Ioo a b)) ∧
      (∫ s in Ioo a b, |p.val.2 s (p.val.1 s) +
        ⟪k s, energyTraceRep T a b hab p s⟫_ℝ|) ≤
        ‖p.val.2‖ * ‖p.val.1‖ + M * ∫ s in Ioo a b, ‖k s‖ := by
  let h := energyTraceRep T a b hab p
  have hc : ContinuousOn h (Icc a b) := (energyTraceRep_spec T a b hab p).1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hM (h s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  exact ⟨M, energy_l2Dual_l1H_pairing_abs_bound _ p.val.2 p.val.1 k h hk hh M hMa⟩

/-- Every time segment of an actual W trace obeys the mixed L² plus L¹
pairing estimate. -/
theorem W_l2Dual_l1H_pairing_subinterval {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b r t : ℝ)
    (hab : a < b) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    (p : energyTimeSubmodule T a b) (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b))) :
    ∃ M : ℝ,
      |∫ s in r..t, (p.val.2 s (p.val.1 s) +
        ⟪k s, energyTraceRep T a b hab p s⟫_ℝ)| ≤
        ‖p.val.2‖ * ‖p.val.1‖ + M * ∫ s in Ioo a b, ‖k s‖ := by
  let h := energyTraceRep T a b hab p
  have hc : ContinuousOn h (Icc a b) := (energyTraceRep_spec T a b hab p).1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc).isBounded
  have hh : AEStronglyMeasurable h
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hM (h s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  exact ⟨M, energy_l2Dual_l1H_pairing_subinterval_bound a b r t hab har hrt htb
    p.val.2 p.val.1 k h hk hh M hMa⟩

/-- For two actual energy paths, the mixed forcing pairing responds to
simultaneous L² dual and L¹ Hilbert perturbations. -/
theorem W_l2Dual_l1H_pairing_stability {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p q : energyTimeSubmodule T a b) (k₁ k₂ : ℝ → H)
    (hk₁ : Integrable k₁ ((volume : Measure ℝ).restrict (Ioo a b)))
    (hk₂ : Integrable k₂ ((volume : Measure ℝ).restrict (Ioo a b))) :
    ∃ M N : ℝ,
      |(∫ s in Ioo a b, (p.val.2 s (p.val.1 s) +
          ⟪k₁ s, energyTraceRep T a b hab p s⟫_ℝ)) -
        ∫ s in Ioo a b, (q.val.2 s (q.val.1 s) +
          ⟪k₂ s, energyTraceRep T a b hab q s⟫_ℝ)| ≤
        ‖p.val.2 - q.val.2‖ * ‖p.val.1‖ +
          ‖q.val.2‖ * ‖p.val.1 - q.val.1‖ +
          M * (∫ s in Ioo a b, ‖k₁ s - k₂ s‖) +
          N * (∫ s in Ioo a b, ‖k₂ s‖) := by
  let h₁ := energyTraceRep T a b hab p
  let h₂ := energyTraceRep T a b hab q
  have hc₁ : ContinuousOn h₁ (Icc a b) := (energyTraceRep_spec T a b hab p).1
  have hc₂ : ContinuousOn h₂ (Icc a b) := (energyTraceRep_spec T a b hab q).1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn hc₁).isBounded
  obtain ⟨N, hN⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image_of_continuousOn (hc₁.sub hc₂)).isBounded
  have hh₁ : AEStronglyMeasurable h₁
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc₁.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hh₂ : AEStronglyMeasurable h₂
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    (hc₂.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo
  have hMa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)), ‖h₁ s‖ ≤ M :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hM (h₁ s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  have hNa : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖h₁ s - h₂ s‖ ≤ N :=
    (ae_restrict_mem measurableSet_Ioo).mono
      (fun s hs => hN (h₁ s - h₂ s) ⟨s, Ioo_subset_Icc_self hs, rfl⟩)
  refine ⟨M, N, ?_⟩
  convert (energy_l2Dual_l1H_pairing_stability_bound _
    p.val.2 q.val.2 p.val.1 q.val.1 k₁ k₂ h₁ h₂
    hk₁ hk₂ hh₁ hh₂ M N hMa hNa) using 1

/-- The pivot of a W path and the scalarized Bochner primitive have the same
distributional derivative under every compactly supported smooth time test. -/
theorem boundedOpen_W_scalar_discrepancy_weak_zero {d : ℕ} (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    (a b : ℝ) (hab : a ≤ b)
    (u : Lp (HsZero d s D) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp ((HsZero d s D) →L[ℝ] ℝ) 2
      ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD)
      (Ioo a b) u g)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηI : tsupport η ⊆ Ioo a b) (v : HsZero d s D) :
    (∫ t in Ioo a b, deriv η t *
      (energyTriple hd s hs0 hs1 D hD).pivot
        ((energyTriple hd s hs0 hs1 D hD).inclusion
          ((u : ℝ → HsZero d s D) t)) v ∂(volume : Measure ℝ)) =
      ∫ t in Ioo a b, deriv η t * dualPrimitive a g t v ∂(volume : Measure ℝ) := by
  let : NormedSpace ℝ (HsZero d s D) := inferInstance
  let : CompleteSpace (HsZero d s D) :=
    (energyTriple hd s hs0 hs1 D hD).completeV
  have hηa : η a = 0 := image_eq_zero_of_notMem_tsupport (by
    intro ha
    exact (hηI ha).1.ne rfl)
  have hηb : η b = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hb
    exact (hηI hb).2.ne rfl)
  have hprim := @dualPrimitive_eval_weak_derivative (HsZero d s D)
    inferInstance (inferInstance : NormedSpace ℝ (HsZero d s D))
    ((energyTriple hd s hs0 hs1 D hD).completeV) a b hab
    (g : ℝ → (HsZero d s D) →L[ℝ] ℝ)
    (dualPrimitive_intervalIntegrable_of_Lp a b hab g) η hη hηa hηb v
  have hprim' :
      -(∫ t in Ioo a b, deriv η t * dualPrimitive a g t v ∂(volume : Measure ℝ)) =
        ∫ t in Ioo a b, η t * g t v ∂(volume : Measure ℝ) := by
    convert hprim using 1 <;>
      simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  have hpath := hw η hη hηc hηI v
  linarith only [hpath, hprim']

/-- Two actual W paths with matching dual trace have one continuous dual
representative and an exact cross-join derivative increment. -/
theorem W_dual_glue
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a r b : ℝ) (har : a < r) (hrb : r < b)
    (u₁ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a r)))
    (u₂ : Lp V 2 ((volume : Measure ℝ).restrict (Ioo r b)))
    (g₁ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a r)))
    (g₂ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo r b)))
    (hW₁ : HasEnergyTimeDerivative T (Ioo a r) u₁ g₁)
    (hW₂ : HasEnergyTimeDerivative T (Ioo r b) u₂ g₂)
    (g : ℝ → V →L[ℝ] ℝ) (hg : IntervalIntegrable g volume a b)
    (hg₁ : (g₁ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Icc a r)] g)
    (hg₂ : (g₂ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Icc r b)] g)
    (htrace : ∀ F₁ F₂ : ℝ → V →L[ℝ] ℝ,
      (fun t => T.pivot (T.inclusion ((u₁ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] F₁ →
      (fun t => T.pivot (T.inclusion ((u₂ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] F₂ →
      AbsolutelyContinuousOnInterval F₁ a r →
      AbsolutelyContinuousOnInterval F₂ r b → F₁ r = F₂ r) :
    ∃ F : ℝ → V →L[ℝ] ℝ,
      AbsolutelyContinuousOnInterval F a b ∧
      (fun t => T.pivot (T.inclusion ((u₁ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo a r)] F ∧
      (fun t => T.pivot (T.inclusion ((u₂ : ℝ → V) t)))
        =ᵐ[(volume : Measure ℝ).restrict (Ioo r b)] F ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
        F y - F x = ∫ τ in x..y, g τ := by
  obtain ⟨F₁, hF₁, hae₁, hinc₁⟩ :=
    HasEnergyTimeDerivative.dual_representative T a r har.le u₁ g₁ hW₁
  obtain ⟨F₂, hF₂, hae₂, hinc₂⟩ :=
    HasEnergyTimeDerivative.dual_representative T r b hrb.le u₂ g₂ hW₂
  obtain ⟨F, hF, heq₁, heq₂, hinc⟩ := energyDerivative_glue_ae
    a r b har.le hrb.le F₁ F₂ g₁ g₂ g hg hinc₁ hinc₂ hg₁ hg₂
      (htrace F₁ F₂ hae₁ hae₂ hF₁ hF₂)
  refine ⟨F, hF, ?_, ?_, hinc⟩
  · filter_upwards [hae₁, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.trans (heq₁ ⟨hmem.1.le, hmem.2.le⟩).symm
  · filter_upwards [hae₂, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact ht.trans (heq₂ ⟨hmem.1.le, hmem.2.le⟩).symm

/-- The actual L² energy path may be smoothed before or after inclusion and
pivot, with pointwise agreement of the resulting smooth dual paths. -/
theorem W_timeMollify_pivot
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (ε : ℝ) (hε : 0 < ε)
    (u : Lp V 2 (volume : Measure ℝ)) :
    ContDiff ℝ ∞ (timeMollify ε hε (u : ℝ → V)) ∧
      ∀ t, timeMollify ε hε
          (fun x => T.pivot (T.inclusion (u x))) t =
        T.pivot (T.inclusion (timeMollify ε hε (u : ℝ → V) t)) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  constructor
  · exact timeMollify_smooth ε hε u
      ((Lp.memLp u).locallyIntegrable (by norm_num))
  · intro t
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      HilbertTriple.pivotCLM_apply] using
      timeMollify_map_L2 ε hε (T.pivotCLM.comp T.inclusion) u t

/-- A bounded time truncation of an actual L² energy path has a globally
integrable time average; normalized averaging preserves its total Bochner
integral and commutes with the Hilbert triple's pivot map. -/
theorem W_timeMollify_truncate_integral_pivot
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (ε : ℝ) (hε : 0 < ε)
    (u : Lp V 2 (volume : Measure ℝ)) (a b : ℝ) :
    Integrable (timeMollify ε hε ((Ioo a b).indicator (u : ℝ → V))) volume ∧
      (∫ t, timeMollify ε hε ((Ioo a b).indicator (u : ℝ → V)) t =
        ∫ t, (Ioo a b).indicator (u : ℝ → V) t) ∧
      (∀ t, timeMollify ε hε
          (fun x => (T.pivotCLM.comp T.inclusion)
            ((Ioo a b).indicator (u : ℝ → V) x)) t =
        (T.pivotCLM.comp T.inclusion)
          (timeMollify ε hε ((Ioo a b).indicator (u : ℝ → V)) t)) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  have hlocal : LocallyIntegrable (u : ℝ → V) volume :=
    (Lp.memLp u).locallyIntegrable (by norm_num)
  have htrunc : Integrable ((Ioo a b).indicator (u : ℝ → V)) volume :=
    ((hlocal.integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  exact ⟨timeMollify_integrable ε hε _ htrunc,
    timeMollify_integral ε hε _ htrunc,
    fun t => timeMollify_map ε hε (T.pivotCLM.comp T.inclusion) _
      htrunc.locallyIntegrable t⟩

/-- Almost-everywhere recovery of an actual L² energy path and its dual
pivot image by the same sequence of time mollifications. -/
theorem W_timeMollify_ae_pivot
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (u : Lp V 2 (volume : Measure ℝ)) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      Filter.Tendsto
        (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u : ℝ → V) t) Filter.atTop (nhds (u t)) ∧
      Filter.Tendsto
        (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (fun x => T.pivot (T.inclusion (u x))) t)
        Filter.atTop (nhds (T.pivot (T.inclusion (u t)))) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  filter_upwards [timeMollify_ae_tendsto u] with t ht
  refine ⟨ht, ?_⟩
  have hmap : Filter.Tendsto
      (fun n => (T.pivotCLM.comp T.inclusion)
        (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u : ℝ → V) t)) Filter.atTop
      (nhds ((T.pivotCLM.comp T.inclusion) (u t))) :=
    ((T.pivotCLM.comp T.inclusion).continuous.tendsto (u t)).comp ht
  have heq :
      (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun x => (T.pivotCLM.comp T.inclusion) (u x)) t) =
      (fun n => (T.pivotCLM.comp T.inclusion)
        (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u : ℝ → V) t)) := by
    funext n
    exact timeMollify_map_L2 _ _ (T.pivotCLM.comp T.inclusion) u t
  change Filter.Tendsto
    (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (fun x => (T.pivotCLM.comp T.inclusion) (u x)) t)
    Filter.atTop (nhds ((T.pivotCLM.comp T.inclusion) (u t)))
  rw [heq]
  exact hmap

/-- A second sequence of time averages recovers, at every time, the smooth
average of an actual L² energy path. -/
theorem W_timeMollify_iterated_tendsto
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (ε : ℝ) (hε : 0 < ε)
    (u : Lp V 2 (volume : Measure ℝ)) (t : ℝ) :
    Filter.Tendsto
      (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (timeMollify ε hε (u : ℝ → V)) t)
      Filter.atTop (nhds (timeMollify ε hε (u : ℝ → V) t)) ∧
    Filter.Tendsto
      (fun n => timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
        (fun x => T.pivot (T.inclusion (timeMollify ε hε (u : ℝ → V) x))) t)
      Filter.atTop
        (nhds (T.pivot (T.inclusion (timeMollify ε hε (u : ℝ → V) t)))) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  have hv : Continuous (timeMollify ε hε (u : ℝ → V)) :=
    ((W_timeMollify_pivot T ε hε u).1.continuous)
  refine ⟨timeMollify_tendsto_continuous _ hv t, ?_⟩
  have hdual : Continuous
      (fun x => T.pivot (T.inclusion (timeMollify ε hε (u : ℝ → V) x))) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      HilbertTriple.pivotCLM_apply] using
      (T.pivotCLM.comp T.inclusion).continuous.comp hv
  exact timeMollify_tendsto_continuous _ hdual t

/-- Every further normalized time average of an actual L² energy path's
smooth representative shares one uniform norm bound. -/
theorem W_timeMollify_iterated_uniform_bound
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (ε : ℝ) (hε : 0 < ε)
    (u : Lp V 2 (volume : Measure ℝ)) :
    ∃ C : ℝ, ∀ δ : ℝ, ∀ hδ : 0 < δ, ∀ t : ℝ,
      ‖timeMollify δ hδ (timeMollify ε hε (u : ℝ → V)) t‖ ≤ C := by
  let : CompleteSpace V := T.completeV
  let A : ENNReal :=
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V)‖ₑ *
      eLpNorm (timeMollifier ε hε) 2 volume *
      eLpNorm (u : ℝ → V) 2 volume
  have hA : A ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by finiteness) (timeMollifier_memLp ε hε).eLpNorm_ne_top)
      (Lp.memLp u).eLpNorm_ne_top
  refine ⟨A.toReal, ?_⟩
  have hb : ∀ x, ‖timeMollify ε hε (u : ℝ → V) x‖ ≤ A.toReal := by
    intro x
    have hx := ENNReal.toReal_mono hA (timeMollify_pointwise_bound ε hε u x)
    simpa only [toReal_eNorm] using hx
  intro δ hδ t
  exact timeMollify_norm_le_of_ae δ hδ _
    ((W_timeMollify_pivot T ε hε u).1.continuous.aestronglyMeasurable)
    A.toReal ENNReal.toReal_nonneg (Filter.Eventually.of_forall hb) t

/-- For an actual global L² energy path supported a.e. in an interval,
both its mollification and dual pivot have the predicted enlarged support. -/
theorem W_timeMollify_ae_support_pivot
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (ε : ℝ) (hε : 0 < ε)
    (u : Lp V 2 (volume : Measure ℝ)) (a b : ℝ)
    (hu : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Ioo a b → (u : ℝ → V) t = 0) :
    Function.support (timeMollify ε hε (u : ℝ → V)) ⊆ Icc (a - ε) (b + ε) ∧
      Function.support (fun t =>
        T.pivot (T.inclusion (timeMollify ε hε (u : ℝ → V) t))) ⊆
          Icc (a - ε) (b + ε) ∧
      MemLp (timeMollify ε hε (u : ℝ → V)) 2 (volume : Measure ℝ) := by
  let : CompleteSpace V := T.completeV
  let : CompleteSpace H := T.completeH
  have hs := timeMollify_support_of_ae_boundedSupport ε hε (u : ℝ → V) a b hu
  refine ⟨hs, ?_, timeMollify_memLp_of_ae_boundedSupport ε hε u a b hu⟩
  intro t ht
  apply hs
  intro hzero
  apply ht
  change T.pivot (T.inclusion (timeMollify ε hε (u : ℝ → V) t)) = 0
  rw [hzero, map_zero, ← T.pivotCLM_apply]
  exact map_zero T.pivotCLM

set_option maxHeartbeats 4000000 in
-- The mollified trace identity elaborates the pivot and kernel pairings together.
/-- For an actual bounded-domain W path, the differentiated-kernel average of
its reflected pivot agrees with that of its dual representative at interior times. -/
theorem boundedOpen_W_mollified_pivot_kernelDerivative_dual
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp ((HsZero d s D) →L[ℝ] ℝ) 2
      ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) (Ioo a b) u g) :
    ∃ (u₀ : Lp (HsZero d s D) 2 (volume : Measure ℝ))
      (F : ℝ → (HsZero d s D) →L[ℝ] ℝ),
      (u₀ : ℝ → HsZero d s D) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (u : ℝ → HsZero d s D) ∧
      AbsolutelyContinuousOnInterval F (2*a-b) (2*b-a) ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (t : ℝ),
        ε < min (t - (2*a-b)) ((2*b-a) - t) →
        (energyTriple hd s hs0 hs1 D hD).pivot
          ((energyTriple hd s hs0 hs1 D hD).inclusion
            (timeMollifyKernelDerivative ε hε
              (u₀ : ℝ → HsZero d s D) t)) =
          timeMollifyKernelDerivative ε hε F t := by
  let T := energyTriple hd s hs0 hs1 D hD
  have hcut := energyTime_reflected_cutoff_interior_W T a b hab u g hw
  obtain ⟨u₀, g₀, uJ, gJ, hWJ, huJ, hgJ, hu, hg⟩ := hcut
  have hJ : 2*a-b ≤ 2*b-a := by linarith
  obtain ⟨F, hAC, hFae, hFinc⟩ :=
    HasEnergyTimeDerivative.dual_representative T (2*a-b) (2*b-a) hJ
      uJ gJ hWJ
  have hF₀ : (fun t => T.pivot (T.inclusion ((u₀ : ℝ → HsZero d s D) t)))
      =ᵐ[(volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))] F := by
    filter_upwards [huJ, hFae] with t ht hF
    exact congrArg (fun v => T.pivot (T.inclusion v)) ht |>.trans hF
  refine ⟨u₀, F, hu, hAC, ?_⟩
  intro ε hε t ht
  have hnear : ∀ z : ℝ, ‖z‖ ≤ ε → t - z ∈ Ioo (2*a-b) (2*b-a) := by
    intro z hz
    have hz' : -ε ≤ z ∧ z ≤ ε := by
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)
    exact ⟨by have := (lt_min_iff.mp ht).1; linarith,
      by have := (lt_min_iff.mp ht).2; linarith⟩
  exact mollified_pivot_kernelDerivative_eq_dualRepresentative T ε hε
    (Ioo (2*a-b) (2*b-a)) measurableSet_Ioo u₀ F hF₀ t hnear

/-- Smooth reflected representatives of an actual W graph pair approximate
both graph components simultaneously in their L² norms. -/
theorem hilbertTriple_W_smooth_graph
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (p : energyTimeSubmodule T a b) (ε : ℝ) (hε : 0 < ε) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ))
      (hu : ∀ n : ℕ,
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (u₀ : ℝ → V)) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (hg : ∀ n : ℕ,
        MemLp (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (g₀ : ℝ → V →L[ℝ] ℝ)) 2
          ((volume : Measure ℝ).restrict (Ioo a b))),
      ∃ N : ℕ, ∀ n ≥ N,
        ‖(hu n).toLp
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (u₀ : ℝ → V)) - p.val.1‖ < ε ∧
        ‖(hg n).toLp
          (timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
            (g₀ : ℝ → V →L[ℝ] ℝ)) - p.val.2‖ < ε := by
  obtain ⟨u₀, g₀, _, _, hu, hg, hU, hG⟩ :=
    energyTime_smooth_graph_approximation T a b hab p.val.1 p.val.2 p.property
  have hUe := ((tendsto_iff_norm_sub_tendsto_zero).1 hU).eventually
    (eventually_lt_nhds hε)
  have hGe := ((tendsto_iff_norm_sub_tendsto_zero).1 hG).eventually
    (eventually_lt_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hUe.and hGe)
  exact ⟨u₀, g₀, hu, hg, N, fun n hn => hN n hn⟩

/-- Smooth endpoint safe cutoffs recover the form and forcing integrals of an
actual W solution, while its equation fixes the endpoint energy balance. -/
theorem hilbertTriple_W_cutoff_form_forcing
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b r t : ℝ) (har : a ≤ r) (hrt : r < t) (htb : t ≤ b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative T (Ioo a b) u g)
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) u = F) :
    (Filter.Tendsto
      (fun n : ℕ => ∫ s,
        timeEndpointCutoffSeq r t hrt n s * E.form s (u s) (u s)
          ∂((volume : Measure ℝ).restrict (Ioo a b)))
      Filter.atTop
      (nhds (∫ s, (Ioo r t).indicator
        (fun s => E.form s (u s) (u s)) s
          ∂((volume : Measure ℝ).restrict (Ioo a b))))) ∧
    (Filter.Tendsto
      (fun n : ℕ => ∫ s,
        timeEndpointCutoffSeq r t hrt n s * F s (u s)
          ∂((volume : Measure ℝ).restrict (Ioo a b)))
      Filter.atTop
      (nhds (∫ s, (Ioo r t).indicator
        (fun s => F s (u s)) s
          ∂((volume : Measure ℝ).restrict (Ioo a b))))) ∧
    ((1 / 2 : ℝ) * ‖energyTraceRep T a b (by linarith) ⟨(u, g), hw⟩ t‖ ^ 2 +
        (∫ s in r..t, E.form s (u s) (u s)) =
      (1 / 2 : ℝ) * ‖energyTraceRep T a b (by linarith) ⟨(u, g), hw⟩ r‖ ^ 2 +
        ∫ s in r..t, F s (u s)) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict (Ioo a b)
  have hform : Integrable (fun s => E.form s (u s) (u s)) μ := by
    have hp : Integrable (fun s => (E.timeAction μ u) s (u s)) μ :=
      dualPair_integrable (E.timeAction μ u) u
    have hae : (fun s => E.form s (u s) (u s)) =ᵐ[μ]
        (fun s => (E.timeAction μ u) s (u s)) := by
      filter_upwards [E.timeAction_apply_ae u] with s hs
      simpa only [MeasurableEnergyForm.formOperator] using
        (congrArg (fun f : V →L[ℝ] ℝ => f (u s)) hs).symm
    exact hp.congr hae.symm
  refine ⟨timeEndpointCutoffSeq_integral_tendsto μ r t hrt _ hform,
    timeEndpointCutoffSeq_integral_tendsto μ r t hrt _ (dualPair_integrable F u), ?_⟩
  exact energy_test_on_subinterval T E a b (by linarith) u g F hw hsol
    r t ⟨har, by linarith⟩ ⟨by linarith, htb⟩ hrt.le

/-- In an actual smooth mixed-forcing equation, the interval mass term is
controlled by the uniform Hilbert norm, and Young's inequality absorbs the
remaining L² dual cross term. -/
theorem hilbertTriple_smooth_mixed_solution_mass_controlled
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (u : ℝ → V) (hu : ContDiff ℝ ∞ u)
    (U : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : (U : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] u)
    (hderiv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      (T.pivotCLM.comp T.inclusion) (deriv u t) = g t + T.pivot (k t))
    (hsol : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (M : ℝ) (hM : ∀ t ∈ Icc a b, ‖T.inclusion (u t)‖ ≤ M) :
    E.α ^ 2 * ‖U‖ ^ 2 ≤
      E.α * ‖T.inclusion (u a)‖ ^ 2 + ‖F‖ ^ 2 +
        2 * E.α * M * (∫ t in Ioo a b, ‖k t‖) +
        2 * E.α * E.ω * ((b - a) * M ^ 2) := by
  have hb := smooth_mixed_solution_L2V_mass_controlled
    T E a b hab u hu U g F k hk hU hderiv hsol M hM
  have hy := sq_nonneg (E.α * ‖U‖ - ‖F‖)
  have hscaled := mul_nonneg E.α_pos.le (sub_nonneg.mpr hb)
  nlinarith

/-- In two actual weak form equations, the difference remains a mixed weak
equation and its energy pairing is bounded by the two forcing gaps. -/
theorem hilbertTriple_weak_mixed_difference_pairing
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hU : HasMixedEnergyTimeDerivative T a b U g k)
    (hW : HasMixedEnergyTimeDerivative T a b W f l)
    (hsolU : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsolW : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion ((U - W) s)‖ ≤ M) :
    HasMixedEnergyTimeDerivative T a b (U - W) (g - f) (k - l) ∧
      (g - f) + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U - W) =
        F - G ∧
      |∫ s in Ioo a b, ((F - G) s ((U - W) s) +
        ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ)| ≤
        ‖F - G‖ * ‖U - W‖ +
          M * ∫ s in Ioo a b, ‖k s - l s‖ := by
  obtain ⟨hd, heq, _, hb⟩ := mixedEnergyTime_solution_difference_pairing_bound
    T E a b U W g f F G k l hk hl hU hW hsolU hsolW M hM
  refine ⟨hd, heq, ?_⟩
  calc
    |∫ s in Ioo a b, ((F - G) s ((U - W) s) +
      ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ)|
        = ‖∫ s in Ioo a b, ((F - G) s ((U - W) s) +
          ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ)‖ :=
            (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in Ioo a b, ‖(F - G) s ((U - W) s) +
        ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ s in Ioo a b, |(F - G) s ((U - W) s) +
        ⟪k s - l s, T.inclusion ((U - W) s)⟫_ℝ| := by simp
    _ ≤ _ := hb

/-- A weak mixed path with the C2 essential H bound extends across both
endpoints, and its extended forcing pairing is controlled by the L² dual term
and three times the original L¹H forcing norm. -/
theorem hilbertTriple_mixed_reflected_pairing {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u t)‖ ≤ M) :
    ∃ (ue : Lp V 2 ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))))
      (ge : Lp (V →L[ℝ] ℝ) 2
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a)))) (ke : ℝ → H),
      HasMixedEnergyTimeDerivative T (2*a-b) (2*b-a) ue ge ke ∧
      Integrable ke ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) ∧
      (ue : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (ge : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      ke =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k ∧
      Integrable (fun t => ge t (ue t) + ⟪ke t, T.inclusion (ue t)⟫_ℝ)
        ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) ∧
      |∫ t in Ioo (2*a-b) (2*b-a), (ge t (ue t) + ⟪ke t, T.inclusion (ue t)⟫_ℝ)| ≤
        ‖ge‖ * ‖ue‖ + 3 * M * ∫ t in Ioo a b, ‖k t‖ := by
  obtain ⟨ue, ge, ke, hwe, hke, hu, hg, hkk, hMe, hnorm⟩ :=
    mixedEnergyTime_reflect_extension_bounded T a b hab u g k hk hw M hM
  have hmeas := T.inclusion.continuous.comp_aestronglyMeasurable (Lp.memLp ue).aestronglyMeasurable
  obtain ⟨hi, hb⟩ := energy_l2Dual_l1H_pairing_bound
    ((volume : Measure ℝ).restrict (Ioo (2*a-b) (2*b-a))) ge ue ke
    (fun t => T.inclusion (ue t)) hke hmeas M hMe
  rw [hnorm] at hb
  refine ⟨ue, ge, ke, hwe, hke, hu, hg, hkk, hi, ?_⟩
  calc
    _ ≤ ‖ge‖ * ‖ue‖ + M * (3 * ∫ t in Ioo a b, ‖k t‖) := hb
    _ = _ := by ring

/-- The actual reflected mixed graph gives the split mollified derivative at
all times of the closed original interval, including both endpoints, for
every positive radius smaller than the reflection margin. -/
theorem hilbertTriple_mixed_reflected_mollified {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u t)‖ ≤ M) :
    ∃ (u₀ : Lp V 2 (volume : Measure ℝ))
      (g₀ : Lp (V →L[ℝ] ℝ) 2 (volume : Measure ℝ)) (k₀ : ℝ → H),
      Integrable k₀ volume ∧
      (u₀ : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (u : ℝ → V) ∧
      (g₀ : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      k₀ =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] k ∧
      (∫ t, ‖k₀ t‖) = 3 * ∫ t in Ioo a b, ‖k t‖ ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ε < b-a → ∀ t ∈ Icc a b,
        HasDerivAt
          (fun τ => T.pivot (T.inclusion (timeMollify ε hε (u₀ : ℝ → V) τ)))
          (timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t +
            T.pivot (timeMollify ε hε k₀ t)) t ∧
        T.pivot (T.inclusion (timeMollifyKernelDerivative ε hε (u₀ : ℝ → V) t)) =
          timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t +
            T.pivot (timeMollify ε hε k₀ t) ∧
        T.pivot (T.inclusion (deriv (timeMollify ε hε (u₀ : ℝ → V)) t)) =
          timeMollify ε hε (g₀ : ℝ → V →L[ℝ] ℝ) t +
            T.pivot (timeMollify ε hε k₀ t) := by
  obtain ⟨u₀, g₀, k₀, ue, ge, ke, hwe, hke, hk₀, _, _, _, huJ, hgJ, hkJ,
      hu₀, hg₀, hkk, _, hnorm⟩ :=
    mixedEnergyTime_global_representatives T a b hab u g k hk hw M hM
  refine ⟨u₀, g₀, k₀, hk₀, hu₀, hg₀, hkk, hnorm, ?_⟩
  intro ε hε hmargin t ht
  have hnear : ∀ z : ℝ, ‖z‖ ≤ ε → t-z ∈ Ioo (2*a-b) (2*b-a) := by
    intro z hz
    have hz' : -ε ≤ z ∧ z ≤ ε := abs_le.mp (by simpa only [Real.norm_eq_abs] using hz)
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨mollified_mixedEnergyDerivative T (2*a-b) (2*b-a) (by linarith)
      ue ge ke hke hwe u₀ g₀ huJ hgJ k₀ hk₀ hkJ ε hε t hnear,
    mollified_mixedEnergyDerivative_kernel_eq T (2*a-b) (2*b-a) (by linarith)
      ue ge ke hke hwe u₀ g₀ huJ hgJ k₀ hk₀ hkJ ε hε t hnear,
    mollified_mixedEnergyDerivative_eq T (2*a-b) (2*b-a) (by linarith)
      ue ge ke hke hwe u₀ g₀ huJ hgJ k₀ hk₀ hkJ ε hε t hnear⟩

/-- Restrict an actual weak mixed path to [a,t], construct its local trace,
and use the restricted energy theorem with the same endpoint values. -/
theorem hilbertTriple_mixed_restricted_trace {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (a b : ℝ) (hab : a < b)
    (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hw : HasMixedEnergyTimeDerivative T a b u g k)
    (M : ℝ) (hM : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioo a b)),
      ‖T.inclusion (u s)‖ ≤ M)
    (t : ℝ) (hat : a < t) (htb : t ≤ b) :
    ∃ (h : ℝ → H)
      (u' : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a t)))
      (g' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a t)))
      (h' : ℝ → H),
      ContinuousOn h (Icc a b) ∧
      h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
        (fun s => T.inclusion (u s)) ∧
      HasMixedEnergyTimeDerivative T a t u' g' k ∧
      (u' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo a t)] (u : ℝ → V) ∧
      (g' : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo a t)]
        (g : ℝ → V →L[ℝ] ℝ) ∧
      ContinuousOn h' (Icc a t) ∧
      h' =ᵐ[(volume : Measure ℝ).restrict (Ioo a t)]
        (fun s => T.inclusion (u' s)) ∧ EqOn h h' (Icc a t) ∧
      (∫ s in a..t, (g' s (u' s) + ⟪k s, h' s⟫_ℝ)) =
        (1 / 2 : ℝ) * ‖h t‖ ^ 2 - (1 / 2 : ℝ) * ‖h a‖ ^ 2 := by
  obtain ⟨h, _, hc, hae, _⟩ := energy_timeTrace_l1H T a b hab u g k hk hw M hM
  obtain ⟨u', g', hw', hk', hM', hua, hga, h', hc', hae', heq⟩ :=
    energyTrace_l1H_restrict T a b a t hab le_rfl hat htb u g k hk hw M hM h hc hae
  refine ⟨h, u', g', h', hc, hae, hw', hua, hga, hc', hae', heq, ?_⟩
  have ha : a ∈ Icc a t := ⟨le_rfl, hat.le⟩
  have ht : t ∈ Icc a t := ⟨hat.le, le_rfl⟩
  have hi := energy_identity_l1H T a t hat u' g' k hk' hw' M hM'
    h' hc' hae' a t ha ht hat.le
  simpa only [← heq ht, ← heq ha] using hi


/-- The coercive specialization has interval-independent constants. -/
theorem hilbertTriple_weak_mixed_coercive_stability {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hdu : HasMixedEnergyTimeDerivative T a b U g k)
    (hdw : HasMixedEnergyTimeDerivative T a b W f l)
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (h q : ℝ → H) (hc : ContinuousOn h (Icc a b)) (qc : ContinuousOn q (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s)))
    (qae : q =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (W s)))
    (hω : E.ω = 0) :
    E.α ^ 2 * ‖U - W‖ ^ 2 ≤
      6 * E.α * ‖h a - q a‖ ^ 2 + 9 * ‖F - G‖ ^ 2 +
        6 * E.α * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 ∧
    ∀ t ∈ Icc a b, E.α * ‖h t - q t‖ ^ 2 ≤
      14 * E.α * ‖h a - q a‖ ^ 2 + 20 * ‖F - G‖ ^ 2 +
        16 * E.α * (∫ s in Ioo a b, ‖k s - l s‖) ^ 2 := by
  have hb := energySolution_stability_l1H T E a b hab U W g f F G k l
    hk hl hdu hdw hsu hsw h q hc qc hae qae
  dsimp only at hb
  simp only [hω, mul_zero, zero_mul, Real.exp_zero] at hb
  constructor
  · nlinarith [hb.1]
  · intro t ht
    nlinarith [hb.2 t ht]

/-- Apply stability to genuine restrictions of two actual weak equations. -/
theorem hilbertTriple_weak_mixed_subinterval_stability {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b c d : ℝ) (hab : a < b) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (U W : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g f F G : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (k l : ℝ → H)
    (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (hl : Integrable l ((volume : Measure ℝ).restrict (Ioo a b)))
    (hdu : HasMixedEnergyTimeDerivative T a b U g k)
    (hdw : HasMixedEnergyTimeDerivative T a b W f l)
    (hsu : g + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) U = F)
    (hsw : f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) W = G)
    (h q : ℝ → H) (hc : ContinuousOn h (Icc a b)) (qc : ContinuousOn q (Icc a b))
    (hae : h =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (U s)))
    (qae : q =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun s => T.inclusion (W s))) :
    ∃ (U' W' : Lp V 2 ((volume : Measure ℝ).restrict (Ioo c d)))
      (F' G' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo c d))),
      (U' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)] (U : ℝ → V) ∧
      (W' : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)] (W : ℝ → V) ∧
      (F' : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
        (F : ℝ → V →L[ℝ] ℝ) ∧
      (G' : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict (Ioo c d)]
        (G : ℝ → V →L[ℝ] ℝ) ∧
    let R := Real.exp (2 * E.ω * (d - c))
    let C := 1 + 2 * R + 4 * E.ω * (d - c) * R
    let B := 2 * E.α * C * ‖h c - q c‖ ^ 2 +
      C ^ 2 * ‖F' - G'‖ ^ 2 + 2 * E.α * R * C * (∫ s in Ioo c d, ‖k s - l s‖) ^ 2
    E.α ^ 2 * ‖U' - W'‖ ^ 2 ≤ B ∧
      ∀ t ∈ Icc c d, E.α * ‖h t - q t‖ ^ 2 ≤
        2 * E.α * R * ‖h c - q c‖ ^ 2 + 2 * R * B +
          2 * R * ‖F' - G'‖ ^ 2 +
          4 * E.α * R ^ 2 * (∫ s in Ioo c d, ‖k s - l s‖) ^ 2 := by
  obtain ⟨U', g', F', hdU, heU, hk', hUa, hFa, hc', hae'⟩ :=
    energySolution_restrict_l1H T E a b c d hab hac hcd hdb U g F k hk hdu hsu h hc hae
  obtain ⟨W', f', G', hdW, heW, hl', hWa, hGa, qc', qae'⟩ :=
    energySolution_restrict_l1H T E a b c d hab hac hcd hdb W f G l hl hdw hsw q qc qae
  exact ⟨U', W', F', G', hUa, hWa, hFa, hGa,
    energySolution_stability_l1H T E c d hcd U' W' g' f' F' G' k l
      hk' hl' hdU hdW heU heW h q hc' qc' hae' qae'⟩


/-- Supplied actual solutions with truncated H forcing converge to a constructed
solution with the original L¹H forcing and the prescribed initial H value.
Stability is applied both to derive Cauchy control and to compare each
approximating equation with the resulting limit. -/
theorem hilbertTriple_truncated_mixed_solution_limit {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (E : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (k : ℝ → H) (hk : Integrable k ((volume : Measure ℝ).restrict (Ioo a b)))
    (U : ℕ → Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (g F : ℕ → Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (h : ℕ → ℝ → H) (hinit : ℕ → H)
    (hd : ∀ n, HasMixedEnergyTimeDerivative T a b (U n) (g n) (l1HTruncation k n))
    (he : ∀ n, g n + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) (U n) = F n)
    (hc : ∀ n, ContinuousOn (h n) (Icc a b))
    (hae : ∀ n, h n =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)]
      (fun t => T.inclusion (U n t)))
    (hi : ∀ n, h n a = hinit n)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
    (h₀ : H) (hFc : Filter.Tendsto F Filter.atTop (nhds F₀))
    (hic : Filter.Tendsto hinit Filter.atTop (nhds h₀)) :
    ∃ (u : Lp V 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (f : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict (Ioo a b)))
      (q : ℝ → H),
      Filter.Tendsto U Filter.atTop (nhds u) ∧ Filter.Tendsto g Filter.atTop (nhds f) ∧
      TendstoUniformlyOn h q Filter.atTop (Icc a b) ∧ ContinuousOn q (Icc a b) ∧
      q =ᵐ[(volume : Measure ℝ).restrict (Ioo a b)] (fun t => T.inclusion (u t)) ∧
      q a = h₀ ∧ HasMixedEnergyTimeDerivative T a b u f k ∧
      f + E.timeAction ((volume : Measure ℝ).restrict (Ioo a b)) u = F₀ ∧
      (∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
        (∫ s in r..t, (f s (u s) + ⟪k s, q s⟫_ℝ)) =
          (1 / 2 : ℝ) * ‖q t‖ ^ 2 - (1 / 2 : ℝ) * ‖q r‖ ^ 2) ∧
      (∀ n : ℕ,
        let R := Real.exp (2 * E.ω * (b - a))
        let C := 1 + 2 * R + 4 * E.ω * (b - a) * R
        let B := 2 * E.α * C * ‖hinit n - h₀‖ ^ 2 + C ^ 2 * ‖F n - F₀‖ ^ 2 +
          2 * E.α * R * C * (∫ s in Ioo a b, ‖l1HTruncation k n s - k s‖) ^ 2
        E.α ^ 2 * ‖U n - u‖ ^ 2 ≤ B ∧
          ∀ t ∈ Icc a b, E.α * ‖h n t - q t‖ ^ 2 ≤
            2 * E.α * R * ‖hinit n - h₀‖ ^ 2 + 2 * R * B +
              2 * R * ‖F n - F₀‖ ^ 2 +
              4 * E.α * R ^ 2 * (∫ s in Ioo a b, ‖l1HTruncation k n s - k s‖) ^ 2) := by
  obtain ⟨htr₂, htrconv⟩ := l1HTruncation_L2_tendsto_L1 a b k hk
  have htrI (n : ℕ) : Integrable (l1HTruncation k n)
      ((volume : Measure ℝ).restrict (Ioo a b)) :=
    memLp_one_iff_integrable.mp ((htr₂ n).mono_exponent (by norm_num))
  have hinitconv : Filter.Tendsto (fun n => h n a) Filter.atTop (nhds h₀) := by
    simpa only [hi] using hic
  obtain ⟨hUc, hhc⟩ := energySolution_cauchy_l1H T E a b hab U g F
    (l1HTruncation k) h htrI hd he hc hae F₀ k hk h₀ hFc htrconv hinitconv
  obtain ⟨u, f, q, hu, hf, hq, qc, qae, qi, qd, qe, qenergy⟩ :=
    energySolution_limit_l1H T E a b hab U g F (l1HTruncation k) h htrI hd he hc hae
      hUc hhc F₀ k hk h₀ hFc htrconv hinitconv
  refine ⟨u, f, q, hu, hf, hq, qc, qae, qi, qd, qe, qenergy, ?_⟩
  intro n
  have hb := energySolution_stability_l1H T E a b hab (U n) u (g n) f (F n) F₀
    (l1HTruncation k n) k (htrI n) hk (hd n) qd (he n) qe
    (h n) q (hc n) qc (hae n) qae
  simpa only [hi, qi] using hb

end MathLeanDirichletHeatKernelBounds.Internal.Variational.TraceConsequences
