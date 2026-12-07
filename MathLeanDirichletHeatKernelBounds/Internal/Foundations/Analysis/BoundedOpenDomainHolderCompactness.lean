/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EventualLocalHolderCompactness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Open-domain Arzelà–Ascoli extraction with prescribed exterior data.

The Hölder modulus is local to the open set. The subsequence is extracted in
the compact-open topology on continuous functions on the subtype, then glued
to the fixed exterior datum pointwise outside the open set.
-/

public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped Topology

/-- A bounded family with a common local positive-power Hölder modulus on an
open set has a subsequence converging locally uniformly there. The limit has
the same pointwise range, is measurable, and agrees everywhere with the fixed
exterior datum outside the open set. -/
theorem exists_bounded_open_domain_locally_uniform_subsequence
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {β : ℝ} (hβ : 0 < β)
    (u : ℕ → Space d → ℝ) (g : Space d → ℝ)
    (humeas : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hurange : ∀ n x, 0 ≤ u n x ∧ u n x ≤ 1)
    (hgrange : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (huext : ∀ n, (u n) =ᵐ[(volume : Measure (Space d)).restrict Ωᶜ] g)
    (hholder : ∀ x ∈ Ω, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ n, ∀ y ∈ Ω ∩ ball x r, ∀ z ∈ Ω ∩ ball x r,
        |u n y - u n z| ≤ C * ‖y - z‖ ^ β) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : Space d → ℝ,
      AEMeasurable v (volume : Measure (Space d)) ∧
      ContinuousOn v Ω ∧
      (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
      (∀ x, x ∉ Ω → v x = g x) ∧
      TendstoLocallyUniformlyOn (fun n x => u (σ n) x) v atTop Ω := by
  classical
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let : SecondCountableTopology Ω := inferInstance
  let seq : ℕ → Ω → ℝ := fun n x => u n (x : Space d)
  have heq : Equicontinuous seq := by
    intro x
    obtain ⟨r, C, hr, _hC, hmodulus⟩ := hholder (x : Space d) x.property
    have hnear : ∀ᶠ y : Ω in 𝓝 x, (y : Space d) ∈ ball (x : Space d) r := by
      exact (isOpen_ball.preimage continuous_subtypeVal).mem_nhds
        (mem_preimage.mpr (mem_ball_self hr))
    have hdist : Tendsto (fun y : Ω => ‖(x : Space d) - (y : Space d)‖)
        (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : Ω => (x : Space d) - (y : Space d)) :=
        continuous_const.sub continuous_subtypeVal
      simpa only [sub_self, norm_zero] using hc.norm.tendsto x
    have hbound : Tendsto (fun y : Ω => C * ‖(x : Space d) - (y : Space d)‖ ^ β)
        (𝓝 x) (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : Ω => C) (𝓝 x) (𝓝 C)).mul
          (hdist.rpow_const_nhds_zero hβ))
    apply equicontinuousAt_of_continuity_modulus _ hbound seq
    filter_upwards [hnear] with y hy n
    have hx' : (x : Space d) ∈ Ω ∩ ball (x : Space d) r :=
      ⟨x.property, mem_ball_self hr⟩
    have hy' : (y : Space d) ∈ Ω ∩ ball (x : Space d) r :=
      ⟨y.property, hy⟩
    simpa only [seq, Real.dist_eq] using
      hmodulus n (x : Space d) hx' (y : Space d) hy'
  let W : ℕ → C(Ω, ℝ) := fun n => ⟨seq n, heq.continuous n⟩
  have hcompact : IsCompact (closure (range W)) := by
    let : T2Space (UniformOnFun Ω ℝ {K : Set Ω | IsCompact K}) :=
      UniformOnFun.t2Space_of_covering (by
        apply eq_univ_iff_forall.mpr
        intro x
        exact mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
    apply ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (F := fun f : C(Ω, ℝ) => (f : Ω → ℝ))
      (𝔖 := {K : Set Ω | IsCompact K})
      (fun _ hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
    · intro K _hK
      have h := (heq.equicontinuousOn K).comp
        (fun f : range W => f.property.choose)
      have hrep : (fun f : range W => (f.val : Ω → ℝ)) =
          seq ∘ (fun f : range W => f.property.choose) := by
        funext f x
        exact (congrArg (fun g : C(Ω, ℝ) => g x)
          f.property.choose_spec).symm
      change EquicontinuousOn (fun f : range W => (f.val : Ω → ℝ)) K
      rw [hrep]
      exact h
    · intro K _hK x _hxK
      refine ⟨Icc (0 : ℝ) 1, isCompact_Icc, ?_⟩
      intro f hf
      obtain ⟨n, rfl⟩ := hf
      change 0 ≤ u n (x : Space d) ∧ u n (x : Space d) ≤ 1
      exact hurange n (x : Space d)
  obtain ⟨V, _hV, σ, hσ, hconv⟩ :=
    hcompact.tendsto_subseq (x := W)
      (fun n => subset_closure (mem_range_self n))
  have hcompactConv : ∀ K : Set Ω, IsCompact K →
      TendstoUniformlyOn (fun n (x : Ω) => u (σ n) (x : Space d))
        (V : Ω → ℝ) atTop K := by
    intro K hK
    simpa only [W, seq, ContinuousMap.coe_mk, Function.comp_def] using
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
        hconv K hK)
  let v : Space d → ℝ := fun x =>
    if hx : x ∈ Ω then V ⟨x, hx⟩ else g x
  have hvOutside : ∀ x, x ∉ Ω → v x = g x := by
    intro x hx
    simp only [v, dite_eq_right hx]
  have hvSubtype : (fun x : Ω => v (x : Space d)) = (V : Ω → ℝ) := by
    funext x
    simp only [v, dite_eq_left x.property]
  have hvDom : Ω.domRestrict v = V := by
    funext x
    change v (x : Space d) = V x
    exact congrFun hvSubtype x
  have hcontinuous : ContinuousOn v Ω := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    rw [hvDom]
    exact V.continuous
  have hUniform : TendstoLocallyUniformly
      (fun n (x : Ω) => u (σ n) (x : Space d)) (V : Ω → ℝ) atTop :=
    (tendstoLocallyUniformly_iff_forall_isCompact.mpr
      fun K hK => hcompactConv K hK)
  have hlocal : TendstoLocallyUniformlyOn
      (fun n x => u (σ n) x) v atTop Ω := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    change TendstoLocallyUniformly
      (fun n (x : Ω) => u (σ n) (x : Space d))
      (fun x : Ω => v (x : Space d)) atTop
    rw [hvSubtype]
    exact hUniform
  have hVrange : ∀ x : Ω, 0 ≤ V x ∧ V x ≤ 1 := by
    intro x
    have hpoint : Tendsto (fun n => u (σ n) (x : Space d)) atTop (𝓝 (V x)) := by
      rw [← congrFun hvSubtype x]
      exact hlocal.tendsto_at x.property
    exact ⟨ge_of_tendsto hpoint (Eventually.of_forall fun n => (hurange (σ n) x).1),
      le_of_tendsto hpoint (Eventually.of_forall fun n => (hurange (σ n) x).2)⟩
  have hvRange : ∀ x, 0 ≤ v x ∧ v x ≤ 1 := by
    intro x
    by_cases hx : x ∈ Ω
    · simpa only [v, dite_eq_left hx] using hVrange ⟨x, hx⟩
    · simpa only [v, dite_eq_right hx] using hgrange x
  have huextGlobal (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∉ Ω → u n x = g x :=
    (ae_restrict_iff' hΩ.measurableSet.compl).mp (huext n)
  have huextAll : ∀ᵐ x ∂(volume : Measure (Space d)),
      ∀ n, x ∉ Ω → u (σ n) x = g x :=
    ae_all_iff.mpr fun n => huextGlobal (σ n)
  have hpointwise : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u (σ n) x) atTop (𝓝 (v x)) := by
    filter_upwards [huextAll] with x hx
    by_cases hxin : x ∈ Ω
    · exact hlocal.tendsto_at hxin
    · have heq : (fun n => u (σ n) x) = fun _ : ℕ => v x := by
        funext n
        rw [hvOutside x hxin]
        exact hx n hxin
      rw [heq]
      exact tendsto_const_nhds
  have hvMeas : AEMeasurable v (volume : Measure (Space d)) :=
    aemeasurable_of_tendsto_metrizable_ae'
      (fun n => humeas (σ n)) hpointwise
  exact ⟨σ, hσ, v, hvMeas, hcontinuous, hvRange, hvOutside, hlocal⟩

end MathLeanDirichletHeatKernelBounds.Internal
