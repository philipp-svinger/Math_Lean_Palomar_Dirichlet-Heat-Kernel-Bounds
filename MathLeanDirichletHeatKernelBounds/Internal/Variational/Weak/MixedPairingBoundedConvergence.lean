/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceIntervalFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ForcingCompatibility

/-! Bounded energy paths with strongly convergent spatial-energy components
have convergent pairings against an actual strict mixed physical source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Operator-norm approximation transfers convergence along bounded paths when
each approximant depends continuously only on the convergent projection. -/
theorem tendsto_apply_of_operatorNorm_and_factorization
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : E →L[ℝ] Y) (F : E →L[ℝ] ℝ) (Fₙ : ℕ → E →L[ℝ] ℝ)
    (hFₙ : Tendsto Fₙ atTop (𝓝 F))
    (U : ℕ → E) (U₀ : E) (M : ℝ) (hM : 0 ≤ M)
    (hU : ∀ n, ‖U n‖ ≤ M)
    (hP : Tendsto (fun n => P (U n)) atTop (𝓝 (P U₀)))
    (hfactor : ∀ n, ∃ G : Y →L[ℝ] ℝ, Fₙ n = G.comp P) :
    Tendsto (fun n => F (U n)) atTop (𝓝 (F U₀)) := by
  have hFₙnorm : Tendsto (fun n => ‖Fₙ n - F‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hFₙ
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply Metric.tendsto_atTop.2
  intro ε hε
  let B : ℝ := M + ‖U₀‖ + 1
  have hBpos : 0 < B := by
    dsimp [B]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg hM (norm_nonneg U₀)) zero_lt_one
  have hMB : M + ‖U₀‖ ≤ B := by
    dsimp [B]
    linarith
  let δ : ℝ := ε / (3 * B)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hδB : δ * B = ε / 3 := by
    dsimp [δ]
    field_simp [ne_of_gt hBpos]
  have hsmallOp : ∀ᶠ n : ℕ in atTop, ‖Fₙ n - F‖ < δ :=
    hFₙnorm.eventually (eventually_lt_nhds hδ)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1 hsmallOp
  obtain ⟨G, hG⟩ := hfactor k
  have hfixed : Tendsto (fun n => Fₙ k (U n)) atTop (𝓝 (Fₙ k U₀)) := by
    have hfixed' : Tendsto (fun n => (G.comp P) (U n)) atTop
        (𝓝 ((G.comp P) U₀)) := by
      simpa only [ContinuousLinearMap.comp_apply, Function.comp_def] using
        (G.continuous.tendsto (P U₀)).comp hP
    simpa only [← hG] using hfixed'
  have hfixedNorm : Tendsto
      (fun n => ‖Fₙ k (U n) - Fₙ k U₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hfixed
  have hthird : ∀ᶠ n : ℕ in atTop,
      ‖Fₙ k (U n) - Fₙ k U₀‖ < ε / 3 :=
    hfixedNorm.eventually (eventually_lt_nhds (by linarith))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hthird
  refine ⟨N, ?_⟩
  intro n hn
  have hthird' : ‖Fₙ k (U n) - Fₙ k U₀‖ < ε / 3 := hN n hn
  have hdecomp : F (U n) - F U₀ =
      (F - Fₙ k) (U n - U₀) + (Fₙ k (U n) - Fₙ k U₀) := by
    simp only [_root_.sub_apply, map_sub]
    ring
  have hsum : ‖F (U n) - F U₀‖ ≤
      ‖(F - Fₙ k) (U n - U₀)‖ +
        ‖Fₙ k (U n) - Fₙ k U₀‖ := by
    rw [hdecomp]
    exact norm_add_le _ _
  have hFk : ‖F - Fₙ k‖ < δ := by
    calc
      ‖F - Fₙ k‖ = ‖-(Fₙ k - F)‖ := by congr 1; abel
      _ = ‖Fₙ k - F‖ := norm_neg _
      _ < δ := hk k le_rfl
  have hdiffU : ‖U n - U₀‖ ≤ M + ‖U₀‖ := by
    exact (norm_sub_le _ _).trans (add_le_add (hU n) le_rfl)
  have hterm₂ : ‖(F - Fₙ k) (U n - U₀)‖ ≤ δ * (M + ‖U₀‖) := by
    calc
      _ ≤ ‖F - Fₙ k‖ * ‖U n - U₀‖ := (F - Fₙ k).le_opNorm _
      _ ≤ δ * (M + ‖U₀‖) :=
        mul_le_mul hFk.le hdiffU (norm_nonneg _) hδ.le
  have hterm₂' : δ * (M + ‖U₀‖) ≤ ε / 3 := by
    calc
      δ * (M + ‖U₀‖) ≤ δ * B := mul_le_mul_of_nonneg_left hMB hδ.le
      _ = ε / 3 := hδB
  have hbound : ‖F (U n) - F U₀‖ ≤
      δ * (M + ‖U₀‖) + ‖Fₙ k (U n) - Fₙ k U₀‖ := by
    calc
      _ ≤ ‖(F - Fₙ k) (U n - U₀)‖ +
          ‖Fₙ k (U n) - Fₙ k U₀‖ := hsum
      _ ≤ _ := add_le_add hterm₂ le_rfl
  have hstrict : δ * (M + ‖U₀‖) +
      ‖Fₙ k (U n) - Fₙ k U₀‖ < ε := by
    linarith [hterm₂', hthird']
  simpa only [dist_eq_norm, sub_zero, norm_norm] using lt_of_le_of_lt hbound hstrict

private theorem spacetimeL2_domainDualPath {d : ℕ} {s : ℝ}
    {I : Set ℝ} {D : Set (Space d)} (hD : MeasurableSet D)
    (f : SpaceTime d → ℝ)
    (hf : MemLp f 2 (volume.restrict (I ×ˢ D))) :
    ∃ G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        G t v = ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) :=
    HsZero.toL2DomainCLM s D
  let pivotCLM : Lp ℝ 2 (volume.restrict D) →L[ℝ]
      (HsZero d s D →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ (HsZero d s D)
      (Lp ℝ 2 (volume.restrict D)) ℝ).flip Q).comp (innerSL ℝ)
  let k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I) :=
    Classical.choose (spacetimeL2_domainSections hD hf)
  have hk : ∀ᵐ t ∂volume.restrict I,
      (k t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => f (t, x)) :=
    Classical.choose_spec (spacetimeL2_domainSections hD hf)
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) :=
    pivotCLM.compLp k
  refine ⟨G, ?_⟩
  filter_upwards [pivotCLM.coeFn_compLp k, hk] with t ht hk
  intro v
  have hpoint : pivotCLM (k t) v =
      ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x := by
    change inner ℝ (k t) (Q v) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm, Q,
      HsZero.toL2DomainCLM_apply]
  calc
    G t v = pivotCLM (k t) v :=
      congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) ht
    _ = ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x := hpoint

private def parabolicEnergyFirstCLM {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} :
    ParabolicEnergy d s D I →L[ℝ] Lp (HsZero d s D) 2 (volume.restrict I) :=
  (ContinuousLinearMap.fst ℝ (Lp (HsZero d s D) 2 (volume.restrict I))
    (Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I))).comp
    (energyIntersection (parabolicEnergyInclusion d s D) I).subtypeL

private theorem parabolicEnergyFirstCLM_apply {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} (U : ParabolicEnergy d s D I) :
    parabolicEnergyFirstCLM (d := d) (s := s) (D := D) (I := I) U = U.val.1 := rfl

private theorem parabolicEnergy_factor_of_spacetimeL2 {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} (hD : MeasurableSet D)
    (f : SpaceTime d → ℝ) (hf : MemLp f 2 (volume.restrict (I ×ˢ D)))
    (F : ParabolicEnergy d s D I →L[ℝ] ℝ)
    (hF : ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
      ParabolicEnergy.Represents U w →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
        F U = ∫ z in I ×ˢ D, f z * w z) :
    ∃ K : Lp (HsZero d s D) 2 (volume.restrict I) →L[ℝ] ℝ,
      F = K.comp (parabolicEnergyFirstCLM (d := d) (s := s) (D := D) (I := I)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hex := spacetimeL2_domainDualPath (s := s) hD f hf
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose hex
  have hG : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      G t v = ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x :=
    Classical.choose_spec hex
  refine ⟨dualPairFunctional G, ?_⟩
  apply ContinuousLinearMap.ext
  intro U
  have hwex := EnergyIntersection.exists_representative (parabolicEnergyInclusion d s D) U
  let w : SpaceTime d → ℝ := Classical.choose hwex
  have hw : ParabolicEnergy.Represents U w := Classical.choose_spec hwex
  have hInt := (hF U w hw).1
  have hval := (hF U w hw).2
  have hbridge := parabolicEnergy_dualPair_eq_spacetime_restrict
    (d := d) (s := s) (D := D) (I := I) (S := I) (Subset.rfl) G f hG U w hw hInt
  change F U = dualPairFunctional G U.val.1
  exact hval.trans (hbridge.symm.trans (dualPairFunctional_apply G U.val.1).symm)

/-- Actual strict mixed-source pairings converge along a uniformly bounded
parabolic-energy family when the first L²(Hˢ₀) components converge strongly.
The second L∞(L²) components need not converge. The theorem constructs the
strict mixed functional approximation internally and obtains each bounded
approximant's L²-dual factorization from its actual spacetime L² source. -/
theorem mixedSource_pairing_tendsto_of_first
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hDB : D ⊆ Metric.ball x₀ R)
    (I : Set ℝ) (hI : MeasurableSet I)
    (hIR : I ⊆ Ioo (t₀ - R ^ (2 * s)) t₀)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hN : mixedLpNorm q r I D f < ∞)
    (U : ℕ → ParabolicEnergy d s D I) (U₀ : ParabolicEnergy d s D I)
    (w : ℕ → SpaceTime d → ℝ) (w₀ : SpaceTime d → ℝ)
    (hrep : ∀ n, ParabolicEnergy.Represents (U n) (w n))
    (hrep₀ : ParabolicEnergy.Represents U₀ w₀)
    (M : ℝ) (hM : 0 ≤ M) (hU : ∀ n, ‖U n‖ ≤ M)
    (hfirst : Tendsto (fun n => (U n).val.1) atTop (𝓝 U₀.val.1)) :
    (∀ n, Integrable (fun z => f z * w n z) (volume.restrict (I ×ˢ D))) ∧
      Integrable (fun z => f z * w₀ z) (volume.restrict (I ×ˢ D)) ∧
      Tendsto (fun n => ∫ z in I ×ˢ D, f z * w n z) atTop
        (𝓝 (∫ z in I ×ˢ D, f z * w₀ z)) := by
  obtain ⟨_, _, happrox⟩ := mixedSource_interval_energyFunctional_approximation
    hs hd q r hq hr hgap
  obtain ⟨F, Fₙ, _, _, hFpair, hFₙpair, hFₙ⟩ :=
    happrox R hR t₀ x₀ D hDB I hI hIR f hf hN
  have hfactor (n : ℕ) : ∃ G :
      Lp (HsZero d s D) 2 (volume.restrict I) →L[ℝ] ℝ,
      Fₙ n = G.comp (parabolicEnergyFirstCLM
        (d := d) (s := s) (D := D) (I := I)) := by
    let fn : SpaceTime d → ℝ := boundedSourceApprox (hf.mk f) n
    let a := t₀ - R ^ (2 * s)
    have hmem : MemLp (boundedSourceApprox (hf.mk f) n) 2
        (volume.restrict (Ioo a t₀ ×ˢ D)) :=
      (boundedSourceApprox_memLp (a := a) (b := t₀)
        (Metric.isBounded_ball.subset hDB) (hf.mk f) hf.measurable_mk n).2.2
    have hIinterval : I ⊆ Ioo a t₀ := by
      simpa only [a] using hIR
    have hprodSub : I ×ˢ D ⊆ Ioo a t₀ ×ˢ D :=
      Set.prod_mono hIinterval (Subset.refl D)
    have hmeasureSub : volume.restrict (I ×ˢ D) ≤
        volume.restrict (Ioo a t₀ ×ˢ D) :=
      Measure.restrict_mono hprodSub le_rfl
    have hmemI : MemLp fn 2 (volume.restrict (I ×ˢ D)) := by
      dsimp [fn]
      exact hmem.mono_measure hmeasureSub
    exact parabolicEnergy_factor_of_spacetimeL2 hD fn hmemI (Fₙ n) (hFₙpair n)
  have hP : Tendsto
      (fun n => parabolicEnergyFirstCLM (d := d) (s := s) (D := D) (I := I)
        (U n)) atTop
      (𝓝 (parabolicEnergyFirstCLM (d := d) (s := s) (D := D) (I := I) U₀)) := by
    simpa only [parabolicEnergyFirstCLM_apply] using hfirst
  have hpairLimit := tendsto_apply_of_operatorNorm_and_factorization
    (parabolicEnergyFirstCLM (d := d) (s := s) (D := D) (I := I))
    F Fₙ hFₙ U U₀ M hM hU hP hfactor
  have hpairSeq : ∀ n,
      F (U n) = ∫ z in I ×ˢ D, f z * w n z :=
    fun n => (hFpair (U n) (w n) (hrep n)).2
  have hpair₀ : F U₀ = ∫ z in I ×ˢ D, f z * w₀ z :=
    (hFpair U₀ w₀ hrep₀).2
  refine ⟨fun n => (hFpair (U n) (w n) (hrep n)).1,
    (hFpair U₀ w₀ hrep₀).1, ?_⟩
  simpa only [hpair₀] using
    hpairLimit.congr' (Filter.Eventually.of_forall hpairSeq)

end MathLeanDirichletHeatKernelBounds.Internal.Variational

