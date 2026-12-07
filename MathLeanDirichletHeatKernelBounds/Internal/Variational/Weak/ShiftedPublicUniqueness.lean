/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicMixedUniqueness
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedUniqueness

/-! Shifted left-endpoint trace identification and public uniqueness on
arbitrary finite intervals. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ContDiff ENNReal InnerProductSpace

private theorem shifted_goodTimes_leftEndpoint {a b : ℝ} (hab : a < b)
    {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo a b), P t) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ioo a b ∧ P (t n)) ∧
      Tendsto t atTop (nhdsWithin a (Ioi a)) := by
  have hex (n : ℕ) :
      ∃ t, t ∈ Ioo a (min b (a + 1 / (n + 1 : ℝ))) ∧ P t := by
    apply Measure.exists_mem_of_measure_ne_zero_of_ae
    · rw [Real.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr
        (sub_pos.mpr (lt_min hab (lt_add_of_pos_right a (by positivity)))))
    · exact hP.filter_mono (ae_mono (Measure.restrict_mono_set _
        (Ioo_subset_Ioo le_rfl (min_le_left _ _))))
  choose t ht using hex
  refine ⟨t, fun n =>
    ⟨⟨(ht n).1.1, (ht n).1.2.trans_le (min_le_left _ _)⟩,
      (ht n).2⟩, ?_⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Filter.Eventually.of_forall fun n => (ht n).1.1⟩
  have hupper : Tendsto (fun n : ℕ => a + 1 / (n + 1 : ℝ))
      atTop (𝓝 a) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := a)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n => (ht n).1.1.le)
    (fun n => (ht n).1.2.le.trans (min_le_right _ _))

/-- A shifted compact-set initial trace identifies the left endpoint of the
continuous domain-L² energy trace. The actual spacetime representative is used
on good times; no all-time predicate is transported across an AE replacement. -/
theorem publicInitialTrace_eq_energyTrace_left {d : ℕ} {a b : ℝ}
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {u : SpaceTime d → ℝ} {g : Space d → ℝ}
    (hg : MemLp g 2 (volume.restrict D))
    (hi : ∀ A : Set (Space d), IsCompact A → A ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hc : ContinuousOn h (Icc a b))
    (hr : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) :
    h a = hg.toLp g := by
  obtain ⟨t, ht, ht0⟩ := shifted_goodTimes_leftEndpoint hab hr
  have hh0 : Tendsto h (nhdsWithin a (Ioi a)) (𝓝 (h a)) := by
    have hh := hc a ⟨le_rfl, hab.le⟩
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hab] at hh
    exact hh.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hn : Tendsto (fun n => ‖h a - h (t n)‖ₑ) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, eNorm_zero] using
      ((tendsto_const_nhds (x := h a)).sub (hh0.comp ht0)).eNorm
  have hlocal (A : Set (Space d)) (hA : IsCompact A) (hAD : A ⊆ D) :
      (h a : Space d → ℝ) =ᵐ[volume.restrict A] g := by
    have hiA := (hi A hA hAD).comp ht0
    have hbound (n : ℕ) :
        eLpNorm (fun x => h a x - g x) 2 (volume.restrict A) ≤
          ‖h a - h (t n)‖ₑ +
            eLpNorm (fun x => u (t n, x) - g x) 2 (volume.restrict A) := by
      have htriangle := eLpNorm_add_le (μ := volume.restrict A) (p := 2)
        (f := fun x => h a x - h (t n) x)
        (g := fun x => h (t n) x - g x) (by norm_num)
      have hsum : (fun x => h a x - h (t n) x) +
          (fun x => h (t n) x - g x) = (fun x => h a x - g x) := by
        funext x
        simp only [Pi.add_apply]
        ring
      rw [hsum] at htriangle
      have heq := (ht n).2.filter_mono
        (ae_mono (Measure.restrict_mono_set _ hAD))
      have hnle : eLpNorm (fun x => h a x - h (t n) x) 2
          (volume.restrict A) ≤ ‖h a - h (t n)‖ₑ := by
        calc
          _ ≤ eLpNorm (fun x => h a x - h (t n) x) 2
              (volume.restrict D) :=
                eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hAD)
          _ = ‖h a - h (t n)‖ₑ := by
            exact (eLpNorm_congr_ae
              (Lp.coeFn_sub (h a) (h (t n)))).symm.trans
                (Lp.eNorm_def _).symm
      exact htriangle.trans (add_le_add hnle
        (le_of_eq (eLpNorm_congr_ae
          (heq.sub (EventuallyEq.refl _ _)))))
    have hz : eLpNorm (fun x => h a x - g x) 2 (volume.restrict A) = 0 := by
      have hlim : Tendsto (fun _ : ℕ =>
          eLpNorm (fun x => h a x - g x) 2 (volume.restrict A)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [Function.comp_def, zero_add] using hn.add hiA)
          (fun _ => bot_le) hbound
      exact tendsto_nhds_unique tendsto_const_nhds hlim
    exact ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hz).mono
      (fun x hx => sub_eq_zero.mp hx)
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  obtain ⟨A, hA, hcover⟩ :=
    (isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace D))
  have he : (h a : Space d → ℝ) =ᵐ[volume.restrict D] g := by
    have heA : (h a : Space d → ℝ) =ᵐ[volume.restrict (⋃ n, A n)] g :=
      (ae_eq_restrict_iUnion_iff A _ _).mpr
        (fun n => hlocal (A n) (hA n) (hcover ▸ subset_iUnion A n))
    exact heA.filter_mono (by rw [hcover])
  exact Lp.ext (he.trans hg.coeFn_toLp.symm)

private theorem shifted_fullInclusionCLM_apply {d : ℕ} {s : ℝ}
    {D : Set (Space d)} (z : HsZero d s D) :
    ((Hs.toL2CLM s).comp (HsZero d s D).subtypeL) z =
      Hs.toL2 s (z : Hs d s) := rfl

private theorem shifted_representation_sub {d : ℕ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (w₁ w₂ : Lp V 2 (volume.restrict I)) (u v : SpaceTime d → ℝ)
    (h₁ : ∀ᵐ t ∂volume.restrict I,
      (Q (w₁ t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)))
    (h₂ : ∀ᵐ t ∂volume.restrict I,
      (Q (w₂ t) : Space d → ℝ) =ᵐ[volume] (fun x => v (t, x))) :
    ∀ᵐ t ∂volume.restrict I,
      (Q ((w₁ - w₂) t) : Space d → ℝ) =ᵐ[volume]
        (fun x => u (t, x) - v (t, x)) := by
  filter_upwards [h₁, h₂, Lp.coeFn_sub w₁ w₂] with t ht₁ ht₂ hsub
  have he : Q ((w₁ - w₂) t) = Q (w₁ t) - Q (w₂ t) := by
    rw [hsub, Pi.sub_apply, map_sub]
  have hreps := Lp.coeFn_sub (Q (w₁ t)) (Q (w₂ t))
  have hecoe := congrArg
    (fun p : Lp ℝ 2 (volume : Measure (Space d)) => (p : Space d → ℝ)) he
  exact (EventuallyEq.of_eq hecoe).trans (hreps.trans (ht₁.sub ht₂))

private theorem shifted_inclusion_rep
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q)
    (w : V) (u : Space d → ℝ)
    (hu : (Q w : Space d → ℝ) =ᵐ[volume] u) :
    (T.inclusion w : Space d → ℝ) =ᵐ[volume.restrict D] u := by
  have he : T.inclusion w = LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D (Q w) :=
    congrArg (fun L : V →L[ℝ] Lp ℝ 2 (volume.restrict D) => L w) hT
  exact (EventuallyEq.of_eq
    (congrArg (fun p : Lp ℝ 2 (volume.restrict D) => (p : Space d → ℝ)) he)).trans
      ((LpToLpRestrictCLM_coeFn ℝ D (Q w)).trans
        (hu.filter_mono (ae_mono Measure.restrict_le_self)))

private theorem shifted_ae_eq_of_sections {d : ℕ} {I : Set ℝ}
    {u v : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (hs : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => v (t, x))) :
    u =ᵐ[volume.restrict (I ×ˢ univ)] v := by
  have hus := ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  have hvs := ae_slices_of_ae_spacetime_restrict hv.ae_eq_mk
  have hmk : hu.mk u =ᵐ[volume.restrict (I ×ˢ univ)] hv.mk v := by
    have hp : hu.mk u =ᵐ[(volume.restrict I).prod volume] hv.mk v := by
      apply (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun hu.measurable_mk hv.measurable_mk)).mpr
      simp only [Measure.restrict_univ] at hus hvs
      filter_upwards [hs, hus, hvs] with t ht htu htv
      filter_upwards [htu, ht, htv] with x hxU hxUV hxV
      exact hxU.symm.trans (hxUV.trans hxV)
    exact hp.filter_mono (by rw [spacetime_restrict_eq_prod, Measure.restrict_univ])
  exact hu.ae_eq_mk.trans (hmk.trans hv.ae_eq_mk.symm)

private theorem shifted_zero_parabolic_solution
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (a b : ℝ) :
    IsParabolicSolutionL1H T A a b
      (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (fun _ => 0) (0 : H) 0 0 (fun _ => 0) := by
  have hu := Lp.coeFn_zero (E := V) (p := 2) (μ := volume.restrict (Ioo a b))
  have hg := Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2)
    (μ := volume.restrict (Ioo a b))
  refine ⟨integrable_zero _ _ _, ?_, ?_, continuousOn_const, ?_, rfl⟩
  · intro η hη hc hI v
    have hleft : (∫ t in Ioo a b,
        deriv η t * T.pivot (T.inclusion ((0 : Lp V 2
          (volume.restrict (Ioo a b))) t)) v) = 0 := by
      calc
        _ = ∫ t in Ioo a b, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hu] with t ht
          simp only [Pi.zero_apply] at ht
          rw [ht]
          simp [HilbertTriple.pivot]
        _ = 0 := integral_zero _ _
    have hright : (∫ t in Ioo a b,
        η t * (((0 : Lp (V →L[ℝ] ℝ) 2
          (volume.restrict (Ioo a b))) t) + T.pivot (0 : H)) v) = 0 := by
      calc
        _ = ∫ t in Ioo a b, (0 : ℝ) := by
          apply integral_congr_ae
          filter_upwards [hg] with t ht
          simp only [Pi.zero_apply] at ht
          rw [ht]
          simp [HilbertTriple.pivot]
        _ = 0 := integral_zero _ _
    change -(∫ t in Ioo a b,
        deriv η t * T.pivot (T.inclusion ((0 : Lp V 2
          (volume.restrict (Ioo a b))) t)) v) =
      ∫ t in Ioo a b, η t * (((0 : Lp (V →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) t) + T.pivot (0 : H)) v
    rw [hleft, hright, neg_zero]
  · simp only [map_zero, add_zero]
  · filter_upwards [hu] with t ht
    simp only [Pi.zero_apply] at ht
    change (0 : H) = T.inclusion ((0 : Lp V 2 (volume.restrict (Ioo a b))) t)
    rw [ht, map_zero]

/-- Arbitrary public zero-exterior solutions with the same actual source and
the same shifted compact-set L² trace agree on full-space spacetime. Only the
difference is assigned an energy derivative and continuous energy trace. -/
theorem public_commonSource_dirichlet_unique_shifted {d : ℕ} (hd : 0 < d)
    {s «λ» Λ a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    {g : Space d → ℝ} (_hg : MemLp g 2 (volume.restrict D))
    {u v f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (huz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hui : ∀ A : Set (Space d), IsCompact A → A ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0))
    (hv : IsWeakSolution s K (Ioo a b) D v f)
    (hvz : v =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hvi : ∀ A : Set (Space d), IsCompact A → A ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => v (t, x) - g x) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0)) :
    v =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] u := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  generalize hTeq : energyTriple hd s hs0 hs1 D hu.2.1 = T
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := by rw [← hTeq]; rfl
  let A : MeasurableEnergyForm T :=
    hTeq ▸ kernelEnergyForm hd hs0 hs1 D hu.2.1 hu.2.2.1 hK hlambda hΛ
  have hA : ∀ t w z, A.formOperator t w z =
      energyForm K t (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (z : Hs d s)) := by
    subst T
    exact kernelEnergyForm_apply hd hs0 hs1 D hu.2.1 hu.2.2.1 hK hlambda hΛ
  have hclassU := publicZeroExterior_energyClass hd hs0 hu huz
  let wu : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hclassU
  have hwu : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s (wu t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => u (t, x)) := Classical.choose_spec hclassU
  have hclassV := publicZeroExterior_energyClass hd hs0 hv hvz
  let wv : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hclassV
  have hwv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Hs.toL2 s (wv t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => v (t, x)) := Classical.choose_spec hclassV
  have hEq : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ z : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (wu t)) z) +
        (∫ t in Ioo a b, η t * A.formOperator t (wu t) z) =
      -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (wv t)) z) +
        (∫ t in Ioo a b, η t * A.formOperator t (wv t) z) := by
    intro η hη hc hI z
    exact (publicWeak_energyTensor_identity hu T hT A hA wu hwu η hη hc hI z).trans
      (publicWeak_energyTensor_identity hv T hT A hA wv hwv η hη hc hI z).symm
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)) := wu - wv
  let r : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    -A.timeAction (volume.restrict (Ioo a b)) w
  have hdr : HasEnergyTimeDerivative T (Ioo a b) w r :=
    tensor_difference_hasEnergyTimeDerivative T A a b wu wv hEq
  have hTrace := energy_timeTrace_ae T a b hab w r hdr
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hTrace
  have hTraceSpec := Classical.choose_spec hTrace
  have hc : ContinuousOn h (Icc a b) := hTraceSpec.1
  have hr : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (w t)) := hTraceSpec.2
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  have hwuQ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (wu t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) := by
    filter_upwards [hwu] with t ht
    exact (EventuallyEq.of_eq (congrArg
      (fun p : Lp ℝ 2 (volume : Measure (Space d)) => (p : Space d → ℝ))
      (shifted_fullInclusionCLM_apply (wu t)))).trans ht
  have hwvQ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (wv t) : Space d → ℝ) =ᵐ[volume] (fun x => v (t, x)) := by
    filter_upwards [hwv] with t ht
    exact (EventuallyEq.of_eq (congrArg
      (fun p : Lp ℝ 2 (volume : Measure (Space d)) => (p : Space d → ℝ))
      (shifted_fullInclusionCLM_apply (wv t)))).trans ht
  have hwQ : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (Q (w t) : Space d → ℝ) =ᵐ[volume]
        (fun x => u (t, x) - v (t, x)) :=
    shifted_representation_sub (V := HsZero d s D) Q wu wv u v hwuQ hwvQ
  have hT' : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q := hT
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (t, x) - v (t, x)) := by
    filter_upwards [hr, hwQ] with t ht hwt
    have he := congrArg
      (fun f : Lp ℝ 2 (volume.restrict D) => (f : Space d → ℝ)) ht
    exact (EventuallyEq.of_eq he).trans
      (shifted_inclusion_rep (d := d) (V := HsZero d s D) (D := D)
        T Q hT' (w t) (fun x => u (t, x) - v (t, x)) hwt)
  have hzeroInitial : ∀ A : Set (Space d), IsCompact A → A ⊆ D →
      Tendsto (fun t => eLpNorm
        (fun x => (u (t, x) - v (t, x)) - (0 : ℝ)) 2 (volume.restrict A))
        (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro E hE hED
    have huTrace := hui E hE hED
    have hvTrace := hvi E hE hED
    have hsum : Tendsto
        (fun t => eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E) +
          eLpNorm (fun x => v (t, x) - g x) 2 (volume.restrict E))
        (nhdsWithin a (Ioi a)) (𝓝 (0 + 0)) := huTrace.add hvTrace
    have hbound (t : ℝ) :
        eLpNorm (fun x => (u (t, x) - v (t, x)) - (0 : ℝ)) 2
            (volume.restrict E) ≤
          eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E) +
            eLpNorm (fun x => v (t, x) - g x) 2 (volume.restrict E) := by
      have hfun : (fun x => (u (t, x) - v (t, x)) - (0 : ℝ)) =
          (fun x => u (t, x) - g x) - (fun x => v (t, x) - g x) := by
        funext x
        dsimp
        ring
      rw [hfun]
      exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_add] using hsum) (fun _ => bot_le) hbound
  have hi : h a = 0 := by
    have hzeroLp : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
    have he : h a = hzeroLp.toLp (0 : Space d → ℝ) :=
      publicInitialTrace_eq_energyTrace_left (d := d) (a := a) (b := b) (D := D)
        (u := fun z => u z - v z) (g := 0) hab hu.2.1 hzeroLp
        hzeroInitial h hc hrep
    have hz : hzeroLp.toLp (0 : Space d → ℝ) =
        (0 : Lp ℝ 2 (volume.restrict D)) :=
      Lp.ext (hzeroLp.coeFn_toLp.trans
        (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict D)).symm)
    exact he.trans hz
  let k₀ : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hmixed : HasMixedEnergyTimeDerivative T a b w r k₀ := by
    intro η hη hc' hI z
    simpa [k₀] using hdr η hη hc' hI z
  have hsolution : IsParabolicSolutionL1H T A a b
      (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      k₀ (0 : Lp ℝ 2 (volume.restrict D)) w r h := by
    refine ⟨integrable_zero _ _ _, hmixed, ?_, hc, hr, hi⟩
    change -A.timeAction (volume.restrict (Ioo a b)) w +
      A.timeAction (volume.restrict (Ioo a b)) w = 0
    exact neg_add_cancel _
  have hzero := shifted_zero_parabolic_solution T A a b
  have huniq := hsolution.unique hab hzero
  have hwEq : w = 0 := huniq.1
  have hweq : wu = wv := sub_eq_zero.mp hwEq
  apply shifted_ae_eq_of_sections hv.2.2.2.1 hu.2.2.2.1
  filter_upwards [hwu, hwv] with t htU htV
  rw [hweq] at htU
  exact htV.symm.trans htU

end MathLeanDirichletHeatKernelBounds.Internal.Variational
