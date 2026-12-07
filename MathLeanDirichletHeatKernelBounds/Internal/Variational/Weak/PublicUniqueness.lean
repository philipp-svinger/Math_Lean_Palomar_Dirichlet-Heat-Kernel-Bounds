/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyRecovery
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver
public import Mathlib.Topology.Compactness.SigmaCompact

/-! Identification of the energy initial trace and uniqueness of public competitors. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal ContDiff

/-- A full-measure set in a right interval contains good times tending to its left endpoint. -/
private theorem goodTimes_zero {b : ℝ} (hb : 0 < b) {P : ℝ → Prop}
    (hP : ∀ᵐ t ∂volume.restrict (Ioo 0 b), P t) :
    ∃ t : ℕ → ℝ, (∀ n, t n ∈ Ioo 0 b ∧ P (t n)) ∧
      Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
  have hex (n : ℕ) : ∃ t, t ∈ Ioo 0 (min b (1 / (n + 1 : ℝ))) ∧ P t := by
    apply Measure.exists_mem_of_measure_ne_zero_of_ae
    · rw [Real.volume_Ioo]
      exact ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hb (by positivity))))
    · exact hP.filter_mono (ae_mono (Measure.restrict_mono_set _
        (Ioo_subset_Ioo le_rfl (min_le_left _ _))))
  choose t ht using hex
  refine ⟨t, fun n => ⟨⟨(ht n).1.1, (ht n).1.2.trans_le (min_le_left _ _)⟩,
    (ht n).2⟩, ?_⟩
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, Eventually.of_forall fun n => (ht n).1.1⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => (ht n).1.1.le) (fun n => (ht n).1.2.le.trans (min_le_right _ _))

/-- Public compact-set convergence identifies the continuous energy trace, even
when the concrete solution has been changed on exceptional time slices. -/
theorem publicInitialTrace_eq_energyTrace {d : ℕ} {b : ℝ} (hb : 0 < b)
    {D : Set (Space d)} (hD : IsOpen D) {u : SpaceTime d → ℝ}
    {g : Space d → ℝ} (hg : MemLp g 2 (volume.restrict D))
    (hi : HasInitialTrace D u g) (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hc : ContinuousOn h (Icc 0 b))
    (hr : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) :
    h 0 = hg.toLp g := by
  obtain ⟨t, ht, ht0⟩ := goodTimes_zero hb hr
  have hh0 : Tendsto h (𝓝[>] (0 : ℝ)) (𝓝 (h 0)) := by
    have hh := hc 0 (left_mem_Icc.mpr hb.le)
    rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hb] at hh
    exact hh.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hn : Tendsto (fun n => ‖h 0 - h (t n)‖ₑ) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := h 0)).sub (hh0.comp ht0)).eNorm
  have hlocal (A : Set (Space d)) (hA : IsCompact A) (hAD : A ⊆ D) :
      (h 0 : Space d → ℝ) =ᵐ[volume.restrict A] g := by
    have hiA := (hi A hA hAD).comp ht0
    have hbound (n : ℕ) :
        eLpNorm (fun x => h 0 x - g x) 2 (volume.restrict A) ≤
          ‖h 0 - h (t n)‖ₑ + eLpNorm (fun x => u (t n, x) - g x) 2
            (volume.restrict A) := by
      have htriangle := eLpNorm_add_le (μ := volume.restrict A) (p := 2)
        (f := fun x => h 0 x - h (t n) x) (g := fun x => h (t n) x - g x)
        (by norm_num)
      have hsum : (fun x => h 0 x - h (t n) x) + (fun x => h (t n) x - g x) =
          (fun x => h 0 x - g x) := by ext x; simp
      rw [hsum] at htriangle
      have heq := (ht n).2.filter_mono (ae_mono (Measure.restrict_mono_set _ hAD))
      have hnle : eLpNorm (fun x => h 0 x - h (t n) x) 2 (volume.restrict A) ≤
          ‖h 0 - h (t n)‖ₑ := by
        calc
          _ ≤ eLpNorm (fun x => h 0 x - h (t n) x) 2 (volume.restrict D) :=
            eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hAD)
          _ = ‖h 0 - h (t n)‖ₑ := by
            exact (eLpNorm_congr_ae (Lp.coeFn_sub (h 0) (h (t n)))).symm.trans
              (Lp.eNorm_def _).symm
      exact htriangle.trans (add_le_add hnle
        (le_of_eq (eLpNorm_congr_ae (heq.sub (EventuallyEq.refl _ _)))))
    have hz : eLpNorm (fun x => h 0 x - g x) 2 (volume.restrict A) = 0 := by
      have hlim : Tendsto (fun _ : ℕ =>
          eLpNorm (fun x => h 0 x - g x) 2 (volume.restrict A)) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hn.add hiA) (fun _ => bot_le) hbound
      exact tendsto_nhds_unique tendsto_const_nhds hlim
    exact ((eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hz).mono
      (fun x hx => sub_eq_zero.mp hx)
  let : LocallyCompactSpace D := hD.locallyCompactSpace
  obtain ⟨A, hA, hcover⟩ :=
    (isSigmaCompact_iff_sigmaCompactSpace.mpr (inferInstance : SigmaCompactSpace D))
  have he : (h 0 : Space d → ℝ) =ᵐ[volume.restrict D] g := by
    have heA : (h 0 : Space d → ℝ) =ᵐ[volume.restrict (⋃ n, A n)] g :=
      (ae_eq_restrict_iUnion_iff A _ _).mpr
        (fun n => hlocal (A n) (hA n) (hcover ▸ subset_iUnion A n))
    exact heA.filter_mono (by rw [hcover])
  exact Lp.ext (he.trans hg.coeFn_toLp.symm)

/-- Apply energy uniqueness after identifying the open-interval time measure. -/
private theorem homogeneousEnergy_unique
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {b : ℝ} (hb : 0 < b)
    (h₀ : H) {μ : Measure ℝ} (hμ : μ = timeAverageMeasure 0 b)
    (w₁ w₂ : Lp V 2 μ) (g₁ g₂ : Lp (V →L[ℝ] ℝ) 2 μ) (h₁ h₂ : ℝ → H)
    (hd₁ : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 b → ∀ v : V,
      -(∫ t, deriv η t * T.pivot (T.inclusion (w₁ t)) v ∂μ) =
        ∫ t, η t * g₁ t v ∂μ)
    (hd₂ : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 b → ∀ v : V,
      -(∫ t, deriv η t * T.pivot (T.inclusion (w₂ t)) v ∂μ) =
        ∫ t, η t * g₂ t v ∂μ)
    (he₁ : g₁ = -A.timeAction μ w₁) (he₂ : g₂ = -A.timeAction μ w₂)
    (hc₁ : ContinuousOn h₁ (Icc 0 b)) (hc₂ : ContinuousOn h₂ (Icc 0 b))
    (hr₁ : h₁ =ᵐ[μ] (fun t => T.inclusion (w₁ t)))
    (hr₂ : h₂ =ᵐ[μ] (fun t => T.inclusion (w₂ t)))
    (hi₁ : h₁ 0 = h₀) (hi₂ : h₂ 0 = h₀) : w₁ = w₂ := by
  subst μ
  have hs₁ : IsParabolicSolution T A 0 b 0 h₀ w₁ g₁ h₁ :=
    ⟨hd₁, by simpa using he₁, hc₁, hr₁, hi₁⟩
  have hs₂ : IsParabolicSolution T A 0 b 0 h₀ w₂ g₂ h₂ :=
    ⟨hd₂, by simpa using he₂, hc₂, hr₂, hi₂⟩
  exact (hs₁.unique hb hs₂).1

/-- Slice equality of arbitrary a.e. measurable public representatives gives
full-space spacetime equality, using measurable versions only for Fubini. -/
private theorem public_ae_eq_of_sections {d : ℕ} {I : Set ℝ}
    {u v : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)))
    (hs : ∀ᵐ t ∂volume.restrict I, (fun x => u (t, x)) =ᵐ[volume]
      (fun x => v (t, x))) :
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

set_option maxHeartbeats 400000 in
-- Recovery and comparison of the concrete graph-space paths require extra instance reductions.
set_option synthInstance.maxHeartbeats 20000 in
/-- Any two public homogeneous zero-exterior solutions with the same public
L² initial trace agree a.e. on the entire space. No heat kernel or pointwise
continuity of either competitor is assumed. -/
theorem public_dirichlet_unique {d : ℕ} (hd : 0 < d)
    {s «λ» Λ b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hb : 0 < b)
    {D : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    {g : Space d → ℝ} (hg : MemLp g 2 (volume.restrict D))
    {u v : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo 0 b) D u 0)
    (huz : u =ᵐ[volume.restrict (Ioo 0 b ×ˢ Dᶜ)] 0) (hui : HasInitialTrace D u g)
    (hv : IsWeakSolution s K (Ioo 0 b) D v 0)
    (hvz : v =ᵐ[volume.restrict (Ioo 0 b ×ˢ Dᶜ)] 0) (hvi : HasInitialTrace D v g) :
    v =ᵐ[volume.restrict (Ioo 0 b ×ˢ univ)] u := by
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
  have hdata (q : SpaceTime d → ℝ)
      (hq : IsWeakSolution s K (Ioo 0 b) D q 0)
      (hqz : q =ᵐ[volume.restrict (Ioo 0 b ×ˢ Dᶜ)] 0) (hqi : HasInitialTrace D q g) :
      ∃ (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo 0 b)))
        (r : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo 0 b)))
        (h : ℝ → Lp ℝ 2 (volume.restrict D)),
        (∀ᵐ t ∂volume.restrict (Ioo 0 b),
          (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => q (t, x))) ∧
        HasEnergyTimeDerivative T (Ioo 0 b) w r ∧
        r = -A.timeAction (volume.restrict (Ioo 0 b)) w ∧
        ContinuousOn h (Icc 0 b) ∧
        h =ᵐ[volume.restrict (Ioo 0 b)] (fun t => T.inclusion (w t)) ∧
        h 0 = hg.toLp g := by
    have hF : ∀ᵐ t ∂volume.restrict (Ioo 0 b), ∀ z : HsZero d s D,
        (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo 0 b))) t z =
          ∫ x in D, (0 : SpaceTime d → ℝ) (t, x) * energyTestRep z x := by
      filter_upwards [Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo 0 b))] with t ht
      intro z
      exact (congrArg (fun f : HsZero d s D →L[ℝ] ℝ => f z) ht).trans (by simp)
    have hRec : ∃ (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo 0 b)))
        (r : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo 0 b))),
        (∀ᵐ t ∂volume.restrict (Ioo 0 b),
          (Hs.toL2 s (w t : Hs d s) : Space d → ℝ) =ᵐ[volume] (fun x => q (t, x))) ∧
        HasEnergyTimeDerivative T (Ioo 0 b) w r ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 b), ∀ z : HsZero d s D,
          r t z + energyForm K t (fun x => q (t, x)) (energyTestRep z) =
            (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo 0 b))) t z) :=
      publicZeroExterior_energyTimeDerivative hd hs0 hq hqz T hT A hA 0 hF
    obtain ⟨w, r, hw, hdr, he⟩ := hRec
    have hTrace : ∃ h : ℝ → Lp ℝ 2 (volume.restrict D),
        ContinuousOn h (Icc 0 b) ∧
        h =ᵐ[volume.restrict (Ioo 0 b)] (fun t => T.inclusion (w t)) :=
      energy_timeTrace_ae T 0 b hb w r hdr
    obtain ⟨h, hc, hr⟩ := hTrace
    have hrep : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => q (t, x)) := by
      filter_upwards [hr, hw] with t ht hwt
      have he := congrArg (fun f : Lp ℝ 2 (volume.restrict D) =>
        (f : Space d → ℝ)) ht
      have hi := congrArg (fun Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) =>
        (Q (w t) : Space d → ℝ)) hT
      exact (EventuallyEq.of_eq he).trans ((EventuallyEq.of_eq hi).trans
        ((LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (w t : Hs d s))).trans
          (hwt.filter_mono (ae_mono Measure.restrict_le_self))))
    refine ⟨w, r, h, hw, hdr, ?_, hc, hr,
      publicInitialTrace_eq_energyTrace hb hu.2.1 hg hqi h hc hrep⟩
    apply Lp.ext
    filter_upwards [he, hw, A.timeAction_apply_ae w,
      Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo 0 b)),
      Lp.coeFn_neg (A.timeAction (volume.restrict (Ioo 0 b)) w)] with t het hwt hat hzt hnt
    apply ContinuousLinearMap.ext
    intro z
    have hform : A.formOperator t (w t) z =
        energyForm K t (fun x => q (t, x)) (energyTestRep z) :=
      (hA t (w t) z).trans
        (energyForm_congr_ae K t hwt (energyTestRep_spec hu.2.1.measurableSet z).1.symm)
    have hez := het z
    have hzero : (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo 0 b))) t z = 0 :=
      congrArg (fun f : HsZero d s D →L[ℝ] ℝ => f z) hzt
    have hnz : (-A.timeAction (volume.restrict (Ioo 0 b)) w) t z =
        -(A.formOperator t (w t) z) := by
      calc
        _ = -(A.timeAction (volume.restrict (Ioo 0 b)) w t z) :=
          congrArg (fun f : HsZero d s D →L[ℝ] ℝ => f z) hnt
        _ = _ := congrArg (fun f : HsZero d s D →L[ℝ] ℝ => -(f z)) hat
    have hrz : r t z = -(A.formOperator t (w t) z) := by
      linarith [hez, hzero, hform]
    exact hrz.trans hnz.symm
  obtain ⟨wu, ru, huH, hwu, hdu, heu, hcu, hru, hiu⟩ := hdata u hu huz hui
  obtain ⟨wv, rv, hvH, hwv, hdv, hev, hcv, hrv, hiv⟩ := hdata v hv hvz hvi
  have hweq : wu = wv := homogeneousEnergy_unique T A hb (hg.toLp g)
    (timeAverageMeasure_eq_open 0 b).symm wu wv ru rv huH hvH
    hdu hdv heu hev hcu hcv hru hrv hiu hiv
  apply public_ae_eq_of_sections hv.2.2.2.1 hu.2.2.2.1
  filter_upwards [hwu, hwv] with t htU htV
  rw [hweq] at htU
  exact htV.symm.trans htU

end MathLeanDirichletHeatKernelBounds.Internal.Variational
