/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicUniqueness

/-! Initial traces and cancellation for public solutions with a common source. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ContDiff

/-- Subtraction preserves the public all-time compact-set initial trace.
No change of representatives on exceptional time slices is used. -/
theorem publicInitialTrace_sub {d : ℕ} {D : Set (Space d)}
    {u v : SpaceTime d → ℝ} {g h : Space d → ℝ}
    (hu : HasInitialTrace D u g) (hv : HasInitialTrace D v h) :
    HasInitialTrace D (fun z => u z - v z) (fun x => g x - h x) := by
  intro A hA hAD
  have hlim := (hu A hA hAD).add (hv A hA hAD)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ENNReal)))
    (by simpa only [zero_add] using hlim)
    (fun _ => zero_le)
  intro t
  change eLpNorm (fun x => u (t, x) - v (t, x) - (g x - h x)) 2
    (volume.restrict A) ≤ _
  have hsub : (fun x => u (t, x) - v (t, x) - (g x - h x)) =
      (fun x => u (t, x) - g x) - (fun x => v (t, x) - h x) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [hsub]
  exact eLpNorm_sub_le (by norm_num : (1 : ENNReal) ≤ 2)

private theorem publicMixedPivotTest_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {I : Set ℝ}
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (u : Lp V 2 (volume.restrict I)) (v : V) :
    Integrable
      (fun t => deriv η t * T.pivot (T.inclusion (u t)) v)
      (volume.restrict I) := by
  let L : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hηLp : MemLp (deriv η) 2 (volume.restrict I) :=
    (hη'.continuous.memLp_of_hasCompactSupport hc.deriv).mono_measure
      Measure.restrict_le_self
  have hL : MemLp (fun t => L (u t)) 2 (volume.restrict I) := by
    change MemLp (L ∘ (u : ℝ → V)) 2 (volume.restrict I)
    exact L.comp_memLp' (Lp.memLp u)
  change Integrable (deriv η * fun t => L (u t)) (volume.restrict I)
  exact memLp_one_iff_integrable.mp (hηLp.mul hL)

private theorem publicMixedFormTest_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {I : Set ℝ}
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (u : Lp V 2 (volume.restrict I)) (v : V) :
    Integrable (fun t => η t * A.formOperator t (u t) v)
      (volume.restrict I) := by
  let μ : Measure ℝ := volume.restrict I
  let E : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hηLp : MemLp η 2 μ :=
    (hη.continuous.memLp_of_hasCompactSupport hc).mono_measure
      Measure.restrict_le_self
  have hE : MemLp (fun t => (A.timeAction μ u) t v) 2 μ := by
    change MemLp (E ∘ (A.timeAction μ u : ℝ → V →L[ℝ] ℝ)) 2 μ
    exact E.comp_memLp' (Lp.memLp (A.timeAction μ u))
  have hi : Integrable (fun t => η t * (A.timeAction μ u) t v) μ := by
    change Integrable (η * fun t => (A.timeAction μ u) t v) μ
    exact memLp_one_iff_integrable.mp (hηLp.mul hE)
  have heq : (fun t => η t * (A.timeAction μ u) t v) =ᵐ[μ]
      (fun t => η t * A.formOperator t (u t) v) := by
    filter_upwards [A.timeAction_apply_ae u] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => η t * L v) ht
  exact hi.congr heq

/-- Equality of the two tensor-equation left sides gives an actual L² dual
 derivative for their difference. No time derivative of either path is assumed. -/
theorem tensor_difference_hasEnergyTimeDerivative
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (a b : ℝ)
    (u₁ u₂ : Lp V 2 (volume.restrict (Ioo a b)))
    (hEq : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ v : V,
        -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u₁ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₁ t) v) =
        -(∫ t in Ioo a b, deriv η t * T.pivot (T.inclusion (u₂ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₂ t) v)) :
    HasEnergyTimeDerivative T (Ioo a b) (u₁ - u₂)
      (-A.timeAction (volume.restrict (Ioo a b)) (u₁ - u₂)) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  let w : Lp V 2 μ := u₁ - u₂
  let g : Lp (V →L[ℝ] ℝ) 2 μ := -(A.timeAction μ w)
  have hP₁ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => deriv η t * T.pivot (T.inclusion (u₁ t)) v) μ :=
    publicMixedPivotTest_integrable T η hη hc u₁ v
  have hP₂ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => deriv η t * T.pivot (T.inclusion (u₂ t)) v) μ :=
    publicMixedPivotTest_integrable T η hη hc u₂ v
  have hB₁ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => η t * A.formOperator t (u₁ t) v) μ :=
    publicMixedFormTest_integrable T A η hη hc u₁ v
  have hB₂ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η) (v : V) :
      Integrable (fun t => η t * A.formOperator t (u₂ t) v) μ :=
    publicMixedFormTest_integrable T A η hη hc u₂ v
  have hderiv : HasEnergyTimeDerivative T (Ioo a b) w g := by
    intro η hη hc hI v
    have hcancel :
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₁ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₁ t) v) =
        -(∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₂ t)) v) +
          (∫ t in Ioo a b, η t * A.formOperator t (u₂ t) v) := hEq η hη hc hI v
    have hP :
        (∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion (w t)) v) =
          (∫ t in Ioo a b,
            deriv η t * T.pivot (T.inclusion (u₁ t)) v) -
            (∫ t in Ioo a b,
              deriv η t * T.pivot (T.inclusion (u₂ t)) v) := by
      rw [← integral_sub (hP₁ η hη hc v) (hP₂ η hη hc v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u₁ u₂] with t ht
      have hsub : w t = u₁ t - u₂ t := by
        simpa only [w, Pi.sub_apply] using ht
      rw [hsub]
      simp [HilbertTriple.pivot, map_sub, mul_sub]
    have hB :
        (∫ t in Ioo a b, η t * A.formOperator t (w t) v) =
          (∫ t in Ioo a b, η t * A.formOperator t (u₁ t) v) -
            (∫ t in Ioo a b, η t * A.formOperator t (u₂ t) v) := by
      rw [← integral_sub (hB₁ η hη hc v) (hB₂ η hη hc v)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub u₁ u₂] with t ht
      have hsub : w t = u₁ t - u₂ t := by
        simpa only [w, Pi.sub_apply] using ht
      rw [hsub]
      have hlin : A.formOperator t (u₁ t - u₂ t) v =
          A.formOperator t (u₁ t) v - A.formOperator t (u₂ t) v :=
        congrArg (fun L : V →L[ℝ] ℝ => L v)
          ((A.formOperator t).map_sub (u₁ t) (u₂ t))
      rw [hlin]
      ring
    have hform :
        -(∫ t in Ioo a b,
          deriv η t * T.pivot (T.inclusion (w t)) v) =
          -(∫ t in Ioo a b, η t * A.formOperator t (w t) v) := by
      rw [hP, hB]
      linarith
    have haction :
        (∫ t in Ioo a b, η t * g t v) =
          -(∫ t in Ioo a b, η t * A.formOperator t (w t) v) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [A.timeAction_apply_ae w,
        Lp.coeFn_neg (A.timeAction μ w)] with t htime hneg
      have hg : g t v = -(A.timeAction μ w t v) := by
        change ((-A.timeAction μ w : Lp (V →L[ℝ] ℝ) 2 μ) :
          ℝ → V →L[ℝ] ℝ) t v = _
        rw [hneg]
        rfl
      rw [hg, htime]
      ring
    exact hform.trans haction.symm
  exact hderiv

private theorem publicMixed_inclusion_rep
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

private theorem publicMixed_realL2_pivot_pair
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (w v : V) (u p : Space d → ℝ)
    (hw : (T.inclusion w : Space d → ℝ) =ᵐ[volume.restrict D] u)
    (hv : (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict D] p) :
    T.pivot (T.inclusion w) v = ∫ x in D, u x * p x := by
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw, hv] with x hx hy
  change inner ℝ ((T.inclusion w) x) ((T.inclusion v) x) = _
  simp only [RCLike.inner_apply, conj_trivial, hx, hy]
  ring

private theorem publicMixed_fullInclusion_apply
    {d : ℕ} {s : ℝ} {D : Set (Space d)} (z : HsZero d s D) :
    ((Hs.toL2CLM s).comp (HsZero d s D).subtypeL) z =
      Hs.toL2 s (z : Hs d s) := rfl

private theorem publicMixed_rep_sub
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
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
  exact (EventuallyEq.of_eq hecoe).trans
    (hreps.trans (ht₁.sub ht₂))

private theorem publicMixed_pivot_pair {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D))),
    T.inclusion = HsZero.toL2DomainCLM s D →
    ∀ (w v : HsZero d s D) (u : Space d → ℝ),
    (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] u →
    T.pivot (T.inclusion w) v = ∫ x in D, u x * energyTestRep v x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT w v u hu
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    (Hs.toL2CLM s).comp (HsZero d s D).subtypeL
  have hT' : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q := hT
  have hwQ : (Q w : Space d → ℝ) =ᵐ[volume] u :=
    (EventuallyEq.of_eq (congrArg
      (fun p : Lp ℝ 2 (volume : Measure (Space d)) => (p : Space d → ℝ))
      (publicMixed_fullInclusion_apply w))).trans hu
  have hvQ : (Q v : Space d → ℝ) =ᵐ[volume] energyTestRep v :=
    (EventuallyEq.of_eq (congrArg
      (fun p : Lp ℝ 2 (volume : Measure (Space d)) => (p : Space d → ℝ))
      (publicMixed_fullInclusion_apply v))).trans (energyTestRep_spec hD v).1.symm
  have hw := publicMixed_inclusion_rep (d := d) (V := HsZero d s D) (D := D)
    T Q hT' w u hwQ
  have hv := publicMixed_inclusion_rep (d := d) (V := HsZero d s D) (D := D)
    T Q hT' v (energyTestRep v) hvQ
  exact publicMixed_realL2_pivot_pair (d := d) (V := HsZero d s D) (D := D)
    T w v u (energyTestRep v) hw hv

/-- Convert an arbitrary public competitor's tensor equation using its
actual energy-class representative. No derivative or continuous trace is
assumed for that competitor. -/
theorem publicWeak_energyTensor_identity
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ} {K : Kernel d}
    {u f : SpaceTime d → ℝ} (hu : IsWeakSolution s K I D u f) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (A : MeasurableEnergyForm T)
      (_hA : ∀ t w z, A.formOperator t w z =
        energyForm K t (Hs.toL2 s (w : Hs d s)) (Hs.toL2 s (z : Hs d s)))
      (w : Lp (HsZero d s D) 2 (volume.restrict I)),
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s ((w : ℝ → HsZero d s D) t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => u (t, x))) →
      ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ I → ∀ v : HsZero d s D,
      -(∫ t in I, deriv η t * T.pivot (T.inclusion ((w : ℝ → HsZero d s D) t)) v) +
        (∫ t in I, η t * A.formOperator t ((w : ℝ → HsZero d s D) t) v) =
          ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT A hA w hw η hη hc hI v
  have hp : (fun t => deriv η t * T.pivot (T.inclusion (w t)) v)
      =ᵐ[volume.restrict I]
      (fun t => deriv η t * ∫ x in D, u (t, x) * energyTestRep v x) := by
    filter_upwards [hw] with t ht
    exact congrArg (fun r : ℝ => deriv η t * r)
      (publicMixed_pivot_pair hu.2.1.measurableSet T hT (w t) v _ ht)
  have hform : (fun t => η t * A.formOperator t (w t) v)
      =ᵐ[volume.restrict I]
      (fun t => η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) := by
    filter_upwards [hw] with t ht
    exact congrArg (fun r : ℝ => η t * r)
      ((hA t (w t) v).trans
        (energyForm_congr_ae K t ht (energyTestRep_spec hu.2.1.measurableSet v).1.symm))
  exact (congrArg₂ (fun r z : ℝ => -r + z)
    (integral_congr_ae hp) (integral_congr_ae hform)).trans
      (publicWeak_tensor_identity hu v η hη hc hI)

private theorem publicMixed_homogeneous_eq_zero
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) {b : ℝ} (hb : 0 < b)
    {μ : Measure ℝ} (hμ : μ = timeAverageMeasure 0 b)
    (w : Lp V 2 μ) (r : Lp (V →L[ℝ] ℝ) 2 μ) (h : ℝ → H)
    (hd : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 b → ∀ v : V,
      -(∫ t, deriv η t * T.pivot (T.inclusion (w t)) v ∂μ) =
        ∫ t, η t * r t v ∂μ)
    (he : r = -A.timeAction μ w) (hc : ContinuousOn h (Icc 0 b))
    (hr : h =ᵐ[μ] (fun t => T.inclusion (w t))) (hi : h 0 = 0) : w = 0 := by
  subst μ
  have hsol : IsParabolicSolution T A 0 b 0 0 w r h :=
    ⟨hd, by simpa only [zero_sub] using he, hc, hr, hi⟩
  have hbound := (garding_energy_bound T A hb hsol).2
  have hn : A.α * ‖w‖ ^ 2 ≤ 0 := by
    simpa only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add] using hbound
  apply norm_eq_zero.mp
  have hs : ‖w‖ ^ 2 ≤ 0 :=
    (mul_le_mul_iff_right₀ A.α_pos).mp (by simpa only [mul_zero] using hn)
  nlinarith only [hs, norm_nonneg w]

private theorem publicMixed_ae_eq_of_sections {d : ℕ} {I : Set ℝ}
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

/-- Arbitrary public zero-exterior solutions with the same actual source and
the same public L² initial trace agree on full-space spacetime. Only their
difference is assigned an energy derivative and a continuous energy trace. -/
theorem public_commonSource_dirichlet_unique {d : ℕ} (hd : 0 < d)
    {s «λ» Λ b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hb : 0 < b)
    {D : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    {g : Space d → ℝ} (_hg : MemLp g 2 (volume.restrict D))
    {u v f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo 0 b) D u f)
    (huz : u =ᵐ[volume.restrict (Ioo 0 b ×ˢ Dᶜ)] 0) (hui : HasInitialTrace D u g)
    (hv : IsWeakSolution s K (Ioo 0 b) D v f)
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
  have hclassU := publicZeroExterior_energyClass hd hs0 hu huz
  let wu : Lp (HsZero d s D) 2 (volume.restrict (Ioo 0 b)) := Classical.choose hclassU
  have hwu : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (Hs.toL2 s (wu t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => u (t, x)) := Classical.choose_spec hclassU
  have hclassV := publicZeroExterior_energyClass hd hs0 hv hvz
  let wv : Lp (HsZero d s D) 2 (volume.restrict (Ioo 0 b)) := Classical.choose hclassV
  have hwv : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (Hs.toL2 s (wv t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => v (t, x)) := Classical.choose_spec hclassV
  have hEq : ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo 0 b → ∀ z : HsZero d s D,
      -(∫ t in Ioo 0 b, deriv η t * T.pivot (T.inclusion (wu t)) z) +
        (∫ t in Ioo 0 b, η t * A.formOperator t (wu t) z) =
      -(∫ t in Ioo 0 b, deriv η t * T.pivot (T.inclusion (wv t)) z) +
        (∫ t in Ioo 0 b, η t * A.formOperator t (wv t) z) := by
    intro η hη hc hI z
    exact (publicWeak_energyTensor_identity hu T hT A hA wu hwu η hη hc hI z).trans
      (publicWeak_energyTensor_identity hv T hT A hA wv hwv η hη hc hI z).symm
  let w : Lp (HsZero d s D) 2 (volume.restrict (Ioo 0 b)) := wu - wv
  let r : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo 0 b)) :=
    -A.timeAction (volume.restrict (Ioo 0 b)) w
  have hdr : HasEnergyTimeDerivative T (Ioo 0 b) w r :=
    tensor_difference_hasEnergyTimeDerivative T A 0 b wu wv hEq
  have hTrace := energy_timeTrace_ae T 0 b hb w r hdr
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hTrace
  have hc : ContinuousOn h (Icc 0 b) := (Classical.choose_spec hTrace).1
  have hr : h =ᵐ[volume.restrict (Ioo 0 b)] (fun t => T.inclusion (w t)) :=
    (Classical.choose_spec hTrace).2
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    (Hs.toL2CLM (d := d) s).comp (HsZero d s D).subtypeL
  have hwuQ : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (Q (wu t) : Space d → ℝ) =ᵐ[volume] (fun x => u (t, x)) := by
    filter_upwards [hwu] with t ht
    exact (EventuallyEq.of_eq (congrArg
      (fun p : Lp ℝ 2 (volume : Measure (Space d)) => (p : Space d → ℝ))
      (publicMixed_fullInclusion_apply (wu t)))).trans ht
  have hwvQ : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (Q (wv t) : Space d → ℝ) =ᵐ[volume] (fun x => v (t, x)) := by
    filter_upwards [hwv] with t ht
    exact (EventuallyEq.of_eq (congrArg
      (fun p : Lp ℝ 2 (volume : Measure (Space d)) => (p : Space d → ℝ))
      (publicMixed_fullInclusion_apply (wv t)))).trans ht
  have hwQ : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (Q (w t) : Space d → ℝ) =ᵐ[volume]
        (fun x => u (t, x) - v (t, x)) :=
    publicMixed_rep_sub (V := HsZero d s D) Q wu wv u v hwuQ hwvQ
  have hT' : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q := hT
  have hrep : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => u (t, x) - v (t, x)) := by
    filter_upwards [hr, hwQ] with t ht hwt
    have he := congrArg (fun f : Lp ℝ 2 (volume.restrict D) => (f : Space d → ℝ)) ht
    exact (EventuallyEq.of_eq he).trans
      (publicMixed_inclusion_rep (d := d) (V := HsZero d s D) (D := D)
        T Q hT' (w t) (fun x => u (t, x) - v (t, x)) hwt)
  have hzeroInitial : HasInitialTrace D (fun z => u z - v z) (0 : Space d → ℝ) := by
    have he : (fun x => g x - g x) = (0 : Space d → ℝ) :=
      funext fun x => sub_self (g x)
    have ht := publicInitialTrace_sub hui hvi
    rw [he] at ht
    exact ht
  have hi : h 0 = 0 := by
    have hzeroLp : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
    have he := publicInitialTrace_eq_energyTrace hb hu.2.1 hzeroLp hzeroInitial h hc hrep
    have hz : hzeroLp.toLp (0 : Space d → ℝ) =
        (0 : Lp ℝ 2 (volume.restrict D)) :=
      Lp.ext (hzeroLp.coeFn_toLp.trans
        (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict D)).symm)
    exact he.trans hz
  have hwzero : w = 0 := publicMixed_homogeneous_eq_zero T A hb
    (timeAverageMeasure_eq_open 0 b).symm w r h hdr rfl hc hr hi
  have hweq : wu = wv := sub_eq_zero.mp hwzero
  apply publicMixed_ae_eq_of_sections hv.2.2.2.1 hu.2.2.2.1
  filter_upwards [hwu, hwv] with t htU htV
  rw [hweq] at htU
  exact htV.symm.trans htU

end MathLeanDirichletHeatKernelBounds.Internal.Variational
