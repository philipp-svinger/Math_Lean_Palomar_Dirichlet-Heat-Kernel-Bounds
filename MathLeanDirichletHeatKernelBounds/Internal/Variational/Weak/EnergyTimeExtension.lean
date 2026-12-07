/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Literal zero extension of energy-intersection paths and mixed norms from
an arbitrary measurable time set to an enclosing time set. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

theorem memLp_timeIndicator_of_subset {E : Type*}
    [NormedAddCommGroup E] {I J : Set ℝ}
    (hI : MeasurableSet I) (hIJ : I ⊆ J) (p : ℝ≥0∞)
    (f : ℝ → E) (hf : MemLp f p (volume.restrict I)) :
    MemLp (I.indicator f) p (volume.restrict J) := by
  rw [memLp_indicator_iff_restrict (μ := volume.restrict J) hI.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hIJ]
  exact hf

namespace EnergyIntersection

/-- The first component extended by the literal indicator of the original
Lp representative. -/
def zeroExtendFst {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) : Lp V 2 (volume.restrict J) := by
  let f : ℝ → V := fun t => u.val.1 t
  have hf : MemLp f 2 (volume.restrict I) := Lp.memLp u.val.1
  have hF : MemLp (I.indicator f) 2 (volume.restrict J) :=
    memLp_timeIndicator_of_subset hI hIJ 2 f hf
  exact hF.toLp (I.indicator f)

/-- The second component extended by the literal indicator of the original
Lp representative. -/
def zeroExtendSnd {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) : Lp H ∞ (volume.restrict J) := by
  let f : ℝ → H := fun t => u.val.2 t
  have hf : MemLp f ∞ (volume.restrict I) := Lp.memLp u.val.2
  have hF : MemLp (I.indicator f) ∞ (volume.restrict J) :=
    memLp_timeIndicator_of_subset hI hIJ ∞ f hf
  exact hF.toLp (I.indicator f)

theorem zeroExtendFst_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    (zeroExtendFst hI hIJ u : ℝ → V) =ᵐ[volume.restrict J]
      I.indicator (fun t => u.val.1 t) := by
  change ((memLp_timeIndicator_of_subset hI hIJ 2
      (fun t => u.val.1 t) (Lp.memLp u.val.1)).toLp
        (I.indicator (fun t => u.val.1 t)) : ℝ → V) =ᵐ[volume.restrict J] _
  exact MemLp.coeFn_toLp _

theorem zeroExtendSnd_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    (zeroExtendSnd hI hIJ u : ℝ → H) =ᵐ[volume.restrict J]
      I.indicator (fun t => u.val.2 t) := by
  change ((memLp_timeIndicator_of_subset hI hIJ ∞
      (fun t => u.val.2 t) (Lp.memLp u.val.2)).toLp
        (I.indicator (fun t => u.val.2 t)) : ℝ → H) =ᵐ[volume.restrict J] _
  exact MemLp.coeFn_toLp _

theorem zeroExtendFst_norm {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    ‖zeroExtendFst hI hIJ u‖ = ‖u.val.1‖ := by
  change ‖(memLp_timeIndicator_of_subset hI hIJ 2
      (fun t => u.val.1 t) (Lp.memLp u.val.1)).toLp
        (I.indicator (fun t => u.val.1 t))‖ = ‖u.val.1‖
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hIJ, ← Lp.norm_def]

theorem zeroExtendSnd_norm {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    ‖zeroExtendSnd hI hIJ u‖ = ‖u.val.2‖ := by
  change ‖(memLp_timeIndicator_of_subset hI hIJ ∞
      (fun t => u.val.2 t) (Lp.memLp u.val.2)).toLp
        (I.indicator (fun t => u.val.2 t))‖ = ‖u.val.2‖
  rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hIJ, ← Lp.norm_def]

/-- Extend both compatible components by zero. Compatibility on the enclosing
set follows from the original compatibility on `I` and `Q 0 = 0` off `I`. -/
def zeroExtend {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) : EnergyIntersection Q J := by
  let v : Lp V 2 (volume.restrict J) := zeroExtendFst hI hIJ u
  let h : Lp H ∞ (volume.restrict J) := zeroExtendSnd hI hIJ u
  have hv : (v : ℝ → V) =ᵐ[volume.restrict J]
      I.indicator (fun t => u.val.1 t) := zeroExtendFst_ae hI hIJ u
  have hh : (h : ℝ → H) =ᵐ[volume.restrict J]
      I.indicator (fun t => u.val.2 t) := zeroExtendSnd_ae hI hIJ u
  have hcompat : ∀ᵐ t ∂volume.restrict J,
      t ∈ I → Q (u.val.1 t) = u.val.2 t := by
    have hcompatI : ∀ᵐ t ∂(volume.restrict J).restrict I,
        Q (u.val.1 t) = u.val.2 t := by
      rw [Measure.restrict_restrict_of_subset hIJ]
      exact u.property
    exact (ae_restrict_iff' (μ := volume.restrict J) hI).1 hcompatI
  refine ⟨(v, h), ?_⟩
  change ∀ᵐ t ∂volume.restrict J, Q (v t) = h t
  filter_upwards [hv, hh, hcompat] with t hv hh hcompat
  rw [hv, hh]
  by_cases ht : t ∈ I
  · simpa only [Set.indicator_of_mem ht] using hcompat ht
  · simp only [Set.indicator_of_notMem ht, Q.map_zero]

theorem zeroExtend_fst_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    (zeroExtend hI hIJ u).val.1 =ᵐ[volume.restrict J]
      I.indicator (fun t => u.val.1 t) :=
  zeroExtendFst_ae hI hIJ u

theorem zeroExtend_snd_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    (zeroExtend hI hIJ u).val.2 =ᵐ[volume.restrict J]
      I.indicator (fun t => u.val.2 t) :=
  zeroExtendSnd_ae hI hIJ u

/-- Zero extension preserves the maximum of the two Lp component norms
exactly, including when either time set has measure zero. -/
theorem norm_zeroExtend {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    ‖zeroExtend hI hIJ u‖ = ‖u‖ := by
  change max ‖zeroExtendFst hI hIJ u‖ ‖zeroExtendSnd hI hIJ u‖ =
    max ‖u.val.1‖ ‖u.val.2‖
  rw [zeroExtendFst_norm hI hIJ u, zeroExtendSnd_norm hI hIJ u]

private theorem indicator_congr_on_subset {E : Type*} [Zero E]
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    {f g : ℝ → E} (hfg : f =ᵐ[volume.restrict I] g) :
    I.indicator f =ᵐ[volume.restrict J] I.indicator g := by
  have hcond : ∀ᵐ t ∂volume.restrict J, t ∈ I → f t = g t := by
    apply (ae_restrict_iff' (μ := volume.restrict J) hI).1
    rw [Measure.restrict_restrict_of_subset hIJ]
    exact hfg
  filter_upwards [hcond] with t ht
  by_cases hti : t ∈ I
  · simpa only [indicator_of_mem hti] using ht hti
  · simp only [indicator_of_notMem hti]

/-- Zero extension is linear on the compatible energy intersections. -/
def zeroExtendLinearMap {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J) :
    EnergyIntersection Q I →ₗ[ℝ] EnergyIntersection Q J where
  toFun := zeroExtend hI hIJ
  map_add' := by
    intro u v
    apply Subtype.ext
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [zeroExtendFst_ae hI hIJ (u + v),
        indicator_congr_on_subset hI hIJ (Lp.coeFn_add u.val.1 v.val.1),
        zeroExtendFst_ae hI hIJ u, zeroExtendFst_ae hI hIJ v,
        Lp.coeFn_add (zeroExtendFst hI hIJ u) (zeroExtendFst hI hIJ v)] with
        t hsum hinput hu hv houtput
      change (zeroExtendFst hI hIJ (u + v) : ℝ → V) t =
        ((zeroExtendFst hI hIJ u + zeroExtendFst hI hIJ v :
          Lp V 2 (volume.restrict J)) : ℝ → V) t
      change (zeroExtendFst hI hIJ (u + v) : ℝ → V) t =
        I.indicator (((u.val.1 + v.val.1 : Lp V 2 (volume.restrict I))) : ℝ → V) t at hsum
      rw [hsum, houtput, Pi.add_apply, hu, hv, hinput]
      by_cases ht : t ∈ I <;> simp [Set.indicator, ht]
    · apply Lp.ext
      filter_upwards [zeroExtendSnd_ae hI hIJ (u + v),
        indicator_congr_on_subset hI hIJ (Lp.coeFn_add u.val.2 v.val.2),
        zeroExtendSnd_ae hI hIJ u, zeroExtendSnd_ae hI hIJ v,
        Lp.coeFn_add (zeroExtendSnd hI hIJ u) (zeroExtendSnd hI hIJ v)] with
        t hsum hinput hu hv houtput
      change (zeroExtendSnd hI hIJ (u + v) : ℝ → H) t =
        ((zeroExtendSnd hI hIJ u + zeroExtendSnd hI hIJ v :
          Lp H ∞ (volume.restrict J)) : ℝ → H) t
      change (zeroExtendSnd hI hIJ (u + v) : ℝ → H) t =
        I.indicator (((u.val.2 + v.val.2 : Lp H ∞ (volume.restrict I))) : ℝ → H) t at hsum
      rw [hsum, houtput, Pi.add_apply, hu, hv, hinput]
      by_cases ht : t ∈ I <;> simp [Set.indicator, ht]
  map_smul' := by
    intro c u
    apply Subtype.ext
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [zeroExtendFst_ae hI hIJ (c • u),
        indicator_congr_on_subset hI hIJ (Lp.coeFn_smul c u.val.1), zeroExtendFst_ae hI hIJ u,
        Lp.coeFn_smul c (zeroExtendFst hI hIJ u)] with t hsmul hinput hu houtput
      change (zeroExtendFst hI hIJ (c • u) : ℝ → V) t =
        ((c • zeroExtendFst hI hIJ u :
          Lp V 2 (volume.restrict J)) : ℝ → V) t
      change (zeroExtendFst hI hIJ (c • u) : ℝ → V) t =
        I.indicator (((c • u.val.1 : Lp V 2 (volume.restrict I))) : ℝ → V) t at hsmul
      rw [hsmul, houtput, Pi.smul_apply, hu, hinput]
      by_cases ht : t ∈ I <;> simp [Set.indicator, ht, Pi.smul_apply]
    · apply Lp.ext
      filter_upwards [zeroExtendSnd_ae hI hIJ (c • u),
        indicator_congr_on_subset hI hIJ (Lp.coeFn_smul c u.val.2), zeroExtendSnd_ae hI hIJ u,
        Lp.coeFn_smul c (zeroExtendSnd hI hIJ u)] with t hsmul hinput hu houtput
      change (zeroExtendSnd hI hIJ (c • u) : ℝ → H) t =
        ((c • zeroExtendSnd hI hIJ u :
          Lp H ∞ (volume.restrict J)) : ℝ → H) t
      change (zeroExtendSnd hI hIJ (c • u) : ℝ → H) t =
        I.indicator (((c • u.val.2 : Lp H ∞ (volume.restrict I))) : ℝ → H) t at hsmul
      rw [hsmul, houtput, Pi.smul_apply, hu, hinput]
      by_cases ht : t ∈ I <;> simp [Set.indicator, ht, Pi.smul_apply]

/-- The continuous linear zero-extension map. Its application is definitionally
the literal extension above, and its norm is exactly isometric. -/
def zeroExtendCLM {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J) :
    EnergyIntersection Q I →L[ℝ] EnergyIntersection Q J :=
  (zeroExtendLinearMap (Q := Q) hI hIJ).mkContinuous 1 (by
    intro u
    change ‖zeroExtend hI hIJ u‖ ≤ 1 * ‖u‖
    rw [norm_zeroExtend hI hIJ]
    norm_num)

@[simp]
theorem zeroExtendCLM_apply {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    zeroExtendCLM hI hIJ u = zeroExtend hI hIJ u := rfl

theorem norm_zeroExtendCLM {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (u : EnergyIntersection Q I) :
    ‖zeroExtendCLM hI hIJ u‖ = ‖u‖ := by
  rw [zeroExtendCLM_apply, norm_zeroExtend]

theorem zeroExtendCLM_norm_le_one {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J) :
    ‖zeroExtendCLM (Q := Q) hI hIJ‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  rw [norm_zeroExtendCLM, one_mul]

end EnergyIntersection

namespace EnergyIntersection

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
  {I J : Set ℝ}

/-- A represented path stays represented after extending both the energy pair
and its concrete spacetime representative by the same time indicator. -/
theorem represents_zeroExtend {u : EnergyIntersection Q I}
    {w : SpaceTime d → ℝ}
    (hw : Represents Q (I := I) u w)
    (hI : MeasurableSet I) (hIJ : I ⊆ J) :
    Represents Q (I := J) (zeroExtend hI hIJ u)
      ((I ×ˢ univ).indicator w) := by
  have hS : MeasurableSet (I ×ˢ (univ : Set (Space d))) :=
    hI.prod MeasurableSet.univ
  have hsub : I ×ˢ (univ : Set (Space d)) ⊆ J ×ˢ (univ : Set (Space d)) :=
    prod_mono hIJ (subset_rfl)
  have hmeasure :
      (volume.restrict (J ×ˢ (univ : Set (Space d)))).restrict
          (I ×ˢ (univ : Set (Space d))) =
        volume.restrict (I ×ˢ (univ : Set (Space d))) :=
    Measure.restrict_restrict_of_subset hsub
  refine ⟨?_, ?_⟩
  · rw [aestronglyMeasurable_indicator_iff hS]
    simpa only [hmeasure] using hw.1
  · have hrepJ : ∀ᵐ t ∂volume.restrict J,
        t ∈ I →
          (Q (u.val.1 t) : Space d → ℝ) =ᵐ[volume]
            (fun x => w (t, x)) := by
      apply (ae_restrict_iff' (μ := volume.restrict J) hI).1
      simpa only [Measure.restrict_restrict_of_subset hIJ] using hw.2
    filter_upwards [zeroExtend_fst_ae hI hIJ u, hrepJ] with t ht hrep
    rw [ht]
    by_cases hti : t ∈ I
    · simpa [Set.indicator, hti] using hrep hti
    · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2)
        (μ := (volume : Measure (Space d)))] with x hx
      simpa only [indicator_of_notMem hti, map_zero, mem_prod, mem_univ,
        and_true, hti, indicator_of_notMem, not_false_eq_true, Pi.zero_apply] using hx

end EnergyIntersection

/-- Joint a.e. strong measurability on `I × D` transports to the literal
zero extension on `J × D`. -/
theorem aestronglyMeasurable_time_zeroExtend {d : ℕ}
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (D : Set (Space d)) (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D))) :
    AEStronglyMeasurable ((I ×ˢ (univ : Set (Space d))).indicator f)
      (volume.restrict (J ×ˢ D)) := by
  have hS : MeasurableSet (I ×ˢ (univ : Set (Space d))) :=
    hI.prod MeasurableSet.univ
  have hrestrict :
      (volume.restrict (J ×ˢ D)).restrict
          (I ×ˢ (univ : Set (Space d))) = volume.restrict (I ×ˢ D) := by
    rw [Measure.restrict_restrict hS, prod_inter_prod]
    simp [Set.inter_eq_left.mpr hIJ]
  rw [aestronglyMeasurable_indicator_iff hS]
  simpa only [hrestrict] using hf

/-- Mixed norms are unchanged when a spacetime function is extended by zero
from a measurable time set to any enclosing time set. The indicator identities
cover finite and infinite exponents and zero-measure time sets uniformly. -/
theorem mixedLpNorm_time_zeroExtend {d : ℕ} (q r : ℝ≥0∞)
    {I J : Set ℝ} (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (D : Set (Space d)) (f : SpaceTime d → ℝ) :
    mixedLpNorm q r J D ((I ×ˢ (univ : Set (Space d))).indicator f) =
      mixedLpNorm q r I D f := by
  let G : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => f (t, x)) r (volume.restrict D)
  have hslice (t : ℝ) :
      eLpNorm
          (fun x => (I ×ˢ (univ : Set (Space d))).indicator f (t, x))
          r (volume.restrict D) = I.indicator G t := by
    by_cases ht : t ∈ I
    · simp [Set.indicator, G, ht]
    · simp [Set.indicator, G, ht]
  calc
    mixedLpNorm q r J D ((I ×ˢ (univ : Set (Space d))).indicator f) =
        eLpNorm (I.indicator G) q (volume.restrict J) := by
      unfold mixedLpNorm
      apply eLpNorm_congr_ae
      exact Filter.Eventually.of_forall hslice
    _ = eLpNorm G q ((volume.restrict J).restrict I) :=
      eLpNorm_indicator_eq_eLpNorm_restrict (μ := volume.restrict J) hI.nullMeasurableSet
    _ = eLpNorm G q (volume.restrict I) := by
      rw [Measure.restrict_restrict_of_subset hIJ]
    _ = mixedLpNorm q r I D f := rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational
