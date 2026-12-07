/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge

/-! The compatible normed intersection L²(HsZero) ∩ L∞(L²).
The norm is the product maximum norm, equivalent to the sum energy norm.
Compatibility is equality of Bochner classes, with no time derivative imposed. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

set_option maxSynthPendingDepth 5

/-- Compatible pairs of energy and essentially bounded pivot paths. -/
def energyIntersection {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Q : V →L[ℝ] H) (I : Set ℝ) :
    Submodule ℝ (Lp V 2 (volume.restrict I) × Lp H ∞ (volume.restrict I)) where
  carrier := {p | ∀ᵐ t ∂volume.restrict I, Q (p.1 t) = p.2 t}
  zero_mem' := by
    change ∀ᵐ t ∂volume.restrict I,
      Q ((0 : Lp V 2 (volume.restrict I)) t) = (0 : Lp H ∞ (volume.restrict I)) t
    filter_upwards [Lp.coeFn_zero (E := V) (p := 2) (μ := volume.restrict I),
      Lp.coeFn_zero (E := H) (p := ∞) (μ := volume.restrict I)] with t hv hh
    rw [hv, hh]
    exact Q.map_zero
  add_mem' := by
    intro p z hp hz
    change ∀ᵐ t ∂volume.restrict I, Q ((p.1 + z.1) t) = (p.2 + z.2) t
    filter_upwards [hp, hz, Lp.coeFn_add p.1 z.1, Lp.coeFn_add p.2 z.2] with t ht hz hv hh
    rw [hv, hh]
    exact (Q.map_add _ _).trans (congrArg₂ (· + ·) ht hz)
  smul_mem' := by
    intro c p hp
    change ∀ᵐ t ∂volume.restrict I, Q ((c • p.1) t) = (c • p.2) t
    filter_upwards [hp, Lp.coeFn_smul c p.1, Lp.coeFn_smul c p.2] with t ht hv hh
    rw [hv, hh]
    exact (Q.map_smul c _).trans (congrArg (c • ·) ht)

/-- The normed compatible intersection for a spatial inclusion. -/
abbrev EnergyIntersection {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (Q : V →L[ℝ] H) (I : Set ℝ) :=
  ↥(energyIntersection Q I)

namespace EnergyIntersection

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option backward.isDefEq.respectTransparency false in
/-- Cut off both compatible components on a measurable time set. This is an
energy-space operation and imposes no time-derivative condition. -/
def timeIndicator {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) :
    EnergyIntersection Q I := by
  let vp : ℝ → V := u.val.1
  let hp : ℝ → H := u.val.2
  have hvp : MemLp vp 2 (volume.restrict I) := Lp.memLp u.val.1
  have hhp : MemLp hp ∞ (volume.restrict I) := Lp.memLp u.val.2
  have hvS : MemLp (S.indicator vp) 2 (volume.restrict I) := hvp.indicator hS.nullMeasurableSet
  have hhS : MemLp (S.indicator hp) ∞ (volume.restrict I) := hhp.indicator hS.nullMeasurableSet
  let v : Lp V 2 (volume.restrict I) := hvS.toLp (S.indicator vp)
  let h : Lp H ∞ (volume.restrict I) := hhS.toLp (S.indicator hp)
  refine ⟨(v, h), ?_⟩
  change ∀ᵐ t ∂volume.restrict I, Q (v t) = h t
  have hv : v =ᵐ[volume.restrict I] S.indicator vp := MemLp.coeFn_toLp hvS
  have hh : h =ᵐ[volume.restrict I] S.indicator hp := MemLp.coeFn_toLp hhS
  filter_upwards [hv, hh, u.property] with t hv hh ht
  rw [hv, hh]
  by_cases hs : t ∈ S
  · simpa only [indicator_of_mem hs] using ht
  · simp only [indicator_of_notMem hs, map_zero]

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option backward.isDefEq.respectTransparency false in
/-- The energy component of the cutoff is the cutoff of the energy component. -/
theorem timeIndicator_fst_ae {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) :
    (timeIndicator u S hS).val.1 =ᵐ[volume.restrict I] S.indicator u.val.1 := by
  let vp : ℝ → V := u.val.1
  have hvp : MemLp vp 2 (volume.restrict I) := Lp.memLp u.val.1
  have hvS : MemLp (S.indicator vp) 2 (volume.restrict I) := hvp.indicator hS.nullMeasurableSet
  change (hvS.toLp (S.indicator vp) : ℝ → V) =ᵐ[volume.restrict I] S.indicator vp
  exact MemLp.coeFn_toLp hvS

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option backward.isDefEq.respectTransparency false in
/-- The pivot component of the cutoff is the cutoff of the pivot component. -/
theorem timeIndicator_snd_ae {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) :
    (timeIndicator u S hS).val.2 =ᵐ[volume.restrict I] S.indicator u.val.2 := by
  let hp : ℝ → H := u.val.2
  have hhp : MemLp hp ∞ (volume.restrict I) := Lp.memLp u.val.2
  have hhS : MemLp (S.indicator hp) ∞ (volume.restrict I) := hhp.indicator hS.nullMeasurableSet
  change (hhS.toLp (S.indicator hp) : ℝ → H) =ᵐ[volume.restrict I] S.indicator hp
  exact MemLp.coeFn_toLp hhS

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option backward.isDefEq.respectTransparency false in
/-- A time indicator is a contraction in the maximum energy norm. -/
theorem norm_timeIndicator_le {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (S : Set ℝ) (hS : MeasurableSet S) :
    ‖timeIndicator u S hS‖ ≤ ‖u‖ := by
  have hv : ‖(timeIndicator u S hS).val.1‖ ≤ ‖u.val.1‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [timeIndicator_fst_ae u S hS] with t ht
    rw [ht]
    exact norm_indicator_le_norm_self _ _
  have hh : ‖(timeIndicator u S hS).val.2‖ ≤ ‖u.val.2‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [timeIndicator_snd_ae u S hS] with t ht
    rw [ht]
    exact norm_indicator_le_norm_self _ _
  exact max_le_max hv hh

variable {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) {I : Set ℝ}

/-- A jointly measurable representative of the pivot image of an energy path. -/
def Represents (u : EnergyIntersection Q I) (w : SpaceTime d → ℝ) : Prop :=
  AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧
    ∀ᵐ t ∂volume.restrict I,
      (Q (u.val.1 t) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x))

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option backward.isDefEq.respectTransparency false in
/-- Localize a spacetime representative by the same time indicator. -/
theorem represents_timeIndicator {u : EnergyIntersection Q I} {w : SpaceTime d → ℝ}
    (hw : Represents Q u w) (S : Set ℝ) (hS : MeasurableSet S) :
    Represents Q (timeIndicator u S hS)
      ((S ×ˢ univ).indicator w) := by
  refine ⟨hw.1.indicator (hS.prod MeasurableSet.univ), ?_⟩
  filter_upwards [hw.2, timeIndicator_fst_ae u S hS] with t ht hv
  rw [hv]
  by_cases hs : t ∈ S
  · simpa only [indicator_of_mem hs, mem_prod, mem_univ, and_true,
      hs, indicator_of_mem, true_and] using ht
  · filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := (volume : Measure (Space d)))] with x hx
    simpa only [indicator_of_notMem hs, map_zero, mem_prod, mem_univ, and_true,
      hs, indicator_of_notMem, not_false_eq_true, Pi.zero_apply] using hx

/-- Every compatible pair has a spacetime representative. -/
theorem exists_representative (u : EnergyIntersection Q I) :
    ∃ w, Represents Q (I := I) u w := by
  let h : Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I) := u.val.2
  obtain ⟨U, w, _, _, hw, hsections⟩ := bochnerL2_spacetime_representative
    (volume.restrict I) (volume : Measure (Space d))
    (h : ℝ → Lp ℝ 2 (volume : Measure (Space d))) (Lp.aestronglyMeasurable h)
  refine ⟨w, ?_, ?_⟩
  · simpa only [spacetime_restrict_eq_prod, Measure.restrict_univ] using hw
  · filter_upwards [u.property] with t ht
    obtain ⟨hm, he⟩ := hsections t
    have hsec : (h t : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)) :=
      he ▸ MemLp.coeFn_toLp hm
    exact ht.symm ▸ hsec

/-- Different measurable representatives of one pair are equal a.e. -/
theorem representatives_ae_eq {u : EnergyIntersection Q I}
    {w W : SpaceTime d → ℝ} (hw : Represents Q (I := I) u w)
    (hW : Represents Q (I := I) u W) :
    w =ᵐ[volume.restrict (I ×ˢ univ)] W := by
  have hs : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    filter_upwards [hw.2, hW.2] with t ht hT
    exact ht.symm.trans hT
  have hwm := ae_slices_of_ae_spacetime_restrict hw.1.ae_eq_mk
  have hWm := ae_slices_of_ae_spacetime_restrict hW.1.ae_eq_mk
  simp only [Measure.restrict_univ] at hwm hWm
  have hm : hw.1.mk w =ᵐ[volume.restrict (I ×ˢ univ)] hW.1.mk W := by
    have hp : hw.1.mk w =ᵐ[(volume.restrict I).prod (volume : Measure (Space d))]
        hW.1.mk W := by
      apply (Measure.ae_prod_iff_ae_ae
        (p := fun z : SpaceTime d => hw.1.mk w z = hW.1.mk W z)
        (measurableSet_eq_fun hw.1.measurable_mk hW.1.measurable_mk)).mpr
      filter_upwards [hs, hwm, hWm] with t ht hm hM
      filter_upwards [ht, hm, hM] with x hx hm hM
      exact hm.symm.trans (hx.trans hM)
    simpa only [spacetime_restrict_eq_prod, Measure.restrict_univ] using hp
  exact hw.1.ae_eq_mk.trans (hm.trans hW.1.ae_eq_mk.symm)

/-- The mixed L∞L² norm equals the norm of the pivot component. -/
theorem mixedNorm_eq (u : EnergyIntersection Q I) {w : SpaceTime d → ℝ}
    (hw : Represents Q (I := I) u w) : mixedLpNorm ∞ 2 I univ w = ‖u.val.2‖ₑ := by
  let h : Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I) := u.val.2
  calc
    _ = eLpNorm (fun t => ‖h t‖ₑ) ∞ (volume.restrict I) := by
      apply eLpNorm_congr_ae
      filter_upwards [hw.2, u.property] with t ht hu
      rw [Measure.restrict_univ, ← eLpNorm_congr_ae ht, hu, ← Lp.eNorm_def]
    _ = eLpNorm h ∞ (volume.restrict I) :=
      eLpNorm_eNorm h (Lp.aestronglyMeasurable h)
    _ = _ := (Lp.eNorm_def h).symm

/-- Every represented L² path with finite L∞ pivot lies in the intersection. -/
theorem of_representative (v : Lp V 2 (volume.restrict I)) (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)))
    (hA : mixedLpNorm ∞ 2 I univ w < ∞) :
    ∃ u : EnergyIntersection Q I, u.val.1 = v ∧ Represents Q (I := I) u w := by
  have hm := Q.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  have hN : eLpNorm (fun t => Q (v t)) ∞ (volume.restrict I) =
      mixedLpNorm ∞ 2 I univ w := by
    rw [← eLpNorm_eNorm _ hm]
    apply eLpNorm_congr_ae
    filter_upwards [hrep] with t ht
    rw [Measure.restrict_univ, ← eLpNorm_congr_ae ht, ← Lp.eNorm_def]
  have hmem : MemLp (fun t => Q (v t)) ∞ (volume.restrict I) := by
    apply (memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by simp)).2
    rw [hN]
    exact hA
  let h := hmem.toLp (fun t => Q (v t))
  have he : ∀ᵐ t ∂volume.restrict I, Q (v t) = h t := (MemLp.coeFn_toLp hmem).symm
  exact ⟨⟨(v, h), he⟩, rfl, hw, hrep⟩

/-- Addition commutes with representatives modulo null sets. -/
theorem represents_add {u z : EnergyIntersection Q I} {w W : SpaceTime d → ℝ}
    (hw : Represents Q (I := I) u w) (hW : Represents Q (I := I) z W) :
    Represents Q (I := I) (u + z) (fun a => w a + W a) := by
  refine ⟨hw.1.add hW.1, ?_⟩
  filter_upwards [hw.2, hW.2, Lp.coeFn_add u.val.1 z.val.1] with t ht hT hv
  change (Q ((u.val.1 + z.val.1) t) : Space d → ℝ) =ᵐ[volume] _
  rw [hv, Pi.add_apply, map_add]
  exact (Lp.coeFn_add (Q (u.val.1 t)) (Q (z.val.1 t))).trans (ht.add hT)

/-- Scalar multiplication commutes with representatives modulo null sets. -/
theorem represents_smul {u : EnergyIntersection Q I} {w : SpaceTime d → ℝ}
    (hw : Represents Q (I := I) u w) (c : ℝ) :
    Represents Q (I := I) (c • u) (fun a => c * w a) := by
  refine ⟨hw.1.const_mul c, ?_⟩
  filter_upwards [hw.2, Lp.coeFn_smul c u.val.1] with t ht hv
  change (Q ((c • u.val.1) t) : Space d → ℝ) =ᵐ[volume] _
  rw [hv, Pi.smul_apply, map_smul]
  exact (Lp.coeFn_smul c (Q (u.val.1 t))).trans
    (ht.mono fun x hx => congrArg (c * ·) hx)


/-- Construct the continuous source functional from an absolute energy bound.
Linearity and independence of representatives are proved from the integral. -/
theorem sourceFunctional (D : Set (Space d)) (f : SpaceTime d → ℝ)
    (K : ℝ) (hK : 0 ≤ K)
    (hp : ∀ (u : EnergyIntersection Q I) (w : SpaceTime d → ℝ),
      Represents Q (I := I) u w →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      ‖∫ z in I ×ˢ D, f z * w z‖ ≤ K * (‖u.val.2‖ + ‖u.val.1‖)) :
    ∃ F : EnergyIntersection Q I →L[ℝ] ℝ, ‖F‖ ≤ 2 * K ∧
      ∀ (u : EnergyIntersection Q I) (w : SpaceTime d → ℝ), Represents Q (I := I) u w →
        Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
        F u = ∫ z in I ×ˢ D, f z * w z := by
  let E := EnergyIntersection Q I
  let W : E → SpaceTime d → ℝ := fun u => Classical.choose (exists_representative Q u)
  have hW (u : E) : Represents Q (I := I) u (W u) :=
    Classical.choose_spec (exists_representative Q u)
  let val : E → ℝ := fun u => ∫ z in I ×ˢ D, f z * W u z
  have heval (u : E) (w : SpaceTime d → ℝ) (hw : Represents Q (I := I) u w) :
      val u = ∫ z in I ×ˢ D, f z * w z := by
    apply integral_congr_ae
    have he := (representatives_ae_eq Q (hW u) hw).filter_mono (ae_mono
      (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
    filter_upwards [he] with z hz
    rw [hz]
  let L : E →ₗ[ℝ] ℝ :=
    { toFun := val
      map_add' := by
        intro u z
        rw [heval (u + z) _ (represents_add Q (hW u) (hW z))]
        simp only [mul_add]
        exact integral_add (hp u _ (hW u)).1 (hp z _ (hW z)).1
      map_smul' := by
        intro c u
        rw [heval (c • u) _ (represents_smul Q (hW u) c)]
        calc
          _ = ∫ z in I ×ˢ D, c * (f z * W u z) := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall (fun z => by ring)
          _ = c * val u := integral_const_mul c _ }
  have hL (u : E) : ‖L u‖ ≤ (2 * K) * ‖u‖ := by
    have hu : ‖u.val.1‖ ≤ ‖u‖ := norm_fst_le u.val
    have hh : ‖u.val.2‖ ≤ ‖u‖ := norm_snd_le u.val
    exact (hp u _ (hW u)).2.trans (by nlinarith)
  refine ⟨L.mkContinuous (2 * K) hL,
    L.mkContinuous_norm_le (by positivity) hL, ?_⟩
  intro u w hw
  exact ⟨(hp u w hw).1, heval u w hw⟩

end EnergyIntersection

/-- The time L² norm identity, independent of the chosen spatial inclusion. -/
theorem energyLp_integral_norm_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {I : Set ℝ} (v : Lp V 2 (volume.restrict I)) :
    ∫ t in I, ‖v t‖ ^ 2 = ‖v‖ ^ 2 := by
  simpa only [L2.inner_def, real_inner_self_eq_norm_sq] using
    (real_inner_self_eq_norm_sq v)

/-- The square-root form of the time L² norm identity. -/
theorem energyLp_energyNorm_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {I : Set ℝ} (v : Lp V 2 (volume.restrict I)) :
    ENNReal.ofReal (∫ t in I, ‖v t‖ ^ 2) ^ (1 / 2 : ℝ) = ‖v‖ₑ := by
  rw [energyLp_integral_norm_sq v, ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

namespace EnergyIntersection

/-- Bundle a proved linear energy pairing estimate. The construction uses the
original extended constant, its proved finiteness, and actual representatives. -/
theorem sourceFunctional_of_energyPairing {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) {I : Set ℝ}
    (D : Set (Space d)) (f : SpaceTime d → ℝ) (K : ℝ≥0∞) (hK : K ≠ ∞)
    (hp : ∀ (w : SpaceTime d → ℝ) (v : ℝ → V),
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm ∞ 2 I univ w < ∞ → MemLp v 2 (volume.restrict I) →
      (∀ᵐ t ∂volume.restrict I,
        (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x))) →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      ‖∫ z in I ×ˢ D, f z * w z‖ₑ ≤ K * (mixedLpNorm ∞ 2 I univ w +
        ENNReal.ofReal (∫ t in I, ‖v t‖ ^ 2) ^ (1 / 2 : ℝ))) :
    ∃ F : EnergyIntersection Q I →L[ℝ] ℝ, ‖F‖ ≤ 2 * K.toReal ∧
      ∀ (u : EnergyIntersection Q I) (w : SpaceTime d → ℝ), Represents Q u w →
        Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
        F u = ∫ z in I ×ˢ D, f z * w z := by
  apply sourceFunctional (d := d) (V := V) (I := I) Q D f K.toReal ENNReal.toReal_nonneg
  intro u w hw
  have hN := mixedNorm_eq (d := d) (V := V) (I := I) Q u hw
  have hNfin : mixedLpNorm ∞ 2 I univ w < ∞ := by
    rw [hN]
    exact eNorm_lt_top
  -- Share the function coercion in the membership and representation proofs.
  let v : Lp V 2 (volume.restrict I) := u.val.1
  let vp : ℝ → V := v
  have hv : MemLp vp 2 (volume.restrict I) := by
    simpa only [vp] using (Lp.memLp v)
  have hrep : ∀ᵐ t ∂volume.restrict I,
      (Q (vp t) : Space d → ℝ) =ᵐ[volume] (fun x => w (t, x)) := by
    simpa only [vp, v] using hw.2
  have hwm : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := hw.1
  have he := hp w vp
  have he1 := he hwm
  have he2 := he1 hNfin
  have he3 := he2 hv
  have he4 := he3 hrep
  obtain ⟨hi, hbound⟩ := he4
  simp only [vp] at hbound
  rw [hN, energyLp_energyNorm_eq v] at hbound
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hK
    (ENNReal.add_ne_top.mpr ⟨eNorm_ne_top, eNorm_ne_top⟩)) hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add eNorm_ne_top eNorm_ne_top,
    toReal_eNorm] at hreal
  exact ⟨hi, hreal⟩

end EnergyIntersection

/-- The full-space L² inclusion of the zero-exterior spatial energy space. -/
def parabolicEnergyInclusion (d : ℕ) (s : ℝ) (D : Set (Space d)) :
    HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
  (Hs.toL2CLM s).comp (HsZero d s D).subtypeL

/-- The full zero-exterior parabolic energy space, with maximum norm. -/
def ParabolicEnergy (d : ℕ) (s : ℝ) (D : Set (Space d)) (I : Set ℝ) :=
  EnergyIntersection (parabolicEnergyInclusion d s D) I

-- Cache the inherited instances at the concrete intersection type. This
-- avoids repeatedly expanding both spatial graph-space instances in duals.
instance instNormedAddCommGroupParabolicEnergy
    (d : ℕ) (s : ℝ) (D : Set (Space d)) (I : Set ℝ) :
    NormedAddCommGroup (ParabolicEnergy d s D I) :=
  inferInstanceAs (NormedAddCommGroup
    (EnergyIntersection (parabolicEnergyInclusion d s D) I))

instance instNormedSpaceParabolicEnergy
    (d : ℕ) (s : ℝ) (D : Set (Space d)) (I : Set ℝ) :
    NormedSpace ℝ (ParabolicEnergy d s D I) :=
  inferInstanceAs (NormedSpace ℝ
    (EnergyIntersection (parabolicEnergyInclusion d s D) I))

namespace ParabolicEnergy

/-- Spacetime representatives of the concrete zero-exterior energy space. -/
def Represents {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ) : Prop :=
  EnergyIntersection.Represents (parabolicEnergyInclusion d s D) u w

end ParabolicEnergy

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- The energy norm is controlled by the L² energy component and any a.e.
bound on its domain Hilbert trace. Zero exterior makes domain and full-space
Hilbert norms equal. -/
theorem parabolicEnergy_norm_le_of_trace_bound
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (hD : MeasurableSet D) (U : ParabolicEnergy d s D I)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hae : h =ᵐ[volume.restrict I]
      (fun t => HsZero.toL2Domain s D (U.val.1 t)))
    (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ᵐ t ∂volume.restrict I, ‖h t‖ ≤ M) :
    ‖U‖ ≤ max ‖U.val.1‖ M := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  have hbound : ∀ᵐ t ∂volume.restrict I, ‖U.val.2 t‖ ≤ M := by
    filter_upwards [U.property, hae, hb] with t ht hh hb
    rw [← ht]
    change ‖Hs.toL2 s (U.val.1 t : Hs d s)‖ ≤ M
    rw [HsZero.norm_toL2_eq_norm_toL2Domain s D hD, ← hh]
    exact hb
  have hn : ‖U.val.2‖ ≤ M := by
    have he := eLpNorm_le_of_ae_bound (p := ∞)
      (Lp.aestronglyMeasurable U.val.2) hbound
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at he
    have hr := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) he
    simpa only [Lp.norm_def, ENNReal.toReal_ofReal hM] using hr
  exact max_le_max le_rfl hn

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- The dual/spacetime pairing identity remains valid on every time subset.
This does not restrict or differentiate the energy path. -/
theorem parabolicEnergy_dualPair_eq_spacetime_restrict
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I S : Set ℝ}
    (hSI : S ⊆ I)
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (f : SpaceTime d → ℝ)
    (hG : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      G t v = ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x)
    (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ)
    (hw : ParabolicEnergy.Represents U w)
    (hi : Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D))) :
    (∫ t in S, G t (U.val.1 t)) = ∫ z in S ×ˢ D, f z * w z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hsource : (fun t => G t (U.val.1 t)) =ᵐ[volume.restrict I]
      (fun t => ∫ x in D, f (t, x) * w (t, x)) := by
    filter_upwards [hG, hw.2] with t hGt hwt
    rw [hGt (U.val.1 t)]
    have hsec : (HsZero.toL2Domain s D (U.val.1 t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => w (t, x)) :=
      (LpToLpRestrictCLM_coeFn ℝ D
        (parabolicEnergyInclusion d s D (U.val.1 t))).trans
          (hwt.filter_mono (ae_mono Measure.restrict_le_self))
    apply integral_congr_ae
    filter_upwards [hsec] with x hx
    rw [hx]
  have hiS : Integrable (fun z => f z * w z) (volume.restrict (S ×ˢ D)) :=
    (show IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume from hi).mono_set
      (Set.prod_mono hSI (Subset.refl D))
  have hp : Integrable (fun z => f z * w z)
      ((volume.restrict S).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hiS
  calc
    _ = ∫ t in S, ∫ x in D, f (t, x) * w (t, x) :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hSI hsource)
    _ = ∫ z, f z * w z ∂((volume.restrict S).prod (volume.restrict D)) :=
      (integral_prod _ hp).symm
    _ = _ := by rw [spacetime_restrict_eq_prod]

set_option maxHeartbeats 400000 in
-- The energy intersection uses overlapping L² and mixed-norm projections.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- Subtracted dual sources have the same localized absolutely integrable
pairing. All spatial energy tests are simultaneous in the source hypothesis. -/
theorem parabolicEnergy_dualPair_sub_eq_spacetime_restrict
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I S : Set ℝ}
    (hSI : S ⊆ I)
    (G H : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (f e : SpaceTime d → ℝ)
    (hG : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      G t v = ∫ x in D, f (t, x) * (HsZero.toL2Domain s D v) x)
    (hH : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      H t v = ∫ x in D, e (t, x) * (HsZero.toL2Domain s D v) x)
    (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ)
    (hw : ParabolicEnergy.Represents U w)
    (hf : Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)))
    (he : Integrable (fun z => e z * w z) (volume.restrict (I ×ˢ D))) :
    (∫ t in S, (G - H) t (U.val.1 t)) =
      ∫ z in S ×ˢ D, (f z - e z) * w z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hpair : (fun t => (G - H) t (U.val.1 t)) =ᵐ[volume.restrict I]
      (fun t => G t (U.val.1 t) - H t (U.val.1 t)) := by
    filter_upwards [Lp.coeFn_sub G H] with t ht
    simp only [ht, Pi.sub_apply, _root_.sub_apply]
  have hGi : IntegrableOn (fun t => G t (U.val.1 t)) S volume :=
    (show IntegrableOn (fun t => G t (U.val.1 t)) I volume from
      dualPair_integrable G U.val.1).mono_set hSI
  have hHi : IntegrableOn (fun t => H t (U.val.1 t)) S volume :=
    (show IntegrableOn (fun t => H t (U.val.1 t)) I volume from
      dualPair_integrable H U.val.1).mono_set hSI
  have hfi : IntegrableOn (fun z => f z * w z) (S ×ˢ D) volume :=
    (show IntegrableOn (fun z => f z * w z) (I ×ˢ D) volume from hf).mono_set
      (Set.prod_mono hSI (Subset.refl D))
  have hei : IntegrableOn (fun z => e z * w z) (S ×ˢ D) volume :=
    (show IntegrableOn (fun z => e z * w z) (I ×ˢ D) volume from he).mono_set
      (Set.prod_mono hSI (Subset.refl D))
  have hGeq := parabolicEnergy_dualPair_eq_spacetime_restrict hSI G f hG U w hw hf
  have hHeq := parabolicEnergy_dualPair_eq_spacetime_restrict hSI H e hH U w hw he
  have hspace : (∫ z in S ×ˢ D, (f z - e z) * w z) =
      (∫ z in S ×ˢ D, f z * w z) - (∫ z in S ×ˢ D, e z * w z) := by
    calc
      _ = ∫ z in S ×ˢ D, f z * w z - e z * w z :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => sub_mul _ _ _)
      _ = _ := integral_sub hfi hei
  calc
    _ = ∫ t in S, G t (U.val.1 t) - H t (U.val.1 t) :=
      integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hSI hpair)
    _ = (∫ t in S, G t (U.val.1 t)) - (∫ t in S, H t (U.val.1 t)) :=
      integral_sub hGi hHi
    _ = (∫ z in S ×ˢ D, f z * w z) - (∫ z in S ×ˢ D, e z * w z) :=
      congrArg₂ (· - ·) hGeq hHeq
    _ = _ := hspace.symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
