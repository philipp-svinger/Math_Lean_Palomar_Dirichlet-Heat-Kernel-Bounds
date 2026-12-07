/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Bounded measurable scalar multiplication in the compatible parabolic energy space.
This is an energy-class operation only; it imposes no time derivative or equation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A globally measurable contraction weight belongs to L∞ on any time set. -/
theorem boundedTimeWeight_memLp {I : Set ℝ} (θ : ℝ → ℝ)
    (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1) :
    MemLp θ ∞ (volume.restrict I) :=
  memLp_top_of_bound hθ.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs] using hθb t)

/-- The literal L² energy component of bounded measurable time multiplication. -/
def energyIntersectionTimeScalarFst {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (u : EnergyIntersection Q I)
    (θ : ℝ → ℝ) (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1) :
    Lp V 2 (volume.restrict I) :=
  let hθLp := boundedTimeWeight_memLp θ hθ hθb
  let hmul : MemLp (fun t => θ t • u.val.1 t) 2 (volume.restrict I) :=
    hθLp.smul (Lp.memLp u.val.1)
  hmul.toLp (fun t => θ t • u.val.1 t)

/-- The constructed L² component equals the pointwise product almost everywhere. -/
theorem energyIntersectionTimeScalarFst_ae {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (u : EnergyIntersection Q I)
    (θ : ℝ → ℝ) (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1) :
    energyIntersectionTimeScalarFst u θ hθ hθb =ᵐ[volume.restrict I]
      (fun t => θ t • u.val.1 t) := by
  change ((boundedTimeWeight_memLp θ hθ hθb).smul (Lp.memLp u.val.1)).toLp
      (fun t => θ t • u.val.1 t) =ᵐ[volume.restrict I] _
  exact MemLp.coeFn_toLp _

/-- The literal L∞ pivot component of bounded measurable time multiplication. -/
def energyIntersectionTimeScalarSnd {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (u : EnergyIntersection Q I)
    (θ : ℝ → ℝ) (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1) :
    Lp H ∞ (volume.restrict I) :=
  let hθLp := boundedTimeWeight_memLp θ hθ hθb
  let hmul : MemLp (fun t => θ t • u.val.2 t) ∞ (volume.restrict I) :=
    hθLp.smul (Lp.memLp u.val.2)
  hmul.toLp (fun t => θ t • u.val.2 t)

/-- The constructed L∞ component equals the pointwise product almost everywhere. -/
theorem energyIntersectionTimeScalarSnd_ae {V H : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {Q : V →L[ℝ] H} {I : Set ℝ} (u : EnergyIntersection Q I)
    (θ : ℝ → ℝ) (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1) :
    energyIntersectionTimeScalarSnd u θ hθ hθb =ᵐ[volume.restrict I]
      (fun t => θ t • u.val.2 t) := by
  change ((boundedTimeWeight_memLp θ hθ hθb).smul (Lp.memLp u.val.2)).toLp
      (fun t => θ t • u.val.2 t) =ᵐ[volume.restrict I] _
  exact MemLp.coeFn_toLp _

namespace EnergyIntersection

/-- Multiply both actual Lp representatives by a bounded measurable real time
weight. The bound is pointwise on all time, as it is for the smooth cutoffs
used in localization. -/
def timeScalar {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (θ : ℝ → ℝ) (hθ : Measurable θ)
    (hθb : ∀ t, |θ t| ≤ 1) : EnergyIntersection Q I := by
  refine ⟨(energyIntersectionTimeScalarFst u θ hθ hθb,
    energyIntersectionTimeScalarSnd u θ hθ hθb), ?_⟩
  change ∀ᵐ t ∂volume.restrict I,
    Q (energyIntersectionTimeScalarFst u θ hθ hθb t) =
      energyIntersectionTimeScalarSnd u θ hθ hθb t
  filter_upwards [energyIntersectionTimeScalarFst_ae u θ hθ hθb,
    energyIntersectionTimeScalarSnd_ae u θ hθ hθb, u.property] with t hv hh hu
  calc
    Q (energyIntersectionTimeScalarFst u θ hθ hθb t) =
        θ t • Q (u.val.1 t) := by rw [hv, map_smul]
    _ = θ t • u.val.2 t := congrArg (θ t • ·) hu
    _ = energyIntersectionTimeScalarSnd u θ hθ hθb t := hh.symm

/-- The first component is represented by pointwise time multiplication. -/
theorem timeScalar_fst_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (θ : ℝ → ℝ) (hθ : Measurable θ)
    (hθb : ∀ t, |θ t| ≤ 1) :
    (timeScalar u θ hθ hθb).val.1 =ᵐ[volume.restrict I]
      (fun t => θ t • u.val.1 t) := by
  change energyIntersectionTimeScalarFst u θ hθ hθb =ᵐ[volume.restrict I] _
  exact energyIntersectionTimeScalarFst_ae u θ hθ hθb

/-- The second component is represented by pointwise time multiplication. -/
theorem timeScalar_snd_ae {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (θ : ℝ → ℝ) (hθ : Measurable θ)
    (hθb : ∀ t, |θ t| ≤ 1) :
    (timeScalar u θ hθ hθb).val.2 =ᵐ[volume.restrict I]
      (fun t => θ t • u.val.2 t) := by
  change energyIntersectionTimeScalarSnd u θ hθ hθb =ᵐ[volume.restrict I] _
  exact energyIntersectionTimeScalarSnd_ae u θ hθ hθb

/-- The energy component norm does not increase under bounded time
multiplication. -/
theorem timeScalar_fst_norm_le {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (θ : ℝ → ℝ) (hθ : Measurable θ)
    (hθb : ∀ t, |θ t| ≤ 1) :
    ‖(timeScalar u θ hθ hθb).val.1‖ ≤ ‖u.val.1‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [timeScalar_fst_ae u θ hθ hθb] with t ht
  rw [ht]
  calc
    ‖θ t • u.val.1 t‖ = ‖θ t‖ * ‖u.val.1 t‖ := norm_smul _ _
    _ ≤ 1 * ‖u.val.1 t‖ := by
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using hθb t) (norm_nonneg _)
    _ = ‖u.val.1 t‖ := one_mul _

/-- The pivot Lp norm does not increase under bounded time multiplication. -/
theorem timeScalar_snd_norm_le {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (θ : ℝ → ℝ) (hθ : Measurable θ)
    (hθb : ∀ t, |θ t| ≤ 1) :
    ‖(timeScalar u θ hθ hθb).val.2‖ ≤ ‖u.val.2‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [timeScalar_snd_ae u θ hθ hθb] with t ht
  rw [ht]
  calc
    ‖θ t • u.val.2 t‖ = ‖θ t‖ * ‖u.val.2 t‖ := norm_smul _ _
    _ ≤ 1 * ‖u.val.2 t‖ := by
      exact mul_le_mul_of_nonneg_right
        (by simpa only [Real.norm_eq_abs] using hθb t) (norm_nonneg _)
    _ = ‖u.val.2 t‖ := one_mul _

/-- The maximum energy-intersection norm does not increase. -/
theorem norm_timeScalar_le {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H] {Q : V →L[ℝ] H} {I : Set ℝ}
    (u : EnergyIntersection Q I) (θ : ℝ → ℝ) (hθ : Measurable θ)
    (hθb : ∀ t, |θ t| ≤ 1) :
    ‖timeScalar u θ hθ hθb‖ ≤ ‖u‖ :=
  max_le_max (timeScalar_fst_norm_le u θ hθ hθb)
    (timeScalar_snd_norm_le u θ hθ hθb)

/-- Pointwise bounded measurable time multiplication preserves the actual
spacetime representative for any spatial inclusion. -/
theorem represents_timeScalar {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) {I : Set ℝ}
    (u : EnergyIntersection Q I) (w : SpaceTime d → ℝ)
    (hw : Represents Q u w) (θ : ℝ → ℝ)
    (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1) :
    Represents Q (timeScalar u θ hθ hθb) (fun z => θ z.1 * w z) := by
  refine ⟨(hθ.comp measurable_fst).aestronglyMeasurable.mul hw.1, ?_⟩
  filter_upwards [hw.2, timeScalar_fst_ae u θ hθ hθb] with t hwt hv
  change (Q ((timeScalar u θ hθ hθb).val.1 t) : Space d → ℝ) =ᵐ[volume]
    (fun x => θ t * w (t, x))
  rw [hv, map_smul]
  exact (Lp.coeFn_smul (θ t) (Q (u.val.1 t))).trans
    (hwt.mono fun x hx => congrArg (θ t * ·) hx)

/-- The mixed L∞L² norm of an actual representative is contracted under
bounded measurable time multiplication, for any spatial inclusion. -/
theorem timeScalar_mixedLpNorm_le {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) {I : Set ℝ}
    (u : EnergyIntersection Q I) (w : SpaceTime d → ℝ)
    (hw : Represents Q u w) (θ : ℝ → ℝ)
    (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1) :
    mixedLpNorm ∞ 2 I univ (fun z => θ z.1 * w z) ≤
      mixedLpNorm ∞ 2 I univ w := by
  have hweighted := represents_timeScalar Q u w hw θ hθ hθb
  calc
    _ = ‖(timeScalar u θ hθ hθb).val.2‖ₑ :=
      mixedNorm_eq Q (timeScalar u θ hθ hθb) hweighted
    _ ≤ ‖u.val.2‖ₑ := by
      exact ENNReal.coe_le_coe.mpr
        (NNReal.coe_le_coe.mpr (timeScalar_snd_norm_le u θ hθ hθb))
    _ = _ := (mixedNorm_eq Q u hw).symm

end EnergyIntersection

/-- A represented concrete energy path is represented after multiplication
by the same actual spacetime time weight. -/
theorem parabolicEnergy_represents_timeScalar {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
    ParabolicEnergy.Represents U w → ∀ (θ : ℝ → ℝ)
      (hθ : Measurable θ) (hθb : ∀ t, |θ t| ≤ 1),
    ParabolicEnergy.Represents (EnergyIntersection.timeScalar U θ hθ hθb)
      (fun z => θ z.1 * w z) := by
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let exactInnerProductSpace : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw θ hθ hθb
  exact EnergyIntersection.represents_timeScalar
    (parabolicEnergyInclusion d s D) U w hw θ hθ hθb

/-- The actual mixed L∞L² norm of a spacetime representative is contracted. -/
theorem parabolicEnergy_timeScalar_mixedLpNorm_le {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
    ParabolicEnergy.Represents U w → ∀ (θ : ℝ → ℝ)
      (_hθ : Measurable θ) (_hθb : ∀ t, |θ t| ≤ 1),
    mixedLpNorm ∞ 2 I univ (fun z => θ z.1 * w z) ≤
      mixedLpNorm ∞ 2 I univ w := by
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let exactInnerProductSpace : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw θ hθ hθb
  exact EnergyIntersection.timeScalar_mixedLpNorm_le
    (parabolicEnergyInclusion d s D) U w hw θ hθ hθb

/-- Pointwise fractional energy scales quadratically under a real time weight. -/
theorem fractionalEnergy_timeWeight (d : ℕ) (s : ℝ) (D V : Set (Space d))
    (θ : ℝ → ℝ) (w : SpaceTime d → ℝ) (t : ℝ) :
    fractionalEnergy s D V (fun x => θ t * w (t, x)) =
      ENNReal.ofReal ((θ t) ^ 2) * fractionalEnergy s D V (fun x => w (t, x)) :=
  fractionalEnergy_smul s (θ t) D V (fun x => w (t, x))

/-- The integrated full interaction energy has the exact ENNReal time-weight
factor. No finiteness is discarded in this identity. -/
theorem fractionalEnergy_timeWeight_lintegral {d : ℕ} (s : ℝ) (I : Set ℝ)
    (θ : ℝ → ℝ) (w : SpaceTime d → ℝ) :
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => θ t * w (t, x))) =
      ∫⁻ t in I, ENNReal.ofReal ((θ t) ^ 2) *
        fractionalEnergy s univ univ (fun x => w (t, x)) := by
  apply lintegral_congr_ae
  filter_upwards [] with t
  exact fractionalEnergy_timeWeight d s univ univ θ w t

/-- Every physical representative of a concrete parabolic energy path has
finite integrated full fractional energy. -/
theorem parabolicEnergy_fractionalEnergy_lintegral_lt_top {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
    ParabolicEnergy.Represents U w →
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ := by
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let exactInnerProductSpace : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw
  let v : Lp (HsZero d s D) 2 (volume.restrict I) := U.val.1
  let vp : ℝ → HsZero d s D := v
  have hv : MemLp vp 2 (volume.restrict I) := Lp.memLp v
  have hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (vp t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => w (t, x)) := hw.2
  have henergy := energyPath_integratedEnergy_le vp hv w hrep
  exact lt_of_le_of_lt henergy ENNReal.ofReal_lt_top

/-- The represented weighted path has finite full energy, and its energy is
the exact ENNReal integral of θ² times the original sectional energy. -/
theorem parabolicEnergy_timeScalar_fullEnergy_law {d : ℕ} {s : ℝ}
    {D : Set (Space d)} {I : Set ℝ} :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
    ParabolicEnergy.Represents U w → ∀ (θ : ℝ → ℝ)
      (_hθ : Measurable θ) (_hθb : ∀ t, |θ t| ≤ 1),
    (∫⁻ t in I, fractionalEnergy s univ univ
      (fun x => θ t * w (t, x))) =
        ∫⁻ t in I, ENNReal.ofReal ((θ t) ^ 2) *
          fractionalEnergy s univ univ (fun x => w (t, x)) ∧
      (∫⁻ t in I, fractionalEnergy s univ univ
        (fun x => θ t * w (t, x))) < ∞ := by
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let exactInnerProductSpace : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro U w hw θ hθ hθb
  have hweighted : ParabolicEnergy.Represents
      (EnergyIntersection.timeScalar U θ hθ hθb) (fun z => θ z.1 * w z) :=
    EnergyIntersection.represents_timeScalar
      (parabolicEnergyInclusion d s D) U w hw θ hθ hθb
  exact ⟨fractionalEnergy_timeWeight_lintegral s I θ w,
    parabolicEnergy_fractionalEnergy_lintegral_lt_top
      (EnergyIntersection.timeScalar U θ hθ hθb) (fun z => θ z.1 * w z) hweighted⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
