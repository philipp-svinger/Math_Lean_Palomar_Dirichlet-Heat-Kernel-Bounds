/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TruncationPaths
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChain

/-! Continuous normal contractions on the full parabolic energy intersection.

The temporal energy component uses the actual zero-exterior spatial
contraction. The essentially bounded pivot component uses scalar Lp
composition in space and then in time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
variable {F : ℝ → ℝ}

namespace ParabolicEnergy

/-- The actual L²-time composition in the full zero-exterior energy space. -/
def compEnergyPath (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : Lp (HsZero d s D) 2 (volume.restrict I)) :
    Lp (HsZero d s D) 2 (volume.restrict I) :=
  normDecreasingCompositionLp
    (fun v : HsZero d s D => HsZero.comp_lipschitz s D v hF h0)
    (hsZero_comp_lipschitz_continuous s D hF h0)
    (hsZero_comp_lipschitz_norm_le s D hF h0) u

private theorem compEnergyPath_ae (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : Lp (HsZero d s D) 2 (volume.restrict I)) :
    compEnergyPath hF h0 u =ᵐ[volume.restrict I]
      fun t => HsZero.comp_lipschitz s D (u t) hF h0 := by
  change normDecreasingCompositionLp
      (fun v : HsZero d s D => HsZero.comp_lipschitz s D v hF h0)
      (hsZero_comp_lipschitz_continuous s D hF h0)
      (hsZero_comp_lipschitz_norm_le s D hF h0) u =ᵐ[volume.restrict I] _
  exact normDecreasingCompositionLp_ae _ _ _ _

/-- Scalar normal contraction on the full-space L² pivot. -/
def scalarLpComp (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    Lp ℝ 2 (volume : Measure (Space d)) → Lp ℝ 2 (volume : Measure (Space d)) :=
  hF.compLp h0

theorem scalarLpComp_lipschitz (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    LipschitzWith 1 (scalarLpComp (d := d) hF h0) := by
  change LipschitzWith 1
    (hF.compLp h0 : Lp ℝ 2 (volume : Measure (Space d)) →
      Lp ℝ 2 (volume : Measure (Space d)))
  exact hF.lipschitzWith_compLp h0

theorem scalarLpComp_zero (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    scalarLpComp (d := d) hF h0 0 = 0 := by
  change hF.compLp h0 0 = 0
  exact hF.compLp_zero h0

/-- Normal contraction of the essentially bounded full-space pivot path. -/
def compPivotPath (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I)) :
    Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I) :=
  (scalarLpComp_lipschitz (d := d) hF h0).compLp (scalarLpComp_zero (d := d) hF h0) u

private theorem compPivotPath_ae (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I)) :
    compPivotPath hF h0 u =ᵐ[volume.restrict I]
      fun t => scalarLpComp (d := d) hF h0 (u t) := by
  change (scalarLpComp_lipschitz (d := d) hF h0).compLp
      (scalarLpComp_zero (d := d) hF h0) u =ᵐ[volume.restrict I] _
  exact (scalarLpComp_lipschitz (d := d) hF h0).coeFn_compLp
    (scalarLpComp_zero (d := d) hF h0) u

private theorem compPivotPath_lipschitz (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    LipschitzWith 1
      (compPivotPath hF h0 :
        Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I) →
        Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I)) := by
  change LipschitzWith 1
    ((scalarLpComp_lipschitz (d := d) hF h0).compLp (scalarLpComp_zero (d := d) hF h0))
  exact (scalarLpComp_lipschitz (d := d) hF h0).lipschitzWith_compLp
    (scalarLpComp_zero (d := d) hF h0)

private theorem compPivotPath_norm_le (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I)) :
    ‖compPivotPath hF h0 u‖ ≤ ‖u‖ := by
  change ‖(scalarLpComp_lipschitz (d := d) hF h0).compLp
      (scalarLpComp_zero (d := d) hF h0) u‖ ≤ ‖u‖
  simpa only [NNReal.coe_one, one_mul] using
    (scalarLpComp_lipschitz (d := d) hF h0).norm_compLp_le
      (scalarLpComp_zero (d := d) hF h0) u

/-- Spatial zero-exterior contraction commutes with the genuine full-space
L2 inclusion. This is the compatibility needed by the parabolic
intersection. -/
theorem comp_lipschitz_spatial_pivot_compatibility
    (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (u : HsZero d s D) :
    parabolicEnergyInclusion d s D (HsZero.comp_lipschitz s D u hF h0) =
      hF.compLp h0 (parabolicEnergyInclusion d s D u) := by
  apply Lp.ext
  filter_upwards [HsZero.comp_lipschitz_ae s D u hF h0,
    hF.coeFn_compLp h0 (parabolicEnergyInclusion d s D u)] with x hx hcomp
  exact hx.trans hcomp.symm

/-- The two actual component maps, before imposing compatibility. -/
def compData (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : Lp (HsZero d s D) 2 (volume.restrict I) ×
      Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I)) :=
    (compEnergyPath hF h0 u.1, compPivotPath hF h0 u.2)

/-- The transformed components represent the same pivot path almost everywhere. -/
theorem compData_compatible (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : ParabolicEnergy d s D I) :
    ∀ᵐ t ∂volume.restrict I,
      parabolicEnergyInclusion d s D ((compData hF h0 u.val).1 t) =
        (compData hF h0 u.val).2 t := by
  change ∀ᵐ t ∂volume.restrict I,
    parabolicEnergyInclusion d s D (compEnergyPath hF h0 u.val.1 t) =
      compPivotPath hF h0 u.val.2 t
  filter_upwards [compEnergyPath_ae hF h0 u.val.1,
    compPivotPath_ae hF h0 u.val.2, u.property] with t henergy hpivot hcompat
  calc
    parabolicEnergyInclusion d s D (compEnergyPath hF h0 u.val.1 t) =
        parabolicEnergyInclusion d s D
          (HsZero.comp_lipschitz s D (u.val.1 t) hF h0) :=
      congrArg (parabolicEnergyInclusion d s D) henergy
    _ = hF.compLp h0 (parabolicEnergyInclusion d s D (u.val.1 t)) :=
      comp_lipschitz_spatial_pivot_compatibility hF h0 (u.val.1 t)
    _ = hF.compLp h0 (u.val.2 t) := congrArg (hF.compLp h0) hcompat
    _ = compPivotPath hF h0 u.val.2 t := hpivot.symm

/-- Apply a scalar normal contraction to both compatible components of a
parabolic energy path. The first factor is the actual temporal L2(HsZero)
composition; the second is scalar Lp composition in the full-space pivot,
including the temporal Linfty class. -/
def comp_lipschitz (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : ParabolicEnergy d s D I) : ParabolicEnergy d s D I := by
  exact ⟨compData hF h0 u.val, compData_compatible hF h0 u⟩

/-- The temporal L2(HsZero) component is represented by the actual spatial
zero-exterior contraction at almost every time. -/
theorem comp_lipschitz_fst_ae (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : ParabolicEnergy d s D I) :
    (comp_lipschitz hF h0 u).val.1 =ᵐ[volume.restrict I]
      fun t => HsZero.comp_lipschitz s D (u.val.1 t) hF h0 := by
  change compEnergyPath hF h0 u.val.1 =ᵐ[volume.restrict I] _
  exact compEnergyPath_ae hF h0 u.val.1

/-- The Linfty pivot component is the actual scalar Lp composition of the
original full-space L2 sections, almost everywhere in time. -/
theorem comp_lipschitz_snd_ae (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : ParabolicEnergy d s D I) :
    (comp_lipschitz hF h0 u).val.2 =ᵐ[volume.restrict I]
      fun t => hF.compLp h0 (u.val.2 t) := by
  change compPivotPath hF h0 u.val.2 =ᵐ[volume.restrict I] _
  exact compPivotPath_ae hF h0 u.val.2

/-- Normal contractions do not increase the full maximum norm on the energy
intersection. This is a bound on values, not a Lipschitz estimate on
differences in HsZero. -/
theorem comp_lipschitz_norm_le (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : ParabolicEnergy d s D I) :
    ‖comp_lipschitz hF h0 u‖ ≤ ‖u‖ := by
  have henergy : ‖compEnergyPath hF h0 u.val.1‖ ≤ ‖u.val.1‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [compEnergyPath_ae hF h0 u.val.1] with t ht
    exact (congrArg (fun v : HsZero d s D => ‖v‖) ht).trans_le
      (hsZero_comp_lipschitz_norm_le s D hF h0 (u.val.1 t))
  have hpivot : ‖compPivotPath hF h0 u.val.2‖ ≤ ‖u.val.2‖ :=
    compPivotPath_norm_le hF h0 u.val.2
  exact max_le_max henergy hpivot

/-- Strong continuity of scalar normal contraction on the full parabolic
intersection norm. No finite-time-measure or dimension/exponent threshold is
needed. -/
theorem comp_lipschitz_continuous (hF : LipschitzWith 1 F) (h0 : F 0 = 0) :
    Continuous (fun u : ParabolicEnergy d s D I => comp_lipschitz hF h0 u) := by
  apply Continuous.subtype_mk
  change Continuous (fun u : ParabolicEnergy d s D I => compData hF h0 u.val)
  have henergy : Continuous (compEnergyPath hF h0 :
      Lp (HsZero d s D) 2 (volume.restrict I) →
        Lp (HsZero d s D) 2 (volume.restrict I)) := by
    change Continuous (normDecreasingCompositionLp
      (fun v : HsZero d s D => HsZero.comp_lipschitz s D v hF h0)
      (hsZero_comp_lipschitz_continuous s D hF h0)
      (hsZero_comp_lipschitz_norm_le s D hF h0))
    exact normDecreasingCompositionLp_continuous _ _ _
  have hpivot : Continuous (compPivotPath hF h0 :
      Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I) →
        Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I)) :=
    (compPivotPath_lipschitz hF h0).continuous
  have hdata : Continuous (compData hF h0 :
      (Lp (HsZero d s D) 2 (volume.restrict I) ×
        Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I)) →
      (Lp (HsZero d s D) 2 (volume.restrict I) ×
        Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I))) := by
    change Continuous (fun u : Lp (HsZero d s D) 2 (volume.restrict I) ×
        Lp (Lp ℝ 2 (volume : Measure (Space d))) ∞ (volume.restrict I) =>
      (compEnergyPath hF h0 u.1, compPivotPath hF h0 u.2))
    exact (henergy.comp continuous_fst).prodMk (hpivot.comp continuous_snd)
  exact hdata.comp continuous_subtypeVal

/-- A jointly measurable representative transports through the same scalar
contraction, using the full-space pivot representative from
ParabolicEnergy.Represents. -/
theorem comp_lipschitz_represents (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (u : ParabolicEnergy d s D I) {w : SpaceTime d → ℝ}
    (hw : Represents u w) :
    Represents (comp_lipschitz hF h0 u) (fun z => F (w z)) := by
  change AEStronglyMeasurable (fun z => F (w z))
      (volume.restrict (I ×ˢ univ)) ∧
    ∀ᵐ t ∂volume.restrict I,
      (parabolicEnergyInclusion d s D ((comp_lipschitz hF h0 u).val.1 t) :
        Space d → ℝ) =ᵐ[volume] fun x => F (w (t, x))
  refine ⟨hF.continuous.comp_aestronglyMeasurable hw.1, ?_⟩
  filter_upwards [hw.2, comp_lipschitz_fst_ae hF h0 u] with t hrep henergy
  rw [henergy]
  have hspatial := HsZero.comp_lipschitz_ae s D (u.val.1 t) hF h0
  have hrep' : (fun x => F ((parabolicEnergyInclusion d s D (u.val.1 t) :
      Space d → ℝ) x)) =ᵐ[volume] fun x => F (w (t, x)) :=
    hrep.mono (fun x hx => congrArg F hx)
  exact hspatial.trans hrep'

end ParabolicEnergy

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
