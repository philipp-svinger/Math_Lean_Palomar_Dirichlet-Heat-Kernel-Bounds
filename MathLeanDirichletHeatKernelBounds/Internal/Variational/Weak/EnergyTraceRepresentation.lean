/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy

/-! A continuous compatible domain trace supplies the bounded energy component. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An arbitrary energy path with a continuous compatible domain trace has a
represented parabolic-energy lift. No time derivative or spatial boundedness
assumption is needed; zero exterior identifies the two spatial L² norms. -/
theorem ParabolicEnergy.exists_represented_of_continuous_trace
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} (hab : a < b)
    (hD : MeasurableSet D)
    (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((u : ℝ → HsZero d s D) t))) :
    ∃ (U : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      U.val.1 = u ∧ ParabolicEnergy.Represents U φ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let Q : HsZero d s D →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)) :=
    parabolicEnergyInclusion d s D
  have hmaxdata : ∃ c ∈ Icc a b, ∀ t ∈ Icc a b, ‖h t‖ ≤ ‖h c‖ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc.norm
  obtain ⟨c, _, hmax⟩ := hmaxdata
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖Q ((u : ℝ → HsZero d s D) t)‖ ≤ ‖h c‖ := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht hIt
    have heq : ‖Q ((u : ℝ → HsZero d s D) t)‖ = ‖h t‖ :=
      (HsZero.norm_toL2_eq_norm_toL2Domain s D hD _).trans
        (congrArg norm ht.symm)
    exact heq.le.trans (hmax t (Ioo_subset_Icc_self hIt))
  have hmeas := Q.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
  have hmem : MemLp (fun t => Q ((u : ℝ → HsZero d s D) t)) ∞ (volume.restrict (Ioo a b)) :=
    memLp_top_of_bound hmeas ‖h c‖ hbound
  let U : EnergyIntersection Q (Ioo a b) :=
    ⟨(u, hmem.toLp (fun t => Q ((u : ℝ → HsZero d s D) t))), hmem.coeFn_toLp.symm⟩
  have hrep : ∃ φ : SpaceTime d → ℝ, EnergyIntersection.Represents Q U φ :=
    EnergyIntersection.exists_representative (V := HsZero d s D) (d := d) Q U
  exact ⟨U, Classical.choose hrep, rfl, Classical.choose_spec hrep⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
