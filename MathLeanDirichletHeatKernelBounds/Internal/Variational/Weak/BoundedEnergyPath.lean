/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy

/-! Construct the energy intersection from an actual L² energy path and a
proved essential bound on its Hilbert image. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A bounded Hilbert image supplies the actual compatible L∞ component and
an explicit bound on the resulting intersection norm. -/
theorem EnergyIntersection.exists_of_ae_bound
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (Q : V →L[ℝ] H) (I : Set ℝ) (v : Lp V 2 (volume.restrict I))
    (M : ℝ) (hM : 0 ≤ M) (hb : ∀ᵐ t ∂volume.restrict I, ‖Q (v t)‖ ≤ M) :
    ∃ U : EnergyIntersection Q I, U.val.1 = v ∧ ‖U‖ ≤ max ‖v‖ M := by
  have hm : AEStronglyMeasurable (fun t => Q (v t)) (volume.restrict I) :=
    Q.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable v)
  have hmem : MemLp (fun t => Q (v t)) ∞ (volume.restrict I) :=
    memLp_top_of_bound hm M hb
  let h : Lp H ∞ (volume.restrict I) := hmem.toLp (fun t => Q (v t))
  have hcompat : ∀ᵐ t ∂volume.restrict I, Q (v t) = h t := hmem.coeFn_toLp.symm
  have hn : ‖h‖ ≤ M := by
    have he := eLpNorm_le_of_ae_bound (p := ∞) hm hb
    simp only [ENNReal.toReal_top, inv_zero, ENNReal.rpow_zero, one_mul] at he
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    simpa only [h, Lp.norm_toLp, ENNReal.toReal_ofReal hM] using hr
  refine ⟨⟨(v, h), hcompat⟩, rfl, ?_⟩
  change max ‖v‖ ‖h‖ ≤ max ‖v‖ M
  exact max_le_max le_rfl hn

/-- For zero-exterior spatial paths, a bound on the interior L² norm produces
the full parabolic energy intersection with exactly the supplied first path. -/
theorem parabolicEnergy_exists_of_ae_domain_bound
    {d : ℕ} (s : ℝ) (D : Set (Space d)) (hD : MeasurableSet D) (I : Set ℝ) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (P : Lp (HsZero d s D) 2 (volume.restrict I))
      (M : ℝ) (_hM : 0 ≤ M)
      (_hb : ∀ᵐ t ∂volume.restrict I, ‖HsZero.toL2Domain s D (P t)‖ ≤ M),
      ∃ U : ParabolicEnergy d s D I, U.val.1 = P ∧ ‖U‖ ≤ max ‖P‖ M := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro P M hM hb
  apply EnergyIntersection.exists_of_ae_bound (parabolicEnergyInclusion d s D) I P M hM
  filter_upwards [hb] with t ht
  change ‖Hs.toL2 s (P t : Hs d s)‖ ≤ M
  rwa [HsZero.norm_toL2_eq_norm_toL2Domain s D hD]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
