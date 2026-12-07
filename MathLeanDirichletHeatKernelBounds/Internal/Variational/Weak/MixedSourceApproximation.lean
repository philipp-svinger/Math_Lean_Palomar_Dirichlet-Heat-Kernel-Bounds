/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceLocalAbsorption

/-! Strict mixed-source approximation and localized energy-dual absorption.
These estimates require no time derivative of the represented energy path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

set_option maxHeartbeats 10000 in
-- Limit the elaboration budget for this local mixed-source adapter.
set_option backward.isDefEq.respectTransparency false in
/-- The scalar pairing of a difference of spatial dual paths with an energy path. -/
def ParabolicEnergy.dualPairDifference {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (G H : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (U : ParabolicEnergy d s D I) : ℝ → ℝ :=
  fun t => (G - H) t (U.val.1 t)

set_option maxHeartbeats 50000 in
-- Limit the elaboration budget for this local mixed-source adapter.
set_option maxSynthPendingDepth 5 in
set_option backward.isDefEq.respectTransparency false in
/-- The localized absorption estimate applies to the actual L² spatial duals
of bounded approximations. The only assumptions on these duals are their
simultaneous spatial pairing identities. The path may have no dual time
derivative, and the same remainder works on every measurable time subset. -/
theorem mixedSource_local_dualPair_absorption {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ)) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (R : ℝ) (hR : 0 < R) (t₀ : ℝ) (x₀ : Space d)
    (D : Set (Space d)) (hDB : D ⊆ Metric.ball x₀ R)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀) D f < ∞)
    (ε : ℝ) (hε : 0 < ε) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    ∃ e : ℕ × ℕ → ℝ, (∀ k, 0 ≤ e k) ∧
      Tendsto e (atTop ×ˢ atTop) (𝓝 0) ∧
      ∀ (G : ℕ → Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)),
        (∀ n, ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
          G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
            (HsZero.toL2Domain s D v) x) →
        ∀ (n m : ℕ) (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents U w →
          ∀ (S : Set ℝ) (hS : MeasurableSet S), S ⊆ I →
            Integrable (ParabolicEnergy.dualPairDifference (G n) (G m) U) (volume.restrict S) ∧
            |∫ t in S, ParabolicEnergy.dualPairDifference (G n) (G m) U t| ≤
              ε * ‖(ParabolicEnergy.timeIndicator U S hS : ParabolicEnergy d s D I)‖ ^ 2 +
                e (n, m) := by
  intro I
  let hlocal := mixedSource_energyFunctional_local_cauchy_absorption (d := d) (s := s)
    hs hd q r hq hr hgap R hR t₀ x₀ D hDB f hf hN ε hε
  let e : ℕ × ℕ → ℝ := Classical.choose hlocal
  have he := Classical.choose_spec hlocal
  have hb := he.2.2
  have hz : boundedSourceApprox (hf.mk f) 0 = 0 := by
    funext z
    by_cases h : (hf.mk f) z = 0
    · simp [boundedSourceApprox, h]
    · have hn : ¬ ‖(hf.mk f) z‖ ≤ (0 : ℝ) := not_le_of_gt (norm_pos_iff.mpr h)
      simp [boundedSourceApprox]
  refine ⟨e, he.1, he.2.1, ?_⟩
  intro G hG n m U w hw S hS hSI
  refine ⟨(show IntegrableOn (fun t => (G n - G m) t (U.val.1 t)) I volume from
    dualPair_integrable (G n - G m) U.val.1).mono_set hSI, ?_⟩
  have hi (j : ℕ) : Integrable (fun z => boundedSourceApprox (hf.mk f) j z * w z)
      (volume.restrict (I ×ˢ D)) := by
    have hp := (hb j 0 U w hw).1
    simpa only [hz, Pi.zero_apply, sub_zero] using hp
  have heq := parabolicEnergy_dualPair_sub_eq_spacetime_restrict hSI (G n) (G m)
    (boundedSourceApprox (hf.mk f) n) (boundedSourceApprox (hf.mk f) m)
    (hG n) (hG m) U w hw (hi n) (hi m)
  exact (congrArg abs heq).le.trans (((hb n m U w hw).2 S hS hSI).2)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
