/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineWeakKatoSubsolution
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.SmoothSubsolutionHsExtension
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Transfer the actual global smooth-test half-line Kato inequality to every
nonnegative `HsZero` representative on a bounded measurable test set. The
compact replacement is built inside the proof and used only by AE invariance. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ContDiff ENNReal NNReal Topology

/-- A continuous nonnegative weakly harmonic half-line function is a weak
subsolution against every nonnegative zero-exterior `Hˢ` test on a bounded
measurable set. The original function retains only its local-energy and
weighted-tail hypotheses. -/
theorem nonnegative_halfline_weak_harmonic_compact_hs_subsolution
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space 1 → ℝ) (hucont : Continuous u)
    (hunonneg : ∀ x, 0 ≤ u x)
    (huzero : ∀ x, x 0 ≤ 0 → u x = 0)
    (huLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space 1) R) (ball (0 : Space 1) R) u)
    (hutail : weightedTailNorm s u < ⊤)
    (hharmonic : ∀ (a : Space 1) (r : ℝ), 0 < r →
      (∀ x ∈ ball a r, 0 < x 0) → ∀ p : HsZero 1 s (ball a r),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) = 0) :
    ∀ (D : Set (Space 1)), Bornology.IsBounded D → MeasurableSet D →
      ∀ p : HsZero 1 s D,
        0 ≤ᵐ[volume] (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) →
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) ≤ 0 := by
  intro D hDbounded hDmeas p hp_nonneg
  let v : Space 1 → ℝ := Hs.toL2 s (p : Hs 1 s)
  obtain ⟨R, _hR, hDball⟩ := hDbounded.subset_ball_lt 1 (0 : Space 1)
  let B : Set (Space 1) := closedBall 0 R
  have hDsubB : D ⊆ B := by
    intro x hx
    exact ball_subset_closedBall (hDball hx)
  let w : Space 1 → ℝ := B.indicator v
  have hcompact : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
      (by
        simpa only [w, B] using (Set.support_indicator_subset :
          Function.support (B.indicator v) ⊆ B))
  have hzeroGlobal : ∀ᵐ x ∂volume, x ∈ Dᶜ → v x = 0 := by
    exact (ae_restrict_iff' hDmeas.compl).1 (HsZero.exterior_ae_zero s D p)
  have hrepEq : w =ᵐ[volume] v := by
    filter_upwards [hzeroGlobal] with x hx
    by_cases hxB : x ∈ B
    · simp [w, hxB]
    · have hxD : x ∉ D := fun hxD => hxB (hDsubB hxD)
      have hvzero : v x = 0 := hx hxD
      simp [w, hxB, hvzero]
  have hnonnegW : 0 ≤ᵐ[volume] w := by
    filter_upwards [hrepEq, hp_nonneg] with x hxeq hx
    rw [hxeq]
    exact hx
  have hvMem : MemHs s v := Hs.memHs_rep s (p : Hs 1 s)
  have hmemW : MemHs s w := by
    refine ⟨(memLp_congr_ae hrepEq).2 hvMem.1, ?_⟩
    calc
      fractionalEnergy s Set.univ Set.univ w =
          fractionalEnergy s Set.univ Set.univ v :=
        fractionalEnergy_congr_ae s Set.univ Set.univ hrepEq
      _ < ⊤ := hvMem.2
  have hsmooth := nonnegative_halfline_weak_harmonic_smooth_subsolution
    hs0 hs1 hlower hupper K0 hK u hucont hunonneg huzero huLocal hutail hharmonic
  have hweak := local_energy_smooth_subsolution_le_on_compact_hs_tests
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper K0 hK u hucont huLocal hutail
    hsmooth w hmemW hcompact hnonnegW
  have hformEq : energyForm (fun _ : ℝ => K0) 0 u w =
      energyForm (fun _ : ℝ => K0) 0 u v :=
    energyForm_congr_ae (fun _ : ℝ => K0) 0 Filter.EventuallyEq.rfl hrepEq
  calc
    energyForm (fun _ : ℝ => K0) 0 u v =
        energyForm (fun _ : ℝ => K0) 0 u w := hformEq.symm
    _ ≤ 0 := hweak

end MathLeanDirichletHeatKernelBounds.Internal
