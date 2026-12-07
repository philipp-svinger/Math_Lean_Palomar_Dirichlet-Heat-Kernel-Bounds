/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SeparatedTailSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffCommutator

/-! The actual separated tail source for ball localization, with its domain-L²
pairing against every energy vector. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- Identify the pivot pairing with the original scalar source whenever an L²
class represents it. This is one spatial identity for all energy vectors. -/
theorem domainL2_energyTest_pairing
    {d : ℕ} {s : ℝ} {D : Set (Space d)} (hD : MeasurableSet D)
    (k : Lp ℝ 2 (volume.restrict D)) (g : Space d → ℝ)
    (hk : (k : Space d → ℝ) =ᵐ[volume.restrict D] g)
    (v : HsZero d s D) :
    IntegrableOn (fun x => g x * energyTestRep v x) D volume ∧
      ⟪k, HsZero.toL2Domain s D v⟫_ℝ = ∫ x in D, g x * energyTestRep v x := by
  have hv : (HsZero.toL2Domain s D v : Space d → ℝ) =ᵐ[volume.restrict D]
      energyTestRep v :=
    (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))).trans
      (ae_restrict_of_ae (energyTestRep_spec hD v).1.symm)
  have heq : (fun x => k x * HsZero.toL2Domain s D v x) =ᵐ[volume.restrict D]
      (fun x => g x * energyTestRep v x) := by
    filter_upwards [hk, hv] with x hx hvx
    rw [hx, hvx]
  refine ⟨(memLp_one_iff_integrable.mp
    ((Lp.memLp k).mul (Lp.memLp (HsZero.toL2Domain s D v)))).congr heq, ?_⟩
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk, hv] with x hx hvx
  change inner ℝ (k x) (HsZero.toL2Domain s D v x) = _
  simp only [RCLike.inner_apply, conj_trivial, hx, hvx]
  ring

/-- Construct the actual far source using only an integrated weighted tail.
The bound's constant is selected before the interval, source and kernel data.
The common a.e. time set covers every energy test. -/
theorem ballCutoff_farSource
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (hDR : D ⊆ Metric.ball x₀ R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ) (K : Kernel d) (Λ : ℝ),
        Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2) →
        0 ≤ Λ →
        (∀ t x y, x ≠ y → K t x y ≤
          ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) →
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        (∫⁻ t in I, weightedTailNorm s (fun y => u (t, y))) < ∞ →
        ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
          Integrable k (volume.restrict I) ∧
          (∀ᵐ t ∂volume.restrict I,
            (k t : Space d → ℝ) =ᵐ[volume.restrict D]
              (fun x => separatedTailSource K (Metric.ball x₀ (2 * R))
                (ballCutoff x₀ R hR) u t x)) ∧
          (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
            IntegrableOn (fun x => separatedTailSource K (Metric.ball x₀ (2 * R))
              (ballCutoff x₀ R hR) u t x * energyTestRep v x) D volume ∧
            ⟪k t, HsZero.toL2Domain s D v⟫_ℝ =
              ∫ x in D, separatedTailSource K (Metric.ball x₀ (2 * R))
                (ballCutoff x₀ R hR) u t x * energyTestRep v x) ∧
          (∀ᵐ t ∂volume.restrict I,
            ‖k t‖ ≤ C * Λ * Real.sqrt (volume D).toReal *
              (weightedTailNorm s (fun y => u (t, y))).toReal) ∧
          (∫ t in I, ‖k t‖) ≤ C * Λ * Real.sqrt (volume D).toReal *
            (∫ t in I, (weightedTailNorm s (fun y => u (t, y))).toReal) := by
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball.subset hDR
  have hsep : ∀ x ∈ D, ∀ y ∈ (Metric.ball x₀ (2 * R))ᶜ, R ≤ ‖x - y‖ :=
    fun x hx y hy => ball_doubleBall_separation x₀ hR x (hDR hx) y hy
  obtain ⟨C, hC, hsource⟩ := separatedTailSource_bochnerL1 hd s hs D
    (Metric.ball x₀ (2 * R)) hbD hD measurableSet_ball R hR hsep
  refine ⟨C, hC, ?_⟩
  intro I u K Λ hK hΛ hKup hu htail
  have hη : Measurable (ballCutoff x₀ R hR) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
  have hηbound : ∀ x ∈ D, ‖ballCutoff x₀ R hR x‖ ≤ 1 := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_mem_Icc x₀ R hR x).1]
    exact (ballCutoff_mem_Icc x₀ R hR x).2
  obtain ⟨k, hk, hrep, _, hnorm, hint⟩ :=
    hsource I u (ballCutoff x₀ R hR) K Λ hη hηbound hK hΛ hKup hu htail
  refine ⟨k, hk, hrep, ?_, hnorm, hint⟩
  filter_upwards [hrep] with t ht
  intro v
  exact domainL2_energyTest_pairing hD (k t) _ ht v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
