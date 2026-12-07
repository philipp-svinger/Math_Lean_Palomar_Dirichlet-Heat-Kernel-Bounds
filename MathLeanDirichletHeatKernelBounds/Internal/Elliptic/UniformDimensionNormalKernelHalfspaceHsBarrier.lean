/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.UniformDimensionNormalKernelHalfspaceBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.HalfspaceCompactHsSmoothDensity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Linarith

/-! Upgrade the actual dimension-uniform normal-profile barrier equation from
smooth tests to every actual zero-exterior Hˢ test on a bounded half-ball. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal InnerProductSpace ContDiff

/-- The dimension-uniform normal-profile barrier equation holds against every
actual Hˢ-zero-exterior test on a ball cut by the strict positive halfspace,
including tests whose support touches the flat boundary. -/
theorem exists_elliptic_kernel_normal_profile_hs_weak_barrier_uniform_dimension
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ), 0 < d →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (nu : Space d), ‖nu‖ = 1 →
        ∃ b : Space 1 → ℝ,
          let B : Space d → ℝ := fun x =>
            b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
          Continuous B ∧
            (∀ x, 0 ≤ B x) ∧
            (∀ x, inner ℝ x nu ≤ 0 → B x = 0) ∧
            (∀ x y, inner ℝ x nu ≤ inner ℝ y nu → B x ≤ B y) ∧
            (∀ x, 0 < inner ℝ x nu →
              c * (inner ℝ x nu) ^ s ≤ B x ∧ B x ≤ C * (inner ℝ x nu) ^ s) ∧
            (∀ x y, |B x - B y| ≤ C * (dist x y) ^ s) ∧
            weightedTailNorm s B < ⊤ ∧
            (∀ R : ℝ, 0 < R →
              MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) B) ∧
            ∀ (R : ℝ), 0 < R →
              ∀ p : HsZero d s
                (ball (0 : Space d) R ∩ {x : Space d | 0 < inner ℝ x nu}),
                energyForm (fun _ : ℝ => K0) 0 B
                  (Hs.toL2 s (p : Hs d s)) = 0 := by
  obtain ⟨c, C, hc, hC, hfactory⟩ :=
    exists_elliptic_kernel_normal_profile_smooth_weak_barrier_uniform_dimension
      hs0 hs1 hlower hupper
  refine ⟨c, C, hc, hC, ?_⟩
  intro d hd K0 hK htrans nu hnu
  obtain ⟨b, hBcont, hBnonneg, hBzero, hBmono, hBpowers,
    hBholder, hBtail, hBlocal, hBsmooth⟩ :=
      hfactory d hd K0 hK htrans nu hnu
  let B : Space d → ℝ := fun x =>
    b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
  refine ⟨b, hBcont, hBnonneg, hBzero, hBmono, hBpowers,
    hBholder, hBtail, hBlocal, ?_⟩
  intro R hR p
  let D : Set (Space d) := ball (0 : Space d) (R + 3)
  let U : Set (Space d) := ball (0 : Space d) (R + 4)
  have hDsubsetU : D ⊆ U := by
    intro x hx
    change x ∈ ball (0 : Space d) (R + 3) at hx
    change x ∈ ball (0 : Space d) (R + 4)
    exact Metric.ball_subset_ball (by linarith) hx
  have hclosureDU : closure D ⊆ U := by
    change closure (ball (0 : Space d) (R + 3)) ⊆
      ball (0 : Space d) (R + 4)
    exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith))
  have hDmeas : MeasurableSet D := by
    dsimp [D]
    exact isOpen_ball.measurableSet
  have hUmeas : MeasurableSet U := by
    dsimp [U]
    exact isOpen_ball.measurableSet
  have hUlocal : MemLocalEnergy s U U B :=
    hBlocal (R + 4) (by linarith)
  have hlocal : MemLocalEnergy s D U B := by
    refine ⟨hUlocal.1, ?_, ?_⟩
    · exact hUlocal.2.1.mono_measure
        (Measure.restrict_mono_set volume hDsubsetU)
    · exact lt_of_le_of_lt
        (fractionalEnergy_mono s B hDsubsetU (Subset.rfl)) hUlocal.2.2
  have hBext : AEMeasurable B ((volume : Measure (Space d)).restrict Uᶜ) :=
    hBcont.aemeasurable.mono_measure Measure.restrict_le_self
  have hDbounded : Bornology.IsBounded D := by
    dsimp [D]
    exact isBounded_ball
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxbound : dist x (0 : Space d) < R + 3 := by
      change x ∈ ball (0 : Space d) (R + 3) at hx
      exact Metric.mem_ball.mp hx
    have hybound : R + 4 ≤ dist y (0 : Space d) := by
      by_contra hnot
      have hyball : y ∈ ball (0 : Space d) (R + 4) :=
        Metric.mem_ball.mpr (lt_of_not_ge hnot)
      exact hy (by simpa only [U] using hyball)
    have htri : dist y (0 : Space d) ≤ dist y x + dist x (0 : Space d) :=
      dist_triangle y x 0
    have hdistYX : (1 : ℝ) ≤ dist y x := by linarith
    have hdistXY : (1 : ℝ) ≤ dist x y := by
      rw [dist_comm]
      exact hdistYX
    simpa only [dist_eq_norm] using hdistXY
  let P : Set (Space d) :=
    ball (0 : Space d) R ∩ {x : Space d | 0 < inner ℝ x nu}
  have hPsubsetD : P ⊆ D := by
    intro x hx
    change x ∈ ball (0 : Space d) R ∩
      {x : Space d | 0 < inner ℝ x nu} at hx
    change x ∈ ball (0 : Space d) (R + 3)
    exact Metric.ball_subset_ball (by linarith) hx.1
  let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hv : MemHs s v := Hs.memHs_rep s (p : Hs d s)
  have hgraph : Hs.ofMemHs s v hv = (p : Hs d s) := by
    apply (Hs.ofMemHs_eq_iff s v hv (p : Hs d s)).2
    exact Filter.EventuallyEq.rfl
  obtain ⟨phi, hphiMem, hphiProps, hphiConv⟩ :=
    exists_halfspace_compact_smooth_hs_approximation
      hd hs0 hs1 nu hnu R hR p
  have htestConv :
      Tendsto (fun n => Hs.ofMemHs s (phi n) (hphiMem n)) atTop
        (nhds (Hs.ofMemHs s v hv)) := by
    simpa only [hgraph] using hphiConv
  have hvzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0 := by
    simpa only [v, Pi.zero_apply] using
      (ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr hPsubsetD)
        (HsZero.exterior_ae_zero s P p))
  have hphiSupportD (n : ℕ) : tsupport (phi n) ⊆ D := by
    intro x hx
    change x ∈ ball (0 : Space d) (R + 3)
    exact (hphiProps n).2.2 hx |>.1
  have hphiZeroGlobal (n : ℕ) :
      ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ Dᶜ → phi n x = 0 := by
    refine Filter.Eventually.of_forall ?_
    intro x hx
    by_contra hne
    exact hx (hphiSupportD n
      (subset_tsupport (phi n) (Function.mem_support.mpr hne)))
  have hphiZero (n : ℕ) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, phi n x = 0 := by
    exact (ae_restrict_iff' hDmeas.compl).2 (hphiZeroGlobal n)
  have hphiPositive (n : ℕ) :
      tsupport (phi n) ⊆ {x : Space d | 0 < inner ℝ x nu} := by
    intro x hx
    exact (hphiProps n).2.2 hx |>.2
  have hphiEquation (n : ℕ) :
      energyForm (fun _ : ℝ => K0) 0 B (phi n) = 0 :=
    hBsmooth (phi n) (hphiProps n).1 (hphiProps n).2.1 (hphiPositive n)
  have hpairConv := localEnergy_testPair_tendsto hd hs0 hK hlower hupper
    0 D U hDbounded hDmeas hUmeas hclosureDU 1 zero_lt_one hsep
    B hlocal hBext hBtail atTop phi v hphiMem hv hphiZero hvzero htestConv
  have hseqZero :
      (fun n : ℕ => energyForm (fun _ : ℝ => K0) 0 B (phi n)) =
        fun _ => (0 : ℝ) := by
    funext n
    exact hphiEquation n
  have hzeroLimit :
      Tendsto (fun n : ℕ => energyForm (fun _ : ℝ => K0) 0 B (phi n))
        atTop (nhds (0 : ℝ)) := by
    rw [hseqZero]
    exact tendsto_const_nhds
  have hvalueZero : energyForm (fun _ : ℝ => K0) 0 B v = 0 := by
    exact (tendsto_nhds_unique hzeroLimit hpairConv).symm
  simpa only [v] using hvalueZero

end MathLeanDirichletHeatKernelBounds.Internal
