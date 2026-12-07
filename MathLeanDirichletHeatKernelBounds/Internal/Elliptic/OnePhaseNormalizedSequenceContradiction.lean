/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedOnePhaseTruncationLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseLocalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBufferedStrongMinimum
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BallC1AlphaDomain
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.CompactHolderMarkedPoints
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.UniformTruncationRepresentative
import Mathlib.Tactic.Linarith

/-! The normalized blow-up contradiction for actual finite-interaction minima.
All energy, forcing and compactness hypotheses are produced inside the proof. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set Metric Variational
open scoped ENNReal Topology

/-- No locally bounded normalized minimum sequence with vanishing phase penalty
can retain a zero at the origin and a unit value on the half-radius sphere. -/
theorem onePhase_normalized_minimum_sequence_impossible
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d,
      Kn n (x + a) (y + a) = Kn n x y)
    (vn : ℕ → Variational.InteractionLift d s (ball (0 : Space d) 2))
    (hnonneg : ∀ n, ∀ x : Space d, 0 ≤ (vn n : Space d → ℝ) x)
    (M : ℕ → ℝ) (hM : ∀ n, 0 ≤ M n) (hMle : ∀ n, M n ≤ 1)
    (hMt : Tendsto M atTop (𝓝 0))
    (hminimum : ∀ n, ∀ z : Variational.InteractionLift d s
        (ball (0 : Space d) 2),
      (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict
        (ball (0 : Space d) 2)ᶜ] (vn n : Space d → ℝ) →
      (∫ y in ((ball (0 : Space d) 2)ᶜ ×ˢ
          (ball (0 : Space d) 2)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn n) 0
          (vn n : Space d → ℝ) (vn n : Space d → ℝ) y) +
          M n * (volume ((ball (0 : Space d) 2) ∩
            {x | 0 < (vn n : Space d → ℝ) x})).toReal ≤
        (∫ y in ((ball (0 : Space d) 2)ᶜ ×ˢ
            (ball (0 : Space d) 2)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Kn n) 0
            (z : Space d → ℝ) (z : Space d → ℝ) y) +
          M n * (volume ((ball (0 : Space d) 2) ∩
            {x | 0 < (z : Space d → ℝ) x})).toReal)
    (H : ℝ) (hH : 0 ≤ H)
    (hlocal : ∀ n, ∀ x ∈ ball (0 : Space d) 2,
      |(vn n : Space d → ℝ) x| ≤ H)
    (hcont : ∀ n, ContinuousOn (vn n : Space d → ℝ) (ball (0 : Space d) 2))
    (hzero : ∀ n, (vn n : Space d → ℝ) 0 = 0)
    (zeta : ℕ → Space d) (hzeta : ∀ n, ‖zeta n‖ = (1/2 : ℝ))
    (hone : ∀ n, (vn n : Space d → ℝ) (zeta n) = 1) : False := by
  classical
  let D : Set (Space d) := ball 0 (5/8 : ℝ)
  let U : Set (Space d) := ball 0 (3/4 : ℝ)
  let K : Set (Space d) := closedBall 0 (3/4 : ℝ)
  let S : Set (Space d) := sphere 0 (1/2 : ℝ)
  have hD : IsC1AlphaDomain (1/2) D :=
    isC1AlphaDomain_ball hd (1/2) (by norm_num) (by norm_num) 0 (5/8) (by norm_num)
  have hDU : closure D ⊆ U := by
    dsimp [D, U]
    rw [closure_ball (0 : Space d) (by norm_num : (5/8 : ℝ) ≠ 0)]
    exact closedBall_subset_ball (by norm_num)
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation isBounded_ball isOpen_ball hDU
  have hnonnegAE (n : ℕ) : ∀ᵐ x ∂volume, 0 ≤ (vn n : Space d → ℝ) x :=
    Eventually.of_forall (hnonneg n)
  have hlocalAE (n : ℕ) : ∀ᵐ x ∂volume.restrict (ball (0 : Space d) 2),
      |(vn n : Space d → ℝ) x| ≤ H := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    exact hlocal n x hx
  obtain ⟨Cbudget, _hCbudget, A, _hAeq, _hA, Cforce, _hCforce,
      f, uInf, fInf, Kinf, σ0, _hfmem, _hfrep, hσ0, humeas, hout,
      htail, hfInf, hKinf, _htransInf, hpoint, _htailconv, _hfconv, henergy, hform⟩ :=
    normalized_onePhase_truncation_limit hd hs0 hs1 hlower hupper Kn hK htrans
      vn hnonnegAE M hM hMle hMt hminimum H hH hlocalAE
      (1/2) D hD (by norm_num) isBounded_ball hDU δ hδ hsep
  have huNonneg : ∀ᵐ x ∂volume, 0 ≤ uInf x := by
    filter_upwards [hpoint] with x hx
    apply ge_of_tendsto hx
    exact Eventually.of_forall fun n => by
      by_cases hxU : x ∈ U
      · simpa only [U, indicator_of_mem hxU] using hnonneg (σ0 n) x
      · simp only [U, indicator_of_notMem hxU, le_refl]
  have hdreal : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hβ : 0 < 2*s*s/((d : ℝ)+4*s) := by
    apply div_pos
    · positivity
    · linarith only [hdreal, hs0]
  obtain ⟨Ch, hCh, hholder⟩ := onePhase_local_holder_exists hd hs0 hs1 hlower hupper
  let C : ℝ := max H (Ch*(H+1))
  have hKtwo : K ⊆ ball (0 : Space d) 2 :=
    closedBall_subset_ball (by norm_num)
  have hboundK (n : ℕ) (x : Space d) (hx : x ∈ K) :
      |(vn (σ0 n) : Space d → ℝ) x| ≤ C :=
    (hlocal (σ0 n) x (hKtwo hx)).trans (le_max_left _ _)
  have hholderK (n : ℕ) (x : Space d) (hx : x ∈ K)
      (y : Space d) (hy : y ∈ K) :
      |(vn (σ0 n) : Space d → ℝ) x-(vn (σ0 n) : Space d → ℝ) y| ≤
        C*‖x-y‖^(2*s*s/((d : ℝ)+4*s)) := by
    have h := hholder (Kn (σ0 n)) (hK (σ0 n)) (htrans (σ0 n))
      (ball 0 2) isOpen_ball isBounded_ball Subset.rfl (vn (σ0 n))
      (hnonnegAE (σ0 n)) (hcont (σ0 n)) (M (σ0 n)) (hM (σ0 n))
      (hminimum (σ0 n)) H hH (hlocalAE (σ0 n)) x hx y hy
    have hsqrt : Real.sqrt (M (σ0 n)) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (hMle (σ0 n))
    have hcoef : Ch*(H+Real.sqrt (M (σ0 n))) ≤ C :=
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt) hCh.le).trans
        (le_max_right _ _)
    exact h.trans (mul_le_mul_of_nonneg_right hcoef
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hSK : S ⊆ K := by
    intro x hx
    have hdist : dist x 0 = (1/2 : ℝ) := hx
    exact mem_closedBall.mpr (hdist.le.trans (by norm_num))
  have hzS (n : ℕ) : zeta (σ0 n) ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using hzeta (σ0 n)
  have h0K : (0 : Space d) ∈ K := by norm_num [K]
  obtain ⟨w, zetaInf, hzInf, σ1, hσ1, huniform, _hzconv, hwzero, hwone⟩ :=
    exists_uniformly_convergent_subsequence_with_marked_values
      K (isCompact_closedBall _ _) hβ (fun n x => (vn (σ0 n) : Space d → ℝ) x)
      C hboundK hholderK S (isCompact_sphere _ _) hSK
      (fun n => zeta (σ0 n)) hzS 0 h0K (fun n => hzero (σ0 n))
      (fun n => hone (σ0 n))
  have hpoint' : ∀ᵐ x ∂volume,
      Tendsto (fun n => U.indicator (vn (σ0 (σ1 n)) : Space d → ℝ) x)
        atTop (𝓝 (uInf x)) := by
    filter_upwards [hpoint] with x hx
    exact hx.comp hσ1.tendsto_atTop
  have hUK : U ⊆ K := ball_subset_closedBall
  obtain ⟨v, hvae, hvcont, hvvalue, _hvout⟩ :=
    exists_continuousOn_representative_of_uniform_truncation_limit U K hUK
      (fun n x => (vn (σ0 (σ1 n)) : Space d → ℝ) x) uInf w hpoint' huniform
  have hvMeas : AEMeasurable v volume := humeas.congr hvae.symm
  have hvEnergy : MemLocalEnergy s D U v := by
    refine ⟨henergy.1.congr (ae_restrict_of_ae hvae.symm),
      (memLp_congr_ae (ae_restrict_of_ae hvae)).mpr henergy.2.1, ?_⟩
    rw [fractionalEnergy_congr_ae s D U hvae]
    exact henergy.2.2
  have hvTail : weightedTailNorm s v < ⊤ := by
    rw [weightedTailNorm_congr_ae s hvae]
    exact htail
  have hvOut : ∀ᵐ x ∂volume.restrict Uᶜ, v x = 0 := by
    filter_upwards [ae_restrict_of_ae hvae, hout] with x hx hz
    exact hx.trans hz
  have hvNonneg : ∀ᵐ x ∂volume, 0 ≤ v x := by
    filter_upwards [hvae, huNonneg] with x hx hn
    simpa only [hx] using hn
  have h0U : (0 : Space d) ∈ U := by norm_num [U]
  have hvZero : v 0 = 0 := (hvvalue 0 h0U).trans hwzero
  have hformV (p : HsZero d s D) :
      4*energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) =
        2*∫ x in D, fInf x*Hs.toL2 s (p : Hs d s) x := by
    rw [energyForm_congr_ae (fun _ : ℝ => Kinf) 0 hvae (EventuallyEq.rfl)]
    exact (hform p).2.2
  have hzeroAll := stationary_buffered_forced_solution_eq_zero_of_zero
    hd hs0 hs1 hlower hupper Kinf hKinf 0 (5/8) (by norm_num)
    U isOpen_ball hDU v hvMeas hvEnergy hvTail hvOut hvNonneg
    (hvcont.mono (subset_closure.trans hDU)) hvZero fInf
    (hfInf.mono fun _ hx => hx.1) hformV
  have hzD : zetaInf ∈ D := by
    have hzdist : dist zetaInf 0 = (1/2 : ℝ) := hzInf
    exact mem_ball.mpr (hzdist.trans_lt (by norm_num))
  have hzU : zetaInf ∈ U := subset_closure.trans hDU hzD
  have hvOne : v zetaInf = 1 := (hvvalue zetaInf hzU).trans hwone
  have hvZeroAt := hzeroAll.1 zetaInf hzD
  linarith only [hvOne, hvZeroAt]

end MathLeanDirichletHeatKernelBounds.Internal
