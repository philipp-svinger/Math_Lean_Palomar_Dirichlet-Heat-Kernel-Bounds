/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactLocalEnergyComposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactSupportLocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactSmoothLocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.KatoCutoffPairUpperBound
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.MulAction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer the literal cutoff-pair Kato argument to any finite dimension.
The truncated tests are obtained from actual local energy by the compact
Lipschitz-composition theorem and belong to the positive halfspace HsZero. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology InnerProductSpace

/-- A continuous nonnegative weakly harmonic function vanishing on the
nonpositive side of a halfspace is a global smooth-test weak subsolution.
Only actual local energy and the linear weighted tail are required of the
original function. -/
theorem nonnegative_halfspace_weak_harmonic_smooth_subsolution
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    (hunonneg : ∀ x, 0 ≤ u x) (nu : Space d)
    (huzero : ∀ x, inner ℝ x nu ≤ 0 → u x = 0)
    (huLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) u)
    (hutail : weightedTailNorm s u < ⊤)
    (hharmonic : ∀ (R : ℝ), 0 < R →
      ∀ p : HsZero d s
        (ball (0 : Space d) R ∩ {x : Space d | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ (phi : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) phi →
      HasCompactSupport phi → (∀ x, 0 ≤ phi x) →
      energyForm (fun _ : ℝ => K0) 0 u phi ≤ 0 := by
  classical
  intro phi hphi hcompact hphiNonneg
  let epsilon : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hepsilonPos (n : ℕ) : 0 < epsilon n := by
    dsimp only [epsilon]
    positivity
  have hepsilonTendsto : Tendsto epsilon atTop (𝓝 (0 : ℝ)) := by
    simpa only [epsilon, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let w : ℕ → Space d → ℝ := fun n x =>
    phi x * min (u x / epsilon n) 1
  obtain ⟨R, hRlarge, hphiSupport⟩ :=
    hcompact.isBounded.subset_ball_lt 1 (0 : Space d)
  have hR : 0 < R := lt_trans (by norm_num : (0 : ℝ) < 1) hRlarge
  let D : Set (Space d) :=
    ball (0 : Space d) R ∩ {x : Space d | 0 < inner ℝ x nu}
  have hinner : Continuous (fun x : Space d => inner ℝ x nu) :=
    continuous_id.inner continuous_const
  have hDopen : IsOpen D := by
    dsimp [D]
    exact isOpen_ball.inter (isOpen_lt continuous_const hinner)
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hw (n : ℕ) : MemHs s (w n) ∧ HasCompactSupport (w n) ∧
      energyForm (fun _ : ℝ => K0) 0 u (w n) = 0 := by
    let F : ℝ → ℝ := fun t => min (t / epsilon n) 1
    have hFscale : LipschitzWith ‖(epsilon n)⁻¹‖₊
        (fun t : ℝ => t / epsilon n) := by
      simpa [div_eq_mul_inv, smul_eq_mul, mul_comm] using
        (lipschitzWith_smul (β := ℝ) ((epsilon n)⁻¹ : ℝ))
    have hF : LipschitzWith ‖(epsilon n)⁻¹‖₊ F := by
      simpa only [F] using hFscale.min_const 1
    have hFzero : F 0 = 0 := by simp [F]
    have hzeroExterior :
        (fun x => phi x * F (u x)) =ᵐ[
          (volume : Measure (Space d)).restrict Dᶜ] 0 := by
      apply ae_restrict_of_forall_mem hDmeas.compl
      intro x hx
      change phi x * F (u x) = 0
      change x ∉ D at hx
      by_cases hpositive : 0 < inner ℝ x nu
      · have hxnotBall : x ∉ ball (0 : Space d) R := by
          intro hxball
          exact hx ⟨hxball, hpositive⟩
        have hphiZero : phi x = 0 := by
          by_contra hphiNe
          exact hxnotBall
            (hphiSupport (subset_tsupport phi
              (Function.mem_support.mpr hphiNe)))
        simp [hphiZero]
      · rw [huzero x (le_of_not_gt hpositive)]
        simp [F]
    obtain ⟨p, hp⟩ :=
      exists_compact_local_energy_lipschitz_comp_mul_hsZero
        hd hs0 hs1 u hucont huLocal hF hFzero phi hphi hcompact D hzeroExterior
    have hpw : (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume] w n := by
      simpa only [F, w] using hp
    have hmem : MemHs s (w n) :=
      (Hs.memHs_iff_exists_graph s (w n)).2 ⟨(p : Hs d s), hpw⟩
    have hcomp : HasCompactSupport (w n) := hcompact.mul_right
    have hrep : energyForm (fun _ : ℝ => K0) 0 u
        (Hs.toL2 s (p : Hs d s)) = energyForm (fun _ : ℝ => K0) 0 u (w n) :=
      energyForm_congr_ae (fun _ : ℝ => K0) 0
        (Eventually.of_forall (fun _ : Space d => rfl)) hpw
    exact ⟨hmem, hcomp, hrep.symm.trans (hharmonic R hR p)⟩
  let F : Space d × Space d → ℝ :=
    energyIntegrand (fun _ : ℝ => K0) 0 u phi
  let Fw : ℕ → Space d × Space d → ℝ := fun n =>
    energyIntegrand (fun _ : ℝ => K0) 0 u (w n)
  have hF : Integrable F (volume : Measure (Space d × Space d)) :=
    compact_smooth_local_energy_pairing_integrable hd hs0 hs1 hK
      hlower hupper 0 u phi hucont huLocal hutail hphi hcompact
  have hFw (n : ℕ) :
      Integrable (Fw n) (volume : Measure (Space d × Space d)) :=
    compact_support_local_energy_pairing_integrable hd hs0 hK
      hlower hupper 0 u (w n) hucont huLocal hutail (hw n).1 (hw n).2.1
  have hformPhi : energyForm (fun _ : ℝ => K0) 0 u phi =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, F z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated F hF]
    rfl
  have hFwIntegral (n : ℕ) :
      (∫ z : Space d × Space d, Fw n z) = 0 := by
    have hform : energyForm (fun _ : ℝ => K0) 0 u (w n) =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d, Fw n z := by
      unfold energyForm
      rw [integral_space_pair_eq_iterated (Fw n) (hFw n)]
      rfl
    have hprod : (1 / 2 : ℝ) *
        (∫ z : Space d × Space d, Fw n z) = 0 :=
      hform.symm.trans (hw n).2.2
    exact (mul_eq_zero.mp hprod).resolve_left (by norm_num)
  let A : ℕ → Set (Space d × Space d) := fun n =>
    {z | u z.1 < epsilon n ∧ u z.2 < epsilon n}
  let g : ℕ → Space d × Space d → ℝ := fun n =>
    (A n).indicator (fun z => |F z|)
  have hAmeas (n : ℕ) : MeasurableSet (A n) :=
    (measurableSet_lt (hucont.measurable.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (hucont.measurable.comp measurable_snd) measurable_const)
  have hg (n : ℕ) : Integrable (g n) (volume : Measure (Space d × Space d)) :=
    hF.abs.indicator (hAmeas n)
  have hgformula (n : ℕ) (z : Space d × Space d) : g n z =
      |(u z.1 - u z.2) * (phi z.1 - phi z.2)| *
        (if u z.1 < epsilon n ∧ u z.2 < epsilon n then (1 : ℝ) else 0) *
          (K0 z.1 z.2).toReal := by
    by_cases hz : z ∈ A n
    · dsimp only [g]
      rw [indicator_of_mem hz]
      change u z.1 < epsilon n ∧ u z.2 < epsilon n at hz
      dsimp only [F, energyIntegrand]
      rw [ite_eq_left hz, mul_one, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    · dsimp only [g]
      rw [indicator_of_notMem hz]
      change ¬(u z.1 < epsilon n ∧ u z.2 < epsilon n) at hz
      rw [ite_eq_right hz, mul_zero, zero_mul]
  have hgBound (n : ℕ) (z : Space d × Space d) : ‖g n z‖ ≤ |F z| := by
    by_cases hz : z ∈ A n
    · simp only [g, indicator_of_mem hz, Real.norm_eq_abs, abs_abs, le_refl]
    · simp only [g, indicator_of_notMem hz, norm_zero]
      exact abs_nonneg _
  have hdifference (n : ℕ) (z : Space d × Space d) : F z - Fw n z =
      (u z.1 - u z.2) *
        (phi z.1 * (1 - min (u z.1 / epsilon n) 1) -
          phi z.2 * (1 - min (u z.2 / epsilon n) 1)) *
            (K0 z.1 z.2).toReal := by
    dsimp only [F, Fw, energyIntegrand, w]
    ring
  have hpairBound (n : ℕ) (z : Space d × Space d) :
      F z - Fw n z ≤ g n z := by
    have hcut := kato_cutoff_pair_upper_bound (epsilon n) (u z.1) (u z.2)
      (phi z.1) (phi z.2) (hepsilonPos n)
      (hunonneg z.1) (hunonneg z.2)
      (hphiNonneg z.1) (hphiNonneg z.2)
    rw [hdifference, hgformula]
    calc
      _ ≤ (if u z.1 < epsilon n ∧ u z.2 < epsilon n then
          |(u z.1 - u z.2) * (phi z.1 - phi z.2)| else 0) *
            (K0 z.1 z.2).toReal :=
        mul_le_mul_of_nonneg_right hcut ENNReal.toReal_nonneg
      _ = _ := by
        by_cases hz : u z.1 < epsilon n ∧ u z.2 < epsilon n
        · simp only [ite_eq_left hz, mul_one]
        · simp only [ite_eq_right hz, mul_zero, zero_mul]
  have hIntegralBound (n : ℕ) :
      (∫ z : Space d × Space d, F z) ≤ ∫ z : Space d × Space d, g n z := by
    have h := integral_mono_ae (hF.sub (hFw n)) (hg n)
      (Eventually.of_forall (hpairBound n))
    simp only [Pi.sub_apply] at h
    rw [integral_sub hF (hFw n), hFwIntegral n, sub_zero] at h
    exact h
  have hgLimit (z : Space d × Space d) :
      Tendsto (fun n => g n z) atTop (𝓝 0) := by
    have h := (tendsto_kato_small_pair_bound_zero
      (u z.1) (u z.2) (phi z.1) (phi z.2)
      (hunonneg z.1) (hunonneg z.2) epsilon hepsilonTendsto).mul_const
        (K0 z.1 z.2).toReal
    simpa only [← hgformula, zero_mul] using h
  have hIntegralLimit :
      Tendsto (fun n => ∫ z : Space d × Space d, g n z) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence
        (f := fun _ : Space d × Space d => (0 : ℝ))
        (fun z => |F z|) (fun n => (hg n).aestronglyMeasurable)
        hF.abs (fun n => Eventually.of_forall (hgBound n))
        (Eventually.of_forall hgLimit))
  have hIntegralNonpos : (∫ z : Space d × Space d, F z) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hIntegralLimit
      (Eventually.of_forall hIntegralBound)
  rw [hformPhi]
  exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hIntegralNonpos

end MathLeanDirichletHeatKernelBounds.Internal
