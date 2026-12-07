/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalPositiveTailWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The stationary positive-tail weak Harnack bound at arbitrary physical scale. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem physical_stationary_tailTimeNorm_top
    {d : ℕ} (I : Set ℝ) (hI : (volume : Measure ℝ).restrict I ≠ 0)
    (s r : ℝ) (x₀ : Space d) (u : Space d → ℝ) :
    tailTimeNorm ∞ I s r x₀ (fun z : SpaceTime d => u z.2) =
      tail s r x₀ (fun z : SpaceTime d => u z.2) 0 := by
  unfold tailTimeNorm
  change eLpNorm (fun _ : ℝ => tail s r x₀ (fun z : SpaceTime d => u z.2) 0) ∞ _ = _
  rw [eLpNorm_const _ ENNReal.top_ne_zero hI]
  simp

private theorem physical_stationary_tailTimeNorm_one
    {d : ℕ} (a b s r : ℝ) (x₀ : Space d) (u : Space d → ℝ) :
    tailTimeNorm 1 (Ioo a b) s r x₀ (fun z : SpaceTime d => u z.2) =
      ENNReal.ofReal (b - a) * tail s r x₀ (fun z : SpaceTime d => u z.2) 0 := by
  unfold tailTimeNorm
  change eLpNorm (fun _ : ℝ => tail s r x₀ (fun z : SpaceTime d => u z.2) 0) 1 _ = _
  rw [eLpNorm_const' _ (by norm_num : (1 : ℝ≥0∞) ≠ 0)
    (by norm_num : (1 : ℝ≥0∞) ≠ ∞)]
  simp only [eNorm_eq_self, ENNReal.toReal_one, div_one, ENNReal.rpow_one,
    Measure.restrict_apply_univ, Real.volume_Ioo, mul_comm]

/-- The actual homogeneous stationary equation controls the original tail
at a physical scale by almost every value in the inner ball. The constant is
chosen before the center, radius, kernel and solution, in every positive
dimension and for every order strictly between zero and one. -/
theorem elliptic_stationary_physical_positive_tail_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball x₀ (16 * R / 7))),
      (∀ p : HsZero d s (ball x₀ (16 * R / 7)),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      tail s (R / 8) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (R / 8)),
        (tail s (R / 8) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤ C * u x := by
  obtain ⟨C0, hC0, hphysical⟩ :=
    publicWeak_physical_positive_tail_weak_harnack_exists hd hs0 hs1 hlambda hLambda
  refine ⟨(8 / 3 : ℝ) * C0, mul_pos (by norm_num) hC0, ?_⟩
  intro x₀ R hR K0 hK u hform hn
  let P : ℝ := R ^ (2 * s)
  let I : Set ℝ := Ioo (0 - P) (0 + P)
  let J : Set ℝ := Ioo (0 + P * (-11 / 16)) (0 + P * (-5 / 16))
  let Ifuture : Set ℝ := Ioo (0 + P * (3 / 8)) (0 + P * (5 / 8))
  have hP : 0 < P := Real.rpow_pos_of_pos hR _
  have hIpos : 0 - P < 0 + P := by linarith only [hP]
  have hIfuturepos : 0 + P * (3 / 8) < 0 + P * (5 / 8) := by
    linarith only [hP]
  have hIne : (volume : Measure ℝ).restrict I ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [I, Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      not_le_of_gt (sub_pos.mpr hIpos)
  have hf0 : MemLp (0 : Space d → ℝ) 2
      (volume.restrict (ball x₀ (16 * R / 7))) := MemLp.zero
  have hweak : IsWeakSolution s (fun _ => K0) I (ball x₀ (16 * R / 7))
      (fun z : SpaceTime d => u z.2) 0 := by
    apply stationary_isWeakSolution_of_energyForm_eq hd hs0 hs1 hIpos
      (ball x₀ (16 * R / 7)) isOpen_ball isBounded_ball
      K0 hK hlambda hLambda (0 : Space d → ℝ) hf0 u
    intro p
    have hz : hf0.toLp (0 : Space d → ℝ) = 0 := MemLp.toLp_zero hf0
    have hpivot :
        (energyTriple hd s hs0 hs1 (ball x₀ (16 * R / 7)) isOpen_ball).pivot
          (hf0.toLp (0 : Space d → ℝ)) p = 0 := by
      simp only [HilbertTriple.pivot_apply, hz, inner_zero_left]
    exact (hform p).trans hpivot.symm
  have hnt : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (univ : Set (Space d))), 0 ≤ u z.2 := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ).restrict I)
      (ν := (volume : Measure (Space d)))).ae hn
  have htailInput : tailTimeNorm ∞ I s (8 * R / 7) x₀
      (fun z : SpaceTime d => u z.2) < ∞ := by
    rw [physical_stationary_tailTimeNorm_top I hIne]
    exact tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail x₀ (8 * R / 7)
      (by positivity)
  have htail : tail s (R / 8) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail x₀ (R / 8)
      (by positivity)
  obtain ⟨_, hb⟩ := hphysical 0 x₀ R hR (fun _ => K0) hK
    (fun z : SpaceTime d => u z.2) hweak ∞ (by simp) htailInput hnt
  change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ifuture ×ˢ ball x₀ (R / 8)),
      tailTimeNorm 1 J s (R / 8) x₀ (fun z : SpaceTime d => u z.2) ≤
        ENNReal.ofReal (C0 * P * u z.2) at hb
  have hlength : (0 + P * (-5 / 16)) - (0 + P * (-11 / 16)) =
      (3 / 8 : ℝ) * P := by ring
  have hnorm : tailTimeNorm 1 J s (R / 8) x₀ (fun z : SpaceTime d => u z.2) =
      ENNReal.ofReal ((3 / 8 : ℝ) * P) *
        tail s (R / 8) x₀ (fun z : SpaceTime d => u z.2) 0 := by
    rw [physical_stationary_tailTimeNorm_one, hlength]
  have hfutureNe : (volume : Measure ℝ).restrict Ifuture ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Ifuture, Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      not_le_of_gt (sub_pos.mpr hIfuturepos)
  let : NeZero ((volume : Measure ℝ).restrict Ifuture) := ⟨hfutureNe⟩
  obtain ⟨_, hslice⟩ := Filter.Eventually.exists (ae_slices_of_ae_spacetime_restrict hb)
  refine ⟨htail, ?_⟩
  have hninner : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (R / 8)),
      0 ≤ u x := ae_restrict_of_ae hn
  filter_upwards [hslice, hninner] with x hx hnx
  rw [hnorm] at hx
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hP.le),
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC0.le hP.le) hnx)] at hr
  have hc : P * ((3 / 8 : ℝ) *
      (tail s (R / 8) x₀ (fun z : SpaceTime d => u z.2) 0).toReal) ≤
      P * (C0 * u x) := by nlinarith only [hr]
  have hc' := (mul_le_mul_iff_of_pos_left hP).mp hc
  nlinarith only [hc']

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
