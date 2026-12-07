/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPhysicalTailBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Control of the harmonic replacement's tail by its actual local L² mass. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic
open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem tail_square_le_local_mass
    {d : ℕ} (x₀ : Space d) (r R : ℝ) (_hr : 0 < r) (hrR : r ≤ R)
    (u : Space d → ℝ) (hu : MemLp u 2 (volume.restrict (ball x₀ R)))
    (T C : ℝ) (hT : 0 ≤ T)
    (hb : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ r), T ≤ C * u x) :
    (volume : Measure (Space d)).real (ball x₀ r) * T ^ 2 ≤
      C ^ 2 * ∫ x in ball x₀ R, (u x) ^ 2 := by
  let : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have huSmall : MemLp u 2 (volume.restrict (ball x₀ r)) :=
    hu.mono_measure (Measure.restrict_mono (ball_subset_ball hrR) le_rfl)
  have hi := integral_mono_ae (integrable_const (T ^ 2))
    (huSmall.integrable_sq.const_mul (C ^ 2))
    (hb.mono fun x hx => by
      calc
        T ^ 2 ≤ (C * u x) ^ 2 := pow_le_pow_left₀ hT hx 2
        _ = C ^ 2 * (u x) ^ 2 := mul_pow _ _ _)
  have hi' : (volume : Measure (Space d)).real (ball x₀ r) * T ^ 2 ≤
      C ^ 2 * ∫ x in ball x₀ r, (u x) ^ 2 := by
    simpa only [integral_const, integral_const_mul, smul_eq_mul,
      Measure.real_def, Measure.restrict_apply_univ] using hi
  exact hi'.trans (mul_le_mul_of_nonneg_left
    (integral_mono_measure (Measure.restrict_mono (ball_subset_ball hrR) le_rfl)
      (Filter.Eventually.of_forall fun x => sq_nonneg (u x)) hu.integrable_sq)
    (sq_nonneg C))

/-- A nonnegative harmonic interaction lift has its half-radius tail square
controlled by the local square integral. This follows from the actual positive
tail weak Harnack estimate; it assumes neither Harnack nor a tail bound. -/
theorem elliptic_stationary_tail_sq_le_l2_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball x₀ R)),
      (∀ p : HsZero d s (ball x₀ R),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
      tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
      (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ^ 2 ≤
        C * R ^ (-(d : ℝ)) * (∫ x in ball x₀ R, (u x) ^ 2) := by
  obtain ⟨C0, hC0, htailFactory⟩ :=
    elliptic_stationary_physical_positive_tail_bound_exists hd hs0 hs1 hlambda hLambda
  let A : ℝ := (64 / 7 : ℝ) ^ (2 * s)
  let V : ℝ := (7 / 128 : ℝ) ^ d *
    (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hV : 0 < V := mul_pos (pow_pos (by norm_num) _) (unit_ball_volume_real_pos hd)
  refine ⟨A ^ 2 * C0 ^ 2 / V,
    div_pos (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hC0)) hV, ?_⟩
  intro x₀ R hR K0 hK u hform hn
  have hsmall : 0 < 7 * R / 128 := by positivity
  have hsmallHalf : 7 * R / 128 ≤ R / 2 := by linarith only [hR]
  have hsmallR : 7 * R / 128 ≤ R := by linarith only [hR]
  have hphysical := htailFactory x₀ (7 * R / 16) (by positivity) K0 hK
  rw [show 16 * (7 * R / 16) / 7 = R by ring,
    show (7 * R / 16) / 8 = 7 * R / 128 by ring] at hphysical
  obtain ⟨hfiniteSmall, hboundSmall⟩ := hphysical u hform hn
  let T : ℝ := (tail s (7 * R / 128) x₀ (fun z : SpaceTime d => u z.2) 0).toReal
  have hmass := tail_square_le_local_mass x₀ (7 * R / 128) R hsmall hsmallR
    (u : Space d → ℝ) u.localEnergy.2.1 T C0 ENNReal.toReal_nonneg hboundSmall
  have hvol : (volume : Measure (Space d)).real (ball x₀ (7 * R / 128)) = R ^ d * V := by
    rw [ball_volume_real_eq_radius_pow hd x₀ hsmall]
    rw [show 7 * R / 128 = R * (7 / 128) by ring, mul_pow]
    dsimp only [V]
    ring
  rw [hvol] at hmass
  have hmass' : T ^ 2 ≤ C0 ^ 2 * (∫ x in ball x₀ R, (u x) ^ 2) / (R ^ d * V) :=
    (le_div_iff₀ (mul_pos (pow_pos hR _) hV)).mpr (by simpa only [mul_comm] using hmass)
  have htail : tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail x₀ (R / 2) (by positivity)
  have hcompare := tail_toReal_le_scaled_tail_of_radius_le s (7 * R / 128) (R / 2)
    hsmall hsmallHalf x₀ (fun z : SpaceTime d => u z.2) 0 hfiniteSmall
  have hratio : (R / 2) / (7 * R / 128) = (64 / 7 : ℝ) := by
    field_simp [hR.ne']
    ring
  rw [hratio] at hcompare
  change (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤ A * T at hcompare
  refine ⟨htail, ?_⟩
  calc
    (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ^ 2 ≤ (A * T) ^ 2 :=
      pow_le_pow_left₀ ENNReal.toReal_nonneg hcompare 2
    _ = A ^ 2 * T ^ 2 := mul_pow _ _ _
    _ ≤ A ^ 2 * (C0 ^ 2 * (∫ x in ball x₀ R, (u x) ^ 2) / (R ^ d * V)) :=
      mul_le_mul_of_nonneg_left hmass' (sq_nonneg A)
    _ = (A ^ 2 * C0 ^ 2 / V) * R ^ (-(d : ℝ)) *
        (∫ x in ball x₀ R, (u x) ^ 2) := by
      rw [Real.rpow_neg hR.le, Real.rpow_natCast]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
