/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryLocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTailL2Bound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EllipticPhysicalInteriorHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A local L²-to-`C^s` estimate for nonnegative stationary interaction lifts, using the local
upper bound and L² tail control. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem stationaryLocalL2_eLpNorm_two_toReal_sq_eq_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) (hg : MemLp g 2 μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg fun x => sq_nonneg ‖g x‖

-- Reduce the inclusion at its Hs carrier before applying toL2 or energyForm.
private theorem stationaryLocalL2_zero_mono_coe
    {d : ℕ} {s : ℝ} {D E : Set (Space d)}
    (hDE : D ⊆ E) (p : HsZero d s D) :
    (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

private theorem stationary_scaled_L2_mass_le
    (d : ℕ) {R N A : ℝ} (hR : 0 < R) (hN : 0 ≤ N) (hA : 0 ≤ A)
    (hmass : N ^ 2 ≤ A ^ 2 * R ^ d) : R ^ (-(d : ℝ) / 2) * N ≤ A := by
  have hcoefSq : (R ^ (-(d : ℝ) / 2)) ^ 2 = R ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    ring
  have hcancel : R ^ (-(d : ℝ)) * R ^ d = 1 := by
    rw [← Real.rpow_natCast R d, ← Real.rpow_add hR]
    rw [show -(d : ℝ) + (d : ℝ) = 0 by ring, Real.rpow_zero]
  have hL2sq : (R ^ (-(d : ℝ) / 2) * N) ^ 2 ≤ A ^ 2 := by
    calc
      _ = R ^ (-(d : ℝ)) * N ^ 2 := by rw [mul_pow, hcoefSq]
      _ ≤ R ^ (-(d : ℝ)) * (A ^ 2 * R ^ d) :=
        mul_le_mul_of_nonneg_left hmass
          (Real.rpow_nonneg hR.le _)
      _ = A ^ 2 := by
        calc
          _ = A ^ 2 * (R ^ (-(d : ℝ)) * R ^ d) := by ring
          _ = _ := by rw [hcancel, mul_one]
  have hL2term : R ^ (-(d : ℝ) / 2) * N ≤ A :=
    (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hR.le _) hN)
      hA).1 hL2sq
  exact hL2term

/-- Actual nonnegative stationary harmonic lifts with local square mass have
a C^s representative on a fixed inner ball. The constants precede the
kernel, geometry, lift, and mass amplitude. -/
theorem elliptic_stationary_local_l2_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1 / 16 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ x₀ : Space d, ∀ R : ℝ, 0 < R →
      ∀ u : InteractionLift d s (ball x₀ R),
        (∀ p : HsZero d s (ball x₀ R),
          energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
        ∀ A : ℝ, 0 ≤ A →
        (∫ x in ball x₀ R, (u x) ^ 2) ≤ A ^ 2 * R ^ d →
        ∃ w : {x : Space d // x ∈ ball x₀ (rho * R)} → ℝ,
          Continuous w ∧
          (∀ᵐ x : {x : Space d // x ∈ ball x₀ (rho * R)}
            ∂(volume : Measure (Space d)).comap Subtype.val,
            u x.val = w x) ∧
          ∀ x y, |w x - w y| ≤
            C * A * (‖x.val - y.val‖ / R) ^ s := by
  obtain ⟨rhoP, CH, hrhoP, hrhoPsmall, hCH, hphysical⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.elliptic_physical_interior_holder_exists
      hd hs hs1 hlower hupper
  obtain ⟨CL, hCL, hlocalFactory⟩ :=
    elliptic_stationary_local_bound_exists hd hs hs1 hlower hupper
  obtain ⟨CT, hCT, htailFactory⟩ :=
    elliptic_stationary_tail_sq_le_l2_exists hd hs hs1 hlower hupper
  let Dtail : ℝ := Real.sqrt (CT * (2 : ℝ) ^ d)
  let F : ℝ := 1 + (2 : ℝ) ^ (2 * s) * Dtail
  let B : ℝ := CL * F + Dtail
  let rho : ℝ := rhoP / 4
  let C : ℝ := CH * B * (4 : ℝ) ^ s
  have hDtail : 0 < Dtail := by
    dsimp [Dtail]
    apply Real.sqrt_pos.2
    exact mul_pos hCT (pow_pos (by norm_num) d)
  have hF : 0 < F := by
    dsimp [F]
    positivity
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hrho : 0 < rho := by
    dsimp [rho]
    exact div_pos hrhoP (by norm_num)
  have hrhoSmall : rho ≤ (1 / 16 : ℝ) := by
    dsimp [rho]
    linarith
  have hCfinal : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨rho, C, hrho, hrhoSmall, hCfinal, ?_⟩
  intro K0 hK htrans x₀ R hR u hform hnonneg A hA hmass
  let S : ℝ := 2 * (R / 4)
  have hS : S = R / 2 := by
    dsimp [S]
    ring
  have hSpos : 0 < S := by
    rw [hS]
    positivity
  have hSleR : S ≤ R := by
    rw [hS]
    linarith
  have hchild : ball x₀ S ⊆ ball x₀ R := ball_subset_ball hSleR
  let v : InteractionLift d s (ball x₀ S) :=
    ⟨(u : Space d → ℝ), u.localEnergy.mono hchild Set.Subset.rfl, u.tail⟩
  have hvfun : (v : Space d → ℝ) = (u : Space d → ℝ) := rfl
  have hformV : ∀ p : HsZero d s (ball x₀ S),
      energyForm (fun _ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    rw [hvfun]
    have heq := congrArg
      (fun q : Hs d s => energyForm (fun _ => K0) 0
        (u : Space d → ℝ) (Hs.toL2 s q))
      (stationaryLocalL2_zero_mono_coe hchild p)
    exact heq.symm.trans (hform (HsZero.mono s hchild p))
  have hhalfParent : ball x₀ (R / 2) ⊆ ball x₀ R :=
    ball_subset_ball (by linarith)
  have hmassSmall :
      (∫ x in ball x₀ (R / 2), (u x) ^ 2) ≤ A ^ 2 * R ^ d := by
    calc
      _ ≤ ∫ x in ball x₀ R, (u x) ^ 2 :=
        integral_mono_measure (Measure.restrict_mono hhalfParent le_rfl)
          (Filter.Eventually.of_forall fun x => sq_nonneg (u x))
          u.localEnergy.2.1.integrable_sq
      _ ≤ _ := hmass
  let N : ℝ :=
    (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x₀ R))).toReal
  have hNsq : N ^ 2 = ∫ x in ball x₀ R, (u x) ^ 2 := by
    simpa only [N] using
      stationaryLocalL2_eLpNorm_two_toReal_sq_eq_integral_sq
        (u : Space d → ℝ) u.localEnergy.2.1
  have hL2term := stationary_scaled_L2_mass_le d hR ENNReal.toReal_nonneg hA
    (hNsq.trans_le hmass)
  have hlocal := hlocalFactory K0 hK x₀ R hR u hform
  obtain ⟨_, hlocalAE⟩ := hlocal
  have hlocalAES : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ S),
      u x ≤ CL * (R ^ (-(d : ℝ) / 2) * N +
        (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal) := by
    simpa only [hS, N] using hlocalAE
  obtain ⟨hTailFiniteS, hTailSqS⟩ :=
    htailFactory x₀ S hSpos K0 hK v hformV hnonneg
  have hRquarter : 0 < R / 4 := by positivity
  have hTailFiniteQuarter :
      tail s (R / 4) x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ := by
    simpa only [hvfun, hS, show (R / 2) / 2 = R / 4 by ring] using hTailFiniteS
  have hTailSqQuarter :
      (tail s (R / 4) x₀ (fun z : SpaceTime d => u z.2) 0).toReal ^ 2 ≤
        CT * (R / 2) ^ (-(d : ℝ)) *
          (∫ x in ball x₀ (R / 2), (u x) ^ 2) := by
    simpa only [hvfun, hS, show (R / 2) / 2 = R / 4 by ring] using hTailSqS
  have hratio : (R / 2) ^ (-(d : ℝ)) * R ^ d = (2 : ℝ) ^ d := by
    rw [Real.rpow_neg (by positivity : 0 ≤ R / 2), Real.rpow_natCast, div_pow]
    field_simp [ne_of_gt hR, pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0)]
  let T : ℝ := (tail s (R / 4) x₀ (fun z : SpaceTime d => u z.2) 0).toReal
  have hTailSq : T ^ 2 ≤ CT * (2 : ℝ) ^ d * A ^ 2 := by
    calc
      _ ≤ CT * (R / 2) ^ (-(d : ℝ)) *
          (∫ x in ball x₀ (R / 2), (u x) ^ 2) := by
        simpa only [T] using hTailSqQuarter
      _ ≤ CT * (R / 2) ^ (-(d : ℝ)) * (A ^ 2 * R ^ d) :=
        mul_le_mul_of_nonneg_left hmassSmall
          (mul_nonneg hCT.le (Real.rpow_nonneg (by positivity) _))
      _ = CT * (2 : ℝ) ^ d * A ^ 2 := by
        calc
          _ = CT * A ^ 2 * ((R / 2) ^ (-(d : ℝ)) * R ^ d) := by ring
          _ = _ := by rw [hratio]; ring
  have hTnonneg : 0 ≤ T := by
    dsimp [T]
    exact ENNReal.toReal_nonneg
  have hDtailSq : Dtail ^ 2 = CT * (2 : ℝ) ^ d := by
    dsimp [Dtail]
    rw [Real.sq_sqrt (le_of_lt (mul_pos hCT (pow_pos (by norm_num) d)))]
  have hTbound : T ≤ Dtail * A :=
    (sq_le_sq₀ hTnonneg (mul_nonneg hDtail.le hA)).1
      (hTailSq.trans_eq (by rw [mul_pow, hDtailSq]))
  have hTailCompare := tail_toReal_le_scaled_tail_of_radius_le s
    (R / 4) (R / 2) hRquarter (by linarith) x₀
    (fun z : SpaceTime d => u z.2) 0 hTailFiniteQuarter
  have hTailRadiusRatio : (R / 2) / (R / 4) = 2 := by
    field_simp [ne_of_gt hR]
    ring
  rw [hTailRadiusRatio] at hTailCompare
  let M : ℝ := CL * F * A
  have hAmp : M + T ≤ B * A := by
    change CL * F * A + T ≤ B * A
    calc
      _ ≤ CL * F * A + Dtail * A := add_le_add le_rfl hTbound
      _ = B * A := by dsimp [B]; ring
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    positivity
  have hlocalAEabs : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ S),
      |u x| ≤ M := by
    filter_upwards [ae_restrict_of_ae hnonneg, hlocalAES] with x hxpos hxbound
    rw [abs_of_nonneg hxpos]
    calc
      u x ≤ CL * (R ^ (-(d : ℝ) / 2) * N +
          (tail s (R / 2) x₀ (fun z : SpaceTime d => u z.2) 0).toReal) := hxbound
      _ ≤ CL * (A + (2 : ℝ) ^ (2 * s) * (Dtail * A)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hL2term (hTailCompare.trans
            (mul_le_mul_of_nonneg_left hTbound (Real.rpow_nonneg (by norm_num) _))))
          (le_trans (by norm_num : (0 : ℝ) ≤ 1) hCL)
      _ = M := by
        dsimp [M, F]
        ring
  obtain ⟨wP, hwPcont, hwPae, hwPbound⟩ :=
    hphysical K0 hK htrans x₀ (R / 4) hRquarter v hformV M hMnonneg
      hlocalAEabs
  have hRad : rho * R = rhoP * (R / 4) := by
    dsimp [rho]
    ring
  rw [hRad]
  refine ⟨wP, hwPcont, ?_, ?_⟩
  · simpa only [hvfun] using hwPae
  · intro x y
    have hPbound := hwPbound x y
    have hscaleDist : ‖x.val - y.val‖ / (R / 4) =
        4 * (‖x.val - y.val‖ / R) := by
      field_simp [ne_of_gt hR]
    calc
      _ ≤ CH * (M + T) * (‖x.val - y.val‖ / (R / 4)) ^ s := by
        simpa only [hvfun, T] using hPbound
      _ = CH * (M + T) *
          ((4 : ℝ) ^ s * (‖x.val - y.val‖ / R) ^ s) := by
        rw [hscaleDist, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4)
          (div_nonneg (norm_nonneg _) hR.le)]
      _ ≤ CH * (B * A) *
          ((4 : ℝ) ^ s * (‖x.val - y.val‖ / R) ^ s) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hAmp hCH.le)
          (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _))
      _ = C * A * (‖x.val - y.val‖ / R) ^ s := by
        dsimp [C]
        ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
