/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarmonicReplacementL2
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionLiftMaximumPrinciple
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPhysicalTailBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailRadiusComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An L¹ tail bound for a one-phase interaction-lift minimum and its harmonic replacement. See
Ros-Oton–Weidner, lines 845–890. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic
open scoped ENNReal

private theorem tail_congr_ae_on_compl_ball
    {d : ℕ} (s R : ℝ) (x₀ : Space d) {f g : Space d → ℝ}
    (h : f =ᵐ[volume.restrict (ball x₀ R)ᶜ] g) :
    tail s R x₀ (fun z : SpaceTime d => f z.2) 0 =
      tail s R x₀ (fun z : SpaceTime d => g z.2) 0 := by
  unfold tail
  congr 1
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

private theorem integral_abs_le_sqrt_ball_mul_sqrt_sq
    {d : ℕ} (x₀ : Space d) {r : ℝ} (_hr : 0 < r) (f : Space d → ℝ)
    (hf : MemLp f 2 (volume.restrict (ball x₀ r))) :
    (∫ x in ball x₀ r, |f x|) ≤
      ((volume : Measure (Space d)).real (ball x₀ r)) ^ (1 / 2 : ℝ) *
        (∫ x in ball x₀ r, |f x| ^ 2) ^ (1 / 2 : ℝ) := by
  let μ : Measure (Space d) := volume.restrict (ball x₀ r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hf' : MemLp (fun x : Space d => |f x|) 2 μ := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hone : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := by
    simpa only [ENNReal.ofReal_ofNat] using
      (memLp_const (1 : ℝ) : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x => abs_nonneg (f x))
    (Filter.Eventually.of_forall fun _ => show (0 : ℝ) ≤ 1 by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hf')
    (by simpa only [ENNReal.ofReal_ofNat] using hone)
  have hcs' : (∫ x, |f x| ∂μ) ≤
      (∫ x, |f x| ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (μ.real Set.univ) ^ (1 / 2 : ℝ) := by
    simpa only [mul_one, Real.rpow_two, one_pow, integral_const, smul_eq_mul] using hcs
  calc
    (∫ x in ball x₀ r, |f x|) ≤
        (∫ x in ball x₀ r, |f x| ^ 2) ^ (1 / 2 : ℝ) *
          ((volume : Measure (Space d)).real (ball x₀ r)) ^ (1 / 2 : ℝ) := by
      simpa only [μ, measureReal_restrict_apply_univ] using hcs'
    _ = _ := by ring

private theorem tail_l1_bound_from_ae
    {d : ℕ} (x₀ : Space d) {r : ℝ} (_hr : 0 < r) (v : Space d → ℝ)
    (hv : IntegrableOn v (ball x₀ r) volume) (T C : ℝ) (_hT : 0 ≤ T)
    (hbound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ r),
      T ≤ C * v x) :
    (volume : Measure (Space d)).real (ball x₀ r) * T ≤
      C * (∫ x in ball x₀ r, v x) := by
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hi := integral_mono_ae (integrable_const T) (hv.const_mul C) hbound
  simpa only [integral_const, integral_const_mul, smul_eq_mul,
    Measure.real_def, Measure.restrict_apply_univ] using hi

private theorem onePhase_interaction_tail_scalar_normalize
    {d : ℕ} {s R M V Ctail Crep E mass T A : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hV : 0 < V)
    (hCtail : 0 < Ctail) (hCrep : 0 < Crep) (hA : 0 < A)
    (hE : 0 ≤ E) (hmass : 0 ≤ mass)
    (hbudget : E ≤ Crep * M * R ^ ((d : ℝ) + 2 * s))
    (hT : T ≤ Ctail *
      (mass / (V * R ^ d) + Real.sqrt E / Real.sqrt (V * R ^ d))) :
    A * T ≤ A * Ctail * max (1 / V) (Real.sqrt (Crep / V)) *
      (Real.sqrt M * R ^ s + R ^ (-(d : ℝ)) * mass) := by
  have hmass' : mass / (V * R ^ d) = (1 / V) * R ^ (-(d : ℝ)) * mass := by
    rw [Real.rpow_neg hR.le, Real.rpow_natCast]
    field_simp [hV.ne', (pow_ne_zero d hR.ne')]
  have hbudgetEq :
      (Crep / V * M * R ^ (2 * s)) * (V * R ^ d) =
        Crep * M * R ^ ((d : ℝ) + 2 * s) := by
    rw [Real.rpow_add hR, Real.rpow_natCast]
    field_simp [hV.ne']
  have hratio : E / (V * R ^ d) ≤ (Crep / V) * M * R ^ (2 * s) := by
    apply (div_le_iff₀ (mul_pos hV (pow_pos hR d))).2
    calc
      E ≤ Crep * M * R ^ ((d : ℝ) + 2 * s) := hbudget
      _ = (Crep / V * M * R ^ (2 * s)) * (V * R ^ d) := hbudgetEq.symm
  have hpow : (R ^ s) ^ 2 = R ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    ring
  let q : ℝ := Real.sqrt E / Real.sqrt (V * R ^ d)
  let p : ℝ := Real.sqrt (Crep / V) * Real.sqrt M * R ^ s
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp : 0 ≤ p := by
    dsimp [p]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg hR.le _)
  have hsq : q ^ 2 ≤ p ^ 2 := by
    dsimp only [q, p]
    rw [div_pow, Real.sq_sqrt hE,
      Real.sq_sqrt (mul_nonneg hV.le (pow_nonneg hR.le _)),
      mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hCrep.le hV.le),
      Real.sq_sqrt hM, hpow]
    exact hratio
  have hrootRatio :
      Real.sqrt E / Real.sqrt (V * R ^ d) ≤
        Real.sqrt (Crep / V) * Real.sqrt M * R ^ s := by
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hq,
      Real.sqrt_sq_eq_abs, abs_of_nonneg hp] at h
    exact h
  have hT' : T ≤ Ctail *
      ((1 / V) * (R ^ (-(d : ℝ)) * mass) +
        Real.sqrt (Crep / V) * (Real.sqrt M * R ^ s)) := by
    rw [hmass'] at hT
    simpa only [mul_assoc] using hT.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hrootRatio) hCtail.le)
  have hcoeff₁max : 1 / V ≤ max (1 / V) (Real.sqrt (Crep / V)) := le_max_left _ _
  have hcoeff₂max : Real.sqrt (Crep / V) ≤ max (1 / V) (Real.sqrt (Crep / V)) :=
    le_max_right _ _
  have hX : 0 ≤ Real.sqrt M * R ^ s :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hR.le _)
  have hY : 0 ≤ R ^ (-(d : ℝ)) * mass :=
    mul_nonneg (Real.rpow_nonneg hR.le _) hmass
  have hsum :
      (1 / V) * (R ^ (-(d : ℝ)) * mass) +
          Real.sqrt (Crep / V) * (Real.sqrt M * R ^ s) ≤
        max (1 / V) (Real.sqrt (Crep / V)) *
          (Real.sqrt M * R ^ s + R ^ (-(d : ℝ)) * mass) := by
    calc
      _ ≤ max (1 / V) (Real.sqrt (Crep / V)) * (R ^ (-(d : ℝ)) * mass) +
          max (1 / V) (Real.sqrt (Crep / V)) * (Real.sqrt M * R ^ s) :=
        add_le_add
          (mul_le_mul_of_nonneg_right hcoeff₁max hY)
          (mul_le_mul_of_nonneg_right hcoeff₂max hX)
      _ = _ := by ring
  calc
    A * T ≤ A * (Ctail *
        ((1 / V) * (R ^ (-(d : ℝ)) * mass) +
          Real.sqrt (Crep / V) * (Real.sqrt M * R ^ s))) :=
      mul_le_mul_of_nonneg_left hT' hA.le
    _ = A * Ctail *
        ((1 / V) * (R ^ (-(d : ℝ)) * mass) +
          Real.sqrt (Crep / V) * (Real.sqrt M * R ^ s)) := by ring
    _ ≤ A * Ctail *
        (max (1 / V) (Real.sqrt (Crep / V)) *
          (Real.sqrt M * R ^ s + R ^ (-(d : ℝ)) * mass)) :=
      mul_le_mul_of_nonneg_left hsum (mul_nonneg hA.le hCtail.le)
    _ = A * Ctail * max (1 / V) (Real.sqrt (Crep / V)) *
        (Real.sqrt M * R ^ s + R ^ (-(d : ℝ)) * mass) := by ring

private theorem onePhase_interaction_tail_divide {W T Ctail mass E : ℝ}
    (hWpos : 0 < W)
    (hTvol : W * T ≤ Ctail * (mass + W ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ))) :
    T ≤ Ctail * (mass / W + E ^ (1 / 2 : ℝ) / W ^ (1 / 2 : ℝ)) := by
  have hdiv : T ≤
      (Ctail * (mass + W ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ))) / W :=
    (le_div_iff₀ hWpos).2 (by simpa only [mul_comm] using hTvol)
  calc
    T ≤ (Ctail * (mass + W ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ))) / W := hdiv
    _ = Ctail * (mass / W + E ^ (1 / 2 : ℝ) / W ^ (1 / 2 : ℝ)) := by
      have hsqrtW : 0 < Real.sqrt W := Real.sqrt_pos.2 hWpos
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      field_simp [hsqrtW.ne', hWpos.ne']
      ring_nf
      simp only [Real.sq_sqrt hWpos.le]
      ring

/-- The actual one-phase minimum controls its L¹ tail. The constant is chosen
before the stationary kernel, domain, ball, phase parameter and lift. -/
theorem exists_interactionLift_onePhase_tail_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
        ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ Ω →
          ∀ (M : ℝ), 0 ≤ M → ∀ (u : InteractionLift d s Ω),
            (∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x) →
            (∀ z : InteractionLift d s Ω,
              (z : Space d → ℝ) =ᵐ[volume.restrict Ωᶜ] (u : Space d → ℝ) →
              (∫ y in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
                energyIntegrand (fun _ => K0) 0 u u y) +
                  M * (volume (Ω ∩ {x | 0 < u x})).toReal ≤
                (∫ y in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
                  energyIntegrand (fun _ => K0) 0 z z y) +
                  M * (volume (Ω ∩ {x | 0 < z x})).toReal) →
            tail s R x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
              (tail s R x₀ (fun z : SpaceTime d => u z.2) 0).toReal ≤
                C * (Real.sqrt M * R ^ s +
                  R ^ (-(d : ℝ)) * (∫ x in ball x₀ R, u x)) := by
  obtain ⟨Crep, hCrep, hreplacement⟩ :=
    exists_interactionLift_harmonicReplacement_l2 hd hs0 hs1 hlambda
  obtain ⟨Ctail, hCtail, htailFactory⟩ :=
    elliptic_stationary_physical_positive_tail_bound_exists
      hd hs0 hs1 hlambda hLambda
  let V : ℝ := (7 / 128 : ℝ) ^ d *
    (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let A : ℝ := (128 / 7 : ℝ) ^ (2 * s)
  have hV : 0 < V := by
    dsimp [V]
    exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 7 / 128) _)
      (unit_ball_volume_real_pos hd)
  have hA : 0 < A := by
    dsimp [A]
    exact Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 128 / 7) _
  have hInvV : 0 < 1 / V := one_div_pos.mpr hV
  let C : ℝ := A * Ctail * max (1 / V) (Real.sqrt (Crep / V))
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos hA hCtail)
      (lt_of_lt_of_le hInvV (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  intro K0 hK Ω hΩ hΩb x₀ R hR hball M hM u hu hminimum
  obtain ⟨v, w, hext, _, _, hform, _, _, _, herrorInt, _, herrorBulk⟩ :=
    hreplacement Lambda (fun _ => K0) hK hLambda 0 Ω hΩ hΩb
      x₀ R hR hball M hM u hu hminimum
  have hsmall : 0 < 7 * R / 128 := by positivity
  have hsmallR : 7 * R / 128 ≤ R := by nlinarith only [hR]
  have hsmallOmega : ball x₀ (7 * R / 128) ⊆ Ω :=
    (ball_subset_ball hsmallR).trans hball
  have huExterior :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ, 0 ≤ u x :=
    ae_restrict_of_ae hu
  have hvExterior :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ, 0 ≤ v x := by
    filter_upwards [hext, huExterior] with x hx hxnonneg
    rw [hx]
    exact hxnonneg
  let vBall : InteractionLift d s (ball x₀ R) := {
    toFun := (v : Space d → ℝ)
    localEnergy := v.localEnergy.mono hball (Set.subset_univ _)
    tail := v.tail
  }
  have hvNonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ vBall x :=
    interactionLift_nonnegative_of_harmonic hd hs0 hK hlambda hLambda 0
      (ball x₀ R) isOpen_ball isBounded_ball vBall hvExterior hform
  have hphysical := htailFactory x₀ (7 * R / 16) (by positivity) K0 hK
  rw [show 16 * (7 * R / 16) / 7 = R by ring,
    show (7 * R / 16) / 8 = 7 * R / 128 by ring] at hphysical
  obtain ⟨hfiniteSmall, hboundSmall⟩ := hphysical vBall hform hvNonneg
  change tail s (7 * R / 128) x₀
    (fun z : SpaceTime d => (v : Space d → ℝ) z.2) 0 < ∞ at hfiniteSmall
  let T : ℝ := (tail s (7 * R / 128) x₀
    (fun z : SpaceTime d => (v : Space d → ℝ) z.2) 0).toReal
  change ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (7 * R / 128)),
    T ≤ Ctail * v x at hboundSmall
  have hratio : R / (7 * R / 128) = (128 / 7 : ℝ) := by
    field_simp [hR.ne']
  have hcompare := tail_toReal_le_scaled_tail_of_radius_le s (7 * R / 128) R
    hsmall hsmallR x₀ (fun z : SpaceTime d => (v : Space d → ℝ) z.2) 0 hfiniteSmall
  rw [hratio] at hcompare
  change (tail s R x₀ (fun z : SpaceTime d => (v : Space d → ℝ) z.2) 0).toReal ≤
    A * T at hcompare
  have huOuterLocal : MemLocalEnergy s (ball x₀ R) (ball x₀ R) (u : Space d → ℝ) :=
    u.localEnergy.mono hball (Set.subset_univ _)
  have huOuterInt : IntegrableOn (u : Space d → ℝ) (ball x₀ R) volume :=
    integrableOn_ball_of_memLocalEnergy hR huOuterLocal
  have huSmallLocal :
      MemLocalEnergy s (ball x₀ (7 * R / 128)) (ball x₀ (7 * R / 128))
        (u : Space d → ℝ) :=
    u.localEnergy.mono hsmallOmega (Set.subset_univ _)
  have hvSmallLocal :
      MemLocalEnergy s (ball x₀ (7 * R / 128)) (ball x₀ (7 * R / 128))
        (v : Space d → ℝ) :=
    v.localEnergy.mono hsmallOmega (Set.subset_univ _)
  have huSmallInt : IntegrableOn (u : Space d → ℝ) (ball x₀ (7 * R / 128)) volume :=
    integrableOn_ball_of_memLocalEnergy hsmall huSmallLocal
  have hvSmallInt : IntegrableOn (v : Space d → ℝ) (ball x₀ (7 * R / 128)) volume :=
    integrableOn_ball_of_memLocalEnergy hsmall hvSmallLocal
  let μ : Measure (Space d) := volume.restrict (ball x₀ (7 * R / 128))
  have huSmallLp : MemLp (u : Space d → ℝ) 2 μ :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono hsmallOmega le_rfl)
  have hvSmallLp : MemLp (v : Space d → ℝ) 2 μ :=
    v.localEnergy.2.1.mono_measure (Measure.restrict_mono hsmallOmega le_rfl)
  have hdiffSmallLp : MemLp (fun x : Space d => u x - v x) 2 μ :=
    huSmallLp.sub hvSmallLp
  have hdiffSmallInt :
      IntegrableOn (fun x : Space d => |u x - v x|)
        (ball x₀ (7 * R / 128)) volume :=
    (huSmallInt.sub hvSmallInt).abs
  have hpointwise (x : Space d) : v x ≤ u x + |u x - v x| := by
    calc
      v x = u x - (u x - v x) := by ring
      _ ≤ u x + |u x - v x| := by linarith [neg_le_abs (u x - v x)]
  have hvMass :
      (∫ x in ball x₀ (7 * R / 128), v x) ≤
        (∫ x in ball x₀ (7 * R / 128), u x) +
          (∫ x in ball x₀ (7 * R / 128), |u x - v x|) := by
    calc
      _ ≤ ∫ x in ball x₀ (7 * R / 128), u x + |u x - v x| :=
        integral_mono_ae hvSmallInt (huSmallInt.add hdiffSmallInt)
          (Filter.Eventually.of_forall hpointwise)
      _ = _ := integral_add huSmallInt hdiffSmallInt
  have hmassSmallLe :
      (∫ x in ball x₀ (7 * R / 128), u x) ≤ (∫ x in ball x₀ R, u x) :=
    integral_mono_measure (Measure.restrict_mono (ball_subset_ball hsmallR) le_rfl)
      (ae_restrict_of_ae hu) huOuterInt
  have herrorSmall :
      (∫ x in ball x₀ (7 * R / 128), |u x - v x| ^ 2) ≤
        (∫ x : Space d, |u x - v x| ^ 2) :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => sq_nonneg (|u x - v x|)) herrorInt
  have hdelta := integral_abs_le_sqrt_ball_mul_sqrt_sq x₀ hsmall
    (fun x : Space d => u x - v x) hdiffSmallLp
  have hdeltaBound :
      (∫ x in ball x₀ (7 * R / 128), |u x - v x|) ≤
        ((volume : Measure (Space d)).real (ball x₀ (7 * R / 128))) ^
            (1 / 2 : ℝ) * (∫ x : Space d, |u x - v x| ^ 2) ^
              (1 / 2 : ℝ) := by
    exact hdelta.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (integral_nonneg fun x => sq_nonneg (|u x - v x|)) herrorSmall
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  let W : ℝ := (volume : Measure (Space d)).real (ball x₀ (7 * R / 128))
  let mass : ℝ := ∫ x in ball x₀ R, u x
  let E : ℝ := ∫ x : Space d, |u x - v x| ^ 2
  have hWvol : W = V * R ^ d := by
    dsimp [W, V]
    rw [ball_volume_real_eq_radius_pow hd x₀ hsmall,
      show 7 * R / 128 = R * (7 / 128 : ℝ) by ring, mul_pow]
    ring
  have hWpos : 0 < W := by
    rw [hWvol]
    exact mul_pos hV (pow_pos hR _)
  have hmassNonneg : 0 ≤ mass := by
    dsimp [mass]
    exact integral_nonneg_of_ae (ae_restrict_of_ae hu)
  have hE_nonneg : 0 ≤ E := by
    dsimp [E]
    exact integral_nonneg fun x => sq_nonneg (|u x - v x|)
  have hEbudget : E ≤ Crep * M * R ^ ((d : ℝ) + 2 * s) := by
    simpa only [E] using herrorBulk
  have hVmass :
      (∫ x in ball x₀ (7 * R / 128), v x) ≤ mass + W ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
    calc
      (∫ x in ball x₀ (7 * R / 128), v x) ≤
          (∫ x in ball x₀ (7 * R / 128), u x) +
            (∫ x in ball x₀ (7 * R / 128), |u x - v x|) := hvMass
      _ ≤ mass + W ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ) := by
        dsimp [mass, E, W]
        exact add_le_add hmassSmallLe hdeltaBound
  have htailMass := tail_l1_bound_from_ae x₀ hsmall (v : Space d → ℝ)
    hvSmallInt T Ctail ENNReal.toReal_nonneg hboundSmall
  have htailMassW : W * T ≤ Ctail * (∫ x in ball x₀ (7 * R / 128), v x) := by
    simpa only [W] using htailMass
  have hTvol :
      W * T ≤ Ctail * (mass + W ^ (1 / 2 : ℝ) * E ^ (1 / 2 : ℝ)) :=
    htailMassW.trans (mul_le_mul_of_nonneg_left hVmass hCtail.le)
  have hTnormalized := onePhase_interaction_tail_divide hWpos hTvol
  have hTnormalized' : T ≤ Ctail *
      (mass / (V * R ^ d) + Real.sqrt E / Real.sqrt (V * R ^ d)) := by
    simpa only [hWvol, Real.sqrt_eq_rpow] using hTnormalized
  have hscalar := onePhase_interaction_tail_scalar_normalize hR hM hV hCtail hCrep
    hA hE_nonneg hmassNonneg hEbudget hTnormalized'
  have htailEq := tail_congr_ae_on_compl_ball s R x₀ hext
  have hfiniteTail : tail s R x₀ (fun z : SpaceTime d => u z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail x₀ R hR
  refine ⟨hfiniteTail, ?_⟩
  rw [← htailEq]
  calc
    (tail s R x₀ (fun z : SpaceTime d => (v : Space d → ℝ) z.2) 0).toReal ≤
        A * T := hcompare
    _ ≤ C * (Real.sqrt M * R ^ s +
        R ^ (-(d : ℝ)) * (∫ x in ball x₀ R, u x)) := by
      simpa only [C, mass] using hscalar

end MathLeanDirichletHeatKernelBounds.Internal
