/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryLocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailSplit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stationary local bound and a buffered tail split yield a child-scale estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem child_local_l2_le_sqrt_mass
    {d : ℕ} (u : Space d → ℝ) (μ ν : Measure (Space d))
    (hμν : μ ≤ ν) (hu : MemLp u 2 μ) (hi : Integrable u ν)
    (hnonneg : ∀ᵐ x ∂ν, 0 ≤ u x) (F : ℝ) (hF : 0 ≤ F)
    (hupper : ∀ᵐ x ∂μ, u x ≤ F) :
    (eLpNorm u 2 μ).toReal ≤ Real.sqrt (F * ∫ x, u x ∂ν) := by
  have hnonnegμ : ∀ᵐ x ∂μ, 0 ≤ u x := ae_mono hμν hnonneg
  have hsqInt : Integrable (fun x => u x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hu.integrable_sq
  have hsqLe : ∀ᵐ x ∂μ, u x ^ 2 ≤ F * u x := by
    filter_upwards [hnonnegμ, hupper] with x hx hxF
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hxF hx
  have hmassLe : (∫ x, u x ∂μ) ≤ ∫ x, u x ∂ν :=
    integral_mono_measure hμν hnonneg hi
  have hsqMass : (∫ x, u x ^ 2 ∂μ) ≤ F * ∫ x, u x ∂ν := by
    calc
      _ ≤ ∫ x, F * u x ∂μ :=
        integral_mono_ae hsqInt ((hi.mono_measure hμν).const_mul F) hsqLe
      _ = F * ∫ x, u x ∂μ := integral_const_mul F _
      _ ≤ _ := mul_le_mul_of_nonneg_left hmassLe hF
  have hnorm : eLpNorm u 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, u x ^ 2 ∂μ)) := by
    have h := hu.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hsqMass

private theorem child_local_absorb (A B T : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) :
    A + B * T ≤ (1 + B) * (A + T) := by
  calc
    _ ≤ A + B * T + (T + B * A) :=
      le_add_of_nonneg_right (add_nonneg hT (mul_nonneg hB hA))
    _ = _ := by ring

-- Reduce the inclusion at its Hs carrier, before applying toL2 or energyForm.
private theorem child_local_zero_mono_coe
    {d : ℕ} {s : ℝ} {D E : Set (Space d)}
    (hDE : D ⊆ E) (p : HsZero d s D) :
    (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

-- Keep the domain-indexed lift inside this transport lemma, and use explicit
-- equalities at the function and Hs carriers for its two coercion transports.
private theorem child_local_pointwise_restrict
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (K0 : Space d → Space d → ℝ≥0∞) (C : ℝ)
    (x : Space d) (R : ℝ) (hR : 0 < R)
    (u : InteractionLift d s D) (hchild : ball x R ⊆ D)
    (hform : ∀ p : HsZero d s D,
      energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (hc : ContinuousOn (u : Space d → ℝ) (ball x (R / 2)))
    (hpointwise : ∀ v : InteractionLift d s (ball x R),
      (∀ p : HsZero d s (ball x R),
        energyForm (fun _ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
      ContinuousOn (v : Space d → ℝ) (ball x (R / 2)) →
      ∀ y ∈ ball x (R / 2),
        v y ≤ C *
          (R ^ (-(d : ℝ) / 2) *
            (eLpNorm (v : Space d → ℝ) 2 (volume.restrict (ball x R))).toReal +
            (tail s (R / 2) x (fun z : SpaceTime d => v z.2) 0).toReal)) :
    u x ≤ C *
      (R ^ (-(d : ℝ) / 2) *
        (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x R))).toReal +
        (tail s (R / 2) x (fun z : SpaceTime d => u z.2) 0).toReal) := by
  let v : InteractionLift d s (ball x R) :=
    ⟨(u : Space d → ℝ), u.localEnergy.mono hchild Set.Subset.rfl, u.tail⟩
  have hvfun : (v : Space d → ℝ) = (u : Space d → ℝ) := rfl
  have hv : ∀ p : HsZero d s (ball x R),
      energyForm (fun _ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    rw [hvfun]
    have heq := congrArg
      (fun q : Hs d s => energyForm (fun _ => K0) 0
        (u : Space d → ℝ) (Hs.toL2 s q))
      (child_local_zero_mono_coe hchild p)
    exact heq.symm.trans (hform (HsZero.mono s hchild p))
  have hvc : ContinuousOn (v : Space d → ℝ) (ball x (R / 2)) := by
    rw [hvfun]
    exact hc
  have hx : x ∈ ball x (R / 2) := by
    rw [Metric.mem_ball, dist_self]
    exact half_pos hR
  have hbound := hpointwise v hv hvc x hx
  rw [hvfun] at hbound
  exact hbound

private theorem buffered_tail_toReal_le
    {X Y : ℝ≥0∞} {a L b B : ℝ}
    (ha : 0 ≤ a) (hL : 0 ≤ L) (hB : 0 ≤ B) (hb : b ≤ B) (hY : Y < ∞)
    (hX : X ≤ ENNReal.ofReal a * ENNReal.ofReal L + ENNReal.ofReal b * Y) :
    X.toReal ≤ a * L + B * Y.toReal := by
  have hbound : X ≤ ENNReal.ofReal (a * L + B * Y.toReal) := by
    calc
      _ ≤ ENNReal.ofReal a * ENNReal.ofReal L + ENNReal.ofReal B * Y :=
        hX.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal hb) (by simp)))
      _ = ENNReal.ofReal a * ENNReal.ofReal L + ENNReal.ofReal B * ENNReal.ofReal Y.toReal := by
        rw [ENNReal.ofReal_toReal hY.ne]
      _ = _ := by
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hB,
          ← ENNReal.ofReal_add (mul_nonneg ha hL) (mul_nonneg hB ENNReal.toReal_nonneg)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg ha hL) (mul_nonneg hB ENNReal.toReal_nonneg)))

/-- A stationary solution has the child estimate needed for radius iteration,
with the true fixed-ball mass and ordinary tail. The data bound is an explicit
conditional input on the outer ball. -/
theorem elliptic_stationary_child_local_estimate_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : InteractionLift d s (ball (0 : Space d) (16 / 7 : ℝ))),
      (∀ p : HsZero d s (ball (0 : Space d) (16 / 7 : ℝ)),
        energyForm (fun _ => K0) 0 u
          (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ᵐ y ∂(volume : Measure (Space d)), 0 ≤ u y) →
      ContinuousOn (u : Space d → ℝ) (ball (0 : Space d) 1) →
      ∀ rho sigma : ℝ, (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 →
      ∀ F : ℝ, 0 ≤ F →
      (∀ y ∈ ball (0 : Space d) (sigma / 4), u y ≤ F) →
        let L : ℝ := ∫ y in ball (0 : Space d) (9 / 20 : ℝ), u y
        let T : ℝ :=
          (tail s (1 / 8 : ℝ) (0 : Space d)
            (fun z : SpaceTime d => u z.2) 0).toReal
        Integrable (u : Space d → ℝ)
            (volume.restrict (ball (0 : Space d) (9 / 20 : ℝ))) ∧
          0 ≤ L ∧
          tail s (1 / 8 : ℝ) (0 : Space d)
            (fun z : SpaceTime d => u z.2) 0 < ∞ ∧
          ∀ x ∈ closedBall (0 : Space d) (rho / 4),
            u x ≤ C *
              (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (F * L) +
                ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + T) := by
  obtain ⟨C₀, hC₀, hpointwise⟩ :=
    elliptic_stationary_local_pointwise_bound_exists hd hs0 hs1 hlambda hLambda
  let B : ℝ := (4 / 9 : ℝ) ^ (-((d : ℝ) + 2 * s)) *
    (1 / 8 : ℝ) ^ (-2 * s)
  have hB : 0 < B := by
    dsimp only [B]
    positivity
  refine ⟨C₀ * (1 + B), mul_pos (by linarith only [hC₀]) (by linarith only [hB]), ?_⟩
  intro K0 hK u hform hnonneg hcontinuous rho sigma hrho hrs hsigma F hF hupper
  let L : ℝ := ∫ y in ball (0 : Space d) (9 / 20 : ℝ), (u : Space d → ℝ) y
  let T : ℝ := (tail s (1 / 8 : ℝ) (0 : Space d)
    (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal
  let Bmass : Set (Space d) := ball (0 : Space d) (9 / 20 : ℝ)
  have hmassParent : Bmass ⊆ ball (0 : Space d) (16 / 7 : ℝ) := by
    dsimp only [Bmass]
    exact ball_subset_ball (by norm_num)
  have huMassL2 : MemLp (u : Space d → ℝ) 2 (volume.restrict Bmass) :=
    u.localEnergy.2.1.mono_measure (Measure.restrict_mono hmassParent le_rfl)
  let μmass : Measure (Space d) := volume.restrict Bmass
  let : IsFiniteMeasure μmass := by
    dsimp only [μmass, Bmass]
    exact isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have huMassInt : Integrable (u : Space d → ℝ) μmass :=
    huMassL2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hnonnegMass : ∀ᵐ y ∂μmass, 0 ≤ (u : Space d → ℝ) y :=
    ae_restrict_of_ae hnonneg
  have hL : 0 ≤ L := integral_nonneg_of_ae hnonnegMass
  have hmassLintegral :
      (∫⁻ y in Bmass, ENNReal.ofReal |(u : Space d → ℝ) y|) = ENNReal.ofReal L := by
    calc
      _ = ∫⁻ y in Bmass, ENNReal.ofReal ((u : Space d → ℝ) y) := by
        apply lintegral_congr_ae
        filter_upwards [hnonnegMass] with y hy
        rw [abs_of_nonneg hy]
      _ = ENNReal.ofReal (∫ y in Bmass, (u : Space d → ℝ) y) :=
        (ofReal_integral_eq_lintegral_ofReal huMassInt hnonnegMass).symm
      _ = ENNReal.ofReal L := rfl
  have hfixedTail : tail s (1 / 8 : ℝ) (0 : Space d)
      (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 u.tail (0 : Space d)
      (1 / 8 : ℝ) (by norm_num)
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hSigmaMass : ball (0 : Space d) (sigma / 4) ⊆ Bmass := by
    dsimp only [Bmass]
    apply ball_subset_ball
    nlinarith only [hsigma]
  refine ⟨huMassInt, hL, hfixedTail, ?_⟩
  intro x hx
  have hx0 : dist x (0 : Space d) ≤ rho / 4 := by
    simpa only [Metric.mem_closedBall] using hx
  have hxQuarter : dist x (0 : Space d) ≤ 1 / 4 := by
    calc
      _ ≤ rho / 4 := hx0
      _ ≤ 1 / 4 := by nlinarith only [hrs, hsigma]
  let R : ℝ := (sigma - rho) / 4
  let r : ℝ := (sigma - rho) / 8
  have hR : 0 < R := by
    dsimp only [R]
    positivity
  have hr : 0 < r := by
    dsimp only [r]
    positivity
  have hRhalf : R / 2 = r := by
    dsimp only [R, r]
    ring
  have hrR : r ≤ R := by
    dsimp only [r, R]
    linarith
  have hrOne : r ≤ 1 := by
    dsimp only [r]
    nlinarith only [hsigma, hrho]
  have hRpow : R ^ (-(d : ℝ) / 2) ≤ r ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos hr hrR (by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith)
  have hrPowOne : r ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one hr.le hrOne (by positivity)
  have hbufferDelta :
      ((9 / 20 : ℝ) - 1 / 4) / (9 / 20) = 4 / 9 := by
    norm_num
  have hbufferCoeff :
      r ^ (2 * s) * (4 / 9 : ℝ) ^ (-((d : ℝ) + 2 * s)) *
        (1 / 8 : ℝ) ^ (-2 * s) ≤ B := by
    have hbufferNonneg : 0 ≤
        (4 / 9 : ℝ) ^ (-((d : ℝ) + 2 * s)) *
          (1 / 8 : ℝ) ^ (-2 * s) := by positivity
    calc
      _ = r ^ (2 * s) * ((4 / 9 : ℝ) ^ (-((d : ℝ) + 2 * s)) *
          (1 / 8 : ℝ) ^ (-2 * s)) := by ring
      _ ≤ 1 * ((4 / 9 : ℝ) ^ (-((d : ℝ) + 2 * s)) *
          (1 / 8 : ℝ) ^ (-2 * s)) :=
        mul_le_mul_of_nonneg_right hrPowOne hbufferNonneg
      _ = B := by simp only [one_mul, B]
  have hchildSigma : ball x R ⊆ ball (0 : Space d) (sigma / 4) :=
    ball_subset_ball' (by dsimp only [R]; linarith only [hx0])
  have hchildMass : ball x R ⊆ Bmass := hchildSigma.trans hSigmaMass
  have hchildParent : ball x R ⊆ ball (0 : Space d) (16 / 7 : ℝ) := by
    exact hchildSigma.trans (ball_subset_ball (by nlinarith only [hsigma]))
  have hinnerOne : ball x (R / 2) ⊆ ball (0 : Space d) 1 := by
    exact (ball_subset_ball (by rw [hRhalf]; exact hrR)).trans
      (hchildSigma.trans (ball_subset_ball (by nlinarith only [hsigma])))
  have hchildAtX := child_local_pointwise_restrict K0 C₀ x R hR u
    hchildParent hform (hcontinuous.mono hinnerOne)
    (fun v hv hc => (hpointwise K0 hK x R hR v hv hc).2)
  rw [hRhalf] at hchildAtX
  have hchildUpper : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x R),
      u y ≤ F := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hupper y (hchildSigma hy)
  have hchildNormBound :
      (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x R))).toReal ≤
        Real.sqrt (F * L) :=
    child_local_l2_le_sqrt_mass (u : Space d → ℝ)
      (volume.restrict (ball x R)) μmass
      (Measure.restrict_mono hchildMass le_rfl)
      (u.localEnergy.2.1.mono_measure (Measure.restrict_mono hchildParent le_rfl))
      huMassInt hnonnegMass F hF hchildUpper
  have hcenterNorm : ‖x - (0 : Space d)‖ ≤ 1 / 4 := by
    simpa only [dist_eq_norm] using hxQuarter
  have hsplit := tail_le_buffered_center_split_add_ball_mass
    s r (1 / 8 : ℝ) (1 / 4 : ℝ) (9 / 20 : ℝ)
    hs0 hr (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (1 / 4 : ℝ) < 9 / 20)
    (by norm_num : (1 / 8 : ℝ) ≤ 9 / 20)
    (0 : Space d) x hcenterNorm
    (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0
  rw [hbufferDelta, hmassLintegral] at hsplit
  let a : ℝ := r ^ (-(d : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg hr.le _
  have hsplitReal : (tail s r x (fun z : SpaceTime d => u z.2) 0).toReal ≤ a * L + B * T :=
    buffered_tail_toReal_le ha hL hB.le hbufferCoeff hfixedTail hsplit
  have htargetRadiusNonneg : 0 ≤ r ^ (-(d : ℝ) / 2) :=
    Real.rpow_nonneg hr.le _
  have hlocalInside :
      R ^ (-(d : ℝ) / 2) *
          (eLpNorm (u : Space d → ℝ) 2 (volume.restrict (ball x R))).toReal +
        (tail s r x (fun z : SpaceTime d => (u : Space d → ℝ) z.2) 0).toReal ≤
      r ^ (-(d : ℝ) / 2) * Real.sqrt (F * L) + a * L + B * T := by
    rw [add_assoc]
    apply add_le_add
    · calc
        _ ≤ r ^ (-(d : ℝ) / 2) *
            (eLpNorm (u : Space d → ℝ)
              2 (volume.restrict (ball x R))).toReal :=
          mul_le_mul_of_nonneg_right hRpow ENNReal.toReal_nonneg
        _ ≤ r ^ (-(d : ℝ) / 2) * Real.sqrt (F * L) :=
          mul_le_mul_of_nonneg_left hchildNormBound htargetRadiusNonneg
    · exact hsplitReal
  have hlocalAtX :
      (u : Space d → ℝ) x ≤ C₀ *
        (r ^ (-(d : ℝ) / 2) * Real.sqrt (F * L) + a * L + B * T) := by
    exact (hchildAtX.trans (mul_le_mul_of_nonneg_left hlocalInside (by linarith only [hC₀])))
  have hA : 0 ≤
      r ^ (-(d : ℝ) / 2) * Real.sqrt (F * L) + a * L := by
    positivity
  have hinnerAbsorb :
      r ^ (-(d : ℝ) / 2) * Real.sqrt (F * L) + a * L + B * T ≤
        (1 + B) *
          (r ^ (-(d : ℝ) / 2) * Real.sqrt (F * L) + a * L + T) := by
    exact child_local_absorb _ _ _ hA hB.le hT
  exact hlocalAtX.trans (by simpa only [mul_assoc] using
    (mul_le_mul_of_nonneg_left hinnerAbsorb (by linarith only [hC₀])))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
