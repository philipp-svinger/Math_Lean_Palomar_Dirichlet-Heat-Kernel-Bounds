/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryDirichletLocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryRadiusIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! A signed homogeneous Dirichlet weighted bound on the natural carrier.
The PDE local bound is applied to u and -u; only the NUMERIC radius-iteration
function is abs(u). No absolute value or positive part is assumed harmonic. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem nsdwb_form_restrict
    {d : ℕ} {s : ℝ} (K : Kernel d) (u : Space d → ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E)
    (hform : ∀ p : HsZero d s E,
      energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ p : HsZero d s D,
      energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  have hcoe : (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
    unfold HsZero.mono
    exact Submodule.coe_inclusion _ p
  have h := hform (HsZero.mono s hDE p)
  rw [hcoe] at h
  exact h

private theorem nsdwb_norm_two_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have he : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [he, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg (fun x => sq_nonneg ‖g x‖)

private theorem nsdwb_local_l2_bound
    {d : ℕ} {s : ℝ} (u : Space d → ℝ)
    (hlocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) u)
    (Q L A : ℝ) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hunit : Integrable u (volume.restrict (ball (0 : Space d) 1)))
    (hmass : (∫ x in ball (0 : Space d) 1, |u x|) ≤ Q * L)
    (z : Space d) (r : ℝ)
    (hball : ball z r ⊆ ball (0 : Space d) 1)
    (hheight : ∀ x ∈ ball z r, |u x| ≤ A) :
    (eLpNorm u 2 (volume.restrict (ball z r))).toReal ≤
      Real.sqrt Q * Real.sqrt (A * L) := by
  have h2 : MemLp u 2 (volume.restrict (ball z r)) :=
    (hlocal 1 zero_lt_one).2.1.mono_measure (Measure.restrict_mono_set volume hball)
  have h1 : Integrable (fun x => |u x|) (volume.restrict (ball z r)) :=
    hunit.abs.mono_measure (Measure.restrict_mono_set volume hball)
  have hmassLocal : (∫ x in ball z r, |u x|) ≤ Q * L := by
    apply le_trans _ hmass
    exact setIntegral_mono_set hunit.abs (Eventually.of_forall fun x => abs_nonneg (u x))
      (Eventually.of_forall fun x hx => hball hx)
  have hsquare : (∫ x in ball z r, (u x) ^ 2) ≤
      A * (∫ x in ball z r, |u x|) := by
    have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball z r),
        (u x) ^ 2 ≤ A * |u x| := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hh := mul_le_mul_of_nonneg_right (hheight x hx) (abs_nonneg (u x))
      simpa only [← pow_two, sq_abs] using hh
    have hi := integral_mono_ae h2.integrable_sq (h1.const_mul A) hpoint
    rw [integral_const_mul] at hi
    exact hi
  have hsq : (eLpNorm u 2 (volume.restrict (ball z r))).toReal ^ 2 ≤ Q * (A * L) := by
    rw [nsdwb_norm_two_sq u h2]
    calc
      _ ≤ A * (∫ x in ball z r, |u x|) := hsquare
      _ ≤ A * (Q * L) := mul_le_mul_of_nonneg_left hmassLocal hA
      _ = Q * (A * L) := by ring
  have hroot := Real.le_sqrt_of_sq_le hsq
  rw [Real.sqrt_mul hQ] at hroot
  exact hroot

private theorem nsdwb_abs_upper (a B : ℝ) (ha : a ≤ B) (hna : -a ≤ B) :
    |a| ≤ B := by
  apply abs_le.mpr
  constructor
  · linarith only [hna]
  · exact ha

/-- Signed homogeneous Dirichlet solutions on the natural regional carrier
are bounded in absolute value on B(0,3/4) by their linear weighted tail.
The structural constant precedes the open set, kernel, and raw profile. -/
theorem elliptic_natural_stationary_signed_dirichlet_weighted_pointwise_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lambda Lambda (fun _ => K0) →
      ∀ (u : Space d → ℝ), Continuous u →
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u) →
      weightedTailNorm s u < ∞ →
      (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
        energyForm (fun _ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      u =ᵐ[(volume : Measure (Space d)).restrict (ball (0 : Space d) 1 \ Ω)] 0 →
      ∀ x ∈ ball (0 : Space d) (3 / 4),
        |u x| ≤ C * (weightedTailNorm s u).toReal := by
  obtain ⟨Q, hQ, hCompare⟩ :=
    weighted_tail_local_mass_and_tail_comparisons_exists hd hs0
  obtain ⟨Cu, hCu, hUpper⟩ :=
    elliptic_natural_stationary_dirichlet_local_pointwise_bound_exists
      hd hs0 hs1 hlambda hLambda
  let S : ℝ := Real.sqrt Q + Q * (2 : ℝ) ^ (d : ℝ) + 1
  have hQP : 0 ≤ Q * (2 : ℝ) ^ (d : ℝ) :=
    mul_nonneg hQ.le (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have hS : 0 < S := by
    dsimp only [S]
    linarith only [Real.sqrt_nonneg Q, hQP]
  have hCuPos : 0 < Cu := lt_of_lt_of_le zero_lt_one hCu
  let C0 : ℝ := Cu * S
  have hC0 : 0 < C0 := mul_pos hCuPos hS
  obtain ⟨C, hC, hIterate⟩ := continuous_ball_sup_radius_iteration_exists d hd C0 hC0
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K0 hK u hucont huLocal hutail hform hzero x₀ hx₀
  let L : ℝ := (weightedTailNorm s u).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  obtain ⟨hunit, hmass, hTail⟩ := hCompare u hucont.measurable.aemeasurable hutail
  let um : Space d → ℝ := fun x => -u x
  have humCont : Continuous um := hucont.neg
  have hcombo := natural_local_energy_linear_combination u u hucont hucont
    huLocal huLocal hutail hutail (-1) 0
  have humLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) um := by
    simpa only [um, neg_one_mul, zero_mul, add_zero] using hcombo.2.1
  have humTailEq : weightedTailNorm s um = weightedTailNorm s u := by
    simp only [weightedTailNorm, um, abs_neg]
  have humTail : weightedTailNorm s um < ⊤ := by
    rw [humTailEq]
    exact hutail
  have humForm : ∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
      energyForm (fun _ : ℝ => K0) 0 um (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    have hDb : Bornology.IsBounded (Ω ∩ ball (0 : Space d) 1) :=
      isBounded_ball.subset inter_subset_right
    have hDm : MeasurableSet (Ω ∩ ball (0 : Space d) 1) :=
      hΩ.measurableSet.inter measurableSet_ball
    have hh := natural_energyForm_linear_combination hd hs0 hK hlambda hLambda 0
      u u hucont hucont huLocal huLocal hutail hutail
      (Ω ∩ ball (0 : Space d) 1) hDb hDm p (-1) 0
    simpa only [um, neg_one_mul, zero_mul, add_zero, hform p, mul_zero, neg_zero] using hh
  have humZero : um =ᵐ[(volume : Measure (Space d)).restrict (ball (0 : Space d) 1 \ Ω)] 0 := by
    filter_upwards [hzero] with x hx
    change -u x = 0
    change u x = 0 at hx
    rw [hx, neg_zero]
  have humNorm (z : Space d) (r : ℝ) :
      eLpNorm um 2 (volume.restrict (ball z r)) =
        eLpNorm u 2 (volume.restrict (ball z r)) := by
    change eLpNorm (-u) 2 (volume.restrict (ball z r)) = _
    exact eLpNorm_neg u 2 _
  have humPhysicalTail (z : Space d) (r : ℝ) :
      tail s r z (fun w : SpaceTime d => um w.2) 0 =
        tail s r z (fun w : SpaceTime d => u w.2) 0 := by
    simp only [tail, um, abs_neg]
  let v : Space d → ℝ := fun y => |u (x₀ + y)|
  have hvcont : Continuous v := (hucont.comp (continuous_const.add continuous_id)).abs
  have hx₀norm : ‖x₀‖ < (3 / 4 : ℝ) := by
    simpa only [mem_ball, dist_zero_right] using hx₀
  have hchild : ∀ rho sigma A : ℝ,
      (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 → 0 ≤ A →
      (∀ y ∈ ball (0 : Space d) (sigma / 4), v y ≤ A) →
      ∀ y ∈ closedBall (0 : Space d) (rho / 4),
        v y ≤ C0 * (((sigma - rho) / 8) ^ (-(d : ℝ) / 2) * Real.sqrt (A * L) +
          ((sigma - rho) / 8) ^ (-(d : ℝ)) * L + 0) := by
    intro rho sigma A hrho hrs hsigma hA hheight y hy
    let r : ℝ := (sigma - rho) / 8
    let z : Space d := x₀ + y
    have hr : 0 < r := div_pos (sub_pos.mpr hrs) (by norm_num)
    have hrhalf : 0 < r / 2 := div_pos hr (by norm_num)
    have hrhalfLe : r / 2 ≤ 1 := by dsimp only [r]; linarith only [hrho, hsigma]
    have hynorm : ‖y‖ ≤ rho / 4 := by
      simpa only [mem_closedBall, dist_zero_right] using hy
    have hzy : dist z x₀ ≤ rho / 4 := by
      simpa only [z, dist_eq_norm, add_sub_cancel_left] using hynorm
    have hzunit : ‖z‖ ≤ 1 := by
      have ht := norm_add_le x₀ y
      change ‖x₀ + y‖ ≤ 1
      linarith only [ht, hx₀norm, hynorm, hrs, hsigma]
    have hballShift : ball z r ⊆ ball x₀ (sigma / 4) := by
      intro w hw
      have hwz := mem_ball.mp hw
      have ht := dist_triangle w z x₀
      apply mem_ball.mpr
      dsimp only [r] at hwz
      linarith only [ht, hwz, hzy, hrs]
    have hballUnit : ball z r ⊆ ball (0 : Space d) 1 := by
      intro w hw
      have hwx := mem_ball.mp (hballShift hw)
      have ht := dist_triangle w x₀ (0 : Space d)
      have hx := hx₀norm
      rw [← dist_zero_right x₀] at hx
      apply mem_ball.mpr
      linarith only [ht, hwx, hx, hsigma]
    have hheightLocal : ∀ w ∈ ball z r, |u w| ≤ A := by
      intro w hw
      have hwx := mem_ball.mp (hballShift hw)
      have hshift : w - x₀ ∈ ball (0 : Space d) (sigma / 4) := by
        simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero] using hwx
      have ha := hheight (w - x₀) hshift
      simpa [v, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using ha
    have hDE : Ω ∩ ball z r ⊆ Ω ∩ ball (0 : Space d) 1 := by
      intro w hw
      exact ⟨hw.1, hballUnit hw.2⟩
    have hformLocal := nsdwb_form_restrict (fun _ : ℝ => K0) u hDE hform
    have hzeroLocal : u =ᵐ[(volume : Measure (Space d)).restrict (ball z r \ Ω)] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (by intro w hw; exact ⟨hballUnit hw.1, hw.2⟩) hzero
    have humFormLocal := nsdwb_form_restrict (fun _ : ℝ => K0) um hDE humForm
    have humZeroLocal : um =ᵐ[(volume : Measure (Space d)).restrict (ball z r \ Ω)] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (by intro w hw; exact ⟨hballUnit hw.1, hw.2⟩) humZero
    obtain ⟨_, hpoint⟩ := hUpper Ω hΩ K0 hK z r hr u hucont huLocal hutail
      hformLocal hzeroLocal
    obtain ⟨_, hpointNeg⟩ := hUpper Ω hΩ K0 hK z r hr um humCont humLocal humTail
      humFormLocal humZeroLocal
    have hpdePos := hpoint z (mem_ball_self hrhalf)
    have hpdeNeg := hpointNeg z (mem_ball_self hrhalf)
    rw [humNorm z r, humPhysicalTail z (r / 2)] at hpdeNeg
    have hpde := nsdwb_abs_upper (u z) _ hpdePos hpdeNeg
    have hnorm := nsdwb_local_l2_bound u huLocal Q L A hQ.le hA
      hunit hmass z r hballUnit hheightLocal
    have ht := (hTail z hzunit (r / 2) hrhalf hrhalfLe).2.1
    have htailScale : (r / 2) ^ (-(d : ℝ)) =
        (2 : ℝ) ^ (d : ℝ) * r ^ (-(d : ℝ)) := by
      rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
    rw [htailScale] at ht
    let X : ℝ := r ^ (-(d : ℝ) / 2) * Real.sqrt (A * L)
    let Y : ℝ := r ^ (-(d : ℝ)) * L
    have hX : 0 ≤ X := mul_nonneg (Real.rpow_pos_of_pos hr _).le (Real.sqrt_nonneg _)
    have hY : 0 ≤ Y := mul_nonneg (Real.rpow_pos_of_pos hr _).le hL
    have hfirst : r ^ (-(d : ℝ) / 2) *
        (eLpNorm u 2 (volume.restrict (ball z r))).toReal ≤ Real.sqrt Q * X := by
      have hh := mul_le_mul_of_nonneg_left hnorm (Real.rpow_pos_of_pos hr (-(d : ℝ) / 2)).le
      convert hh using 1; dsimp only [X]; ring
    have hsecond : (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal ≤
        (Q * (2 : ℝ) ^ (d : ℝ)) * Y := by
      convert ht using 1; dsimp only [Y, L]; ring
    have hcoeff1 : Real.sqrt Q ≤ S := by dsimp only [S]; linarith only [hQP]
    have hcoeff2 : Q * (2 : ℝ) ^ (d : ℝ) ≤ S := by
      dsimp only [S]
      linarith only [Real.sqrt_nonneg Q]
    change |u z| ≤ C0 * (X + Y + 0)
    calc
      |u z| ≤ Cu * (r ^ (-(d : ℝ) / 2) *
          (eLpNorm u 2 (volume.restrict (ball z r))).toReal +
          (tail s (r / 2) z (fun q : SpaceTime d => u q.2) 0).toReal) := hpde
      _ ≤ Cu * (Real.sqrt Q * X + (Q * (2 : ℝ) ^ (d : ℝ)) * Y) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hCuPos.le
      _ ≤ Cu * (S * X + S * Y) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right hcoeff1 hX)
          (mul_le_mul_of_nonneg_right hcoeff2 hY)) hCuPos.le
      _ = C0 * (X + Y + 0) := by dsimp only [C0]; ring
  have hvbound := hIterate v L 0 hvcont.continuousOn
    (fun y _ => abs_nonneg (u (x₀ + y))) hL le_rfl hchild (0 : Space d)
      (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 8))
  simpa only [v, add_zero] using hvbound

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
