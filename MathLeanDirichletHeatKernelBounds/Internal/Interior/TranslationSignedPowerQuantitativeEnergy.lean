/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerFiniteTimeEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerFullCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationWeightedTailUniform
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative signed-power energy with a fixed spatial cutoff and a common trace for every
exponent and time cutoff. The nonnegative terminal power potential can be dropped. See Step 2 in
Byun2023, lines 1312–1340. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Scalar integration by parts for a closed endpoint balance. The AC,
integrability, and all-endpoint balance inputs are numerical facts that an
actual PDE producer must establish; no derivative identity is postulated. -/
private theorem weighted_signed_power_closed_cutoff_balance
    {a b : ℝ} (hab : a ≤ b) (A E : ℝ → ℝ)
    (hAac : AbsolutelyContinuousOnInterval A a b)
    (hEInt : Integrable E (volume.restrict (Ioo a b)))
    (hbalance : ∀ r t : ℝ, r ∈ Icc a b → t ∈ Icc a b → r ≤ t →
      A t - A r + (∫ s in r..t, E s) = 0)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ 1 ζ) (hζa : ζ a = 0) :
    ∀ t ∈ Icc a b,
      IntervalIntegrable (fun s => ζ s ^ 2 * E s) volume a t ∧
      IntervalIntegrable (fun s => A s * (2 * ζ s * deriv ζ s)) volume a t ∧
      A t * ζ t ^ 2 + (∫ s in a..t, ζ s ^ 2 * E s) =
        ∫ s in a..t, A s * (2 * ζ s * deriv ζ s) := by
  intro t ht
  let rho : ℝ → ℝ := fun s => -E s
  let eta : ℝ → ℝ := fun s => ζ s ^ 2
  have hEta : ContDiff ℝ 1 eta := hζ.pow 2
  have hEOn : IntegrableOn E (Ioo a b) volume := hEInt
  have hsub : Ioo a t ⊆ Ioo a b := by
    intro s hs
    exact ⟨hs.1, lt_of_lt_of_le hs.2 ht.2⟩
  have hEIntLocal : IntervalIntegrable E volume a t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).2 (hEOn.mono_set hsub)
  have hAcontLocal : ContinuousOn A (Icc a t) := by
    apply hAac.continuousOn.mono
    intro s hs
    rw [uIcc_of_le hab]
    exact ⟨hs.1, le_trans hs.2 ht.2⟩
  have hfactorCont : ContinuousOn (fun s => 2 * ζ s * deriv ζ s) (Icc a t) :=
    (continuousOn_const.mul hζ.continuous.continuousOn).mul
      hζ.continuous_deriv_one.continuousOn
  have hleftInt : IntervalIntegrable (fun s => eta s * E s) volume a t :=
    hEIntLocal.continuousOn_mul hEta.continuous.continuousOn
  have hrightInt : IntervalIntegrable
      (fun s => A s * (2 * ζ s * deriv ζ s)) volume a t :=
    (hAcontLocal.mul hfactorCont).intervalIntegrable_of_Icc ht.1
  have hEtaDeriv (s : ℝ) : deriv eta s = 2 * ζ s * deriv ζ s := by
    simpa only [eta, Pi.pow_def, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by rfl, pow_one] using
      ((hζ.differentiable_one s).hasDerivAt.pow 2).deriv
  have hprimitive : ∀ s ∈ uIcc a t,
      A s = A a + (∫ q in a..s, rho q) := by
    intro s hs
    have hs' : s ∈ Icc a t := by
      simpa only [uIcc_of_le ht.1] using hs
    have hsGlobal : s ∈ Icc a b :=
      ⟨hs'.1, le_trans hs'.2 ht.2⟩
    have hbal := hbalance a s ⟨le_rfl, hab⟩ hsGlobal hs'.1
    have hrho : (∫ q in a..s, rho q) = -(∫ q in a..s, E q) := by
      dsimp [rho]
      rw [intervalIntegral.integral_neg]
    have hvalue : A s = A a - (∫ q in a..s, E q) := by
      linarith only [hbal]
    calc
      A s = A a - (∫ q in a..s, E q) := hvalue
      _ = A a + (∫ q in a..s, rho q) := by rw [hrho]; ring
  have hrhoInt : IntervalIntegrable rho volume a t := hEIntLocal.neg
  have hweighted := energyBalance_weighted_identity A rho hrhoInt hprimitive eta hEta
  have hderivIntegral : (∫ s in a..t, deriv eta s * A s) =
      (∫ s in a..t, A s * (2 * ζ s * deriv ζ s)) := by
    apply intervalIntegral.integral_congr
    intro s hs
    change deriv eta s * A s = A s * (2 * ζ s * deriv ζ s)
    rw [hEtaDeriv s]
    ring
  have hrhoIntegral : (∫ s in a..t, eta s * rho s) =
      -(∫ s in a..t, eta s * E s) := by
    calc
      (∫ s in a..t, eta s * rho s) =
          ∫ s in a..t, -(eta s * E s) := by
        apply intervalIntegral.integral_congr
        intro s hs
        dsimp [rho]
        ring
      _ = -(∫ s in a..t, eta s * E s) := intervalIntegral.integral_neg
  have hraw := hweighted.2.2
  rw [hderivIntegral, hrhoIntegral] at hraw
  have hstart : eta a * A a = 0 := by simp [eta, hζa]
  have hmain : eta t * A t =
      (∫ s in a..t, A s * (2 * ζ s * deriv ζ s)) -
        (∫ s in a..t, eta s * E s) := by
    linarith only [hraw, hstart]
  have hformula : A t * ζ t ^ 2 + (∫ s in a..t, ζ s ^ 2 * E s) =
      ∫ s in a..t, A s * (2 * ζ s * deriv ζ s) := by
    calc
      A t * ζ t ^ 2 + (∫ s in a..t, ζ s ^ 2 * E s) =
          eta t * A t + (∫ s in a..t, eta s * E s) := by
        dsimp [eta]
        ring
      _ = ∫ s in a..t, A s * (2 * ζ s * deriv ζ s) := by
        rw [hmain]
        dsimp [eta]
        ring
  exact ⟨hleftInt, hrightInt, hformula⟩


private theorem quantitative_signed_power_succ_le (p a : ℝ) (hp : 2 ≤ p)
    (ha : |a| ≤ 2) : |a| ^ (p + 1) ≤ 2 * |a| ^ p := by
  rw [Real.rpow_add' (abs_nonneg a) (by linarith : p + 1 ≠ 0), Real.rpow_one]
  calc
    |a| ^ p * |a| ≤ |a| ^ p * 2 :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg (abs_nonneg a) p)
    _ = _ := by ring

/-- Pure numerical absorption after the actual PDE integrals have been
constructed. No PDE response assumptions occur in the public theorem. -/
private theorem quantitative_signed_power_absorb
    (p lambda D S L J F : ℝ) (hp : 2 ≤ p) (hlambda : 0 < lambda)
    (hD : 0 ≤ D) (hS : 0 ≤ S) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (h : lambda / (8 * (p + 1)) * F ≤
      (D * (1 + S) + 4 * L / (p + 1)) * J) :
    F ≤ (8 / lambda * (D + 4)) * (p + 1) * (1 + S) * (1 + L) * J := by
  have hq : 0 < p + 1 := by linarith only [hp]
  have ha : 0 < lambda / (8 * (p + 1)) := by positivity
  have hscale := mul_le_mul_of_nonneg_left h (le_of_lt (inv_pos.mpr ha))
  have hcancel : (lambda / (8 * (p + 1)))⁻¹ *
      (lambda / (8 * (p + 1)) * F) = F := by
    rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  rw [hcancel] at hscale
  have hcoeff : (lambda / (8 * (p + 1)))⁻¹ *
      (D * (1 + S) + 4 * L / (p + 1)) =
      8 / lambda * ((p + 1) * D * (1 + S) + 4 * L) := by
    field_simp [hlambda.ne', hq.ne']
  have hq1 : 1 ≤ p + 1 := by linarith only [hp]
  have hbig : 1 ≤ (p + 1) * (1 + S) :=
    one_le_mul_of_one_le_of_one_le hq1 (by linarith only [hS])
  have hcost : (p + 1) * D * (1 + S) + 4 * L ≤
      (D + 4) * (p + 1) * (1 + S) * (1 + L) := by
    have h0 : 0 ≤ (p + 1) * D * (1 + S) * L := by positivity
    have h1 : 4 * L ≤ 4 * ((p + 1) * (1 + S)) * L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hbig (by norm_num : (0 : ℝ) ≤ 4)) hL
    have h2 : 0 ≤ 4 * (p + 1) * (1 + S) := by positivity
    nlinarith only [h0, h1, h2]
  calc
    F ≤ (lambda / (8 * (p + 1)))⁻¹ *
        ((D * (1 + S) + 4 * L / (p + 1)) * J) := hscale
    _ = (8 / lambda * ((p + 1) * D * (1 + S) + 4 * L)) * J := by
      rw [← mul_assoc, hcoeff]
    _ ≤ (8 / lambda * ((D + 4) * (p + 1) * (1 + S) * (1 + L))) * J :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcost (by positivity)) hJ
    _ = _ := by ring

private theorem weighted_signed_power_potential_le_mass {d : ℕ}
    {μ : Measure (Space d)} {p : ℝ} (hp : 2 ≤ p) {eta g : Space d → ℝ}
    (H : Lp ℝ 2 μ) (heta : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hrep : ∀ᵐ x ∂μ, eta x ≠ 0 → H x = g x)
    (hBound : ∀ᵐ x ∂μ, |g x| ≤ 2)
    (hPotential : Integrable (fun x => eta x ^ 2 * (|H x| ^ (p + 1) / (p + 1))) μ)
    (hMass : Integrable (fun x => |g x| ^ p) μ) :
    weightedScalarPotential (fun q : ℝ => |q| ^ (p + 1) / (p + 1)) (fun x => eta x ^ 2) H ≤
      2 / (p + 1) * ∫ x, |g x| ^ p ∂μ := by
  have hq : 0 < p + 1 := by linarith only [hp]
  have hEq : (fun x => eta x ^ 2 * (|H x| ^ (p + 1) / (p + 1))) =ᵐ[μ]
      (fun x => eta x ^ 2 * (|g x| ^ (p + 1) / (p + 1))) := by
    filter_upwards [hrep] with x hx
    by_cases hzero : eta x = 0
    · simp [hzero]
    · rw [hx hzero]
  have hPoint : ∀ᵐ x ∂μ, eta x ^ 2 * (|g x| ^ (p + 1) / (p + 1)) ≤
      (2 / (p + 1)) * |g x| ^ p := by
    filter_upwards [hBound] with x hx
    have he := heta x
    have hesq : eta x ^ 2 ≤ 1 := by nlinarith only [he.1, he.2]
    calc
      _ ≤ |g x| ^ (p + 1) / (p + 1) := mul_le_of_le_one_left (by positivity) hesq
      _ ≤ (2 * |g x| ^ p) / (p + 1) :=
        div_le_div_of_nonneg_right (quantitative_signed_power_succ_le p (g x) hp hx) hq.le
      _ = _ := by ring
  rw [weightedScalarPotential, integral_congr_ae hEq, ← integral_const_mul]
  exact integral_mono_ae (hPotential.congr hEq) (hMass.const_mul _) hPoint

private theorem weighted_signed_power_cutoff_cost {ν : Measure ℝ} {A M ζ : ℝ → ℝ}
    {p L : ℝ} (hL : 0 ≤ L) (hA : ∀ t, 0 ≤ A t)
    (hζrange : ∀ᵐ t ∂ν, 0 ≤ ζ t ∧ ζ t ≤ 1) (hζderiv : ∀ᵐ t ∂ν, |deriv ζ t| ≤ L)
    (hAbound : ∀ᵐ t ∂ν, A t ≤ 2 / (p + 1) * M t)
    (hM : Integrable M ν) (hR : Integrable (fun t => A t * (2 * ζ t * deriv ζ t)) ν) :
    (∫ t, A t * (2 * ζ t * deriv ζ t) ∂ν) ≤ (4 * L / (p + 1)) * ∫ t, M t ∂ν := by
  have hPoint : ∀ᵐ t ∂ν, A t * (2 * ζ t * deriv ζ t) ≤ (4 * L / (p + 1)) * M t := by
    filter_upwards [hAbound, hζrange, hζderiv] with t ht hz hd
    have hFac : 2 * ζ t * deriv ζ t ≤ 2 * L :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd) (mul_nonneg (by norm_num) hz.1)).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hz.2]) hL)
    calc
      _ ≤ A t * (2 * L) := mul_le_mul_of_nonneg_left hFac (hA t)
      _ ≤ (2 / (p + 1) * M t) * (2 * L) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by ring
  rw [← integral_const_mul]
  exact integral_mono_ae hR (hM.const_mul _) hPoint

private theorem weighted_signed_power_coercivity_integral {ν : Measure ℝ} {a Cs D S : ℝ}
    {ζ E M T : ℝ → ℝ} {F : ℝ → ℝ≥0∞} (hD : 0 ≤ D) (hS : 0 ≤ S) (hM0 : ∀ t, 0 ≤ M t)
    (hζ : ∀ᵐ t ∂ν, 0 ≤ ζ t ^ 2 ∧ ζ t ^ 2 ≤ 1)
    (hCost : ∀ᵐ t ∂ν, Cs * (1 + T t) ≤ D * (1 + S))
    (hCoercivity : ∀ᵐ t ∂ν, a * (F t).toReal - Cs * (1 + T t) * M t ≤ E t)
    (hF : Integrable (fun t => ζ t ^ 2 * (F t).toReal) ν) (hM : Integrable M ν)
    (hE : Integrable (fun t => ζ t ^ 2 * E t) ν) :
    a * (∫ t, ζ t ^ 2 * (F t).toReal ∂ν) - D * (1 + S) * (∫ t, M t ∂ν) ≤
      ∫ t, ζ t ^ 2 * E t ∂ν := by
  have hLower : ∀ᵐ t ∂ν,
      a * (ζ t ^ 2 * (F t).toReal) - D * (1 + S) * M t ≤ ζ t ^ 2 * E t := by
    filter_upwards [hCoercivity, hCost, hζ] with t ht hcost hzt
    have hbase := mul_le_mul_of_nonneg_left ht hzt.1
    have hcost' : ζ t ^ 2 * (Cs * (1 + T t) * M t) ≤ D * (1 + S) * M t :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcost (hM0 t)) hzt.1).trans
        (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hD (by positivity)) (hM0 t)) hzt.2)
    nlinarith only [hbase, hcost']
  simpa only [Pi.sub_apply, integral_sub (hF.const_mul a) (hM.const_mul (D * (1 + S))),
    integral_const_mul] using
    integral_mono_ae ((hF.const_mul a).sub (hM.const_mul (D * (1 + S)))) hE hLower

/-- The actual quantitative EI input at the fixed spatial cutoff. The
constant depends only on the displayed structural data, and is selected
before the kernel, solution, shift, power, and C¹ time cutoff. Extended
space/time energy finiteness precedes every real-energy conclusion. -/
theorem publicWeak_translation_signed_power_quantitative_energy
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      ∀ (h : Space d), ‖h‖ ≤ (1 : ℝ) / 8 →
      ∀ (p : ℝ), 2 ≤ p →
      ∀ (ζ : ℝ → ℝ), ContDiff ℝ 1 ζ → ζ (-1) = 0 →
      (∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ ζ t ∧ ζ t ≤ 1) →
      ∀ (L : ℝ), 0 ≤ L →
      (∀ t ∈ Icc (-1 : ℝ) 0, |deriv ζ t| ≤ L) →
      let I : Set ℝ := Ioo (-1 : ℝ) 0
      let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
      let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
      let f : SpaceTime d → ℝ := fun z =>
        eta z.2 * (|w z| ^ ((p - 1) / 2) * w z)
      let F : ℝ → ℝ≥0∞ := fun t =>
        fractionalEnergy s univ univ (fun x => f (t, x))
      MemLp f 2 (volume.restrict (I ×ˢ univ)) ∧
      (∀ᵐ t ∂volume.restrict I, MemHs s (fun x => f (t, x))) ∧
      (∫⁻ t in I, F t) < ∞ ∧
      (∫⁻ t in I, ENNReal.ofReal (ζ t ^ 2) * F t) < ∞ ∧
      Integrable (fun t => (F t).toReal) (volume.restrict I) ∧
      Integrable (fun t => ζ t ^ 2 * (F t).toReal) (volume.restrict I) ∧
      Integrable (fun t => ∫ x in ball (0 : Space d) (1 / 2),
        |w (t, x)| ^ p) (volume.restrict I) ∧
      (∫ t in I, ζ t ^ 2 * (F t).toReal) ≤
        C * (p + 1) *
          (1 + (tailTimeNorm ∞ I s 1 0 u).toReal) * (1 + L) *
            (∫ t in I, ∫ x in ball (0 : Space d) (1 / 2), |w (t, x)| ^ p) ∧
      (∫⁻ t in I, ENNReal.ofReal (ζ t ^ 2) * F t) ≤
        ENNReal.ofReal (C * (p + 1) *
          (1 + (tailTimeNorm ∞ I s 1 0 u).toReal) * (1 + L) *
            (∫ t in I, ∫ x in ball (0 : Space d) (1 / 2), |w (t, x)| ^ p)) := by
  obtain ⟨Cs, hCs, hStatic⟩ := publicWeak_translation_signed_power_full_coercivity
    hd hs0 hs1 hlambda hLambda
  obtain ⟨Ct, hCt, hUniform⟩ := publicWeak_translation_weightedTail_uniform_exists
    hd hs0 hs1
  let D : ℝ := Cs * (1 + Ct)
  let C : ℝ := 8 / lambda * (D + 4)
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal h hh
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let N : Set (Space d) := ball 0 (1 / 2)
  let μ : Measure (Space d) := volume.restrict N
  let ν : Measure ℝ := volume.restrict I
  let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
  -- Select the SAME actual continuous H before the exponent or time cutoff.
  obtain ⟨H, _hHcont, _hrep, _hHbound, hinner, hFactory⟩ :=
    publicWeak_translation_signed_power_balance hd hs0 hs1 hlambda hLambda hK
      hu htrans htail hlocal h hh
  intro p hp ζ hζ hζstart hζrange L hL hζderiv
  let f : SpaceTime d → ℝ := fun z => eta z.2 * (|w z| ^ ((p - 1) / 2) * w z)
  let F : ℝ → ℝ≥0∞ := fun t => fractionalEnergy s univ univ (fun x => f (t, x))
  let M : ℝ → ℝ := fun t => ∫ x in N, |w (t, x)| ^ p
  let E : ℝ → ℝ := fun t => energyForm K t (fun x => w (t, x))
    (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))
  let A : ℝ → ℝ := fun t => weightedScalarPotential (μ := μ)
    (fun q : ℝ => |q| ^ (p + 1) / (p + 1)) (fun x => eta x ^ 2) (H t)
  let S : ℝ := (tailTimeNorm ∞ I s 1 0 u).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  obtain ⟨hfL2, hfHs, hFfinite, hFInt⟩ :=
    publicWeak_translation_signed_power_finite_time_energy hd hs0 hs1
      hu htrans htail hlocal h hh p hp
  -- The extended integral is already finite; no finiteness is inferred from toReal.
  have hζsq : ∀ᵐ t ∂ν, 0 ≤ ζ t ^ 2 ∧ ζ t ^ 2 ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hz := hζrange t ⟨ht.1.le, ht.2.le⟩
    exact ⟨sq_nonneg _, by nlinarith only [hz.1, hz.2]⟩
  have hWFfinite : (∫⁻ t in I, ENNReal.ofReal (ζ t ^ 2) * F t) < ∞ := by
    apply lt_of_le_of_lt (lintegral_mono_ae ?_) hFfinite
    filter_upwards [hζsq] with t ht
    calc
      ENNReal.ofReal (ζ t ^ 2) * F t ≤ 1 * F t :=
        mul_le_mul_of_nonneg_right (by simpa using ENNReal.ofReal_le_ofReal ht.2) bot_le
      _ = F t := one_mul _
  have hζmeas : AEStronglyMeasurable (fun t => ζ t ^ 2) ν :=
    (hζ.continuous.pow 2).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hζbdd : ∀ᵐ t ∂ν, ‖ζ t ^ 2‖ ≤ 1 := by
    filter_upwards [hζsq] with t ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  have hWFInt : Integrable (fun t => ζ t ^ 2 * (F t).toReal) ν :=
    hFInt.bdd_mul hζmeas hζbdd
  rcases hFactory p hp with
    ⟨Φ, g, Lip, B, _hformula, _hprimitive, _hLip, _hB, _hderiv, _hgLip,
      _hgBound, _hzero, _hrange, _htest, hEInt, _hspatialE, _hACclipped,
      hAC, hApowerInt, _hpotentialEq, hclosed⟩
  have hWEInt : Integrable (fun t => ζ t ^ 2 * E t) ν :=
    hEInt.bdd_mul hζmeas hζbdd
  have hstatic := hStatic hK hu htrans htail hlocal p hp h hh
  obtain ⟨hTailBound, _hTailNorm, _hTailNormFinite, _hTailFinite⟩ :=
    hUniform K u hu htrans htail hlocal h hh
  obtain ⟨hw, _hwTail, hwbound⟩ := publicWeak_translation_difference_tail
    hd hs0 hs1 hu htrans htail hlocal h hh
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hwProd : AEStronglyMeasurable w (ν.prod μ) := by
    rw [← spacetime_restrict_eq_prod]
    exact hw.2.2.2.1.mono_measure
      (Measure.restrict_mono (prod_mono Subset.rfl (subset_univ N)) le_rfl)
  have hPow : Continuous (fun v : ℝ => |v| ^ p) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  have hMmeas : AEStronglyMeasurable M ν :=
    (hPow.comp_aestronglyMeasurable hwProd).integral_prod_right'
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (by
    exact measure_Ioo_lt_top.ne)
  have hMbdd : ∀ᵐ t ∂ν, ‖M t‖ ≤ (2 : ℝ) ^ p * (volume : Measure (Space d)).real N := by
    filter_upwards [hstatic, hwbound] with t ht hb
    have hMassInt := ht.2.2.1
    have hbN : ∀ᵐ x ∂μ, |w (t, x)| ≤ 2 :=
      ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
    have hle : M t ≤ ∫ _x in N, (2 : ℝ) ^ p := by
      apply integral_mono_ae hMassInt (integrable_const _)
      filter_upwards [hbN] with x hx
      exact Real.rpow_le_rpow (abs_nonneg _) hx (by linarith)
    have hM0 : 0 ≤ M t := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hM0, integral_const,
      Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] using hle
  have hMInt : Integrable M ν :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hMmeas _ hMbdd)
  have hM0 (t : ℝ) : 0 ≤ M t :=
    integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hA0 (t : ℝ) : 0 ≤ A t := by
    exact integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by linarith only [hp]))
  -- This is the true power potential of H, identified only at AE interior times.
  have hAbound : ∀ᵐ t ∂ν, A t ≤ 2 / (p + 1) * M t := by
    filter_upwards [hinner, hstatic, hwbound, ae_restrict_mem measurableSet_Ioo]
      with t htInner htStatic htBound htTime
    have hi : ∀ᵐ x ∂μ, x ∈ ball (0 : Space d) (2 / 7) →
        (H t : Space d → ℝ) x = w (t, x) :=
      ae_restrict_of_ae ((ae_restrict_iff' measurableSet_ball).mp htInner)
    have hrep : ∀ᵐ x ∂μ, eta x ≠ 0 → (H t : Space d → ℝ) x = w (t, x) := by
      filter_upwards [hi] with x hx hz
      have hsupp : x ∈ Function.support (ballCutoff 0 (1 / 4) (by norm_num)) := hz
      rw [ballCutoff_support] at hsupp
      exact hx (ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 2 / 7) hsupp)
    exact weighted_signed_power_potential_le_mass hp (H t) (ballCutoff_mem_Icc 0 _ _)
      hrep (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num)) htBound)
      (hApowerInt t ⟨htTime.1.le, htTime.2.le⟩) htStatic.2.2.1
  -- Apply the proved scalar integration-by-parts lemma INSIDE the EI proof.
  obtain ⟨_hWEInterval, hRInterval, hWeightedBalance⟩ :=
    weighted_signed_power_closed_cutoff_balance (a := -1) (b := 0)
      (by norm_num) A E hAC hEInt hclosed ζ hζ hζstart 0 ⟨by norm_num, le_rfl⟩
  have hRInt : Integrable (fun t => A t * (2 * ζ t * deriv ζ t)) ν :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mp hRInterval
  have hRbound : (∫ t in I, A t * (2 * ζ t * deriv ζ t)) ≤
      (4 * L / (p + 1)) * (∫ t in I, M t) := by
    have hTime : ∀ᵐ t ∂ν, t ∈ Icc (-1 : ℝ) 0 :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => ⟨ht.1.le, ht.2.le⟩
    exact weighted_signed_power_cutoff_cost hL hA0
      (hTime.mono fun t ht => hζrange t ht) (hTime.mono fun t ht => hζderiv t ht)
      hAbound hMInt hRInt
  have hWEupper : (∫ t in I, ζ t ^ 2 * E t) ≤
      (4 * L / (p + 1)) * (∫ t in I, M t) := by
    have hbal : A 0 * ζ 0 ^ 2 + (∫ t in I, ζ t ^ 2 * E t) =
        ∫ t in I, A t * (2 * ζ t * deriv ζ t) := by
      simpa only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
        integral_Ioc_eq_integral_Ioo] using hWeightedBalance
    have hend : 0 ≤ A 0 * ζ 0 ^ 2 := mul_nonneg (hA0 0) (sq_nonneg _)
    linarith only [hbal, hend, hRbound]
  let a : ℝ := lambda / (8 * (p + 1))
  let T : ℝ → ℝ := fun t => (weightedTailNorm s (fun x => w (t, x))).toReal
  have hCost : ∀ᵐ t ∂ν, Cs * (1 + T t) ≤ D * (1 + S) := by
    filter_upwards [hTailBound] with t ht
    have htReal : T t ≤ Ct * (1 + S) := by
      have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
      rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ Ct * (1 + S))] at he
    have he := mul_le_mul_of_nonneg_left htReal hCs.le
    dsimp [D]
    nlinarith only [he, mul_nonneg hCs.le hS]
  have hIntegrated := weighted_signed_power_coercivity_integral (a := a) (F := F) (E := E)
    hD.le hS hM0 hζsq hCost (hstatic.mono fun _ ht => ht.2.2.2.2) hWFInt hMInt hWEInt
  have hBudget : a * (∫ t in I, ζ t ^ 2 * (F t).toReal) ≤
      (D * (1 + S) + 4 * L / (p + 1)) * (∫ t in I, M t) := by
    linarith only [hIntegrated, hWEupper]
  have hFinal := quantitative_signed_power_absorb p lambda D S L
    (∫ t in I, M t) (∫ t in I, ζ t ^ 2 * (F t).toReal)
    hp hlambda hD.le hS hL (integral_nonneg hM0) hBudget
  have hNonneg : ∀ᵐ t ∂ν, 0 ≤ ζ t ^ 2 * (F t).toReal :=
    Eventually.of_forall fun t => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hExtendedEq : ENNReal.ofReal (∫ t in I, ζ t ^ 2 * (F t).toReal) =
      ∫⁻ t in I, ENNReal.ofReal (ζ t ^ 2) * F t := by
    rw [ofReal_integral_eq_lintegral_ofReal hWFInt hNonneg]
    apply lintegral_congr_ae
    filter_upwards [hfHs] with t ht
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal ht.2.ne]
  have hExtended := ENNReal.ofReal_le_ofReal hFinal
  rw [hExtendedEq] at hExtended
  exact ⟨hfL2, hfHs, hFfinite, hWFfinite, hFInt, hWFInt, hMInt, hFinal, hExtended⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
