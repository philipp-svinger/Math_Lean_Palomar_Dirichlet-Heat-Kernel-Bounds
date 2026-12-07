/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelCutoffSource
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelPairingCutoffRemoval
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pointwise strong equations for convolution of bare distributional
halfspace solutions. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set ContinuousLinearMap Function
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal ContDiff Convolution Topology InnerProductSpace

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

variable {d : ℕ}

private theorem hsMollify_eq_integral_translated
    (ε : ℝ) (hε : 0 < ε) (u : Space d → ℝ) (z : Space d) :
    hsMollify ε hε u z =
      ∫ y : Space d, hsMollifierKernel ε hε (z - y) * u y := by
  change (hsMollifierKernel ε hε ⋆[lsmul ℝ ℝ, volume] u) z = _
  rw [convolution_eq_swap]
  simp only [lsmul_apply, smul_eq_mul]

private theorem translated_mollifier_tsupport_subset_halfspace
    (x ν : Space d) (hν : ‖ν‖ = 1) {ε : ℝ} (hε : 0 < ε) (hx : ε < inner ℝ x ν) :
    tsupport (fun y : Space d => hsMollifierKernel ε hε (x - y)) ⊆ {y | 0 < inner ℝ y ν} := by
  have hsub : Function.support (fun y : Space d => hsMollifierKernel ε hε (x - y)) ⊆
      closedBall x ε := by
    intro y hy
    have hm : x - y ∈ ball (0 : Space d) ε := by
      rw [← hsMollifierKernel_support ε hε]
      exact hy
    have hd : ‖x - y‖ < ε := mem_ball_zero_iff.mp hm
    exact mem_closedBall.mpr (by rw [dist_comm, dist_eq_norm]; exact hd.le)
  have hc := closure_minimal hsub isClosed_closedBall
  intro y hy
  have hnorm : ‖y - x‖ ≤ ε := by simpa only [dist_eq_norm] using mem_closedBall.mp (hc hy)
  have hinner := neg_le_of_abs_le (abs_real_inner_le_norm (y - x) ν)
  rw [hν, mul_one, inner_sub_left] at hinner
  change 0 < inner ℝ y ν
  linarith only [hnorm, hinner, hx]

/-- Mollifying a continuous distributional solution gives a pointwise solution at half-space depth
greater than the mollifier radius. Both operators use the full symmetric second difference. -/
theorem hsMollify_strong_equation_inset
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hlowerupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (u : Space d → ℝ) (hucont : Continuous u)
    (hutail : weightedTailNorm s u < ⊤)
    (hdist : ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {y : Space d | 0 < inner ℝ y ν} →
        (∫ y : Space d,
          u y * symmetricKernelOperator (fun _ : ℝ => K0) 0 φ y) = 0)
    (ε : ℝ) (hε : 0 < ε) (x : Space d)
    (hdepth : ε < inner ℝ x ν) :
    ContDiff ℝ ∞ (hsMollify ε hε u) ∧
      Integrable (fun h : Space d =>
        (2 * hsMollify ε hε u x - hsMollify ε hε u (x + h) -
          hsMollify ε hε u (x - h)) * (K0 0 h).toReal) volume ∧
      symmetricKernelOperator (fun _ : ℝ => K0) 0 (hsMollify ε hε u) x = 0 := by
  have hmollSmooth : ContDiff ℝ ∞ (hsMollify ε hε u) := by
    exact (hsMollifierKernel_compact ε hε).contDiff_convolution_left
      (lsmul ℝ ℝ) (hsMollifierKernel_smooth ε hε) hucont.locallyIntegrable
  let φ : Space d → ℝ := fun y => hsMollifierKernel ε hε (x - y)
  have hφSmooth : ContDiff ℝ ∞ φ := by
    change ContDiff ℝ ∞ (hsMollifierKernel ε hε ∘ fun y : Space d => x - y)
    exact (hsMollifierKernel_smooth ε hε).comp (by fun_prop)
  have hφCompact : HasCompactSupport φ := by
    change HasCompactSupport (hsMollifierKernel ε hε ∘ fun y : Space d => x - y)
    exact (hsMollifierKernel_compact ε hε).comp_homeomorph (Homeomorph.subLeft x)
  have hφHalfspace : tsupport φ ⊆ {y : Space d | 0 < inner ℝ y ν} :=
    translated_mollifier_tsupport_subset_halfspace x ν hν hε hdepth
  let Q : Space d × Space d → ℝ := fun p =>
    u p.1 * (2 * φ p.1 - φ (p.1 + p.2) - φ (p.1 - p.2)) *
      (K0 0 p.2).toReal
  have hQ : Integrable Q (volume.prod volume) :=
    integrable_symmetric_kernel_secondDifference_pairing hd hs0 hs1 hlower
      hlowerupper K0 hK φ hφSmooth hφCompact u
      hucont.measurable.aemeasurable hutail
  have houter : (fun y : Space d => ∫ h : Space d, Q (y, h)) =
      (fun y => u y * symmetricKernelOperator (fun _ : ℝ => K0) 0 φ y) := by
    funext y
    rw [symmetricKernelOperator_eq_displacement K0 htrans φ y]
    simp only [Q, mul_assoc, integral_const_mul]
  have htestIntegrable : Integrable (fun y : Space d =>
      u y * symmetricKernelOperator (fun _ : ℝ => K0) 0 φ y) volume := by
    rw [← houter]
    exact hQ.integral_prod_left
  have htested : Integrable (fun y : Space d =>
      u y * symmetricKernelOperator (fun _ : ℝ => K0) 0 φ y) volume ∧
      (∫ y : Space d,
        u y * symmetricKernelOperator (fun _ : ℝ => K0) 0 φ y) = 0 :=
    ⟨htestIntegrable, hdist φ hφSmooth hφCompact hφHalfspace⟩
  have hpairZero :
      (∫ y : Space d, ∫ h : Space d, Q (y, h)) = 0 := by
    rw [houter]
    exact htested.2
  have hmollRep (z : Space d) :
      hsMollify ε hε u z =
        ∫ y : Space d, hsMollifierKernel ε hε (z - y) * u y :=
    hsMollify_eq_integral_translated ε hε u z
  have hconv0 : hsMollify ε hε u x = ∫ y : Space d, u y * φ y := by
    rw [hmollRep]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [φ]
    ring
  have hconvPlus (h : Space d) :
      hsMollify ε hε u (x + h) = ∫ y : Space d, u y * φ (y - h) := by
    rw [hmollRep]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [φ]
    rw [show x + h - y = x - (y - h) by abel]
    ring
  have hconvMinus (h : Space d) :
      hsMollify ε hε u (x - h) = ∫ y : Space d, u y * φ (y + h) := by
    rw [hmollRep]
    apply integral_congr_ae
    filter_upwards with y
    dsimp [φ]
    rw [show x - h - y = x - (y + h) by abel]
    ring
  have hInt0 : Integrable (fun y : Space d => u y * φ y) volume := by
    exact (hucont.mul hφSmooth.continuous).integrable_of_hasCompactSupport
      (hφCompact.mul_left)
  have hIntPlus (h : Space d) :
      Integrable (fun y : Space d => u y * φ (y + h)) volume := by
    have hcompact : HasCompactSupport (fun y : Space d => φ (y + h)) :=
      hφCompact.comp_homeomorph (Homeomorph.addRight h)
    exact (hucont.mul (hφSmooth.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hcompact.mul_left)
  have hIntMinus (h : Space d) :
      Integrable (fun y : Space d => u y * φ (y - h)) volume := by
    have hcompact : HasCompactSupport (fun y : Space d => φ (y - h)) := by
      simp only [sub_eq_add_neg]
      exact hφCompact.comp_homeomorph (Homeomorph.addRight (-h))
    exact (hucont.mul (hφSmooth.continuous.comp (by fun_prop))).integrable_of_hasCompactSupport
      (hcompact.mul_left)
  have hlinear (h : Space d) :
      (∫ y : Space d, u y *
        (2 * φ y - φ (y + h) - φ (y - h))) =
        2 * (∫ y : Space d, u y * φ y) -
          (∫ y : Space d, u y * φ (y + h)) -
          (∫ y : Space d, u y * φ (y - h)) := by
    calc
      _ = ∫ y : Space d, 2 * (u y * φ y) -
          (u y * φ (y + h) + u y * φ (y - h)) := by
            apply integral_congr_ae
            filter_upwards with y
            ring
      _ = (∫ y : Space d, 2 * (u y * φ y)) -
          (∫ y : Space d, u y * φ (y + h) + u y * φ (y - h)) := by
            exact integral_sub (hInt0.const_mul 2) ((hIntPlus h).add (hIntMinus h))
      _ = _ := by
            rw [integral_const_mul, integral_add (hIntPlus h) (hIntMinus h)]
            ring
  have hsection (h : Space d) :
      (∫ y : Space d, Q (y, h)) =
        (2 * hsMollify ε hε u x - hsMollify ε hε u (x + h) -
          hsMollify ε hε u (x - h)) * (K0 0 h).toReal := by
    calc
      _ = (∫ y : Space d, u y *
          (2 * φ y - φ (y + h) - φ (y - h))) * (K0 0 h).toReal := by
            dsimp only [Q]
            rw [integral_mul_const]
      _ = _ := by
            rw [hlinear h, hconv0, hconvPlus h, hconvMinus h]
            ring
  have hQright : Integrable (fun h : Space d => ∫ y : Space d, Q (y, h)) volume :=
    hQ.integral_prod_right
  have hstrongIntegrable : Integrable (fun h : Space d =>
      (2 * hsMollify ε hε u x - hsMollify ε hε u (x + h) -
        hsMollify ε hε u (x - h)) * (K0 0 h).toReal) volume :=
    hQright.congr (Filter.Eventually.of_forall hsection)
  have hstrongZero :
      (∫ h : Space d,
        (2 * hsMollify ε hε u x - hsMollify ε hε u (x + h) -
          hsMollify ε hε u (x - h)) * (K0 0 h).toReal) = 0 := by
    calc
      _ = ∫ h : Space d, ∫ y : Space d, Q (y, h) := by
            apply integral_congr_ae
            filter_upwards with h
            exact (hsection h).symm
      _ = ∫ p : Space d × Space d, Q p :=
            (integral_prod_symm Q hQ).symm
      _ = ∫ y : Space d, ∫ h : Space d, Q (y, h) :=
            integral_prod Q hQ
      _ = 0 := hpairZero
  have hoperator :
      symmetricKernelOperator (fun _ : ℝ => K0) 0 (hsMollify ε hε u) x = 0 := by
    rw [symmetricKernelOperator_eq_displacement K0 htrans (hsMollify ε hε u) x]
    exact hstrongZero
  exact ⟨hmollSmooth, hstrongIntegrable, hoperator⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
