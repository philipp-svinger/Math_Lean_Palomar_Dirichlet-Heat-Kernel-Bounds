/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.MixedCrossCoercivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The retained mixed-sign mass in the actual global cutoff form.
The original/positive-part pairing difference is exactly the sum of the two
nonnegative cross densities. Thus its global integral controls the regional
mixed mass, while the existing positive-part form estimate retains the full
global cutoff energy. No two unrelated lower bounds are added together. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- Comparing the actual two global pairings retains the entire regional
mixed mass. Its only analytic inputs beyond the regional data are the two
actual global pairing integrabilities, discharged in the natural theorem. -/
private theorem mixedGlobal_form_gain {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} (hs0 : 0 < s) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x0 : Space d) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (u : Space d → ℝ) (hu : MemLp u 2 (volume.restrict (Metric.ball x0 R)))
    (he : fractionalEnergy s (Metric.ball x0 R) (Metric.ball x0 R) u < ∞)
    (k : ℝ) (eta : Space d → ℝ) (heta : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.ball x0 r, eta x = 1)
    (hiu : Integrable (energyIntegrand K t u
      (fun x => eta x ^ 2 * levelPositivePart k (u x))) volume)
    (hiP : Integrable (energyIntegrand K t (fun x => levelPositivePart k (u x))
      (fun x => eta x ^ 2 * levelPositivePart k (u x))) volume) :
    energyForm K t (fun x => levelPositivePart k (u x))
        (fun x => eta x ^ 2 * levelPositivePart k (u x)) +
      (lambda / (2 * r) ^ ((d : ℝ) + 2 * s)) *
        (∫ x in Metric.ball x0 r, levelPositivePart k (u x)) *
        (∫ y in Metric.ball x0 r, negativePart (u y - k)) ≤
      energyForm K t u (fun x => eta x ^ 2 * levelPositivePart k (u x)) := by
  let B := Metric.ball x0 R
  let P : Space d → ℝ := fun x => positivePart (u x - k)
  let N : Space d → ℝ := fun x => negativePart (u x - k)
  let g : Space d → ℝ := fun x => eta x ^ 2 * P x
  let D : Space d × Space d → ℝ := fun z =>
    energyIntegrand K t u g z - energyIntegrand K t P g z
  let C1 : Space d × Space d → ℝ := fun z =>
    eta z.1 ^ 2 * P z.1 * N z.2 * (K t z.1 z.2).toReal
  let C2 : Space d × Space d → ℝ := fun z =>
    eta z.2 ^ 2 * P z.2 * N z.1 * (K t z.1 z.2).toReal
  have cross := mixedCross_regional_mass_lower_bound hd hs0 hK hlambda hLambda
    t x0 r R hr hrR u hu he k eta heta hrange hone
  have hpoint (z : Space d × Space d) : D z = C1 z + C2 z := by
    have hpositive := cutoff_positivePart_identity
      (u z.1 - k) (u z.2 - k) (eta z.1) (eta z.2)
    have hproduct := cutoff_two_point_identity
      (P z.1) (P z.2) (eta z.1) (eta z.2)
    have hshift : (u z.1 - k) - (u z.2 - k) = u z.1 - u z.2 := by ring
    rw [hshift] at hpositive
    have hscalar :
        (u z.1 - u z.2) * (g z.1 - g z.2) -
          (P z.1 - P z.2) * (g z.1 - g z.2) =
        eta z.1 ^ 2 * P z.1 * N z.2 + eta z.2 ^ 2 * P z.2 * N z.1 := by
      change (u z.1 - u z.2) * (eta z.1 ^ 2 * P z.1 - eta z.2 ^ 2 * P z.2) -
        (P z.1 - P z.2) * (eta z.1 ^ 2 * P z.1 - eta z.2 ^ 2 * P z.2) = _
      change (u z.1 - u z.2) * (eta z.1 ^ 2 * P z.1 - eta z.2 ^ 2 * P z.2) =
        (eta z.1 * P z.1 - eta z.2 * P z.2) ^ 2 -
          P z.1 * P z.2 * (eta z.1 - eta z.2) ^ 2 +
          eta z.1 ^ 2 * P z.1 * N z.2 + eta z.2 ^ 2 * P z.2 * N z.1 at hpositive
      linarith only [hpositive, hproduct]
    calc
      D z = ((u z.1 - u z.2) * (g z.1 - g z.2) -
          (P z.1 - P z.2) * (g z.1 - g z.2)) * (K t z.1 z.2).toReal := by
        dsimp [D, energyIntegrand]
        ring
      _ = C1 z + C2 z := by rw [hscalar]; dsimp [C1, C2]; ring
  have hD0 (z : Space d × Space d) : 0 ≤ D z := by
    rw [hpoint]
    have hp (x : Space d) : 0 ≤ P x := le_max_right _ _
    have hn (x : Space d) : 0 ≤ N x := le_max_right _ _
    exact add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hp _)) (hn _)) ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hp _)) (hn _)) ENNReal.toReal_nonneg)
  have hDi : Integrable D volume := hiu.sub hiP
  have hregional : (∫ z in B ×ˢ B, D z) =
      (∫ z in B ×ˢ B, C1 z) + ∫ z in B ×ˢ B, C2 z := by
    calc
      _ = ∫ z in B ×ˢ B, C1 z + C2 z :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = _ := integral_add cross.1 cross.2.1
  have hmono : (∫ z in B ×ˢ B, D z) ≤ ∫ z, D z :=
    setIntegral_le_integral hDi (Filter.Eventually.of_forall hD0)
  have hiug : Integrable (energyIntegrand K t u g) volume := hiu
  have hiPg : Integrable (energyIntegrand K t P g) volume := hiP
  have huform : energyForm K t u g =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, energyIntegrand K t u g z := by
    unfold energyForm
    exact congrArg (fun q : ℝ => (1 / 2 : ℝ) * q)
      (integral_space_pair_eq_iterated _ hiug).symm
  have hPform : energyForm K t P g =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, energyIntegrand K t P g z := by
    unfold energyForm
    exact congrArg (fun q : ℝ => (1 / 2 : ℝ) * q)
      (integral_space_pair_eq_iterated _ hiPg).symm
  have hdifference : (1 / 2 : ℝ) * (∫ z, D z) =
      energyForm K t u g - energyForm K t P g := by
    rw [huform, hPform]
    dsimp only [D]
    rw [integral_sub hiug hiPg]
    ring
  have hmass : (lambda / (2 * r) ^ ((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball x0 r, P x) * (∫ y in Metric.ball x0 r, N y) ≤
        (1 / 2 : ℝ) * ∫ z, D z := by
    calc
      _ ≤ (1 / 2 : ℝ) * ((∫ z in B ×ˢ B, C1 z) + ∫ z in B ×ˢ B, C2 z) := cross.2.2
      _ = (1 / 2 : ℝ) * ∫ z in B ×ˢ B, D z := by rw [hregional]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by norm_num)
  rw [hdifference] at hmass
  change energyForm K t P g +
    (lambda / (2 * r) ^ ((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball x0 r, P x) * (∫ y in Metric.ball x0 r, N y) ≤
    energyForm K t u g
  linarith only [hmass]

/-- Natural global cutoff coercivity retaining both the full global
fractional energy and the exact regional mixed-sign mass. The level is
nonnegative, so both errors use the original function's ordinary tail.
No global L² class of the original function or time-PDE assertion is used. -/
theorem givenCutoff_level_global_mixed_coercivity
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi)
    (x0 : Space d) (R rho sigma : ℝ)
    (hR : 0 < R) (hRrho : R / 2 ≤ rho)
    (hrhosigma : rho < sigma) (hSigmaR : sigma ≤ R)
    (eta : Space d → ℝ)
    (heta : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x0 rho, eta x = 1)
    (houter : tsupport eta ⊆ Metric.ball x0 ((rho + sigma) / 2))
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    {lambda Lambda : ℝ} {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (u : SpaceTime d → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hu : MemLocalEnergy s (Metric.ball x0 sigma) (Metric.ball x0 sigma)
      (fun x => u (t, x)))
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      (volume.restrict (Metric.ball x0 sigma)ᶜ))
    (hweighted : weightedTailNorm s (fun y : Space d => u (t, y)) < ∞)
    (htail : tail s (R / 2) x0 u t < ∞) :
    let Cnear : ℝ := (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    MemHs s (fun x => eta x * levelPositivePart k (u (t, x))) ∧
    MemHs s (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ∧
    Integrable (energyIntegrand K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
    Integrable (energyIntegrand K t (fun x => levelPositivePart k (u (t, x)))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
    Integrable (energyIntegrand K t (fun x => eta x * levelPositivePart k (u (t, x)))
      (fun x => eta x * levelPositivePart k (u (t, x)))) volume ∧
    (lambda / 2) * (fractionalEnergy s Set.univ Set.univ
        (fun x => eta x * levelPositivePart k (u (t, x)))).toReal +
      (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
        (∫ x in Metric.ball x0 rho, levelPositivePart k (u (t, x))) *
        (∫ y in Metric.ball x0 rho, negativePart (u (t, y) - k)) ≤
      energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) +
      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
        (∫ x in Metric.ball x0 sigma, (levelPositivePart k (u (t, x))) ^ 2) +
      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
        (∫ x in Metric.ball x0 sigma, |levelPositivePart k (u (t, x))|) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x0 u t).toReal) := by
  intro Cnear
  let B := Metric.ball x0 sigma
  let u0 : Space d → ℝ := fun x => u (t, x)
  let P : Space d → ℝ := fun x => levelPositivePart k (u0 x)
  let vST : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let w : Space d → ℝ := fun x => eta x * P x
  let g : Space d → ℝ := fun x => eta x ^ 2 * P x
  have originalData := givenCutoff_level_energy_lower_bound hd hs0 hs1 Cchi hCchi
    x0 R rho sigma hR hRrho hrhosigma hSigmaR eta heta hrange hone houter hlip
    hlambda hLambda hK t u k hk hu hext hweighted htail
  have hw : MemHs s w := originalData.1
  have hg : MemHs s g := originalData.2.1
  have hRaw : Integrable (energyIntegrand K t u0 g) volume := originalData.2.2.1
  have hSelf : Integrable (energyIntegrand K t w w) volume := originalData.2.2.2.1
  have hPmeas : AEMeasurable P (volume.restrict B) :=
    (levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable hu.1
  have hPLp : MemLp P 2 (volume.restrict B) := by
    apply MemLp.of_le_mul (c := 1) hu.2.1 hPmeas.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs, one_mul] using levelPositivePart_abs_le_abs k (u0 x) hk
  have hPEnergy : fractionalEnergy s B B P < ∞ := by
    apply lt_of_le_of_lt _ hu.2.2
    simpa only [P, u0, Function.comp_def] using fractionalEnergy_levelPositivePart_le s B B u0 k
  have hPLocal : MemLocalEnergy s B B P := ⟨hPmeas, hPLp, hPEnergy⟩
  have hPExt : AEMeasurable P (volume.restrict Bᶜ) :=
    (levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable hext
  have hweightedLe : weightedTailNorm s P ≤ weightedTailNorm s u0 := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    have hden : 0 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by positivity
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (levelPositivePart_abs_le_abs k (u0 x) hk) hden)
  have hPWeighted : weightedTailNorm s P < ∞ := hweightedLe.trans_lt hweighted
  have htailLe : tail s (R / 2) x0 vST t ≤ tail s (R / 2) x0 u t := by
    unfold tail
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono
    intro y
    have hden : 0 ≤ ‖y - x0‖ ^ ((d : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg _) _
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (levelPositivePart_abs_le_abs k (u (t, y)) hk) hden)
  have hPTail : tail s (R / 2) x0 vST t < ∞ := htailLe.trans_lt htail
  have positiveData := nestedBallCutoff_signed_energy_identity_global_lower_bound
    hd hs0 hs1 Cchi hCchi x0 R rho sigma hR hRrho hrhosigma hSigmaR
    eta hrange hone houter hlip hlambda hLambda hK t vST hPLocal
    hPExt hPWeighted hPTail hw hg
  rcases positiveData with ⟨_, _, _, hPRaw, _, _, _, _, _, hPLower⟩
  have hPRaw' : Integrable (energyIntegrand K t P g) volume := by
    simpa only [P, g, vST, u0] using hPRaw
  have hrho : 0 < rho := (half_pos hR).trans_le hRrho
  have honeBall : ∀ x ∈ Metric.ball x0 rho, eta x = 1 := by
    intro x hx
    exact hone x (Metric.ball_subset_closedBall hx)
  have hgain := mixedGlobal_form_gain hd hs0 hK hlambda hLambda t x0 rho sigma
    hrho hrhosigma u0 hu.2.1 hu.2.2 k eta hlip.continuous.measurable hrange honeBall hRaw hPRaw'
  have htailReal : (tail s (R / 2) x0 vST t).toReal ≤ (tail s (R / 2) x0 u t).toReal :=
    ENNReal.toReal_mono htail.ne htailLe
  have hgap : 0 < sigma - rho := sub_pos.mpr hrhosigma
  have hsigma : 0 < sigma := hrho.trans hrhosigma
  let F : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
    (∫ x in B, |P x|)
  let J : ℝ := (R / 2) ^ (-2 * s)
  have hF0 : 0 ≤ F := by
    exact mul_nonneg
      (mul_nonneg (hlambda.le.trans hLambda)
        (Real.rpow_nonneg (div_nonneg (by positivity) hgap.le) _))
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet (fun x _ => abs_nonneg (P x)))
  have hJ0 : 0 ≤ J := Real.rpow_nonneg (half_pos hR).le _
  have hfar : F * (J * (tail s (R / 2) x0 vST t).toReal) ≤
      F * (J * (tail s (R / 2) x0 u t).toReal) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htailReal hJ0) hF0
  let main : ℝ := (lambda / 2) * (fractionalEnergy s Set.univ Set.univ w).toReal
  let near : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s) * (∫ x in B, P x ^ 2)
  let mixed : ℝ := (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
    (∫ x in Metric.ball x0 rho, P x) *
    (∫ y in Metric.ball x0 rho, negativePart (u0 y - k))
  have hlower : main - near - F * (J * (tail s (R / 2) x0 vST t).toReal) ≤
      energyForm K t P g := by
    simpa only [main, near, F, J, Cnear, w, g, P, vST, u0, B] using hPLower
  have hgain' : energyForm K t P g + mixed ≤ energyForm K t u0 g := hgain
  have hfinal : main + mixed ≤ energyForm K t u0 g + near +
      F * (J * (tail s (R / 2) x0 u t).toReal) := by
    linarith only [hlower, hgain', hfar]
  refine ⟨hw, hg, hRaw, hPRaw', hSelf, ?_⟩
  simpa only [main, mixed, near, F, J, w, g, P, u0, B] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
