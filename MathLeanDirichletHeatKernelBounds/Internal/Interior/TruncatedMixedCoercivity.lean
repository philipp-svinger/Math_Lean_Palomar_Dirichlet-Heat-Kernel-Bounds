/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedArbitraryLevel
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.MixedCrossCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Spatial mixed coercivity at an arbitrary truncation level. The exact pairing difference
retains both oriented positive-negative terms. See Liao, Corollary 1. -/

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
private theorem truncatedMixed_form_gain {d : ℕ} (hd : 0 < d)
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

/-- For every real level, the full global energy and exact inner mixed mass
are controlled by the actual original global form, near positive-level mass,
and the unsquared ordinary tail of `(u-k)+` times its regional L¹ mass.
All cutoff Hs classes, global pair integrabilities, and truncation-tail
finiteness are derived from the original regional energy and weighted tail.
There is no global L² assumption on the original function or `2*s < d` restriction. -/
theorem givenCutoff_arbitraryLevel_truncated_mixed_coercivity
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
    (t : ℝ) (u : SpaceTime d → ℝ) (k : ℝ)
    (hu : MemLocalEnergy s (Metric.ball x0 sigma) (Metric.ball x0 sigma)
      (fun x => u (t, x)))
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      (volume.restrict (Metric.ball x0 sigma)ᶜ))
    (hweighted : weightedTailNorm s (fun y : Space d => u (t, y)) < ∞) :
    let Cnear : ℝ := (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    weightedTailNorm s (fun x => levelPositivePart k (u (t, x))) < ∞ ∧
    tail s (R / 2) x0 (fun z => levelPositivePart k (u z)) t < ∞ ∧
    MemHs s (fun x => eta x * levelPositivePart k (u (t, x))) ∧
    MemHs s (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ∧
    fractionalEnergy s Set.univ Set.univ
      (fun x => eta x * levelPositivePart k (u (t, x))) < ∞ ∧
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
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x0 (fun z => levelPositivePart k (u z))
          t).toReal) := by
  intro Cnear
  let B := Metric.ball x0 sigma
  let u0 : Space d → ℝ := fun x => u (t, x)
  let shifted : Space d → ℝ := fun x => u0 x - k
  let P : Space d → ℝ := fun x => levelPositivePart k (u0 x)
  let pST : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let w : Space d → ℝ := fun x => eta x * P x
  let g : Space d → ℝ := fun x => eta x ^ 2 * P x
  -- Only the natural class conclusions are used here. Its larger-tail
  -- inequality is discarded; the sharp inequality below comes from P itself.
  have inherited := givenCutoff_arbitraryLevel_global_mixed_coercivity
    hd hs0 hs1 Cchi hCchi x0 R rho sigma hR hRrho hrhosigma hSigmaR
    eta heta hrange hone houter hlip hlambda hLambda hK t u k hu hext hweighted
  rcases inherited with ⟨hshiftWeighted, _, hw, hg, hEfinite, hRaw, hPRaw, hSelf, _⟩
  have hw' : MemHs s w := hw
  have hg' : MemHs s g := hg
  have hRaw' : Integrable (energyIntegrand K t u0 g) volume := hRaw
  have hPRaw' : Integrable (energyIntegrand K t P g) volume := hPRaw
  have hSelf' : Integrable (energyIntegrand K t w w) volume := hSelf
  -- The shift is used only on the finite-volume regional ball.
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hshiftLp : MemLp shifted 2 (volume.restrict B) := hu.2.1.sub (memLp_const k)
  have hshiftEnergy : fractionalEnergy s B B shifted < ∞ := by
    change fractionalEnergy s B B (fun x => u0 x - k) < ∞
    rw [fractionalEnergy_sub_const_eq s k B B u0]
    exact hu.2.2
  have hshiftLocal : MemLocalEnergy s B B shifted :=
    ⟨hu.1.sub aemeasurable_const, hshiftLp, hshiftEnergy⟩
  have hPLp : MemLp P 2 (volume.restrict B) :=
    positivePart_lipschitz.comp_memLp (by simp [positivePart]) hshiftLocal.2.1
  have hPMeas : AEMeasurable P (volume.restrict B) :=
    positivePart_lipschitz.continuous.measurable.comp_aemeasurable hshiftLocal.1
  have hPEnergy : fractionalEnergy s B B P < ∞ := by
    have he := fractionalEnergy_positivePart_le s B B shifted
    have hle : fractionalEnergy s B B P ≤ fractionalEnergy s B B shifted := by
      simpa only [Function.comp_def, P, shifted, positivePart, levelPositivePart] using he
    exact hle.trans_lt hshiftLocal.2.2
  have hPLocal : MemLocalEnergy s B B P := ⟨hPMeas, hPLp, hPEnergy⟩
  have hPExt : AEMeasurable P (volume.restrict Bᶜ) :=
    (levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable hext
  have hP0 (x : Space d) : 0 ≤ P x := le_max_right _ _
  have hDom (x : Space d) : |P x| ≤ |shifted x| := by
    rw [abs_of_nonneg (hP0 x)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hPWeightedLe : weightedTailNorm s P ≤ weightedTailNorm s shifted := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    have hden : 0 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by positivity
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hDom x) hden)
  have hPWeighted : weightedTailNorm s P < ∞ := hPWeightedLe.trans_lt hshiftWeighted
  have hPTail : tail s (R / 2) x0 pST t < ∞ := by
    have ht := tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hPWeighted
      x0 (R / 2) (half_pos hR)
    simpa only [tail, pST, P, u0] using ht
  -- This bound contains Tail(P), before any comparison to Tail(u) or Tail(u-k).
  have signedP := nestedBallCutoff_signed_energy_identity_global_lower_bound
    hd hs0 hs1 Cchi hCchi x0 R rho sigma hR hRrho hrhosigma hSigmaR
    eta hrange hone houter hlip hlambda hLambda hK t pST hPLocal
    hPExt hPWeighted hPTail hw' hg'
  rcases signedP with ⟨_, _, _, _, _, _, _, _, _, hPLower⟩
  have hrho : 0 < rho := (half_pos hR).trans_le hRrho
  have honeBall : ∀ x ∈ Metric.ball x0 rho, eta x = 1 := by
    intro x hx
    exact hone x (Metric.ball_subset_closedBall hx)
  have hgain := truncatedMixed_form_gain hd hs0 hK hlambda hLambda t x0 rho sigma
    hrho hrhosigma u0 hu.2.1 hu.2.2 k eta hlip.continuous.measurable hrange honeBall
    hRaw' hPRaw'
  let main : ℝ := (lambda / 2) * (fractionalEnergy s Set.univ Set.univ w).toReal
  let near : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s) * (∫ x in B, P x ^ 2)
  let far : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
    (∫ x in B, |P x|) * ((R / 2) ^ (-2 * s) * (tail s (R / 2) x0 pST t).toReal)
  let mixed : ℝ := (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
    (∫ x in Metric.ball x0 rho, P x) *
    (∫ y in Metric.ball x0 rho, negativePart (u0 y - k))
  have hlower : main - near - far ≤ energyForm K t P g := by
    simpa only [main, near, far, Cnear, w, g, P, pST, u0, B] using hPLower
  have hgain' : energyForm K t P g + mixed ≤ energyForm K t u0 g := hgain
  have hfinal : main + mixed ≤ energyForm K t u0 g + near + far := by
    linarith only [hlower, hgain']
  refine ⟨hPWeighted, hPTail, hw', hg', hEfinite, hRaw', hPRaw', hSelf', ?_⟩
  simpa only [main, mixed, near, far, w, g, P, pST, u0, B] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
