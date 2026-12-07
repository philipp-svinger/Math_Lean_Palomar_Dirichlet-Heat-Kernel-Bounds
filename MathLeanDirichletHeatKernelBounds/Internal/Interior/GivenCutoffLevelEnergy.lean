/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffSignedGeneric
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-level coercivity for the supplied cutoff and the full cut energy. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- A nonnegative level truncation preserves local energy and does not increase either tail. -/
theorem levelPositivePart_localEnergy_and_tails {d : ℕ} {s r : ℝ} {N : Set (Space d)}
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t k : ℝ) (hk : 0 ≤ k)
    (hu : MemLocalEnergy s N N (fun x => u (t, x)))
    (hext : AEMeasurable (fun x => u (t, x)) (volume.restrict Nᶜ))
    (hweighted : weightedTailNorm s (fun x => u (t, x)) < ∞)
    (htail : tail s r x₀ u t < ∞) :
    let vST := fun z => levelPositivePart k (u z)
    let vₜ := fun x => vST (t, x)
    MemLocalEnergy s N N vₜ ∧ AEMeasurable vₜ (volume.restrict Nᶜ) ∧
      weightedTailNorm s vₜ < ∞ ∧ tail s r x₀ vST t < ∞ ∧
      tail s r x₀ vST t ≤ tail s r x₀ u t := by
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let vₜ : Space d → ℝ := fun x => levelPositivePart k (uₜ x)
  let vST : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  have hlevelMeas : AEMeasurable vₜ (volume.restrict N) :=
    (levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable hu.1
  have hlevelLp : MemLp vₜ 2 (volume.restrict N) := by
    apply MemLp.of_le_mul (c := 1) hu.2.1 hlevelMeas.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs, one_mul] using
      levelPositivePart_abs_le_abs k (uₜ x) hk
  have hlevelEnergy : fractionalEnergy s N N vₜ < ∞ := by
    apply lt_of_le_of_lt _ hu.2.2
    simpa only [vₜ, uₜ, Function.comp_def] using
      fractionalEnergy_levelPositivePart_le s N N uₜ k
  have hlevelLocal : MemLocalEnergy s N N vₜ :=
    ⟨hlevelMeas, hlevelLp, hlevelEnergy⟩
  have hlevelExt : AEMeasurable vₜ (volume.restrict Nᶜ) :=
    (levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable hext
  have hweightedLe : weightedTailNorm s vₜ ≤ weightedTailNorm s uₜ := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    have hden : 0 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) := by positivity
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right
        (levelPositivePart_abs_le_abs k (uₜ x) hk) hden)
  have hweightedLevel : weightedTailNorm s vₜ < ∞ :=
    lt_of_le_of_lt hweightedLe hweighted
  have htailLe : tail s r x₀ vST t ≤ tail s r x₀ u t := by
    unfold tail
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono
    intro y
    have hden : 0 ≤ ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_nonneg (norm_nonneg _) _
    exact ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right
        (levelPositivePart_abs_le_abs k (u (t, y)) hk) hden)
  have htailLevel : tail s r x₀ vST t < ∞ :=
    lt_of_le_of_lt htailLe htail
  exact ⟨hlevelLocal, hlevelExt, hweightedLevel, htailLevel, htailLe⟩

/-- A supplied nested cutoff gives positive-level global coercivity. The
original function needs only regional energy and finite tails; both cutoff
truncations are proved globally in `Hˢ`, and the full cut energy is retained. -/
theorem givenCutoff_level_energy_lower_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi)
    (x₀ : Space d) (R rho sigma : ℝ)
    (hR : 0 < R) (hRrho : R / 2 ≤ rho)
    (hrhosigma : rho < sigma) (hSigmaR : sigma ≤ R)
    (eta : Space d → ℝ)
    (heta : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (houter : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2))
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    {lambda Lambda : ℝ} {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (u : SpaceTime d → ℝ) (k : ℝ) (hk : 0 ≤ k)
    (hu : MemLocalEnergy s (Metric.ball x₀ sigma) (Metric.ball x₀ sigma)
      (fun x => u (t, x)))
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      ((volume : Measure (Space d)).restrict (Metric.ball x₀ sigma)ᶜ))
    (hweighted : weightedTailNorm s (fun y : Space d => u (t, y)) < ∞)
    (htail : tail s (R / 2) x₀ u t < ∞) :
    let Cnear : ℝ := (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    MemHs s (fun x => eta x * levelPositivePart k (u (t, x))) ∧
    MemHs s (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ∧
    Integrable
      (energyIntegrand K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
    Integrable
      (energyIntegrand K t
        (fun x => eta x * levelPositivePart k (u (t, x)))
        (fun x => eta x * levelPositivePart k (u (t, x)))) volume ∧
    energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ≥
      (lambda / 2) *
        (fractionalEnergy s Set.univ Set.univ
          (fun x => eta x * levelPositivePart k (u (t, x)))).toReal -
      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
        (∫ x : Space d in Metric.ball x₀ sigma,
          (levelPositivePart k (u (t, x))) ^ 2) -
      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
        (∫ x : Space d in Metric.ball x₀ sigma,
          |levelPositivePart k (u (t, x))|) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ u t).toReal) := by
  intro Cnear
  let N : Set (Space d) := Metric.ball x₀ sigma
  let E : Set (Space d) := Metric.ball x₀ ((rho + 3 * sigma) / 4)
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let vₜ : Space d → ℝ := fun x => levelPositivePart k (uₜ x)
  let vST : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let w : Space d → ℝ := fun x => eta x * vₜ x
  let g : Space d → ℝ := fun x => eta x ^ 2 * vₜ x
  have hRhalf : 0 < R / 2 := half_pos hR
  have hsigma : 0 < sigma :=
    lt_trans (lt_of_lt_of_le hRhalf hRrho) hrhosigma
  have hgap : 0 < sigma - rho := sub_pos.mpr hrhosigma
  have hmid : (rho + sigma) / 2 < sigma := by linarith
  have htheta : (rho + 3 * sigma) / 4 < sigma := by linarith
  have hdelta : 0 < sigma - (rho + 3 * sigma) / 4 := by linarith
  obtain ⟨hlevelLocal, hlevelExt, hweightedLevel, htailLevel, htailLe⟩ :=
    levelPositivePart_localEnergy_and_tails x₀ u t k hk hu hext hweighted htail
  have hfirst := givenCutoff_local_energy_bound hd hs0 hs1 x₀
    (sigma := sigma) (delta := sigma - rho) (m := (rho + sigma) / 2)
    (Cchi := Cchi) hsigma hgap hmid hCchi eta heta hrange houter hlip
    vₜ hlevelLocal
  have hEtaV : MemHs s w := hfirst.1
  have hlocalW : MemLocalEnergy s N N w := by
    refine ⟨?_, ?_, ?_⟩
    · exact hEtaV.1.aestronglyMeasurable.aemeasurable.mono_measure
        Measure.restrict_le_self
    · exact hEtaV.1.mono_measure Measure.restrict_le_self
    · exact lt_of_le_of_lt
        (fractionalEnergy_mono s w (Set.subset_univ _) (Set.subset_univ _))
        hEtaV.2
  have hsecond := givenCutoff_local_energy_bound hd hs0 hs1 x₀
    (sigma := sigma) (delta := sigma - rho) (m := (rho + sigma) / 2)
    (Cchi := Cchi) hsigma hgap hmid hCchi eta heta hrange houter hlip
    w hlocalW
  have hEta2V : MemHs s g := by
    have hmul : (fun x => eta x * w x) = g := by
      funext x
      dsimp [w, g]
      ring
    rw [← hmul]
    exact hsecond.1
  let theta : ℝ := (rho + 3 * sigma) / 4
  have hEtaZero : ∀ x ∉ E, eta x = 0 := by
    have hmidE : Metric.ball x₀ ((rho + sigma) / 2) ⊆ E :=
      Metric.ball_subset_ball (by linarith)
    intro x hx
    exact Function.notMem_support.mp (fun hx' => hx (hmidE (houter (subset_tsupport eta hx'))))
  have hTestZero : ∀ x ∉ E, g x = 0 := by
    intro x hx
    simp [g, hEtaZero x hx]
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  have hEN : E ⊆ N := Metric.ball_subset_ball htheta.le
  have hclosure : closure E ⊆ N :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball htheta)
  have hsep : ∀ x ∈ E, ∀ y ∈ Nᶜ,
      sigma - theta ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x x₀ < theta := hx
    have hy' : sigma ≤ dist y x₀ := le_of_not_gt hy
    have ht := dist_triangle y x x₀
    rw [dist_comm y x, dist_eq_norm x y] at ht
    linarith only [hx', hy', ht]
  have hlocalE : MemLocalEnergy s E N uₜ := by
    refine ⟨hu.1, ?_, ?_⟩
    · exact hu.2.1.mono_measure (Measure.restrict_mono hEN le_rfl)
    · exact (fractionalEnergy_mono s uₜ hEN (Subset.refl N)).trans_lt hu.2.2
  have horiginalPair : Integrable (energyIntegrand K t uₜ g) volume :=
    localEnergy_testPair_integrable hd hs0 hK hlambda hLambda t E N
      Metric.isBounded_ball hE hN hclosure (sigma - theta) hdelta hsep
      uₜ g hlocalE hext hweighted hEta2V
      (ae_restrict_of_forall_mem hE.compl hTestZero)
  have hlevelData := nestedBallCutoff_signed_energy_identity_global_lower_bound
    hd hs0 hs1 Cchi hCchi x₀ R rho sigma hR hRrho hrhosigma hSigmaR
    eta hrange hone houter hlip hlambda hLambda hK t vST hlevelLocal
    hlevelExt hweightedLevel htailLevel hEtaV hEta2V
  rcases hlevelData with
    ⟨_, _, hlevelSelfPair, hlevelRawPair, _, _, _, _, _, hlevelLower⟩
  have hlevelPair : Integrable (energyIntegrand K t vₜ g) volume := by
    simpa only [g, vₜ, vST, uₜ] using hlevelRawPair
  have hpoint : ∀ z : Space d × Space d,
      energyIntegrand K t vₜ g z ≤ energyIntegrand K t uₜ g z := by
    intro z
    have hscalar := levelPositivePart_squared_cutoff_monotone k
      (uₜ z.1) (uₜ z.2) (eta z.1) (eta z.2)
    have hkernel : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_right hscalar hkernel
  have hintegral := integral_mono hlevelPair horiginalPair hpoint
  have hlevelForm : energyForm K t vₜ g =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand K t vₜ g z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hlevelPair]
    rfl
  have horiginalForm : energyForm K t uₜ g =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand K t uₜ g z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ horiginalPair]
    rfl
  have hformCompare : energyForm K t vₜ g ≤ energyForm K t uₜ g := by
    rw [hlevelForm, horiginalForm]
    exact mul_le_mul_of_nonneg_left hintegral (by norm_num)
  have htailReal : (tail s (R / 2) x₀ vST t).toReal ≤
      (tail s (R / 2) x₀ u t).toReal :=
    ENNReal.toReal_mono htail.ne htailLe
  have hmass : 0 ≤ ∫ x in N, |vₜ x| :=
    setIntegral_nonneg hN (fun x _ => abs_nonneg (vₜ x))
  have hratio : 0 ≤ 2 * sigma / (sigma - rho) :=
    div_nonneg (mul_nonneg (by norm_num) hsigma.le) hgap.le
  have hratioPow : 0 ≤ (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg hratio _
  have hRpow : 0 ≤ (R / 2) ^ (-2 * s) :=
    Real.rpow_nonneg hRhalf.le _
  let mainTerm : ℝ := (lambda / 2) *
    (fractionalEnergy s Set.univ Set.univ w).toReal
  let nearTerm : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
    (∫ x in N, vₜ x ^ 2)
  let farFactor : ℝ := Lambda *
    (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
      (∫ x in N, |vₜ x|)
  let radiusFactor : ℝ := (R / 2) ^ (-2 * s)
  let levelTail : ℝ := (tail s (R / 2) x₀ vST t).toReal
  let originalTail : ℝ := (tail s (R / 2) x₀ u t).toReal
  let levelFar : ℝ := farFactor * (radiusFactor * levelTail)
  let originalFar : ℝ := farFactor * (radiusFactor * originalTail)
  have hfarCoefficient : 0 ≤ farFactor := by
    dsimp [farFactor]
    exact mul_nonneg
      (mul_nonneg (le_trans hlambda.le hLambda) hratioPow) hmass
  have hfarCompare : levelFar ≤ originalFar := by
    dsimp [levelFar, originalFar, farFactor, radiusFactor,
      levelTail, originalTail]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htailReal hRpow) hfarCoefficient
  have hlevelBound : mainTerm - nearTerm - levelFar ≤ energyForm K t vₜ g := by
    simpa only [mainTerm, nearTerm, levelFar, farFactor, radiusFactor,
      levelTail, w, g, vₜ, vST, uₜ, N] using hlevelLower
  have hsourceBound : mainTerm - nearTerm - originalFar ≤
      energyForm K t uₜ g := by
    have htailBound : mainTerm - nearTerm - originalFar ≤
        mainTerm - nearTerm - levelFar := by linarith only [hfarCompare]
    exact (le_trans htailBound hlevelBound).trans hformCompare
  refine ⟨hEtaV, hEta2V, horiginalPair, hlevelSelfPair, ?_⟩
  simpa only [mainTerm, nearTerm, originalFar, farFactor, radiusFactor,
    originalTail, w, g, vₜ, vST, uₜ, N] using hsourceBound

end MathLeanDirichletHeatKernelBounds.Internal.Interior
