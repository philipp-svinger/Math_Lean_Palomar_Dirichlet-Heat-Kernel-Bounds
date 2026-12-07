/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeDeficitGrowth
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorContinuousTrace
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CutoffTraceComparison
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TraceMeasurePersistence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Measure propagation for the actual original continuous interior trace.
The only additional restrictions are numerical geometry and time-length
budgets, independent of the solution and height. The cutoff deficit energy
estimate is derived from the unforced public equation. The original trace is
selected before every height. This is not the construction of a uniform
physical persistence cylinder or an expansion-of-positivity theorem. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem deficit_potential_budget {m1 m2 P1 P2 alpha M V : ℝ}
    (h1 : m2 ≤ 2 * P2)
    (hg : P2 ≤ P1 + (alpha / 16) * M ^ 2 * V)
    (h2 : P1 ≤ (1 / 2 : ℝ) * m1) :
    m2 ≤ m1 + (alpha / 8) * M ^ 2 * V := by
  linarith only [h1, hg, h2]

/-- Actual closed-trace measure persistence under explicit geometric and
pure time-length budgets. No deficit-energy or growth bound is assumed.
The same original unshifted trace works for every admissible height. -/
theorem publicWeak_interiorCutoff_negative_measure_persistence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∃ Ctail : ℝ, 0 < Ctail ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 →
        ∀ (a b : ℝ), a < b →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
          (1 - alpha / 4) * (volume : Measure (Space d)).real (Metric.ball x₀ theta) ≤
            (volume : Measure (Space d)).real (Metric.ball x₀ rho) →
          (b - a) * (volume : Measure (Space d)).real (Metric.ball x₀ sigma) *
              (Cnear * Lambda * (sigma - rho) ^ (-2 * s) +
                Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                  ((R / 2) ^ (-2 * s) * (1 + Ctail))) ≤
            (alpha / 16) * (volume : Measure (Space d)).real (Metric.ball x₀ theta) →
          ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0) →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ sigma), 0 ≤ u z) →
            let I := Ioo a b
            let E := Metric.ball x₀ theta
            ∃ H : ℝ → Lp ℝ 2 (volume.restrict E),
              ContinuousOn H (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict I,
                (H t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => u (t, x))) ∧
              (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict E, 0 ≤ (H t : Space d → ℝ) x) ∧
              ∀ M : ℝ, 0 < M →
                (∀ᵐ t ∂volume.restrict I,
                  tail s (R / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
                alpha * ((volume.restrict E) univ).toReal ≤
                  ((volume.restrict E) {x | M ≤ (H a : Space d → ℝ) x}).toReal →
                ∀ t ∈ Icc a b,
                  (alpha / 2) * ((volume.restrict E) univ).toReal ≤
                    ((volume.restrict E)
                      {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
  have base := publicWeak_interiorCutoff_negativeDeficit_growth_exists hd hs0 hs1 hds
  refine base.elim ?_
  intro Cchi afterChi
  refine afterChi.2.elim ?_
  intro Cnear nearData
  refine nearData.2.2.elim ?_
  intro Ctail tailData
  refine ⟨Cchi, afterChi.1, Cnear, nearData.1, nearData.2.1, Ctail, tailData.1, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have geometry := tailData.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro alpha halpha halpha1 a b hab lambda Lambda K hK hlambda hLambda
    hInner hTime u hu hTail2 hNonneg I E
  have hrhoTheta : rho < theta := by dsimp only [theta]; linarith only [hrs]
  have hthetaSigma : theta < sigma := by dsimp only [theta]; linarith only [hrs]
  have hthetaR : theta < R := hthetaSigma.trans_le hsigmaR
  have hBE : Metric.ball x₀ rho ⊆ E := Metric.ball_subset_ball hrhoTheta.le
  have hEN : E ⊆ Metric.ball x₀ sigma := Metric.ball_subset_ball hthetaSigma.le
  have hEmeas : MeasurableSet E := Metric.isOpen_ball.measurableSet
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hgap : 2 * s * invExponent (∞ : ℝ≥0∞) +
      (d : ℝ) * invExponent (∞ : ℝ≥0∞) < 2 * s := by
    simpa only [invExponent_top, mul_zero, zero_add] using
      mul_pos (by norm_num : (0 : ℝ) < 2) hs0
  have hzeroNorm : mixedLpNorm ∞ ∞ I (Metric.ball x₀ R) (fun _ => (0 : ℝ)) < ∞ := by
    simp [mixedLpNorm]
  have traceData := publicWeak_interior_continuous_trace_exists_unique
    hd hs0 hs1 hds ∞ ∞ (by simp) (by simp) hgap
    x₀ R theta hR (hhalf.trans hrhoTheta.le) hthetaR a b hab
    lambda Lambda K hK hlambda hLambda u (fun _ => 0) hu hTail2 hzeroNorm
  refine traceData.elim ?_
  intro H hHdata
  rcases hHdata with ⟨hHcont, hHrep, _⟩
  have hNonnegE : ∀ᵐ z ∂volume.restrict (I ×ˢ E), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) hEN) hNonneg
  have hNonnegProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict E)), 0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod]
    exact hNonnegE
  have hNonnegSlices := Measure.ae_ae_of_ae_prod hNonnegProd
  have hHnonneg := continuousOn_lp_ae_nonneg (volume.restrict E) hab H hHcont <| by
    filter_upwards [hHrep, hNonnegSlices] with t ht hn
    filter_upwards [ht, hn] with x hx hnx using hx ▸ hnx
  refine ⟨H, hHcont, hHrep, hHnonneg, ?_⟩
  intro M hM hTailMinus hInitial
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have paths := hpaths a b hab lambda Lambda K hK hlambda hLambda
    u hu hTail2 M hM.le hNonneg hTailMinus
  refine paths.elim ?_
  intro hdef afterH
  refine afterH.elim ?_
  intro P pdata
  rcases pdata with ⟨hdefCont, hdefRep, _, _, _, _, _, hGrowth⟩
  have hDefH : ∀ᵐ t ∂volume.restrict I,
      (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * (M - (H t : Space d → ℝ) x)) := by
    filter_upwards [hdefRep, hHrep] with t hdrep hrep
    filter_upwards [hdrep, hrep] with x hx hux
    rw [hux]
    exact hx
  have comparison := continuousOn_cutoff_deficit_trace_comparison
    (volume.restrict E) hab eta hsmooth.continuous.measurable hrange
    H hdef hHcont hdefCont hDefH
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hPotentialA := (comparison a ha).2.1
  let rate : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s) +
    Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
      ((R / 2) ^ (-2 * s) * (1 + Ctail))
  let V : ℝ := (volume : Measure (Space d)).real (Metric.ball x₀ sigma)
  let VE : ℝ := ((volume.restrict E) univ).toReal
  have hRate0 : 0 ≤ rate := by
    have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
    have hgap0 : 0 ≤ sigma - rho := (sub_pos.mpr hrs).le
    have hrho0 : 0 < rho := (half_pos hR).trans_le hhalf
    have hsigma0 : 0 < sigma := hrho0.trans hrs
    dsimp only [rate]
    exact add_nonneg
      (mul_nonneg (mul_nonneg nearData.1.le hLambda0) (Real.rpow_nonneg hgap0 _))
      (mul_nonneg
        (mul_nonneg hLambda0
          (Real.rpow_nonneg (div_nonneg (by positivity : 0 ≤ 2 * sigma) hgap0) _))
        (mul_nonneg (Real.rpow_nonneg (half_pos hR).le _)
          (add_nonneg zero_le_one tailData.1.le)))
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hTime' : (b - a) * V * rate ≤ (alpha / 16) * VE := by
    simpa only [V, VE, E, Measure.restrict_apply_univ, measureReal_def] using hTime
  have hInner' : (1 - alpha / 4) * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict (Metric.ball x₀ rho)) univ).toReal := by
    simpa only [E, Measure.restrict_apply_univ, measureReal_def] using hInner
  intro t ht
  have hCutRep := (comparison t ht).1
  have hCutRepB : (hdef t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ rho)]
      (fun x => eta x * (M - (H t : Space d → ℝ) x)) :=
    ae_restrict_of_ae_restrict_of_subset hBE hCutRep
  have hInnerEq :
      (∫ x in Metric.ball x₀ rho, (max (M - (H t : Space d → ℝ) x) 0) ^ 2) =
        ∫ x in Metric.ball x₀ rho, (max ((hdef t : Space d → ℝ) x) 0) ^ 2 := by
    apply integral_congr_ae
    filter_upwards [hCutRepB, ae_restrict_mem Metric.isOpen_ball.measurableSet]
      with x hx hxb
    have hEta : eta x = 1 := hone x (Metric.ball_subset_closedBall hxb)
    rw [hx, hEta, one_mul]
  have hSqMem : MemLp (fun x => max ((hdef t : Space d → ℝ) x) 0) 2
      (volume.restrict E) :=
    (memLp_congr_ae (positivePartL2_ae (hdef t))).1 (Lp.memLp (positivePartL2 (hdef t)))
  have hInnerPot :
      (∫ x in Metric.ball x₀ rho, (max (M - (H t : Space d → ℝ) x) 0) ^ 2) ≤
        2 * positivePartPotential (hdef t) := by
    calc
      _ = ∫ x in Metric.ball x₀ rho, (max ((hdef t : Space d → ℝ) x) 0) ^ 2 := hInnerEq
      _ ≤ ∫ x in E, (max ((hdef t : Space d → ℝ) x) 0) ^ 2 :=
        integral_mono_measure (Measure.restrict_mono hBE le_rfl)
          (ae_of_all _ (fun x => sq_nonneg _)) hSqMem.integrable_sq
      _ = 2 * positivePartPotential (hdef t) := by
        rw [positivePartPotential_eq_integral, integral_const_mul]
        ring
  have hIncrement : (t - a) * M ^ 2 * V * rate ≤ (alpha / 16) * M ^ 2 * VE := by
    calc
      (t - a) * M ^ 2 * V * rate ≤ (b - a) * M ^ 2 * V * rate :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (sq_nonneg M)) hV0) hRate0
      _ = M ^ 2 * ((b - a) * V * rate) := by ring
      _ ≤ M ^ 2 * ((alpha / 16) * VE) := mul_le_mul_of_nonneg_left hTime' (sq_nonneg M)
      _ = (alpha / 16) * M ^ 2 * VE := by ring
  have hGrowthAt : positivePartPotential (hdef t) ≤ positivePartPotential (hdef a) +
      (alpha / 16) * M ^ 2 * VE := by
    have hg : positivePartPotential (hdef t) ≤ positivePartPotential (hdef a) +
        (t - a) * M ^ 2 * V * rate := hGrowth a t ha ht ht.1
    exact hg.trans (add_le_add le_rfl hIncrement)
  have hEnergy := deficit_potential_budget hInnerPot hGrowthAt hPotentialA
  have hPersist := positive_deficit_measure_persists E (Metric.ball x₀ rho)
    hEmeas Metric.isOpen_ball.measurableSet hBE measure_ball_lt_top
    alpha M halpha halpha1 hM (H a) (H t) (Lp.memLp (H a))
    ((Lp.memLp (H t)).mono_measure (Measure.restrict_mono hBE le_rfl))
    (hHnonneg a ha) hInitial hInner' hEnergy
  have hMeasureMono :
      (volume.restrict (Metric.ball x₀ rho))
          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} ≤
        (volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} :=
    Measure.le_iff'.1 (Measure.restrict_mono hBE le_rfl) _
  exact hPersist.trans (ENNReal.toReal_mono (measure_ne_top (volume.restrict E) _) hMeasureMono)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
