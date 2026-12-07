/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualMeasurePersistence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PersistenceGeometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform physical time persistence, assembled from the actual cutoff-energy
measure estimate and the dimensionally scaled ball geometry. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- A short uniform time interval preserves a fixed fraction of a high set on
one common continuous trace of the original, unshifted solution. The negative
ordinary tail controls the cutoff cost; the trace is chosen before the height. -/
theorem publicWeak_buffered_negative_measure_persistence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∀ alpha : ℝ, 0 < alpha → alpha ≤ 1 →
    ∀ lambda Lambda : ℝ, 0 < lambda → lambda ≤ Lambda →
      ∃ delta : ℝ, 0 < delta ∧ delta < 1 ∧
        ∀ (R : ℝ) (x₀ : Space d), 0 < R →
          ∀ (a b : ℝ), a < b → b - a ≤ delta * R ^ (2 * s) →
            ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
              ∀ u : SpaceTime d → ℝ,
                IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (3 * R / 2)) u
                  (fun _ => 0) →
                MemLp (fun t =>
                    (tail s ((3 * R / 2) / 2) x₀ u t).toReal) 2
                  (volume.restrict (Ioo a b)) →
                (∀ᵐ z ∂volume.restrict
                  (Ioo a b ×ˢ Metric.ball x₀ (3 * R / 2)), 0 ≤ u z) →
                ∃ H : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ R)),
                  ContinuousOn H (Icc a b) ∧
                  (∀ᵐ t ∂volume.restrict (Ioo a b),
                    (H t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ R)]
                      (fun x => u (t, x))) ∧
                  (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict (Metric.ball x₀ R),
                    0 ≤ (H t : Space d → ℝ) x) ∧
                  ∀ M : ℝ, 0 < M →
                    (∀ᵐ t ∂volume.restrict (Ioo a b),
                      tail s ((3 * R / 2) / 2) x₀
                        (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
                    alpha * (volume : Measure (Space d)).real
                        (Metric.ball x₀ R) ≤
                      ((volume.restrict (Metric.ball x₀ R))
                        {x | M ≤ (H a : Space d → ℝ) x}).toReal →
                    (∀ t ∈ Icc a b,
                      (alpha / 2) * (volume : Measure (Space d)).real
                          (Metric.ball x₀ R) ≤
                        ((volume.restrict (Metric.ball x₀ R))
                          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal) ∧
                    (∀ᵐ t ∂volume.restrict (Ioo a b),
                      (alpha / 2) * (volume : Measure (Space d)).real
                          (Metric.ball x₀ R) ≤
                        ((volume.restrict (Metric.ball x₀ R))
                          {x | (alpha / 16) * M ≤ u (t, x)}).toReal) := by
  obtain ⟨_Cchi, _hCchi, Cnear, hCnear, _hCnearFormula, Ctail, hCtail, hBase⟩ :=
    publicWeak_interiorCutoff_negative_measure_persistence_exists hd hs0 hs1 hds
  intro alpha halpha halpha1 lambda Lambda hlambda hlambdaLambda
  have hLambda : 0 < Lambda := lt_of_lt_of_le hlambda hlambdaLambda
  obtain ⟨beta, gamma, delta, _hbeta, _hgamma, hdelta, hdelta1, hgeometry⟩ :=
    choose_uniform_persistence_geometry hd s alpha Cnear Ctail Lambda
      hs0 halpha halpha1 hCnear hCtail hLambda
  refine ⟨delta, hdelta, hdelta1, ?_⟩
  intro R x₀ hR a b hab hlength K hK u hu hTail₂ hNonneg
  let Parent : ℝ := 3 * R / 2
  let rho : ℝ := beta * R
  let sigma : ℝ := gamma * R
  let theta : ℝ := (rho + 3 * sigma) / 4
  rcases hgeometry R x₀ hR with
    ⟨hRadii, hmiddle, _hBallSubset, hinnerMass,
      _hRhoPos, _hRhoTop, _hSigmaPos, _hSigmaTop,
      _hParentPos, _hParentTop, _hOuterPos, _hOuterTop,
      _hgapExact, hbudget⟩
  rcases hRadii with ⟨hhalf, hrhosigma, hsigmaparent⟩
  have hthetaR : theta = R := by
    dsimp [theta, rho, sigma]
    exact hmiddle
  have hInner :
      (1 - alpha / 4) * (volume : Measure (Space d)).real
          (Metric.ball x₀ theta) ≤
        (volume : Measure (Space d)).real (Metric.ball x₀ rho) := by
    rw [hthetaR]
    exact hinnerMass
  have hParentPos : 0 < Parent := by
    dsimp [Parent]
    positivity
  have hParentHalfPos : 0 < Parent / 2 := by
    dsimp [Parent]
    positivity
  have hrhoPos : 0 < rho := lt_of_lt_of_le hParentHalfPos hhalf
  have hsigmaPos : 0 < sigma := hrhoPos.trans hrhosigma
  have hgapPos : 0 < sigma - rho := sub_pos.mpr hrhosigma
  have _hratioPos : 0 < 2 * sigma / (sigma - rho) :=
    div_pos (mul_pos (by norm_num) hsigmaPos) hgapPos
  let rate : ℝ :=
    Cnear * Lambda * (sigma - rho) ^ (-2 * s) +
      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
        ((Parent / 2) ^ (-2 * s) * (1 + Ctail))
  have hRatePos : 0 < rate := by
    dsimp [rate]
    positivity
  let vSigma : ℝ := (volume : Measure (Space d)).real (Metric.ball x₀ sigma)
  let vOuter : ℝ := (volume : Measure (Space d)).real (Metric.ball x₀ R)
  have hvSigma : 0 ≤ vSigma := ENNReal.toReal_nonneg
  have hnegExp : -2 * s = -(2 * s) := by ring
  have hbudget' : delta * R ^ (2 * s) * vSigma * rate ≤
      (alpha / 16) * vOuter := by
    simpa only [vSigma, vOuter, rate, rho, sigma, Parent, hnegExp] using hbudget
  have htime :
      (b - a) * (volume : Measure (Space d)).real (Metric.ball x₀ sigma) * rate ≤
        (alpha / 16) * (volume : Measure (Space d)).real (Metric.ball x₀ theta) := by
    calc
      (b - a) * vSigma * rate ≤ (delta * R ^ (2 * s)) * vSigma * rate :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlength hvSigma) hRatePos.le
      _ ≤ (alpha / 16) * vOuter := hbudget'
      _ = (alpha / 16) *
          (volume : Measure (Space d)).real (Metric.ball x₀ theta) := by
        dsimp only [vOuter]
        rw [← hthetaR]
  have hNonnegSigma : ∀ᵐ z ∂volume.restrict
      (Ioo a b ×ˢ Metric.ball x₀ sigma), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Set.Subset.refl (Ioo a b))
        (Metric.ball_subset_ball hsigmaparent)) hNonneg
  have hfamily := hBase x₀ Parent rho sigma hParentPos hhalf hrhosigma hsigmaparent
  rcases hfamily with
    ⟨eta, _hetaSmooth, _hetaRange, _hetaOne, _hetaCompact,
      _hetaSupport, _hetaSupport', _hetaLip, hwithEta⟩
  have hresponse := hwithEta alpha halpha halpha1 a b hab
    lambda Lambda K hK hlambda hlambdaLambda hInner htime u hu hTail₂ hNonnegSigma
  rcases hresponse with ⟨H, hHcont, hHrep, hHnonneg, hHheight⟩
  let motive : Set (Space d) → Prop := fun D =>
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn H (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (H t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) ∧
      (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D, 0 ≤ (H t : Space d → ℝ) x) ∧
      ∀ M : ℝ, 0 < M →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
        alpha * (volume : Measure (Space d)).real D ≤
          ((volume.restrict D) {x | M ≤ (H a : Space d → ℝ) x}).toReal →
        (∀ t ∈ Icc a b,
          (alpha / 2) * (volume : Measure (Space d)).real D ≤
            ((volume.restrict D)
              {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          (alpha / 2) * (volume : Measure (Space d)).real D ≤
            ((volume.restrict D)
              {x | (alpha / 16) * M ≤ u (t, x)}).toReal)
  have hOld : motive (Metric.ball x₀ theta) := by
    refine ⟨H, hHcont, hHrep, hHnonneg, ?_⟩
    intro M hM hTailM hInitial
    have hVolE : ((volume.restrict (Metric.ball x₀ theta)) univ).toReal =
        (volume : Measure (Space d)).real (Metric.ball x₀ theta) := by
      simp only [Measure.restrict_apply_univ, measureReal_def]
    have hInitialPDE :
        alpha * ((volume.restrict (Metric.ball x₀ theta)) univ).toReal ≤
          ((volume.restrict (Metric.ball x₀ theta))
            {x | M ≤ (H a : Space d → ℝ) x}).toReal := by
      simpa only [← hVolE] using hInitial
    have hPDE := hHheight M hM hTailM hInitialPDE
    have hclosed : ∀ t ∈ Icc a b,
        (alpha / 2) * (volume : Measure (Space d)).real
            (Metric.ball x₀ theta) ≤
          ((volume.restrict (Metric.ball x₀ theta))
            {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
      intro t ht
      have hAt : (alpha / 2) *
          ((volume.restrict (Metric.ball x₀ theta)) univ).toReal ≤
          ((volume.restrict (Metric.ball x₀ theta))
            {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := hPDE t ht
      rw [hVolE] at hAt
      exact hAt
    refine ⟨hclosed, ?_⟩
    filter_upwards [hHrep, ae_restrict_mem measurableSet_Ioo] with t hrep htI
    have htcc : t ∈ Icc a b := ⟨le_of_lt htI.1, le_of_lt htI.2⟩
    have hsets :
        (volume.restrict (Metric.ball x₀ theta))
            {x | (alpha / 16) * M ≤ u (t, x)} =
          (volume.restrict (Metric.ball x₀ theta))
            {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} := by
      apply measure_congr
      filter_upwards [hrep] with x hx
      simp [hx]
    have hAt := hclosed t htcc
    rw [← hsets] at hAt
    exact hAt
  have hballEq : Metric.ball x₀ theta = Metric.ball x₀ R :=
    congrArg (Metric.ball x₀) hthetaR
  have hAtR : motive (Metric.ball x₀ R) :=
    Eq.mp (congrArg motive hballEq) hOld
  simpa only [motive] using hAtR

end MathLeanDirichletHeatKernelBounds.Internal.Interior
