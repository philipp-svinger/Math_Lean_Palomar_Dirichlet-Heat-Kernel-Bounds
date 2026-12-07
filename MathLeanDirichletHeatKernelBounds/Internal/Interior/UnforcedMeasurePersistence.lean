/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedTruncatedMixedBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedInteriorTrace
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeLevelDensity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CutoffTraceComparison
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TraceMeasurePersistence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PersistenceGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All-dimensional unforced buffered measure persistence.
The same actual sharp cutoff balance gives negative-deficit potential growth.
A common original continuous trace is selected before every height. Numerical
radius and time budgets are discharged by the existing scaled geometry. The
ordinary real tail L² assumption is retained as preliminary analytic data.
No optimal dependence on alpha, expansion of positivity, or main-result
closure is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem unforcedPersistence_integral_upper {a b c e : ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    (v : ℝ → ℝ) (hv : Integrable v (volume.restrict (Ioo a b)))
    (C : ℝ) (hbound : ∀ᵐ t ∂volume.restrict (Ioo a b), v t ≤ C) :
    (∫ t in c..e, v t) ≤ (e - c) * C := by
  have hsub : Ioo c e ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hvOn : IntegrableOn v (Ioo a b) volume := hv
  let : IsFiniteMeasure (volume.restrict (Ioo c e)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hi := integral_mono_ae (hvOn.mono_set hsub) (integrable_const C)
    (hbound.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hi' : (∫ t in c..e, v t) ≤ ∫ _ in c..e, C := by
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using hi
  exact hi'.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])

private theorem unforcedPersistence_growth {d : ℕ}
    {s a b Parent rho sigma Cnear Ctail lambda Lambda M : ℝ}
    (hParentPos : 0 < Parent) (hhalf : Parent / 2 ≤ rho) (hrhosigma : rho < sigma)
    (hCnear : 0 < Cnear) (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda)
    (x₀ : Space d) (pot energy mixed mass far : ℝ → ℝ)
    (hEnergy0 : ∀ t, 0 ≤ energy t) (hMixed0 : ∀ t, 0 ≤ mixed t) :
    let I := Ioo a b
    let N := Metric.ball x₀ sigma
    let A := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let B := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    let T := (1 + Ctail) * M
    let rate := A + B * ((Parent / 2) ^ (-2 * s) * (1 + Ctail))
    Integrable mass (volume.restrict I) → Integrable far (volume.restrict I) →
    (∀ᵐ t ∂volume.restrict I,
      mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N ∧
      far t ≤ M * (volume : Measure (Space d)).real N * ((Parent / 2) ^ (-2 * s) * T)) →
    (∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      pot e - pot c + (lambda / 2) * (∫ t in c..e, energy t) + (∫ t in c..e, mixed t) ≤
        A * (∫ t in c..e, mass t) + B * (∫ t in c..e, far t)) →
    ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      pot e ≤ pot c + (e - c) * M ^ 2 * (volume : Measure (Space d)).real N * rate := by
  intro I N A B T rate hmass hfar hDensityBounds hweighted c e hc he hce
  have hgap0 : 0 < sigma - rho := sub_pos.mpr hrhosigma
  have hrho : 0 < rho := (half_pos hParentPos).trans_le hhalf
  have hsigma : 0 < sigma := hrho.trans hrhosigma
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hlambdaLambda
  have hA0 : 0 ≤ A := mul_nonneg (mul_nonneg hCnear.le hLambda0)
    (Real.rpow_nonneg hgap0.le _)
  have hB0 : 0 ≤ B := mul_nonneg hLambda0
    (Real.rpow_nonneg (div_nonneg (by positivity : 0 ≤ 2 * sigma) hgap0.le) _)
  have hPotential := hweighted c e hc he hce
  have hEnergyNonneg : 0 ≤ (lambda / 2) * (∫ t in c..e, energy t) := by
    apply mul_nonneg (by linarith only [hlambda])
    exact intervalIntegral.integral_nonneg_of_forall hce hEnergy0
  have hMixedNonneg : 0 ≤ ∫ t in c..e, mixed t :=
    intervalIntegral.integral_nonneg_of_forall hce hMixed0
  have hDrop : pot e - pot c ≤
      A * (∫ t in c..e, mass t) + B * (∫ t in c..e, far t) := by
    linarith only [hPotential, hEnergyNonneg, hMixedNonneg]
  have hMassI := unforcedPersistence_integral_upper hc he hce mass hmass
    (M ^ 2 * (volume : Measure (Space d)).real N) (hDensityBounds.mono (fun _ ht => ht.1))
  have hFarI := unforcedPersistence_integral_upper hc he hce far hfar
    (M * (volume : Measure (Space d)).real N * ((Parent / 2) ^ (-2 * s) * T))
    (hDensityBounds.mono (fun _ ht => ht.2))
  have hFinal := hDrop.trans (add_le_add
    (mul_le_mul_of_nonneg_left hMassI hA0) (mul_le_mul_of_nonneg_left hFarI hB0))
  have hscalar : A * ((e - c) * (M ^ 2 * (volume : Measure (Space d)).real N)) +
      B * ((e - c) * (M * (volume : Measure (Space d)).real N * ((Parent / 2) ^ (-2 * s) *
        T))) =
      (e - c) * (A * M ^ 2 * (volume : Measure (Space d)).real N +
        B * M * (volume : Measure (Space d)).real N * ((Parent / 2) ^ (-2 * s) * T)) := by ring
  rw [hscalar] at hFinal
  have hfactor :
      (e - c) * (A * M ^ 2 * (volume : Measure (Space d)).real N +
        B * M * (volume : Measure (Space d)).real N * ((Parent / 2) ^ (-2 * s) * T)) =
      (e - c) * M ^ 2 * (volume : Measure (Space d)).real N * rate := by
    dsimp only [A, B, T, rate]
    ring
  rw [hfactor] at hFinal
  have hscalar (x y z : ℝ) (h : x - y ≤ z) : x ≤ y + z := by linarith only [h]
  exact hscalar _ _ _ hFinal

private theorem unforcedPersistence_closed_height {d : ℕ} {a b alpha M V rate : ℝ}
    {E : Set (Space d)} {rho : ℝ} (x₀ : Space d) (hab : a < b)
    (hM : 0 < M) (halpha : 0 < alpha) (halpha1 : alpha ≤ 1)
    (hRatePos : 0 < rate) (hV0 : 0 ≤ V)
    (hEmeas : MeasurableSet E) (hEfin : volume E < ∞)
    (hBE : Metric.ball x₀ rho ⊆ E) (eta : Space d → ℝ)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (H hdef : ℝ → Lp ℝ 2 (volume.restrict E))
    (hHnonneg : ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict E, 0 ≤ (H t : Space d → ℝ) x)
    (hClosedRep : ∀ t ∈ Icc a b, (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * (M - (H t : Space d → ℝ) x)))
    (hDefClosed : ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict E, (hdef t : Space d → ℝ) x ≤ M)
    (hPotentialA : positivePartPotential (hdef a) ≤ (1 / 2 : ℝ) *
      (∫ x in E, (max (M - (H a : Space d → ℝ) x) 0) ^ 2))
    (hGrowth : ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      positivePartPotential (hdef e) ≤ positivePartPotential (hdef c) + (e - c) * M ^ 2 * V * rate)
    (hInitial : alpha * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict E) {x | M ≤ (H a : Space d → ℝ) x}).toReal)
    (hInner' : (1 - alpha / 4) * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict (Metric.ball x₀ rho)) univ).toReal)
    (hTime' : (b - a) * V * rate ≤ (alpha / 16) * ((volume.restrict E) univ).toReal) :
    ∀ t ∈ Icc a b, (alpha / 2) * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin.ne
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  let VE : ℝ := ((volume.restrict E) univ).toReal
  have hRate0 : 0 ≤ rate := hRatePos.le
  intro t ht
  have hCutRep := hClosedRep t ht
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
      (volume.restrict E) := by
    apply MemLp.of_bound
      ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (hdef t))) M
    filter_upwards [hDefClosed t ht] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le hx hM.le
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
  have hEnergy :
      (∫ x in Metric.ball x₀ rho, (max (M - (H t : Space d → ℝ) x) 0) ^ 2) ≤
        (∫ x in E, (max (M - (H a : Space d → ℝ) x) 0) ^ 2) +
          (alpha / 8) * M ^ 2 * ((volume.restrict E) univ).toReal := by
    calc
      _ ≤ 2 * positivePartPotential (hdef t) := hInnerPot
      _ ≤ 2 * (positivePartPotential (hdef a) + (alpha / 16) * M ^ 2 * VE) :=
        mul_le_mul_of_nonneg_left hGrowthAt (by norm_num : (0 : ℝ) ≤ 2)
      _ ≤ 2 * ((1 / 2 : ℝ) *
          (∫ x in E, (max (M - (H a : Space d → ℝ) x) 0) ^ 2) +
            (alpha / 16) * M ^ 2 * VE) :=
        mul_le_mul_of_nonneg_left (add_le_add hPotentialA le_rfl)
          (by norm_num : (0 : ℝ) ≤ 2)
      _ = _ := by dsimp only [VE]; ring
  have hPersist := positive_deficit_measure_persists E (Metric.ball x₀ rho)
      hEmeas Metric.isOpen_ball.measurableSet hBE hEfin
    alpha M halpha halpha1 hM (H a) (H t) (Lp.memLp (H a))
    ((Lp.memLp (H t)).mono_measure (Measure.restrict_mono hBE le_rfl))
    (hHnonneg a ha) hInitial hInner' hEnergy
  have hMeasureMono :
      (volume.restrict (Metric.ball x₀ rho))
          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} ≤
        (volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} :=
    Measure.le_iff'.1 (Measure.restrict_mono hBE le_rfl) _
  exact hPersist.trans (ENNReal.toReal_mono (measure_ne_top (volume.restrict E) _) hMeasureMono)

private theorem unforcedPersistence_positive_height {d : ℕ}
    {s a b Parent rho sigma Cnear Ctail lambda Lambda M alpha : ℝ} {E : Set (Space d)}
    (hab : a < b) (hParentPos : 0 < Parent) (hhalf : Parent / 2 ≤ rho) (hrhosigma : rho < sigma)
    (hCnear : 0 < Cnear) (hCtail : 0 < Ctail)
    (hlambda : 0 < lambda) (hlambdaLambda : lambda ≤ Lambda)
    (hM : 0 < M) (halpha : 0 < alpha) (halpha1 : alpha ≤ 1)
    (hEmeas : MeasurableSet E) (hEfin : volume E < ∞)
    (x₀ : Space d) (hBE : Metric.ball x₀ rho ⊆ E)
    (eta : Space d → ℝ) (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (K : Kernel d) (u : SpaceTime d → ℝ) (H hdef : ℝ → Lp ℝ 2 (volume.restrict E))
    (hHcont : ContinuousOn H (Icc a b)) (hdefCont : ContinuousOn hdef (Icc a b))
    (hHnonneg : ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict E, 0 ≤ (H t : Space d → ℝ) x) :
    let I := Ioo a b
    let negu := fun z => -u z
    let v := fun z => levelPositivePart (-M) (negu z)
    let energy := fun t => (fractionalEnergy s univ univ (fun x => eta x * v (t, x))).toReal
    let N := Metric.ball x₀ sigma
    let mass := fun t => ∫ x in N, v (t, x) ^ 2
    let far := fun t => (∫ x in N, |v (t, x)|) *
      ((Parent / 2) ^ (-2 * s) * (tail s (Parent / 2) x₀ v t).toReal)
    let mixed := fun t => (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball x₀ rho, v (t, x)) *
      (∫ y in Metric.ball x₀ rho, negativePart (negu (t, y) - (-M)))
    let A := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let B := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    let rate := A + B * ((Parent / 2) ^ (-2 * s) * (1 + Ctail))
    IsWeakSolution s K I (Metric.ball x₀ Parent) negu 0 →
    (∀ᵐ z ∂volume.restrict (I ×ˢ E), 0 ≤ u z) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ N), 0 ≤ u z) →
    (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => u (t, x))) →
    (∀ᵐ t ∂volume.restrict I, (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
      (fun x => eta x * (negu (t, x) - (-M)))) →
    (∀ᵐ t ∂volume.restrict I, tail s (Parent / 2) x₀
      (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
    (∀ t, tail s (Parent / 2) x₀ (fun z => positivePart (M - u z)) t ≤
      tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t + ENNReal.ofReal (Ctail * M)) →
    Integrable mass (volume.restrict I) → Integrable far (volume.restrict I) →
    (∀ t, 0 ≤ mixed t) →
    (∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      positivePartPotential (hdef e) - positivePartPotential (hdef c) +
        (lambda / 2) * (∫ t in c..e, energy t) + (∫ t in c..e, mixed t) ≤
          A * (∫ t in c..e, mass t) + B * (∫ t in c..e, far t)) →
    0 < rate →
    (b - a) * (volume : Measure (Space d)).real N * rate ≤ (alpha / 16) * volume.real E →
    (1 - alpha / 4) * (volume : Measure (Space d)).real E ≤ volume.real (Metric.ball x₀ rho) →
    alpha * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict E) {x | M ≤ (H a : Space d → ℝ) x}).toReal →
    ∀ t ∈ Icc a b, (alpha / 2) * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
  intro I negu v energy N mass far mixed A B rate hNegWeak hNonnegE hNonnegSigma hHrep
    hdefRep hTailMinus hTailCompare hmass hfar hMixed0 hweighted hRatePos htime hInner hInitial
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hEfin.ne
  have hParentHalfPos := half_pos hParentPos
  have hShift (z : SpaceTime d) : negu z - (-M) = M - u z := by dsimp only [negu]; ring
  have hPart (z : SpaceTime d) : levelPositivePart (-M) (negu z) = positivePart (M - u z) := by
    change max (negu z - (-M)) 0 = max (M - u z) 0
    rw [hShift]
  have hDefH : ∀ᵐ t ∂volume.restrict I,
      (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * (M - (H t : Space d → ℝ) x)) := by
    filter_upwards [hdefRep, hHrep] with t hdrep hrep
    filter_upwards [hdrep, hrep] with x hx hux
    rw [hx, hShift, hux]
  have comparison := continuousOn_cutoff_deficit_trace_comparison
    (volume.restrict E) hab eta hsmooth.continuous.measurable hrange H hdef hHcont hdefCont hDefH
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hPotentialA := (comparison a ha).2.1
  have hDefRaw : ∀ᵐ t ∂volume.restrict I,
      (hdef t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => eta x * (M - u (t, x))) := by
    filter_upwards [hdefRep] with t ht
    filter_upwards [ht] with x hx
    rw [hx, hShift]
  have hDefClosed :=
    negative_level_trace_upper hab hM.le hEfin eta hrange u hdef hdefCont hNonnegE hDefRaw
  let T : ℝ := (1 + Ctail) * M
  have hT : 0 ≤ T := mul_nonneg (add_nonneg zero_le_one hCtail.le) hM.le
  have hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ N), v z ≤ M := by
    filter_upwards [hNonnegSigma] with z hz
    change levelPositivePart (-M) (negu z) ≤ M
    rw [hPart]
    exact max_le (sub_le_self M hz) hM.le
  have hTailHeight : ∀ᵐ t ∂volume.restrict I,
      tail s (Parent / 2) x₀ v t ≤ ENNReal.ofReal T := by
    filter_upwards [hTailMinus] with t ht
    have hDeficit := hTailCompare t
    have hp : (fun z => positivePart (M - u z)) = v := funext fun z => (hPart z).symm
    rw [hp] at hDeficit
    calc
      _ ≤ tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t + ENNReal.ofReal (Ctail * M) :=
        hDeficit
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal (Ctail * M) := add_le_add ht le_rfl
      _ = ENNReal.ofReal T := by
        rw [← ENNReal.ofReal_add hM.le (mul_nonneg hCtail.le hM.le)]
        congr 1
        dsimp only [T]
        ring
  have hum : AEStronglyMeasurable negu (volume.restrict (I ×ˢ univ)) := hNegWeak.2.2.2.1
  have hDensityBounds := negative_level_density_bounds x₀ N measure_ball_lt_top
    hParentHalfPos.le hM.le hT negu hum hBound hTailHeight
  have hGrowth := unforcedPersistence_growth (s := s) (M := M) (Ctail := Ctail)
    hParentPos hhalf hrhosigma hCnear hlambda hlambdaLambda x₀
    (fun t => positivePartPotential (hdef t)) energy mixed mass far
    (fun _ => ENNReal.toReal_nonneg) hMixed0 hmass hfar hDensityBounds hweighted
  have hTime' : (b - a) * (volume : Measure (Space d)).real N * rate ≤
      (alpha / 16) * ((volume.restrict E) univ).toReal := by
    simpa only [N, Measure.restrict_apply_univ, measureReal_def] using htime
  have hInner' : (1 - alpha / 4) * ((volume.restrict E) univ).toReal ≤
      ((volume.restrict (Metric.ball x₀ rho)) univ).toReal := by
    simpa only [Measure.restrict_apply_univ, measureReal_def] using hInner
  exact unforcedPersistence_closed_height x₀ hab hM halpha halpha1 hRatePos
    ENNReal.toReal_nonneg hEmeas hEfin hBE eta hone H hdef hHnonneg
    (fun t ht => (comparison t ht).1) hDefClosed hPotentialA hGrowth hInitial hInner' hTime'

private def unforcedPersistence_trace_statement {d : ℕ} (s a b Parent alpha : ℝ)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (D : Set (Space d)) : Prop :=
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict D),
      ContinuousOn H (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (H t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x))) ∧
      (∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D, 0 ≤ (H t : Space d → ℝ) x) ∧
      ∀ M : ℝ, 0 ≤ M →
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

private theorem unforcedPersistence_trace_output {d : ℕ} {s a b Parent alpha : ℝ}
    (x₀ : Space d) (E : Set (Space d)) (u : SpaceTime d → ℝ)
    (H : ℝ → Lp ℝ 2 (volume.restrict E))
    (hHcont : ContinuousOn H (Icc a b))
    (hHrep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => u (t, x)))
    (hHnonneg : ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict E, 0 ≤ (H t : Space d → ℝ) x)
    (halpha1 : alpha ≤ 1)
    (hPositiveHeight : ∀ M : ℝ, 0 < M →
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
      alpha * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict E) {x | M ≤ (H a : Space d → ℝ) x}).toReal →
      ∀ t ∈ Icc a b, (alpha / 2) * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal) :
    unforcedPersistence_trace_statement s a b Parent alpha x₀ u E := by
  refine ⟨H, hHcont, hHrep, hHnonneg, ?_⟩
  intro M hM hTailM hInitial
  have hVolE : ((volume.restrict E) univ).toReal =
      (volume : Measure (Space d)).real E := by
    simp only [Measure.restrict_apply_univ, measureReal_def]
  have hInitialPDE :
      alpha * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict E)
          {x | M ≤ (H a : Space d → ℝ) x}).toReal := by
    simpa only [← hVolE] using hInitial
  have hclosed : ∀ t ∈ Icc a b,
      (alpha / 2) * (volume : Measure (Space d)).real E ≤
        ((volume.restrict E)
          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
    by_cases hMzero : M = 0
    · subst M
      intro t ht
      have hSetFull : (volume.restrict E)
          {x | (alpha / 16) * 0 ≤ (H t : Space d → ℝ) x} =
          (volume.restrict E) univ := by
        apply measure_congr
        filter_upwards [hHnonneg t ht] with x hx
        change ((alpha / 16) * 0 ≤ (H t : Space d → ℝ) x) ↔ True
        simp only [mul_zero]
        exact iff_true_intro hx
      rw [hSetFull, hVolE]
      calc
        (alpha / 2) * (volume : Measure (Space d)).real E ≤
            1 * (volume : Measure (Space d)).real E :=
          mul_le_mul_of_nonneg_right (by linarith only [halpha1]) ENNReal.toReal_nonneg
        _ = _ := one_mul _
    · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMzero)
      have hPDE := hPositiveHeight M hMpos hTailM hInitialPDE
      intro t ht
      have hAt := hPDE t ht
      rw [hVolE] at hAt
      exact hAt
  refine ⟨hclosed, ?_⟩
  filter_upwards [hHrep, ae_restrict_mem measurableSet_Ioo] with t hrep htI
  have htcc : t ∈ Icc a b := ⟨le_of_lt htI.1, le_of_lt htI.2⟩
  have hsets :
      (volume.restrict E)
          {x | (alpha / 16) * M ≤ u (t, x)} =
        (volume.restrict E)
          {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x} := by
    apply measure_congr
    filter_upwards [hrep] with x hx
    simp [hx]
  have hAt := hclosed t htcc
  rw [← hsets] at hAt
  exact hAt

/-- A short uniform time interval preserves a fixed fraction of a high set on
one common continuous trace of the original, unshifted solution. The negative
ordinary tail controls the cutoff cost; the trace is chosen before the height. -/
theorem publicWeak_unforced_buffered_negative_measure_persistence_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    :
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
                  ∀ M : ℝ, 0 ≤ M →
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
  have sharp :=
    publicWeak_unforced_interiorCutoff_arbitraryLevel_truncated_mixed_weighted_balance_exists
    hd hs0 hs1
  refine sharp.elim ?_
  intro Cchi chiData
  refine chiData.2.elim ?_
  intro Cnear nearData
  have tails := ordinaryTail_positivePart_sub_le_negativePart_add_constant hd hs0
  refine tails.elim ?_
  intro Ctail tailData
  have hCnear : 0 < Cnear := nearData.1
  have hCtail : 0 < Ctail := tailData.1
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
  have family := nearData.2.2 x₀ Parent rho sigma hParentPos hhalf hrhosigma hsigmaparent
  refine family.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  let I := Ioo a b
  let E := Metric.ball x₀ theta
  have hrhoTheta : rho < theta := by dsimp only [theta]; linarith only [hrhosigma]
  have hthetaSigma : theta < sigma := by dsimp only [theta]; linarith only [hrhosigma]
  have hthetaParent : theta < Parent := hthetaSigma.trans_le hsigmaparent
  have hBE : Metric.ball x₀ rho ⊆ E := Metric.ball_subset_ball hrhoTheta.le
  have hEN : E ⊆ Metric.ball x₀ sigma := Metric.ball_subset_ball hthetaSigma.le
  have hEmeas : MeasurableSet E := Metric.isOpen_ball.measurableSet
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have originalTrace := publicWeak_unforced_interior_continuous_trace_exists_unique
    hd hs0 hs1 x₀ Parent theta hParentPos (hhalf.trans hrhoTheta.le) hthetaParent
    a b hab lambda Lambda K hK hlambda hlambdaLambda u hu hTail₂
  refine originalTrace.elim ?_
  intro H hHdata
  rcases hHdata with ⟨hHcont, hHrep, _⟩
  have hNonnegE : ∀ᵐ z ∂volume.restrict (I ×ˢ E), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono (Subset.refl I) hEN) hNonnegSigma
  have hNonnegProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict E)), 0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod]
    exact hNonnegE
  have hNonnegSlices := Measure.ae_ae_of_ae_prod hNonnegProd
  have hHnonneg := continuousOn_lp_ae_nonneg (volume.restrict E) hab H hHcont <| by
    filter_upwards [hHrep, hNonnegSlices] with t ht hn
    filter_upwards [ht, hn] with x hx hnx using hx ▸ hnx
  let negu : SpaceTime d → ℝ := fun z => -u z
  have hNegWeak : IsWeakSolution s K I (Metric.ball x₀ Parent) negu (fun _ => 0) := by
    simpa only [neg_zero] using publicWeak_neg s K I (Metric.ball x₀ Parent) u (fun _ => 0) hu
  have hTailNeg (t : ℝ) : tail s (Parent / 2) x₀ negu t = tail s (Parent / 2) x₀ u t := by
    unfold tail
    simp only [negu, abs_neg]
  have hTailNeg2 : MemLp (fun t => (tail s (Parent / 2) x₀ negu t).toReal) 2
      (volume.restrict I) := by simpa only [hTailNeg] using hTail₂
  have negativePaths := hpaths a b hab lambda Lambda K hK hlambda hlambdaLambda
    negu hNegWeak hTailNeg2
  refine negativePaths.elim ?_
  intro hbaseNegative negativeData
  have hPositiveHeight : ∀ M : ℝ, 0 < M →
      (∀ᵐ t ∂volume.restrict I,
        tail s (Parent / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
      alpha * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict E) {x | M ≤ (H a : Space d → ℝ) x}).toReal →
      ∀ t ∈ Icc a b, (alpha / 2) * ((volume.restrict E) univ).toReal ≤
        ((volume.restrict E) {x | (alpha / 16) * M ≤ (H t : Space d → ℝ) x}).toReal := by
    intro M hM hTailMinus hInitial
    have levels := negativeData.2.2 (-M)
    refine levels.elim ?_
    intro cE afterC
    refine afterC.elim ?_
    intro hdef afterH
    refine afterH.elim ?_
    intro P pdata
    rcases pdata with ⟨_, _, _, _, hdefCont, hdefRep, _, _, _, _, _, _, _,
      hmass, hfar, hMixed0, _, _, _, _, hweighted⟩
    refine unforcedPersistence_positive_height hab hParentPos hhalf hrhosigma
      hCnear hCtail hlambda hlambdaLambda hM halpha halpha1 hEmeas measure_ball_lt_top
      x₀ hBE eta hsmooth hrange hone K u H hdef hHcont hdefCont hHnonneg hNegWeak
      hNonnegE hNonnegSigma hHrep hdefRep hTailMinus
      (tailData.2 (Parent / 2) hParentHalfPos x₀ M hM.le u)
      hmass hfar hMixed0 ?_ hRatePos htime hInner hInitial
    intro c e hc he hce
    have hb := hweighted c e hc he hce (fun _ => (1 : ℝ)) contDiff_const
      (fun _ _ => by norm_num)
    simp only [one_mul, deriv_const, zero_mul, intervalIntegral.integral_zero, zero_add] at hb
    exact hb.2.2.2.2
  let motive := unforcedPersistence_trace_statement s a b Parent alpha x₀ u
  have hOld : motive (Metric.ball x₀ theta) :=
    unforcedPersistence_trace_output x₀ E u H hHcont hHrep hHnonneg halpha1 hPositiveHeight
  have hballEq : Metric.ball x₀ theta = Metric.ball x₀ R :=
    congrArg (Metric.ball x₀) hthetaR
  have hAtR : motive (Metric.ball x₀ R) :=
    Eq.mp (congrArg motive hballEq) hOld
  simpa only [motive, unforcedPersistence_trace_statement] using hAtR

end MathLeanDirichletHeatKernelBounds.Internal.Interior
