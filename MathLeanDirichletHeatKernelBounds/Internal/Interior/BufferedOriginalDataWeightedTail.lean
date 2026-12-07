/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffCaccioppoliTimeTail
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A quantitative weighted-tail time bound on every buffered inner window,
from the original unit-cylinder data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem bufferedWeightedTail_far_ball_le_halfTail
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (rho : ℝ) (hrho : (1 / 2 : ℝ) ≤ rho)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    weightedTailNorm s
        ((Metric.ball (0 : Space d) rho)ᶜ.indicator (fun x => u (t, x))) ≤
      ENNReal.ofReal (((1 / 2 : ℝ) ^ (2 * s))⁻¹) *
        tail s (1 / 2 : ℝ) 0 u t := by
  let B : Set (Space d) := Metric.ball 0 rho
  let R : ℝ := 1 / 2
  let m : ℝ := (d : ℝ) + 2 * s
  let c : ℝ := (R ^ (2 * s))⁻¹
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hm : 0 < m := by dsimp [m]; linarith
  have hR : 0 < R := by norm_num [R]
  have hRle : R ≤ rho := by simpa [R] using hrho
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hc : 0 < c := by dsimp [c]; positivity
  have hcancel : ENNReal.ofReal c * ENNReal.ofReal (R ^ (2 * s)) = 1 := by
    rw [← ENNReal.ofReal_mul hc.le]
    have hmul : c * R ^ (2 * s) = 1 := by
      dsimp [c]
      exact inv_mul_cancel₀ hRpow.ne'
    rw [hmul]
    simp
  have hhalf : MeasurableSet (Metric.ball (0 : Space d) R) :=
    Metric.isOpen_ball.measurableSet
  have hpoint (x : Space d) :
      ENNReal.ofReal
          (|Bᶜ.indicator (fun y => u (t, y)) x| /
            (1 + ‖x‖) ^ m) ≤
        (Metric.ball (0 : Space d) R)ᶜ.indicator
          (fun y => ENNReal.ofReal (|u (t, y)| / ‖y‖ ^ m)) x := by
    by_cases hx : x ∈ Bᶜ
    · have hdist : rho ≤ dist x (0 : Space d) := le_of_not_gt hx
      have hnormR : R ≤ ‖x‖ := by
        have hnorm : rho ≤ ‖x‖ := by simpa only [dist_zero_right] using hdist
        exact hRle.trans hnorm
      have hxhalf : x ∈ (Metric.ball (0 : Space d) R)ᶜ := by
        intro hball
        have hdist' : dist x (0 : Space d) < R := Metric.mem_ball.mp hball
        have hnorm' : ‖x‖ < R := by simpa only [dist_zero_right] using hdist'
        exact (not_le_of_gt hnorm') hnormR
      have hden1 : 0 < (1 + ‖x‖) ^ m :=
        Real.rpow_pos_of_pos (by positivity) _
      have hnormpos : 0 < ‖x‖ := by linarith
      have hden2 : 0 < ‖x‖ ^ m := Real.rpow_pos_of_pos hnormpos _
      have hpow : ‖x‖ ^ m ≤ (1 + ‖x‖) ^ m :=
        Real.rpow_le_rpow (norm_nonneg x) (by linarith) hm.le
      have hfrac : |u (t, x)| / (1 + ‖x‖) ^ m ≤
          |u (t, x)| / ‖x‖ ^ m := by
        apply (div_le_div_iff₀ hden1 hden2).2
        nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (u (t, x)))]
      simpa [Set.indicator, hx, hxhalf] using ENNReal.ofReal_le_ofReal hfrac
    · have hzero : ENNReal.ofReal
          (|Bᶜ.indicator (fun y => u (t, y)) x| / (1 + ‖x‖) ^ m) = 0 := by
        simp [Set.indicator, hx]
      rw [hzero]
      exact bot_le
  let F : ℝ≥0∞ :=
    ∫⁻ x in (Metric.ball (0 : Space d) R)ᶜ,
      ENNReal.ofReal (|u (t, x)| / ‖x‖ ^ m)
  have htailFormula : tail s R 0 u t = ENNReal.ofReal (R ^ (2 * s)) * F := by
    simp [tail, F, R, m, sub_zero]
  unfold weightedTailNorm
  calc
    _ ≤ ∫⁻ x,
        (Metric.ball (0 : Space d) R)ᶜ.indicator
          (fun y => ENNReal.ofReal (|u (t, y)| / ‖y‖ ^ m)) x :=
      lintegral_mono hpoint
    _ = F := by rw [lintegral_indicator hhalf.compl]
    _ = ENNReal.ofReal c * tail s R 0 u t := by
      rw [htailFormula]
      calc
        F = (ENNReal.ofReal c * ENNReal.ofReal (R ^ (2 * s))) * F := by
          rw [hcancel, one_mul]
        _ = ENNReal.ofReal c * (ENNReal.ofReal (R ^ (2 * s)) * F) := by ac_rfl

/- The quantitative norm split states the actual local mixed bound and
finiteness, whole-space a.e. measurability, and the finite-window mass as
explicit hypotheses. -/
private theorem bufferedWeightedTailTimeLp_le_of_local_mixed_top_two
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (Cnear : ℝ)
    (hnearSpatial : ∀ v : Space d → ℝ,
      MemLp v 2 (volume : Measure (Space d)) →
        weightedTailNorm s v ≤ ENNReal.ofReal Cnear * eLpNorm v 2 volume)
    (rho : ℝ) (hrho : (1 / 2 : ℝ) ≤ rho)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (hI : (volume : Measure ℝ) I ≤ 1)
    (hIpos : 0 < (volume : Measure ℝ) I)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))))
    (M : ℝ≥0∞) (hM : M < ∞)
    (hmixed : mixedLpNorm ∞ 2 I (Metric.ball (0 : Space d) rho) u ≤ M) :
    eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      ((volume : Measure ℝ).restrict I) ≤
      ENNReal.ofReal Cnear * M +
        ENNReal.ofReal (((1 / 2 : ℝ) ^ (2 * s))⁻¹) *
          tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
  let B : Set (Space d) := Metric.ball (0 : Space d) rho
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μcyl : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))
  have hμI : μI Set.univ < ∞ := by
    exact lt_of_le_of_lt (by simpa only [μI, Measure.restrict_apply_univ] using hI)
      ENNReal.one_lt_top
  have hμIle : μI Set.univ ≤ 1 := by
    simpa only [μI, Measure.restrict_apply_univ] using hI
  have hμIpos : μI Set.univ ≠ 0 := by
    have hμIvalue : μI Set.univ = (volume : Measure ℝ) I := by
      simp [μI]
    rw [hμIvalue]
    exact (ne_of_gt hIpos)
  have hμIne : μI ≠ 0 := by
    intro hzero
    apply hμIpos
    simp [hzero]
  let : IsFiniteMeasure μI := ⟨hμI⟩
  let huAE : AEMeasurable u μcyl := hu.aemeasurable
  let uModel : SpaceTime d → ℝ := huAE.mk u
  have huModelMeas : Measurable uModel := huAE.measurable_mk
  have huModelEq : u =ᵐ[μcyl] uModel := huAE.ae_eq_mk
  have huSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huModelEq
  have huSliceEq : ∀ᵐ t ∂μI,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => uModel (t, x)) := by
    filter_upwards [huSlices] with t ht
    change ∀ᵐ x ∂volume, u (t, x) = uModel (t, x)
    simpa only [Measure.restrict_univ] using ht
  have hmodelEqBall : u =ᵐ[volume.restrict (I ×ˢ B)] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : I ⊆ I) (Set.subset_univ B)) huModelEq
  have hmixedModel : mixedLpNorm ∞ 2 I B uModel = mixedLpNorm ∞ 2 I B u :=
    (mixedLpNorm_congr_ae ∞ 2 I B hmodelEqBall).symm
  let g : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => uModel (t, x)) 2 (volume.restrict B)
  have hgMeas : Measurable g := by
    simpa only [g] using measurable_spatial_eLpNorm_two B uModel huModelMeas
  have hgStrong : AEStronglyMeasurable g μI :=
    hgMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hessModel : eLpNormEssSup g μI = mixedLpNorm ∞ 2 I B uModel := by
    calc
      eLpNormEssSup g μI = eLpNorm g ∞ μI :=
        (eLpNorm_exponent_top hgStrong).symm
      _ = mixedLpNorm ∞ 2 I B uModel := by rfl
  have hessBound : eLpNormEssSup g μI ≤ M := by
    rw [hessModel, hmixedModel]
    exact hmixed
  have hgBound : ∀ᵐ t ∂μI, g t ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μI)] with t ht
    simpa only [eNorm_eq_self] using ht.trans hessBound
  let T : ℝ → ℝ≥0∞ := fun t => tail s (1 / 2 : ℝ) 0 uModel t
  let W : ℝ → ℝ≥0∞ := fun t => weightedTailNorm s (fun x => uModel (t, x))
  have htailModelAE : (fun t => tail s (1 / 2 : ℝ) 0 u t) =ᵐ[μI] T := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s (1 / 2 : ℝ) 0 t ht
  have htailModelEq : eLpNorm T p μI = tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    simpa only [tailTimeNorm, T] using (eLpNorm_congr_ae htailModelAE).symm
  have htailModelMeas : AEMeasurable T μI := by
    have hm := aemeasurable_tail_time s (1 / 2 : ℝ) 0 huModelMeas.aemeasurable
    exact hm.mono_measure Measure.restrict_le_self
  have htailModelStrong : AEStronglyMeasurable T μI :=
    htailModelMeas.aestronglyMeasurable
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  let cnear : ℝ≥0∞ := ENNReal.ofReal Cnear * M
  let cfar : ℝ≥0∞ := ENNReal.ofReal (((1 / 2 : ℝ) ^ (2 * s))⁻¹)
  let G : ℝ → ℝ≥0∞ := fun t => cnear + cfar * T t
  have hnearPoint : ∀ᵐ t ∂μI,
      weightedTailNorm s (B.indicator (fun x => uModel (t, x))) ≤ cnear := by
    filter_upwards [hgBound] with t ht
    have hlocalFinite : g t < ∞ := lt_of_le_of_lt ht hM
    have hlocalMem : MemLp (fun x => uModel (t, x)) 2 (volume.restrict B) :=
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hlocalFinite
    have hcutMem : MemLp (B.indicator (fun x => uModel (t, x))) 2 volume :=
      (memLp_indicator_iff_restrict hBmeas.nullMeasurableSet).2 hlocalMem
    have hcutNorm :
        eLpNorm (B.indicator (fun x => uModel (t, x))) 2 volume = g t := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hBmeas.nullMeasurableSet]
    calc
      _ ≤ ENNReal.ofReal Cnear *
          eLpNorm (B.indicator (fun x => uModel (t, x))) 2 volume :=
        hnearSpatial _ hcutMem
      _ = ENNReal.ofReal Cnear * g t := by rw [hcutNorm]
      _ ≤ cnear := mul_le_mul_of_nonneg_left ht bot_le
  have hWpoint : ∀ᵐ t ∂μI, W t ≤ G t := by
    filter_upwards [hnearPoint] with t hnear
    let near : Space d → ℝ := B.indicator (fun x => uModel (t, x))
    let far : Space d → ℝ := Bᶜ.indicator (fun x => uModel (t, x))
    have hsliceMeas : Measurable (fun x => uModel (t, x)) :=
      huModelMeas.comp (Measurable.prodMk measurable_const measurable_id)
    have hnearMeas : Measurable near := hsliceMeas.indicator hBmeas
    have hfarMeas : Measurable far := hsliceMeas.indicator hBmeas.compl
    have hparts : (fun x => uModel (t, x)) =ᵐ[volume] (fun x => near x + far x) := by
      filter_upwards [] with x
      by_cases hx : x ∈ B <;> simp [near, far, hx]
    have htriangle : W t ≤ weightedTailNorm s near + weightedTailNorm s far := by
      calc
        W t = weightedTailNorm s (fun x => near x + far x) :=
          weightedTailNorm_congr_ae s hparts
        _ ≤ weightedTailNorm s near + weightedTailNorm s far :=
          weightedTailNorm_add_le_ae s hnearMeas.aemeasurable hfarMeas.aemeasurable
    have hfar := bufferedWeightedTail_far_ball_le_halfTail hd hs rho hrho uModel t
    change weightedTailNorm s far ≤ cfar * T t at hfar
    exact htriangle.trans ((add_le_add hnear hfar).trans_eq (by simp [G]))
  have hWstrong : AEStronglyMeasurable W μI := by
    have hmeas := aemeasurable_weightedTailNorm_time s huModelMeas.aemeasurable
    exact (hmeas.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hGnorm : eLpNorm G p μI ≤
      ENNReal.ofReal Cnear * M +
        ENNReal.ofReal (((1 / 2 : ℝ) ^ (2 * s))⁻¹) *
          tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    have hconstNorm : eLpNorm (fun _ : ℝ => cnear) p μI ≤ cnear := by
      rw [eLpNorm_const _ (ne_of_gt (zero_lt_one.trans_le hp)) hμIne]
      exact mul_le_of_le_one_right bot_le (ENNReal.rpow_le_one hμIle (by positivity))
    have hscaleNorm : eLpNorm (fun t => cfar * T t) p μI =
        ENNReal.ofReal (((1 / 2 : ℝ) ^ (2 * s))⁻¹) *
          tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
      rw [eLpNorm_ennreal_const_mul μI p cfar ENNReal.ofReal_ne_top T htailModelStrong,
        htailModelEq]
    calc
      eLpNorm G p μI ≤ eLpNorm (fun _ : ℝ => cnear) p μI +
          eLpNorm (fun t => cfar * T t) p μI := eLpNorm_add_le hp
      _ ≤ _ := add_le_add hconstNorm (by rw [hscaleNorm])
  have hWactualAE :
      (fun t => weightedTailNorm s (fun x => u (t, x))) =ᵐ[μI] W := by
    filter_upwards [huSliceEq] with t ht
    exact weightedTailNorm_congr_ae s ht
  calc
    eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p μI =
        eLpNorm W p μI := eLpNorm_congr_ae hWactualAE
    _ ≤ eLpNorm G p μI := by
      apply eLpNorm_mono_eNorm_ae hWstrong
      filter_upwards [hWpoint] with t ht
      simpa only [eNorm_eq_self] using ht
    _ ≤ _ := hGnorm

private theorem bufferedWeightedTail_square_to_linear
    {C gap k : ℝ} {N L T F : ℝ≥0∞}
    (hgap : 0 ≤ gap) (hC : 0 ≤ C) (hL : L < ∞) (hT : T < ∞) (hF : F < ∞)
    (hN : N ^ 2 ≤ ENNReal.ofReal (C * gap ^ (2 * k)) * (L ^ 2 + T ^ 2 + F ^ 2)) :
    let M := ENNReal.ofReal (Real.sqrt C * gap ^ k) * (L + T + F)
    M < ∞ ∧ N ≤ M := by
  have hLT := ENNReal.add_lt_top.mpr ⟨hL, hT⟩
  have hLsq := ENNReal.pow_lt_top hL (n := 2)
  have hTsq := ENNReal.pow_lt_top hT (n := 2)
  have hFsq := ENNReal.pow_lt_top hF (n := 2)
  have hLTsq := ENNReal.add_lt_top.mpr ⟨hLsq, hTsq⟩
  have hS := ENNReal.add_lt_top.mpr ⟨hLT, hF⟩
  have hSq := ENNReal.add_lt_top.mpr ⟨hLTsq, hFsq⟩
  have hright : ENNReal.ofReal (C * gap ^ (2 * k)) * (L ^ 2 + T ^ 2 + F ^ 2) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSq
  have hNfin := (ENNReal.pow_lt_top_iff.mp (hN.trans_lt hright)).resolve_right (by norm_num)
  have hroot : 0 ≤ Real.sqrt C * gap ^ k :=
    mul_nonneg (Real.sqrt_nonneg C) (Real.rpow_nonneg hgap _)
  have hscale : (Real.sqrt C * gap ^ k) ^ 2 = C * gap ^ (2 * k) := by
    rw [mul_pow, Real.sq_sqrt hC, ← Real.rpow_natCast, ← Real.rpow_mul hgap]
    congr 2
    push_cast
    ring
  have hcoeff : 0 ≤ C * gap ^ (2 * k) := mul_nonneg hC (Real.rpow_nonneg hgap _)
  have hsumsq : L.toReal ^ 2 + T.toReal ^ 2 + F.toReal ^ 2 ≤
      (L.toReal + T.toReal + F.toReal) ^ 2 := by
    have hLT : 0 ≤ L.toReal * T.toReal := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hLF : 0 ≤ L.toReal * F.toReal := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hTF : 0 ≤ T.toReal * F.toReal := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    nlinarith only [hLT, hLF, hTF]
  have hNreal := ENNReal.toReal_mono hright.ne hN
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hcoeff,
    ENNReal.toReal_add hLTsq.ne hFsq.ne, ENNReal.toReal_add hLsq.ne hTsq.ne,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow] at hNreal
  have hsq : N.toReal ^ 2 ≤ (Real.sqrt C * gap ^ k * (L.toReal + T.toReal + F.toReal)) ^ 2 := by
    rw [mul_pow, hscale]
    exact hNreal.trans (mul_le_mul_of_nonneg_left hsumsq hcoeff)
  refine ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hS, ?_⟩
  have hNle := (sq_le_sq₀ ENNReal.toReal_nonneg (by positivity)).1 hsq
  change N ≤ ENNReal.ofReal (Real.sqrt C * gap ^ k) * (L + T + F)
  rw [← ENNReal.ofReal_toReal hNfin.ne, ← ENNReal.ofReal_toReal hS.ne,
    ← ENNReal.ofReal_mul hroot, ENNReal.toReal_add hLT.ne hF.ne, ENNReal.toReal_add hL.ne hT.ne]
  exact ENNReal.ofReal_le_ofReal hNle

/-- Quantitative weighted-tail control on every prescribed buffered window,
with the explicit gap growth needed by a later L²-to-L¹ iteration. -/
theorem publicWeak_buffered_weightedTail_original_L2_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (tau : ℝ), (1 / 2 : ℝ) ≤ tau → tau < 1 →
        ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
          ∀ (Ω : Set (Space d)), IsOpen Ω →
            ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
              ∀ (u f : SpaceTime d → ℝ),
                IsWeakSolution s K (Ioo (-1) 0)
                  (Ω ∩ Metric.ball (0 : Space d) 1) u f →
                u =ᵐ[volume.restrict
                  (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
                mixedLpNorm q r (Ioo (-1) 0)
                  (Ω ∩ Metric.ball (0 : Space d) 1) f < ∞ →
                tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u < ∞ →
                eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
                  (volume.restrict (backwardInterval s 0 tau)) ≤
                  ENNReal.ofReal
                    (C * (2 / (1 - tau)) ^ ((d : ℝ) + s + 1)) *
                    (eLpNorm u 2 (volume.restrict
                        (Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) 1)) +
                      tailTimeNorm p (Ioo (-1) 0) s (1 / 2 : ℝ) 0 u +
                      mixedLpNorm q r (Ioo (-1) 0)
                        (Ω ∩ Metric.ball (0 : Space d) 1) f) := by
  obtain ⟨Cacc, hCacc, hCaccFamily⟩ :=
    publicWeak_nestedBallCutoff_inner_energy_timeTail_bound_exists
      hd hs0 hs1 hds q r hq hr hgap lambda Lambda hlambda hLambda
  obtain ⟨Cnear, hCnear, hnearSpatial⟩ :=
    weightedTailNorm_le_of_memLp_two hd hs0
  let cfar : ℝ := ((1 / 2 : ℝ) ^ (2 * s))⁻¹
  let C : ℝ := Cnear * Real.sqrt Cacc + cfar
  have hcfar : 0 < cfar := by dsimp [cfar]; positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro tau htau0 htau1 p hp Ω hΩ K hK u f hweak hzero hsource htail
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bunit : Set (Space d) := Metric.ball 0 (1 : ℝ)
  let Dunit : Set (Space d) := Ω ∩ Bunit
  let Itau : Set ℝ := backwardInterval s 0 tau
  let Btau : Set (Space d) := Metric.ball 0 tau
  let N : ℝ≥0∞ := mixedLpNorm ∞ 2 Itau Btau u
  let L : ℝ≥0∞ := eLpNorm u 2 (volume.restrict (Iunit ×ˢ Bunit))
  let T : ℝ≥0∞ := tailTimeNorm p Iunit s (1 / 2 : ℝ) 0 u
  let F : ℝ≥0∞ := mixedLpNorm q r Iunit Dunit f
  let S : ℝ≥0∞ := L + T + F
  have htauPos : 0 < tau := by linarith
  have htimePower : 0 ≤ 2 * s := by positivity
  have htimeLe : tau ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one htauPos.le htau1.le htimePower
  have htimePos : 0 < tau ^ (2 * s) := Real.rpow_pos_of_pos htauPos _
  have hItauVolume : (volume : Measure ℝ) Itau = ENNReal.ofReal (tau ^ (2 * s)) := by
    dsimp [Itau, backwardInterval]
    rw [Real.volume_Ioo]
    simp
  have hItauMeasure : (volume : Measure ℝ) Itau ≤ 1 := by
    rw [hItauVolume]
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal htimeLe
  have hItauPos : 0 < (volume : Measure ℝ) Itau := by
    rw [hItauVolume]
    exact ENNReal.ofReal_pos.mpr htimePos
  have hItauSub : Itau ⊆ Iunit := by
    intro t ht
    have ht' : -tau ^ (2 * s) < t ∧ t < 0 := by
      simpa only [Itau, backwardInterval, zero_sub, mem_Ioo] using ht
    constructor
    · linarith
    · exact ht'.2
  have hσ : (1 + tau) / 2 - tau = (1 - tau) / 2 := by ring
  have hgapPositive : 0 < 1 - tau := by linarith
  have hgapScale :
      1 / ((1 + tau) / 2 - tau) = 2 / (1 - tau) := by
    rw [hσ]
    field_simp [ne_of_gt hgapPositive]
  have hraw := hCaccFamily p hp (0 : ℝ) (0 : Space d) 1 tau
    ((1 + tau) / 2) (by norm_num) htau0
    (by linarith) (by linarith)
    Ω hΩ K hK u f
    (by simpa only [Real.one_rpow, zero_sub] using hweak)
    (by simpa only [Real.one_rpow, zero_sub] using hzero)
  have henergy : N ^ 2 +
      (∫⁻ t in Itau, fractionalEnergy s Btau Btau (fun x => u (t, x))) ≤
        ENNReal.ofReal (Cacc * (2 / (1 - tau)) ^
          (2 * (d : ℝ) + 2 * s + 2)) *
          ((L ^ 2 + T ^ 2) + F ^ 2) := by
    simpa [N, L, T, F, Itau, Btau, Iunit, Bunit, Dunit, backwardInterval,
      hσ, hgapScale] using hraw
  have hNsqBound : N ^ 2 ≤
      ENNReal.ofReal (Cacc * (2 / (1 - tau)) ^
        (2 * (d : ℝ) + 2 * s + 2)) * ((L ^ 2 + T ^ 2) + F ^ 2) := by
    exact (le_add_of_nonneg_right bot_le).trans henergy
  by_cases hLfinite : L < ∞
  · let gap : ℝ := 2 / (1 - tau)
    let k : ℝ := (d : ℝ) + s + 1
    let gapFactor : ℝ := gap ^ k
    have hgapBase : 1 ≤ gap := (le_div_iff₀ hgapPositive).2 (by linarith)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hgapFactor : 1 ≤ gapFactor := Real.one_le_rpow hgapBase hk
    have hgapNonneg : 0 ≤ gapFactor := zero_le_one.trans hgapFactor
    let M : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt Cacc * gapFactor) * S
    have hNsq : N ^ 2 ≤ ENNReal.ofReal (Cacc * gap ^ (2 * k)) * (L ^ 2 + T ^ 2 + F ^ 2) := by
      rw [show 2 * k = 2 * (d : ℝ) + 2 * s + 2 by dsimp [k]; ring]
      exact hNsqBound
    obtain ⟨hMfinite, hNbound⟩ := bufferedWeightedTail_square_to_linear
      (zero_le_one.trans hgapBase) hCacc.le hLfinite htail hsource hNsq
    have humeasData := hweak.2.2.2.1
    have huTau : AEStronglyMeasurable u
        (volume.restrict (Itau ×ˢ (Set.univ : Set (Space d)))) :=
      humeasData.mono_measure
        (Measure.restrict_mono
          (Set.prod_mono hItauSub (Set.subset_univ _)) le_rfl)
    have htailTauLe : tailTimeNorm p Itau s (1 / 2 : ℝ) 0 u ≤ T := by
      dsimp [T, Iunit]
      exact eLpNorm_mono_measure _
        (Measure.restrict_mono hItauSub le_rfl)
    have hpone : (1 : ℝ≥0∞) ≤ p := le_trans (by norm_num) hp
    have hweighted := bufferedWeightedTailTimeLp_le_of_local_mixed_top_two
      hd hs0 Cnear hnearSpatial tau htau0 p hpone Itau hItauMeasure hItauPos
      u huTau M hMfinite hNbound
    let A : ℝ := Cnear * Real.sqrt Cacc
    have hnearFinal : ENNReal.ofReal Cnear * M = ENNReal.ofReal (A * gapFactor) * S := by
      dsimp only [M, A]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hCnear.le, ← mul_assoc]
    have hTS : T ≤ S := by
      dsimp [S]
      calc
        T ≤ T + L := le_add_of_nonneg_right bot_le
        _ = L + T := add_comm _ _
        _ ≤ L + T + F := le_add_of_nonneg_right bot_le
    have htailTauLeS : tailTimeNorm p Itau s (1 / 2 : ℝ) 0 u ≤ S :=
      htailTauLe.trans hTS
    have hcfarG : cfar ≤ cfar * gapFactor := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hgapFactor hcfar.le
    have hfarFinal :
        ENNReal.ofReal cfar * tailTimeNorm p Itau s (1 / 2 : ℝ) 0 u ≤
          ENNReal.ofReal (cfar * gapFactor) * S := by
      calc
        _ ≤ ENNReal.ofReal cfar * S := by
          exact mul_le_mul_right htailTauLeS _
        _ ≤ ENNReal.ofReal (cfar * gapFactor) * S :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hcfarG) _
    have hcombine : ENNReal.ofReal (A * gapFactor) * S +
        ENNReal.ofReal (cfar * gapFactor) * S =
          ENNReal.ofReal ((A + cfar) * gapFactor) * S := by
      calc
        _ = (ENNReal.ofReal (A * gapFactor) +
              ENNReal.ofReal (cfar * gapFactor)) * S := by rw [← add_mul]
        _ = ENNReal.ofReal ((A * gapFactor + cfar * gapFactor)) * S := by
          rw [ENNReal.ofReal_add
            (mul_nonneg (by positivity) hgapNonneg)
            (mul_nonneg hcfar.le hgapNonneg)]
        _ = _ := by rw [add_mul]
    have hfinal : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
        (volume.restrict Itau) ≤
          ENNReal.ofReal (C * gapFactor) * S := by
      calc
        _ ≤ ENNReal.ofReal Cnear * M +
            ENNReal.ofReal cfar * tailTimeNorm p Itau s (1 / 2 : ℝ) 0 u := hweighted
        _ ≤ ENNReal.ofReal (A * gapFactor) * S +
            ENNReal.ofReal (cfar * gapFactor) * S :=
          add_le_add hnearFinal.le hfarFinal
        _ = ENNReal.ofReal ((A + cfar) * gapFactor) * S := hcombine
        _ = ENNReal.ofReal (C * gapFactor) * S := rfl
        _ = ENNReal.ofReal
            (C * (2 / (1 - tau)) ^ ((d : ℝ) + s + 1)) * S := rfl
    simpa [S, L, T, F, Iunit, Bunit, Dunit, Itau, C] using hfinal
  · have hLtop : L = ∞ := le_antisymm le_top (not_lt.mp hLfinite)
    have hgapFactorPos : 0 < (2 / (1 - tau)) ^ ((d : ℝ) + s + 1) := by
      exact Real.rpow_pos_of_pos (by positivity) _
    have htargetCoefPos : 0 < ENNReal.ofReal
        (C * (2 / (1 - tau)) ^ ((d : ℝ) + s + 1)) :=
      ENNReal.ofReal_pos.mpr (mul_pos hC hgapFactorPos)
    have htarget : ENNReal.ofReal
        (C * (2 / (1 - tau)) ^ ((d : ℝ) + s + 1)) * S = ∞ := by
      simp [S, L, hLtop, ne_of_gt htargetCoefPos]
    calc
      _ ≤ ∞ := le_top
      _ = ENNReal.ofReal
          (C * (2 / (1 - tau)) ^ ((d : ℝ) + s + 1)) * S := htarget.symm

end MathLeanDirichletHeatKernelBounds.Internal.Interior
