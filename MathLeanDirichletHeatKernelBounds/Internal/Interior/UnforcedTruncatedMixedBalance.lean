/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedInteriorBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedMixedCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedBalanceSupport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dimension-free unforced sharp mixed weighted cutoff balance.
The same unshifted cutoff trace precedes every real level. The original raw
form identity is retained. Truncation-tail, mass and far-term classes are
derived from the public data; nonnegative full energy and mixed mass are
then controlled together by the sharp spatial bound. No source duality,
Sobolev dimension condition, or supplied response estimate is used. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem unforcedSharp_shift_tail_memLp {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (x0 : Space d) (r0 : ℝ) (hr0 : 0 < r0)
    {D : Set (Space d)} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hTail2 : MemLp (fun t => (tail s r0 x0 u t).toReal) 2
      (volume.restrict (Ioo a b))) (k : ℝ) :
    (∀ᵐ t ∂volume.restrict (Ioo a b), tail s r0 x0 (fun z => u z - k) t < ∞) ∧
    MemLp (fun t => (tail s r0 x0 (fun z => u z - k) t).toReal) 2
      (volume.restrict (Ioo a b)) := by
  let I := Ioo a b
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  let U : SpaceTime d → ℝ := hum.mk u
  have hU : Measurable U := hum.measurable_mk
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hum.ae_eq_mk
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have hweightedMeas : AEMeasurable (fun t => weightedTailNorm s (fun x => u (t, x)))
      (volume.restrict I) := by
    apply (measurable_weightedTailNorm_time s hU).aemeasurable.restrict.congr
    filter_upwards [hslices] with t ht
    exact (weightedTailNorm_congr_ae s ht).symm
  have hweightedFin : ∀ᵐ t ∂volume.restrict I,
      weightedTailNorm s (fun x => u (t, x)) < ∞ := ae_lt_top' hweightedMeas hweighted.ne
  have hconstantWeighted : weightedTailNorm s (fun _ : Space d => -k) < ∞ := by
    calc
      weightedTailNorm s (fun _ : Space d => -k) =
          ENNReal.ofReal |-k| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
        simpa only [mul_one] using weightedTailNorm_smul s (-k) (fun _ : Space d => (1 : ℝ))
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weightedTailNorm_one_lt_top hd hs0)
  have hconstantTail : tail s r0 x0 (fun _ : SpaceTime d => -k) 0 < ∞ := by
    simpa only [tail] using
      tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hconstantWeighted x0 r0 hr0
  have hbounds : ∀ᵐ t ∂volume.restrict I,
      tail s r0 x0 u t < ∞ ∧ tail s r0 x0 (fun z => u z - k) t < ∞ ∧
      tail s r0 x0 (fun z => u z - k) t ≤
        tail s r0 x0 u t + tail s r0 x0 (fun _ : SpaceTime d => -k) 0 := by
    filter_upwards [hslices, hweightedFin] with t ht hfin
    have hsliceMeas : AEMeasurable (fun x => u (t, x)) volume :=
      ((hU.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
    have hOriginal : tail s r0 x0 u t < ∞ := by
      simpa only [tail] using tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hfin x0 r0 hr0
    have hsum : tail s r0 x0 u t + tail s r0 x0 (fun _ : SpaceTime d => -k) 0 < ∞ :=
      ENNReal.add_lt_top.mpr ⟨hOriginal, hconstantTail⟩
    have htriangle : tail s r0 x0 (fun z => u z - k) t ≤
        tail s r0 x0 u t + tail s r0 x0 (fun _ : SpaceTime d => -k) 0 := by
      simpa only [sub_eq_add_neg, tail] using
        tail_add_le_ae s r0 x0 (u := u) (v := fun _ => -k) t hsliceMeas aemeasurable_const
    exact ⟨hOriginal, htriangle.trans_lt hsum, htriangle⟩
  have hshiftMeas : AEStronglyMeasurable
      (fun t => (tail s r0 x0 (fun z => u z - k) t).toReal) (volume.restrict I) := by
    have hV : Measurable (fun z : SpaceTime d => U z - k) := hU.sub measurable_const
    apply ((measurable_tail_time s r0 x0 hV).ennreal_toReal.aestronglyMeasurable.restrict).congr
    filter_upwards [hslices] with t ht
    have heq : (fun x => u (t, x) - k) =ᵐ[volume] (fun x => U (t, x) - k) := by
      filter_upwards [ht] with x hx
      rw [hx]
    exact congrArg ENNReal.toReal (tail_congr_ae s r0 x0 t heq).symm
  let C : ℝ := (tail s r0 x0 (fun _ : SpaceTime d => -k) 0).toReal
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmajor : MemLp (fun t => (tail s r0 x0 u t).toReal + C) 2 (volume.restrict I) :=
    hTail2.add (memLp_const C)
  refine ⟨hbounds.mono (fun _ ht => ht.2.1), ?_⟩
  apply hmajor.mono' hshiftMeas
  filter_upwards [hbounds] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨ht.1, hconstantTail⟩).ne ht.2.2
  rw [ENNReal.toReal_add ht.1.ne hconstantTail.ne] at hreal
  exact hreal

private theorem unforcedSharp_energy_measurable {d : ℕ} (s : ℝ) (I : Set ℝ)
    (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ))) :
    AEMeasurable (fun t => fractionalEnergy s univ univ (fun x => w (t, x)))
      (volume.restrict I) := by
  let V := hw.mk w
  have hV : Measurable V := hw.measurable_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have henergy : Measurable (fun t => fractionalEnergy s univ univ (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by fun_prop
    exact hm.lintegral_prod_right
  apply henergy.aemeasurable.congr
  filter_upwards [hsections] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht.symm

private theorem unforcedSharp_majorants (α E G F N T : ℝ)
    (hα : 0 < α) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (h : α * E + G ≤ F + N + T) :
    ‖E‖ ≤ (|F| + |N| + |T|) / α ∧ ‖G‖ ≤ |F| + |N| + |T| := by
  have hF := le_abs_self F
  have hN := le_abs_self N
  have hT := le_abs_self T
  have hαE : 0 ≤ α * E := mul_nonneg hα.le hE
  constructor
  · rw [Real.norm_eq_abs, abs_of_nonneg hE]
    apply (le_div_iff₀ hα).2
    linarith only [h, hG, hF, hN, hT]
  · rw [Real.norm_eq_abs, abs_of_nonneg hG]
    linarith only [h, hαE, hF, hN, hT]

private theorem unforcedSharp_level_densities
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {Cchi : ℝ} (hCchi : 0 ≤ Cchi)
    {x₀ : Space d} {R rho sigma : ℝ} (hR : 0 < R) (hhalf : R / 2 ≤ rho)
    (hrs : rho < sigma) (hsigmaR : sigma ≤ R) {eta : Space d → ℝ}
    (hsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) eta) (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x₀ rho, eta x = 1)
    (hsupport' : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2))
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    {a b lambda Lambda : ℝ} (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    {u : SpaceTime d → ℝ} (hu : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u 0)
    (hTail2 : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2 (volume.restrict (Ioo a b)))
    (k : ℝ) :
    let I := Ioo a b
    let N := Metric.ball x₀ sigma
    let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
    let cut : ℝ → ℝ≥0∞ := fun t => fractionalEnergy s univ univ (fun x => eta x * v (t, x))
    let energy : ℝ → ℝ := fun t => (cut t).toReal
    let form : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * v (t, x))
    let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
    let far : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
      ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ v t).toReal)
    let mixed : ℝ → ℝ := fun t => (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball x₀ rho, v (t, x)) *
      (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))
    let Cnear : ℝ := (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    let A : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let B : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    Integrable form (volume.restrict I) →
    MemLp (fun t => (tail s (R / 2) x₀ v t).toReal) 2 (volume.restrict I) ∧
      (∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ v t < ∞) ∧
      (∀ᵐ t ∂volume.restrict I, cut t < ∞) ∧ Integrable energy (volume.restrict I) ∧
      Integrable mass (volume.restrict I) ∧ Integrable far (volume.restrict I) ∧
      (∀ t, 0 ≤ mixed t) ∧ Integrable mixed (volume.restrict I) ∧
      ∀ᵐ t ∂volume.restrict I,
        (lambda / 2) * energy t + mixed t ≤ form t + A * mass t + B * far t := by
  intro I N v cut energy form mass far mixed Cnear A B hform
  let D := Metric.ball x₀ R
  have hNR : N ⊆ D := Metric.ball_subset_ball hsigmaR
  have hNm : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hDm : MeasurableSet D := Metric.isOpen_ball.measurableSet
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    apply ae_restrict_of_forall_mem (measurableSet_Ioo.prod (hNm.diff hDm))
    intro z hz
    exact (hz.2.2 (hNR hz.2.1)).elim
  have regional := publicWeak_localZero_regionalData hd hs0 a b K D N u (fun _ => 0)
    hu hNm hzeroN
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hweighted : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞ :=
    hu.2.2.2.2.2.2.2.2.1
  have sections := localEnergy_tail_ae s I N N u hum regional.1 regional.2.1 hweighted
  let small := Metric.ball x₀ rho
  let coeff : ℝ := lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)
  have hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hum
  have shiftTail := unforcedSharp_shift_tail_memLp hd hs0 x₀ (R / 2) (half_pos hR)
    hu hTail2 k
  have hDom (z : SpaceTime d) : |v z| ≤ |u z - k| := by
    change |max (u z - k) 0| ≤ |u z - k|
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hTailLe (t : ℝ) : tail s (R / 2) x₀ v t ≤
      tail s (R / 2) x₀ (fun z => u z - k) t := by
    unfold tail
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono
    intro y
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hDom (t, y))
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hTailFin : ∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ v t < ∞ :=
    shiftTail.1.mono (fun t ht => (hTailLe t).trans_lt ht)
  have hTailMeas : AEStronglyMeasurable (fun t => (tail s (R / 2) x₀ v t).toReal)
      (volume.restrict I) := by
    let V := hvMeas.mk v
    have hV : Measurable V := hvMeas.measurable_mk
    have hsl := ae_slices_of_ae_spacetime_restrict hvMeas.ae_eq_mk
    apply ((measurable_tail_time s (R / 2) x₀
      hV).ennreal_toReal.aestronglyMeasurable.restrict).congr
    filter_upwards [hsl] with t ht
    have heq : (fun x => v (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
      simpa only [Measure.restrict_univ, EventuallyEq] using ht
    exact congrArg ENNReal.toReal (tail_congr_ae s (R / 2) x₀ t heq).symm
  have hTailP2 : MemLp (fun t => (tail s (R / 2) x₀ v t).toReal) 2 (volume.restrict I) := by
    apply shiftTail.2.mono' hTailMeas
    filter_upwards [shiftTail.1] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ht.ne (hTailLe t)
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (volume.restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hconst : MemLp (fun _ : SpaceTime d => k) 2 (volume.restrict (I ×ˢ N)) := by
    rw [spacetime_restrict_eq_prod]
    exact memLp_const k
  have hshiftLp : MemLp (fun z => u z - k) 2 (volume.restrict (I ×ˢ N)) :=
    regional.1.sub hconst
  have hvLp : MemLp v 2 (volume.restrict (I ×ˢ N)) := by
    simpa only [Function.comp_def, positivePart, levelPositivePart, v] using
      positivePart_lipschitz.comp_memLp (by simp only [positivePart, max_self]) hshiftLp
  have hvLpProd : MemLp v 2 ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod I N]
    exact hvLp
  have hmass : Integrable mass (volume.restrict I) := hvLpProd.integrable_sq.integral_prod_left
  have htailProd := hTailP2.comp_fst (volume.restrict N)
  have hfarProd : Integrable (fun z : SpaceTime d =>
      |v z| * (tail s (R / 2) x₀ v z.1).toReal)
      ((volume.restrict I).prod (volume.restrict N)) := by
    apply (hvLpProd.norm.integrable_mul htailProd).congr
    filter_upwards [] with z
    simp only [Pi.mul_apply, Real.norm_eq_abs]
  have hfarBase : Integrable (fun t =>
      (∫ x in N, |v (t, x)|) * (tail s (R / 2) x₀ v t).toReal)
      (volume.restrict I) := by
    simpa only [integral_mul_const] using hfarProd.integral_prod_left
  have hfar : Integrable far (volume.restrict I) := by
    have hf := hfarBase.const_mul ((R / 2) ^ (-2 * s))
    convert hf using 1
    funext t
    dsimp only [far]
    ring
  have hrho : 0 < rho := (half_pos hR).trans_le hhalf
  have hcoeff0 : 0 ≤ coeff :=
    div_nonneg hlambda.le (Real.rpow_nonneg (by positivity : 0 ≤ 2 * rho) _)
  have spatial : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ (fun x => eta x * v (t, x)) < ∞ ∧
      (lambda / 2) * energy t + mixed t ≤ form t + A * mass t + B * far t := by
    filter_upwards [sections, regional.2.2] with t ht hlocal
    have sharp := givenCutoff_arbitraryLevel_truncated_mixed_coercivity
      hd hs0 hs1 Cchi hCchi x₀ R rho sigma hR hhalf hrs hsigmaR
      eta hsmooth hrange hone hsupport' hlip hlambda hLambda hK t u k hlocal
      ht.1.aemeasurable.restrict ht.2.2.2
    rcases sharp with ⟨_, _, _, _, hfinite, _, _, _, hbound⟩
    refine ⟨hfinite, ?_⟩
    simpa only [energy, mixed, coeff, small, form, mass, far, A, B, v, N, Cnear, mul_assoc]
      using hbound
  have hcutMeas : AEStronglyMeasurable (fun z => eta z.2 * v z)
      (volume.restrict (I ×ˢ univ)) :=
    ((hsmooth.continuous.measurable.comp measurable_snd).aestronglyMeasurable).mul hvMeas
  have henergyMeas : AEStronglyMeasurable energy (volume.restrict I) :=
    (unforcedSharp_energy_measurable s I _ hcutMeas).ennreal_toReal.aestronglyMeasurable
  have hpoint := spatial.mono (fun _ ht => ht.2)
  obtain ⟨hMixed0, hMixed⟩ := mixedBalance_level_mass_integrable (D := small) hum k coeff hcoeff0
    (fun t => mul_nonneg (half_pos hlambda).le ENNReal.toReal_nonneg) hform hmass hfar hpoint
  have majorant := (hform.abs.add (hmass.const_mul A).abs).add (hfar.const_mul B).abs
  have henergy : Integrable energy (volume.restrict I) := by
    apply (majorant.div_const (lambda / 2)).mono' henergyMeas
    filter_upwards [spatial] with t ht
    exact (unforcedSharp_majorants (lambda / 2) (energy t) (mixed t) (form t)
      (A * mass t) (B * far t) (by linarith only [hlambda])
      ENNReal.toReal_nonneg (hMixed0 t) ht.2).1
  exact ⟨hTailP2, hTailFin, spatial.mono (fun _ ht => ht.1), henergy, hmass, hfar,
    hMixed0, hMixed, hpoint⟩

/-- Actual all-dimensional unforced sharp mixed weighted estimate at every
real level, retaining the tail of the positive truncation itself. Constants
and the same cutoff precede the PDE data, and a common unshifted cutoff trace
precedes the level. All quantitative densities have derived integrability. -/
theorem publicWeak_unforced_interiorCutoff_arbitraryLevel_truncated_mixed_weighted_balance_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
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
        ∀ (a b : ℝ), a < b →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
          ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0) →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
            let I := Ioo a b
            let E := Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ hbase : ℝ → Lp ℝ 2 (volume.restrict E),
              ContinuousOn hbase (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict I,
                (hbase t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * u (t, x))) ∧
              ∀ k : ℝ,
                ∃ (cE : Lp ℝ 2 (volume.restrict E))
                  (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
                  (P : ParabolicEnergy d s E I),
                MemLp (fun t => (tail s (R / 2) x₀
                  (fun z => levelPositivePart k (u z)) t).toReal) 2 (volume.restrict I) ∧
                (∀ᵐ t ∂volume.restrict I,
                  tail s (R / 2) x₀ (fun z => levelPositivePart k (u z)) t < ∞) ∧
                (cE : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => k * eta x) ∧
                hlevel = (fun t => hbase t - cE) ∧
                ContinuousOn hlevel (Icc a b) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * (u (t, x) - k))) ∧
                (∀ᵐ t ∂volume.restrict I,
                  (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[volume.restrict E]
                    (fun x => eta x * levelPositivePart k (u (t, x)))) ∧
                ParabolicEnergy.Represents P
                  (fun z => eta z.2 * levelPositivePart k (u z)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
                (∀ᵐ t ∂volume.restrict I,
                  Integrable (energyIntegrand K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume) ∧
                Integrable (fun t => energyForm K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))))
                  (volume.restrict I) ∧
                (∀ᵐ t ∂volume.restrict I,
                  fractionalEnergy s univ univ
                    (fun x => eta x * levelPositivePart k (u (t, x))) < ∞) ∧
                Integrable (fun t => (fractionalEnergy s univ univ
                  (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
                  (volume.restrict I) ∧
                Integrable (fun t => ∫ x in Metric.ball x₀ sigma,
                  levelPositivePart k (u (t, x)) ^ 2) (volume.restrict I) ∧
                Integrable (fun t => (∫ x in Metric.ball x₀ sigma,
                  |levelPositivePart k (u (t, x))|) *
                  ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => levelPositivePart k (u z))
                    t).toReal))
                  (volume.restrict I) ∧
                (∀ t : ℝ, 0 ≤
                  (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                    (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))) ∧
                Integrable (fun t =>
                  (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                    (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                    (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))
                  (volume.restrict I) ∧
                AbsolutelyContinuousOnInterval
                  (fun t => positivePartPotential (hlevel t)) a b ∧
                (∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  positivePartPotential (hlevel e) - positivePartPotential (hlevel c) +
                    (∫ t in c..e, energyForm K t (fun x => u (t, x))
                      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) = 0) ∧
                (∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  IntervalIntegrable (fun t => chi t * energyForm K t
                    (fun x => u (t, x))
                    (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume c e ∧
                  IntervalIntegrable
                    (fun t => deriv chi t * positivePartPotential (hlevel t)) volume c e ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (∫ t in c..e, chi t * energyForm K t (fun x => u (t, x))
                        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) =
                    ∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) ∧
                ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                  ∀ chi : ℝ → ℝ, ContDiff ℝ 1 chi →
                  (∀ t ∈ Icc c e, 0 ≤ chi t) →
                  IntervalIntegrable (fun t => chi t *
                    (fractionalEnergy s univ univ
                      (fun x => eta x * levelPositivePart k (u (t, x)))).toReal)
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                      (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                      (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k))))
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2))
                    volume c e ∧
                  IntervalIntegrable (fun t => chi t *
                    ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                      ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => levelPositivePart k
                        (u z)) t).toReal)))
                    volume c e ∧
                  chi e * positivePartPotential (hlevel e) -
                      chi c * positivePartPotential (hlevel c) +
                      (lambda / 2) * (∫ t in c..e, chi t *
                        (fractionalEnergy s univ univ
                          (fun x => eta x * levelPositivePart k (u (t, x)))).toReal) +
                      (∫ t in c..e, chi t *
                        ((lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
                          (∫ x in Metric.ball x₀ rho, levelPositivePart k (u (t, x))) *
                          (∫ y in Metric.ball x₀ rho, negativePart (u (t, y) - k)))) ≤
                    (∫ t in c..e, deriv chi t * positivePartPotential (hlevel t)) +
                      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
                        (∫ t in c..e, chi t *
                          (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x)) ^ 2)) +
                      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                        (∫ t in c..e, chi t *
                          ((∫ x in Metric.ball x₀ sigma, |levelPositivePart k (u (t, x))|) *
                            ((R / 2) ^ (-2 * s) * (tail s (R / 2) x₀ (fun z => levelPositivePart k
                              (u z)) t).toReal))) := by
  have base := publicWeak_unforced_interiorCutoff_arbitraryLevel_balance_exists hd hs0 hs1
  refine base.elim ?_
  intro Cchi chiData
  let Cnear : ℝ := (Cchi ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  have hRadial : 0 < (d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith only [hs1]))
        (inv_pos.mpr (by linarith only [hs0])))
  have hCnear : 0 < Cnear := mul_pos (by positivity) hRadial
  refine ⟨Cchi, chiData.1, Cnear, hCnear, rfl, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩ :=
    chiData.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab lambda Lambda K hK hlambda hLambda u hu hTail2 I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  obtain ⟨hbase, hcontBase, hrepBase, hlevelData⟩ :=
    hpaths a b hab lambda Lambda K hK hlambda hLambda u hu hTail2
  refine ⟨hbase, hcontBase, hrepBase, ?_⟩
  intro k
  obtain ⟨cE, hlevel, P, hcE, hlevelEq, hcont, hshift, hpositive, hPrep,
    hPdomain, hpair, hform, hAC, hUnweighted, hbalance⟩ := hlevelData k
  obtain ⟨hTailP2, hTailFin, hEnergyFin, henergy, hmass, hfar, hMixed0, hMixed, spatial⟩ :=
    unforcedSharp_level_densities hd hs0 hs1 chiData.1.le hR hhalf hrs hsigmaR
      hsmooth hrange hone hsupport' hlip hlambda hLambda hK hu hTail2 k hform
  refine ⟨cE, hlevel, P, hTailP2, hTailFin, hcE, hlevelEq, hcont, hshift, hpositive,
    hPrep, hPdomain, hpair, hform, hEnergyFin, henergy,
    hmass, hfar, hMixed0, hMixed, hAC, hUnweighted, hbalance, ?_⟩
  intro c e hc he hce chi hchi hchi0
  have hb := hbalance c e hc he hce chi hchi
  have heq := hb.2.2.trans (add_zero _).symm
  simpa only [add_zero] using mixedBalance_weighted hc he hce hchi.continuous hchi0
    henergy hMixed hmass hfar hb.1 spatial heq

end MathLeanDirichletHeatKernelBounds.Internal.Interior
