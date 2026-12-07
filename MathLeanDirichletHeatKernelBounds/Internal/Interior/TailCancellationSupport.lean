/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedPositiveCoerciveBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrability and interval cancellation for the original tail-primitive shift. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

private theorem cancellation_memHs_congr {d : ℕ} {s : ℝ}
    {f g : Space d → ℝ} (hf : MemHs s f) (hfg : f =ᵐ[volume] g) :
    MemHs s g := by
  refine ⟨hf.1.ae_eq hfg, ?_⟩
  rw [← fractionalEnergy_congr_ae s univ univ hfg]
  exact hf.2

/- Actual finite-volume L² → L¹ comparison, followed by squaring.
All extended quantities are finite before passing to `toReal`; zero measure
is handled separately. The time version below is obtained by Fubini. -/
private theorem cancellation_mass_square {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] {f : X → ℝ} (hf : MemLp f 2 ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ν.real univ * ∫ x, f x ^ 2 ∂ν := by
  by_cases hν : ν = 0
  · simp [hν]
  have hvol : (ν univ) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
  have hcmp : eLpNorm f 1 ν ≤ eLpNorm f 2 ν * (ν univ) ^ (1 / 2 : ℝ) := by
    convert eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num)
      hf.aestronglyMeasurable using 1; norm_num
  have hfinite : eLpNorm f 2 ν * (ν univ) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.mul_lt_top hf.eLpNorm_lt_top hvol
  have hL1 : MemLp f 1 ν :=
    (memLp_iff_eLpNorm_of_ne_zero (p := 1) (by norm_num)).2 (lt_of_le_of_lt hcmp hfinite)
  have hreal : (eLpNorm f 1 ν).toReal ≤
      (eLpNorm f 2 ν).toReal * Real.sqrt (ν univ).toReal := by
    have h := ENNReal.toReal_mono hfinite.ne hcmp
    simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow] using h
  have hnorm1 : (eLpNorm f 1 ν).toReal = ∫ x, ‖f x‖ ∂ν := by
    rw [toReal_eLpNorm, lpNorm_one_eq_integral_norm hL1.aestronglyMeasurable]
  have hnorm2 : (eLpNorm f 2 ν).toReal = Real.sqrt (∫ x, f x ^ 2 ∂ν) := by
    rw [toReal_eLpNorm]
    convert lpNorm_eq_integral_norm_rpow_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
      hf.aestronglyMeasurable using 1;
      norm_num [Real.norm_eq_abs, Real.rpow_two, Real.sqrt_eq_rpow]
  have hmass : |∫ x, f x ∂ν| ≤
      Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (ν univ).toReal := by
    calc
      |∫ x, f x ∂ν| = ‖∫ x, f x ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x, ‖f x‖ ∂ν := norm_integral_le_integral_norm f
      _ = (eLpNorm f 1 ν).toReal := hnorm1.symm
      _ ≤ _ := by simpa only [hnorm2] using hreal
  have hsq := mul_self_le_mul_self (abs_nonneg (∫ x, f x ∂ν)) hmass
  have hQ : 0 ≤ ∫ x, f x ^ 2 ∂ν := integral_nonneg (fun x => sq_nonneg (f x))
  have hV : 0 ≤ (ν univ).toReal := ENNReal.toReal_nonneg
  rw [← sq_abs (∫ x, f x ∂ν)]
  calc
    |∫ x, f x ∂ν| ^ 2 ≤
        (Real.sqrt (∫ x, f x ^ 2 ∂ν) * Real.sqrt (ν univ).toReal) ^ 2 := by
      simpa only [pow_two] using hsq
    _ = ν.real univ * ∫ x, f x ^ 2 ∂ν := by
      rw [mul_pow, Real.sq_sqrt hQ, Real.sq_sqrt hV]
      exact mul_comm _ _

private theorem cancellation_shift_mass_two {d : ℕ} (I : Set ℝ)
    (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (_hI : (volume : Measure ℝ) I < ∞)
    (hD : (volume : Measure (Space d)) D < ∞)
    (hu : MemLp u 2 ((volume.restrict I).prod (volume.restrict D))) :
    MemLp (fun t => ∫ x in D, u (t, x)) 2 (volume.restrict I) := by
  let μ := volume.restrict I
  let ν := (volume : Measure (Space d)).restrict D
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hD.ne
  have hm : AEStronglyMeasurable (fun t => ∫ x, u (t, x) ∂ν) μ :=
    hu.aestronglyMeasurable.integral_prod_right'
  have hsq := hu.integrable_sq
  have hQ : Integrable (fun t => ν.real univ * ∫ x, u (t, x) ^ 2 ∂ν) μ :=
    hsq.integral_prod_left.const_mul _
  apply (memLp_two_iff_integrable_sq hm).2
  apply hQ.mono' (hm.pow 2)
  have hsections := hu.aestronglyMeasurable.prodMk_left
  filter_upwards [hsq.prod_right_ae, hsections] with t ht hmt
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact cancellation_mass_square ν ((memLp_two_iff_integrable_sq hmt).2 ht)

private theorem cancellation_interval {a b c e : ℝ} (hc : c ∈ Icc a b)
    (he : e ∈ Icc a b) (hce : c ≤ e) {f : ℝ → ℝ}
    (hf : Integrable f (volume.restrict (Ioo a b))) :
    IntervalIntegrable f volume c e := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2
  exact hf.mono_measure (Measure.restrict_mono
    (show Ioo c e ⊆ Ioo a b from fun t ht =>
      ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩) le_rfl)

theorem cancellation_original_sections {d : ℕ} (hd : 0 < d) {s sigma : ℝ}
    (hs0 : 0 < s) (hsigma0 : 0 < sigma) (K : Kernel d) (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (-1) 0) (Metric.ball (0 : Space d) (16 / 7)) u 0)
    (pTail : ℝ≥0∞) (hpTail : 2 ≤ pTail)
    (htail : tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7) (0 : Space d) u < ∞) :
    let I := Ioo (-1 : ℝ) 0
    let B := Metric.ball (0 : Space d) 1
    MemLp u 2 (volume.restrict (I ×ˢ B)) ∧
    (∀ᵐ t ∂volume.restrict I,
      AEStronglyMeasurable (fun x => u (t, x)) volume ∧
      MemLp (fun x => u (t, x)) 2 (volume.restrict B) ∧
      fractionalEnergy s B B (fun x => u (t, x)) < ∞ ∧
      weightedTailNorm s (fun x => u (t, x)) < ∞) ∧
    (∀ᵐ t ∂volume.restrict I, tail s (sigma / 2) (0 : Space d) u t < ∞) := by
  intro I B
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hBparent : Metric.ball (0 : Space d) 1 ⊆ Metric.ball 0 (16 / 7) :=
    Metric.ball_subset_ball (by norm_num)
  have hzeroOriginal : u =ᵐ[volume.restrict
      (I ×ˢ (Metric.ball (0 : Space d) 1 \ Metric.ball 0 (16 / 7)))] 0 := by
    have hempty : Metric.ball (0 : Space d) 1 \ Metric.ball 0 (16 / 7) = ∅ :=
      sdiff_eq_empty.mpr hBparent
    simp [Filter.EventuallyEq, hempty]
  obtain ⟨huL2, huEnergy, huLocal⟩ := publicWeak_localZero_regionalData
    hd hs0 (-1) 0 K (Metric.ball 0 (16 / 7)) (Metric.ball 0 1)
    u (fun _ => 0) hu Metric.isOpen_ball.measurableSet hzeroOriginal
  have horiginalSections := localEnergy_tail_ae s I (Metric.ball (0 : Space d) 1)
    (Metric.ball 0 1) u hum huL2 huEnergy hu.2.2.2.2.2.2.2.2.1
  obtain ⟨hsmallFin, _⟩ :=
    (publicWeak_physical_ordinaryTail_memLp_two hd hs0 (-1) 0 0 (16 / 7)
      (by norm_num) K u (fun _ => 0) hu pTail hpTail (by
        simpa only [show ((16 / 7 : ℝ) / 2) = (8 / 7 : ℝ) by norm_num] using htail))
      0 (sigma / 2) (by positivity)
  exact ⟨huL2, horiginalSections, hsmallFin⟩

theorem cancellation_parent_masses {d : ℕ} (u : SpaceTime d → ℝ) :
    let I := Ioo (-1 : ℝ) 0
    let B := Metric.ball (0 : Space d) 1
    let μ := (volume : Measure ℝ).restrict I
    MemLp u 2 (volume.restrict (I ×ˢ B)) →
    MemLp (fun t => ∫ x in B, u (t, x)) 2 μ ∧ MemLp (fun t => ∫ x in B, |u (t, x)|) 2 μ := by
  intro I B μ huL2
  have huL2prod : MemLp u 2 (μ.prod (volume.restrict B)) := by
    simpa only [spacetime_restrict_eq_prod] using huL2
  have huAbsL2 : MemLp (fun z => |u z|) 2 (μ.prod (volume.restrict B)) := by
    simpa only [Real.norm_eq_abs] using huL2prod.norm
  exact ⟨cancellation_shift_mass_two I B u measure_Ioo_lt_top measure_ball_lt_top huL2prod,
    cancellation_shift_mass_two I B (fun z => |u z|) measure_Ioo_lt_top measure_ball_lt_top
      huAbsL2⟩

theorem cancellation_source_mass {d : ℕ} {rho sigma Cstatic : ℝ} (hrs : rho < sigma)
    (eta : Space d → ℝ) (T : ℝ → ℝ) (w : SpaceTime d → ℝ) :
    let theta := (rho + 3 * sigma) / 4
    let I := Ioo (-1 : ℝ) 0
    let μ := (volume : Measure ℝ).restrict I
    let N := Metric.ball (0 : Space d) sigma
    let E := (univ : Set (Space d)) ∩ Metric.ball 0 theta
    let g (z : SpaceTime d) := eta z.2 ^ 2 * w z
    let Z (t : ℝ) := Cstatic * T t * ∫ x in N, g (t, x)
    tsupport eta ⊆ Metric.ball 0 ((rho + theta) / 2) →
    Integrable (fun z : SpaceTime d => (-Cstatic * T z.1) * g z) (volume.restrict (I ×ˢ E)) →
    (∀ t, (∫ x in N, g (t, x)) = ∫ x in E, g (t, x)) ∧ Integrable Z μ := by
  intro theta I μ N E g Z hsupp hsource
  have hgSupport (t : ℝ) : (∫ x in N, g (t, x)) = ∫ x in E, g (t, x) := by
    have hEN : E ⊆ N := fun x hx => Metric.ball_subset_ball
      (by dsimp only [theta]; linarith only [hrs]) hx.2
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet hEN
    intro x hx
    have heta0 : eta x = 0 := by
      by_contra hne
      have hxs := hsupp (subset_tsupport eta hne)
      have hxE : x ∈ E := by
        refine ⟨mem_univ x, ?_⟩
        change dist x (0 : Space d) < theta
        have hxs' : dist x (0 : Space d) < (rho + theta) / 2 := hxs
        dsimp only [theta] at *
        linarith only [hxs', hrs]
      exact hx.2 hxE
    simp only [g, heta0, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hsourceProd : Integrable (fun z : SpaceTime d => (-Cstatic * T z.1) * g z)
      (μ.prod (volume.restrict E)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hsource
  have hZ : Integrable Z μ := by
    have hi := hsourceProd.integral_prod_left.neg
    have heq : (fun t => -(∫ x in E, (-Cstatic * T t) * g (t, x))) = Z := by
      funext t
      rw [integral_const_mul, ← hgSupport t]
      dsimp only [Z]
      ring
    exact heq ▸ hi
  exact ⟨hgSupport, hZ⟩

theorem cancellation_level_product_mass {d : ℕ} {sigma k : ℝ} (hsigma1 : sigma ≤ 1)
    (u v : SpaceTime d → ℝ) (H : ℝ → ℝ) (hlevel0 : ∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ H t + k)
    (hlevelAlgebra : ∀ t x, levelPositivePart (H t + k) (u (t, x)) =
      levelPositivePart k (v (t, x))) (m : ℝ → ℝ) :
    let I := Ioo (-1 : ℝ) 0
    let N := Metric.ball (0 : Space d) sigma
    let B := Metric.ball (0 : Space d) 1
    let μ := (volume : Measure ℝ).restrict I
    let w (z : SpaceTime d) := levelPositivePart k (v z)
    MemLp u 2 (volume.restrict (I ×ˢ B)) →
    AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) →
    MemLp m 2 μ →
    Integrable (fun t => (∫ x in N, w (t, x)) * m t) μ := by
  intro I N B μ w huL2 hv hmassU
  have hwm : AEStronglyMeasurable w (volume.restrict (I ×ˢ N)) :=
    ((levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hv).mono_measure
      (Measure.restrict_mono (prod_mono_right (subset_univ N)) le_rfl)
  have huN : MemLp u 2 (volume.restrict (I ×ˢ N)) :=
    huL2.mono_measure (Measure.restrict_mono
      (prod_mono_right (Metric.ball_subset_ball hsigma1)) le_rfl)
  have hwN : MemLp w 2 (volume.restrict (I ×ˢ N)) := by
    apply huN.norm.mono' hwm
    have hHprod : ∀ᵐ z : SpaceTime d ∂volume.restrict (I ×ˢ N), 0 ≤ H z.1 + k := by
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)] with z hz
      exact hlevel0 z.1 (Ioo_subset_Icc_self hz.1)
    filter_upwards [hHprod] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    change levelPositivePart k (v (z.1, z.2)) ≤ ‖u z‖
    rw [← hlevelAlgebra z.1 z.2]
    simpa only [Real.norm_eq_abs] using
      (le_abs_self _).trans (levelPositivePart_abs_le_abs _ _ hz)
  have hmassW := cancellation_shift_mass_two I N w measure_Ioo_lt_top measure_ball_lt_top
    (by simpa only [spacetime_restrict_eq_prod] using hwN)
  exact hmassW.integrable_mul hmassU

theorem cancellation_closed_intervals {d : ℕ} {lambda Cstatic near far : ℝ}
    (E N : Set (Space d)) (g : SpaceTime d → ℝ) (T F D M A potential : ℝ → ℝ) :
    let I := Ioo (-1 : ℝ) 0
    let Z (t : ℝ) := Cstatic * T t * ∫ x in N, g (t, x)
    Integrable F (volume.restrict I) → Integrable D (volume.restrict I) →
    Integrable M (volume.restrict I) → Integrable A (volume.restrict I) →
    Integrable Z (volume.restrict I) →
    Integrable (fun z : SpaceTime d => (-Cstatic * T z.1) * g z) (volume.restrict (I ×ˢ E)) →
    (∀ t, (∫ x in N, g (t, x)) = ∫ x in E, g (t, x)) →
    (∀ᵐ t ∂volume.restrict I, (lambda / 2) * D t ≤ F t + near * M t + far * A t + Z t) →
    (∀ c e : ℝ, c ∈ Icc (-1) 0 → e ∈ Icc (-1) 0 → c ≤ e →
      potential e - potential c + (∫ t in c..e, F t) =
        ∫ z in Ioo c e ×ˢ E, (-Cstatic * T z.1) * g z) →
    ∀ c e : ℝ, c ∈ Icc (-1) 0 → e ∈ Icc (-1) 0 → c ≤ e →
      IntervalIntegrable F volume c e ∧ IntervalIntegrable D volume c e ∧
      IntervalIntegrable M volume c e ∧ IntervalIntegrable A volume c e ∧
      IntervalIntegrable Z volume c e ∧
      potential e - potential c + (∫ t in c..e, F t) = -(∫ t in c..e, Z t) ∧
      potential e - potential c + (lambda / 2) * (∫ t in c..e, D t) ≤
        near * (∫ t in c..e, M t) + far * (∫ t in c..e, A t) := by
  intro I Z hF hD hM hA hZ hsource hgSupport hrefined hclosed c e hc he hce
  have hFI := cancellation_interval hc he hce hF
  have hDI := cancellation_interval hc he hce hD
  have hMI := cancellation_interval hc he hce hM
  have hAI := cancellation_interval hc he hce hA
  have hZI := cancellation_interval hc he hce hZ
  have hsub : Ioo c e ⊆ I := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hsourceCE : Integrable (fun z : SpaceTime d => (-Cstatic * T z.1) * g z)
      ((volume.restrict (Ioo c e)).prod (volume.restrict E)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hsource.mono_measure
      (Measure.restrict_mono (prod_mono_left hsub) le_rfl)
  have hsourceIdentity : (∫ z in Ioo c e ×ˢ E, (-Cstatic * T z.1) * g z) =
      -(∫ t in c..e, Z t) := by
    rw [spacetime_restrict_eq_prod, integral_prod _ hsourceCE]
    simp_rw [integral_const_mul, ← hgSupport]
    have heq : (fun t => (-Cstatic * T t) * ∫ x in N, g (t, x)) = fun t => -Z t := by
      funext t
      dsimp only [Z]
      ring
    rw [heq, integral_neg, intervalIntegral.integral_of_le hce,
      integral_Ioc_eq_integral_Ioo]
  have hclosed' := (hclosed c e hc he hce).trans hsourceIdentity
  refine ⟨hFI, hDI, hMI, hAI, hZI, hclosed', ?_⟩
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioo c e),
      (lambda / 2) * D t ≤ F t + near * M t +
        far * A t + Z t :=
    ae_restrict_of_ae_restrict_of_subset hsub hrefined
  have hi := integral_mono_ae
    (((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hDI).const_mul (lambda / 2))
    (((((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hFI).add
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hMI).const_mul
        (near))).add
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hAI).const_mul
        (far))).add
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hZI)) hpoint
  have hsum : (∫ t in c..e, F t + near * M t +
      far * A t + Z t) =
      (∫ t in c..e, F t) + near * (∫ t in c..e, M t) +
      far * (∫ t in c..e, A t) +
      (∫ t in c..e, Z t) := by
    rw [intervalIntegral.integral_add ((hFI.add (hMI.const_mul _)).add (hAI.const_mul _)) hZI,
      intervalIntegral.integral_add (hFI.add (hMI.const_mul _)) (hAI.const_mul _),
      intervalIntegral.integral_add hFI (hMI.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
  have hi' : (lambda / 2) * (∫ t in c..e, D t) ≤
      (∫ t in c..e, F t) + near * (∫ t in c..e, M t) +
      far * (∫ t in c..e, A t) +
      (∫ t in c..e, Z t) := by
    rw [← hsum]
    simpa only [Pi.add_apply, integral_const_mul,
      intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using hi
  -- The same Z occurs on the two sides, with exactly opposite signs.
  change potential e - potential c +
    (lambda / 2) * (∫ t in c..e, D t) ≤
      near * (∫ t in c..e, M t) +
      far * (∫ t in c..e, A t)
  linarith only [hi', hclosed']

theorem cancellation_refined_sections {d : ℕ} {s lambda Cstatic rho sigma k : ℝ}
    (K : Kernel d) (u U v : SpaceTime d → ℝ) (eta : Space d → ℝ) (H m : ℝ → ℝ) :
    let I := Ioo (-1 : ℝ) 0
    let B := Metric.ball (0 : Space d) 1
    let N := Metric.ball (0 : Space d) sigma
    let T (t : ℝ) := (tail s 1 (0 : Space d) u t).toReal
    let w (z : SpaceTime d) := levelPositivePart k (v z)
    let g (z : SpaceTime d) := eta z.2 ^ 2 * w z
    let F (t : ℝ) := energyForm K t (fun x => u (t, x)) (fun x => g (t, x))
    let D (t : ℝ) := (fractionalEnergy s univ univ (fun x => eta x * w (t, x))).toReal
    let M (t : ℝ) := ∫ x in N, w (t, x) ^ 2
    let A (t : ℝ) := (∫ x in N, w (t, x)) * (∫ x in B, m (u (t, x)))
    let Z (t : ℝ) := Cstatic * T t * ∫ x in N, g (t, x)
    (∀ t x, levelPositivePart (H t + k) (u (t, x)) = w (t, x)) →
    (∀ t ∈ Icc (-1 : ℝ) 0, 0 ≤ H t + k) →
    (∀ᵐ t ∂volume.restrict I, (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x))) →
    (∀ᵐ t ∂volume.restrict I,
      AEStronglyMeasurable (fun x => u (t, x)) volume ∧
      MemLp (fun x => u (t, x)) 2 (volume.restrict B) ∧
      fractionalEnergy s B B (fun x => u (t, x)) < ∞ ∧
      weightedTailNorm s (fun x => u (t, x)) < ∞) →
    (∀ᵐ t ∂volume.restrict I, tail s (sigma / 2) (0 : Space d) u t < ∞) →
    (∀ᵐ t ∂volume.restrict I, fractionalEnergy s univ univ (fun x => eta x * w (t, x)) < ∞) →
    (∀ t, MemLocalEnergy s B B (fun x => U (t, x)) →
      weightedTailNorm s (fun x => U (t, x)) < ∞ →
      tail s (sigma / 2) (0 : Space d) U t < ∞ → 0 ≤ H t + k →
      let W (x : Space d) := levelPositivePart (H t + k) (U (t, x))
      let G (x : Space d) := eta x ^ 2 * W x
      MemHs s (fun x => eta x * W x) ∧ MemHs s G ∧
      Integrable (energyIntegrand K t (fun x => U (t, x)) G) volume ∧
      (lambda / 2) * (fractionalEnergy s univ univ (fun x => eta x * W x)).toReal -
          Cstatic * (sigma - rho) ^ (-2 * s) * (∫ x in N, W x ^ 2) -
          Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) * (∫ x in N, W x) *
            (∫ x in B, m (U (t, x))) -
          Cstatic * (tail s 1 (0 : Space d) U t).toReal * (∫ x in N, G x) ≤
        energyForm K t (fun x => U (t, x)) G) →
    ∀ᵐ t ∂volume.restrict I,
      MemHs s (fun x => eta x * w (t, x)) ∧ MemHs s (fun x => g (t, x)) ∧
      Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => g (t, x))) volume ∧
      fractionalEnergy s univ univ (fun x => eta x * w (t, x)) < ∞ ∧
      (lambda / 2) * D t ≤ F t + Cstatic * (sigma - rho) ^ (-2 * s) * M t +
        Cstatic * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) * A t + Z t := by
  intro I B N T w g F D M A Z hlevelAlgebra hlevel0 hslices horiginalSections hsmallFin henergyFin
    hstatic
  filter_upwards [hslices, horiginalSections, hsmallFin, henergyFin,
    ae_restrict_mem (μ := volume) (s := I) measurableSet_Ioo]
    with t ht hsec htailt hnestedFin htime
  have hloc : MemLocalEnergy s B B (fun x => U (t, x)) := by
    refine ⟨(hsec.1.aemeasurable.restrict).congr (ae_restrict_of_ae ht),
      hsec.2.1.ae_eq (ae_restrict_of_ae ht), ?_⟩
    rw [← fractionalEnergy_congr_ae s B B ht]
    exact hsec.2.2.1
  have hweighted : weightedTailNorm s (fun x => U (t, x)) < ∞ := by
    rw [← weightedTailNorm_congr_ae s ht]
    exact hsec.2.2.2
  have htailmodel : tail s (sigma / 2) 0 U t < ∞ := by
    rw [← tail_congr_ae s (sigma / 2) 0 t ht]
    exact htailt
  obtain ⟨hwHs, hgHs, hrawPair, hbound⟩ :=
    hstatic t hloc hweighted htailmodel (hlevel0 t (Ioo_subset_Icc_self htime))
  have hwEq : (fun x => levelPositivePart (H t + k) (U (t, x))) =ᵐ[volume]
      (fun x => w (t, x)) := by
    filter_upwards [ht] with x hx
    rw [← hx, hlevelAlgebra]
  have hcutEq : (fun x => eta x * levelPositivePart (H t + k) (U (t, x))) =ᵐ[volume]
      (fun x => eta x * w (t, x)) := by
    filter_upwards [hwEq] with x hx
    rw [hx]
  have hgEq : (fun x => eta x ^ 2 * levelPositivePart (H t + k) (U (t, x))) =ᵐ[volume]
      (fun x => g (t, x)) := by
    filter_upwards [hwEq] with x hx
    exact congrArg (fun a => eta x ^ 2 * a) hx
  have hpairEq : energyIntegrand K t (fun x => U (t, x))
      (fun x => eta x ^ 2 * levelPositivePart (H t + k) (U (t, x))) =ᵐ[volume]
      energyIntegrand K t (fun x => u (t, x)) (fun x => g (t, x)) := by
    filter_upwards [ae_pair_difference_product ht.symm hgEq] with z hz
    exact congrArg (fun a : ℝ => a * (K t z.1 z.2).toReal) hz
  have hmass2 : (∫ x in N, levelPositivePart (H t + k) (U (t, x)) ^ 2) = M t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hwEq] with x hx
    exact congrArg (fun a : ℝ => a ^ 2) hx
  have hmass1 : (∫ x in N, levelPositivePart (H t + k) (U (t, x))) = ∫ x in N, w (t, x) :=
    integral_congr_ae (ae_restrict_of_ae hwEq)
  have hmassParent : (∫ x in B, m (U (t, x))) = ∫ x in B, m (u (t, x)) :=
    integral_congr_ae (ae_restrict_of_ae (ht.symm.mono fun x hx => congrArg m hx))
  have hmassCut : (∫ x in N, eta x ^ 2 * levelPositivePart (H t + k) (U (t, x))) =
      ∫ x in N, g (t, x) := integral_congr_ae (ae_restrict_of_ae hgEq)
  rw [energyForm_congr_ae K t ht.symm hgEq,
    fractionalEnergy_congr_ae s univ univ hcutEq,
    hmass2, hmass1, hmassParent, hmassCut, ← tail_congr_ae s 1 0 t ht] at hbound
  refine ⟨cancellation_memHs_congr hwHs hcutEq,
    cancellation_memHs_congr hgHs hgEq, hrawPair.congr hpairEq,
    hnestedFin, ?_⟩
  dsimp only [F, D, A, Z, T, M, N, B, g, w] at hbound ⊢
  nlinarith only [hbound]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
