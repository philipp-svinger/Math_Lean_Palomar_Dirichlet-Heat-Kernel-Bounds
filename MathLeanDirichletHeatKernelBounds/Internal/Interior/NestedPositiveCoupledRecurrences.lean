/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveZRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCoupledRecurrences
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NestedIterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveMassHolder
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelSetMixedNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveSetMeasure
import MathLeanDirichletHeatKernelBounds.Internal.Interior.LevelCutoffComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual two-radius recurrences, with the sole radius-loss factor
`(sigma-rho)^(-(d+2))`. The auxiliary private Z producer constructs its own
actual finite data; no response estimate is assumed. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal

private theorem nested_z_mixed_restrict {d : ℕ} (Q P : ℝ≥0∞)
    {I J : Set ℝ} (hIJ : I ⊆ J) (D : Set (Space d)) (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (J ×ˢ univ))) :
    mixedLpNorm Q P I D w ≤ mixedLpNorm Q P J univ w := by
  let wm : SpaceTime d → ℝ := hw.mk w
  have heq : w =ᵐ[volume.restrict (I ×ˢ D)] wm :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ (subset_univ D)) hw.ae_eq_mk
  calc
    _ = mixedLpNorm Q P I D wm := mixedLpNorm_congr_ae Q P I D heq
    _ ≤ mixedLpNorm Q P I univ wm :=
      mixedLpNorm_mono_space Q P I (subset_univ D) wm hw.measurable_mk
    _ ≤ mixedLpNorm Q P J univ wm := mixedLpNorm_mono_time Q P hIJ univ wm
    _ = _ := (mixedLpNorm_congr_ae Q P J univ hw.ae_eq_mk).symm

private theorem nested_coupled_dyadic_core (D δ : ℝ) (n : ℕ) :
    ((1 / 2 : ℝ) ^ (n + 3)) ^ (-D) *
        ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ =
      2 ^ (3 * D + 2 * δ) * (2 ^ (D + 2 * δ)) ^ n := by
  have hp (m : ℕ) : (1 / 2 : ℝ) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    simp only [one_div, inv_pow]
  have hi : ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ =
      (2 : ℝ) ^ (2 * ((n : ℝ) + 1) * δ) := by
    rw [hp (n + 1), ← Real.rpow_natCast ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [hp (n + 3), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hi,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    ← Real.rpow_natCast ((2 : ℝ) ^ (D + 2 * δ)) n,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  push_cast
  ring

private theorem nested_coupled_dyadic_growth (g D δ : ℝ) (hg : 0 < g) (n : ℕ) :
    (g * (1 / 2 : ℝ) ^ (n + 3)) ^ (-D) *
      ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ =
    g ^ (-D) * (2 ^ (3 * D + 2 * δ) * (2 ^ (D + 2 * δ)) ^ n) := by
  rw [Real.mul_rpow hg.le (pow_nonneg (by norm_num) _)]
  calc
    _ = g ^ (-D) * (((1 / 2 : ℝ) ^ (n + 3)) ^ (-D) *
        ((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ) := by ring
    _ = _ := by rw [nested_coupled_dyadic_core]

private theorem nested_z_dyadic_coefficient (g D : ℝ) (hg : 0 < g) (n : ℕ) :
    (g * (1 / 2 : ℝ) ^ (n + 3)) ^ (-D) / ((1 / 2 : ℝ) ^ (n + 1)) ^ 2 =
      g ^ (-D) * (2 ^ (3 * D + 2) * (2 ^ (D + 2)) ^ n) := by
  have h := nested_coupled_dyadic_growth g D 1 hg n
  simpa only [Real.rpow_one, mul_one, div_eq_mul_inv] using h

private theorem nested_cutoff_level_finite
    {d : ℕ} {Q P : ℝ≥0∞} (hQ : Q ≠ 0) (hQfin : Q < ∞) (hP : P ≠ 0) (hPfin : P < ∞)
    {I : Set ℝ} {D : Set (Space d)} (hI : volume I < ∞) (hD : volume D < ∞)
    {k : ℝ} (hk : 0 ≤ k) {u um : SpaceTime d → ℝ}
    (huLp : MemLp u 2 (volume.restrict (I ×ˢ D))) (hum : Measurable um)
    (huEq : u =ᵐ[volume.restrict (I ×ˢ D)] um) :
    (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) < ∞ ∧
      mixedLpNorm Q P I D (fun z => if k < u z then (1 : ℝ) else 0) < ∞ := by
  have hvMeas := (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable
    huLp.aestronglyMeasurable
  have hvLp : MemLp (fun z => levelPositivePart k (u z)) 2
      (volume.restrict (I ×ˢ D)) := by
    apply MemLp.of_le_mul (c := 1) huLp hvMeas
    filter_upwards [] with z
    simpa only [Real.norm_eq_abs, one_mul] using
      levelPositivePart_abs_le_abs k (u z) hk
  have hm : (∫⁻ z in I ×ˢ D, ENNReal.ofReal (levelPositivePart k (u z) ^ 2)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hvLp.integrable_sq
      (ae_of_all _ (fun z => sq_nonneg (levelPositivePart k (u z))))]
    exact ENNReal.ofReal_lt_top
  let S : Set (SpaceTime d) := {z | k < um z}
  have hS : MeasurableSet S := measurableSet_lt measurable_const hum
  have hi := (mixedLpNorm_indicator_const_one_bound Q P
    hQ hQfin.ne
    hP hPfin.ne
    (I) (D) hI hD S hS).2
  have heq : mixedLpNorm Q P (I) (D) (fun z => if k < u z then (1 : ℝ) else 0) =
      mixedLpNorm Q P (I) (D) (S.indicator (fun _ => (1 : ℝ))) := by
    apply mixedLpNorm_congr_ae
    filter_upwards [huEq] with z hz
    simp only [S, indicator_apply, mem_ofPred_eq, hz]
  exact ⟨hm, heq.trans_lt hi⟩

private theorem nested_positiveLevel_z_recurrence
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    ∃ M0 : ℝ, 1 ≤ M0 ∧ ∀ rho sigma : ℝ,
      1 / 2 ≤ rho → rho < sigma → sigma ≤ 7 / 8 →
      let g := sigma - rho
      let M := M0 * g ^ (-((d : ℝ) + 2))
      1 ≤ M ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ N : ℝ, 0 < N →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal N →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal N) →
      let radius : ℕ → ℝ := fun n => rho + g * (1 / 2 : ℝ) ^ (n + 1)
      let level : ℕ → ℝ := fun n => N + N * (1 - (1 / 2 : ℝ) ^ n)
      let I : ℕ → Set ℝ := fun n => Ioo (-(radius n) ^ (2 * s)) 0
      let B : ℕ → Set (Space d) := fun n => Metric.ball (0 : Space d) (radius n)
      let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in I n ×ˢ B n,
        ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
      let indicatorNorm : ℕ → ℝ≥0∞ := fun n => mixedLpNorm Q P (I n) (B n)
        (fun z => if level n < u z then (1 : ℝ) else 0)
      let Y : ℕ → ℝ := fun n => ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass n).toReal
      let Z : ℕ → ℝ := fun n => (indicatorNorm n ^ (2 : ℕ)).toReal
      (∀ n, mass n < ∞ ∧ indicatorNorm n < ∞) ∧
      ∀ n, Z (n + 1) ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y n + Z n ^ (1 + κ)) := by
  intro κ Q P
  have factory := strict_mixed_iteration_holder_exponents (d : ℝ) s hs0 hds
    q r qprime rprime hgap
  rcases factory with ⟨hκ, _hqprime, _hrprime, hQ, hQfin, hP, hPfin,
    _hU, _hUfin, _hV, _hVfin, _hPmax, hcritical, _hQT, _hPT⟩
  have squared := parabolic_mixed_energy_squared s ⟨hs0, hs1⟩ hds
  refine squared.elim ?_
  intro Cs hCs
  have caccioppoli := publicWeak_unit_positiveLevel_caccioppoli_exists hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine caccioppoli.elim ?_
  intro C hC
  refine hC.2.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Ctime hCtime
  let D : ℝ := (d : ℝ) + 2
  let KZ : ℝ := 4 * Cs * C * 2 ^ (3 * D + 2)
  let M0 : ℝ := max 1 KZ
  have hM0 : 1 ≤ M0 := le_max_left _ _
  refine ⟨M0, hM0, ?_⟩
  intro rho sigma hhalf hrs hsigma g M
  have hg : 0 < g := sub_pos.mpr hrs
  have hg1 : g ≤ 1 := by dsimp [g]; linarith only [hhalf, hsigma]
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hgapOne : 1 ≤ g ^ (-D) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (neg_nonpos.mpr hD0)
  have hM : 1 ≤ M := by
    calc
      1 ≤ M0 := hM0
      _ = M0 * 1 := (mul_one _).symm
      _ ≤ M0 * g ^ (-D) := mul_le_mul_of_nonneg_left hgapOne (zero_le_one.trans hM0)
  refine ⟨hM, ?_⟩
  intro Ω hΩ K hK u f hu hzero N hN hfheight htailheight radius level I B mass indicatorNorm Y Z
  let mid : ℕ → ℝ := fun n => (radius n + radius (n + 1)) / 2
  have geom := unit_nested_iteration_geometry rho sigma N hhalf hrs hsigma hN
  have hgeometry := geom.2.2.2.1
  have ht := geom.2.2.2.2.1 s hs0
  have hIunit (n : ℕ) : I n ⊆ Ioo (-1) 0 := (ht n).2.2.2.1.trans (ht n).2.2.2.2
  have hBunit (n : ℕ) : B n ⊆ Metric.ball (0 : Space d) 1 :=
    Metric.ball_subset_ball ((hgeometry n).2.2.2.1.le.trans (hsigma.trans (by norm_num)))
  have hzeroFull : u =ᵐ[volume.restrict
      (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ (Ω ∩ Metric.ball (0 : Space d) 1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    (Ω ∩ Metric.ball (0 : Space d) 1) (Metric.ball (0 : Space d) 1) u f hu
    Metric.isOpen_ball.measurableSet hzeroFull
  have huMeas := hu.2.2.2.1
  let um : SpaceTime d → ℝ := huMeas.mk u
  have hum : Measurable um := huMeas.measurable_mk
  have huEq (n : ℕ) : u =ᵐ[volume.restrict (I n ×ˢ B n)] um :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (hIunit n) (subset_univ (B n))) huMeas.ae_eq_mk
  have hkn (n : ℕ) : 0 < level n := hN.trans_le (hgeometry n).2.2.2.2.2.2.2.1
  have hfinite (n : ℕ) : mass n < ∞ ∧ indicatorNorm n < ∞ :=
    nested_cutoff_level_finite (ne_of_gt (zero_lt_two.trans hQ)) hQfin
      (ne_of_gt (zero_lt_two.trans hP)) hPfin measure_Ioo_lt_top measure_ball_lt_top
      (hkn n).le (regional.1.mono_measure (Measure.restrict_mono
        (Set.prod_mono (hIunit n) (hBunit n)) le_rfl)) hum (huEq n)
  refine ⟨hfinite, ?_⟩
  intro n
  have hn := hgeometry n
  rcases hn with ⟨hrnext, hrmid, hmidrho, hrho1, _h34, _hrgap, hgapExact,
    hNlevel, hlevelNext, hlevelUpperNext, hdeltaExact⟩
  have hmidhalf : 1 / 2 ≤ mid n := hhalf.trans (hrnext.le.trans hrmid.le)
  have hrhoOne : radius n ≤ 1 := hrho1.le.trans (hsigma.trans (by norm_num))
  have cutoff := hCtime.2 (mid n) (radius n) hmidhalf hmidrho hrhoOne
  obtain ⟨eta, zeta, heta, hetarange, hetaone, _hetacompact, _hetasupport, _hetaLip,
    hzeta, hzetarange, _hzetazero, hzetaone, _hzetaderiv, hactual⟩ := cutoff
  have htailLevel :=
    htailheight.mono fun _ ht => ht.trans (ENNReal.ofReal_le_ofReal hNlevel)
  have energy := hactual Ω hΩ K hK u f hu hzero (level n) (hkn n)
    (hfheight.trans (ENNReal.ofReal_le_ofReal hNlevel)) htailLevel
  let w : SpaceTime d → ℝ := fun z => zeta z.1 * (eta z.2 * levelPositivePart (level n) (u z))
  change mixedLpNorm ∞ 2 (I n) univ w < ∞ ∧
    (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
    (mixedLpNorm ∞ 2 (I n) univ w) ^ 2 +
      (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
    ENNReal.ofReal (C * (radius n - mid n) ^ (-D)) *
      (mass n + ENNReal.ofReal (level n ^ 2) * indicatorNorm n ^ (2 * (1 + κ))) at energy
  have huw : AEStronglyMeasurable w (volume.restrict (I n ×ˢ univ)) := by
    have huI := huMeas.mono_measure (Measure.restrict_mono
      (Set.prod_mono (hIunit n) Subset.rfl) le_rfl)
    exact ((hzeta.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
      ((heta.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
        ((levelPositivePart_lipschitz (level n)).continuous.comp_aestronglyMeasurable huI)))
  have crit := hCs.2 Q P hQ.le hP.le hcritical (I n) w huw energy.1 energy.2.1
  have hinnerEq : mixedLpNorm Q P (I (n + 1)) (B (n + 1))
      (fun z => levelPositivePart (level n) (u z)) =
      mixedLpNorm Q P (I (n + 1)) (B (n + 1)) w := by
    apply mixedLpNorm_congr_ae
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)] with z hz
    have hx : z.2 ∈ Metric.closedBall (0 : Space d) (mid n) :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrmid.le) hz.2)
    have htinner : z.1 ∈ Ioo (-(mid n) ^ (2 * s)) 0 := (ht n).2.1 hz.1
    simp only [w, hetaone _ hx, hzetaone _ htinner.1.le, one_mul]
  have hgapnorm := mixedLpNorm_superlevel_gap_mul_le_positivePart Q P
    (I (n + 1)) (B (n + 1)) um (level n) (level (n + 1)) hlevelNext hum
  have hindEq : mixedLpNorm Q P (I (n + 1)) (B (n + 1))
      (fun z => if level (n + 1) < um z then (1 : ℝ) else 0) = indicatorNorm (n + 1) := by
    apply mixedLpNorm_congr_ae
    filter_upwards [huEq (n + 1)] with z hz
    simp only [hz]
  have hlevelEq : mixedLpNorm Q P (I (n + 1)) (B (n + 1))
      (fun z => levelPositivePart (level n) (um z)) =
      mixedLpNorm Q P (I (n + 1)) (B (n + 1)) (fun z => levelPositivePart (level n) (u z)) := by
    exact mixedLpNorm_congr_ae Q P _ _
      ((huEq (n + 1)).symm.fun_comp (levelPositivePart (level n)))
  rw [hindEq, hlevelEq, hinnerEq] at hgapnorm
  have hInext : I (n + 1) ⊆ I n := (ht n).2.1.trans (ht n).2.2.1
  have hgapNorm : ENNReal.ofReal (level (n + 1) - level n) * indicatorNorm (n + 1) ≤
      mixedLpNorm Q P (I n) univ w :=
    hgapnorm.trans (nested_z_mixed_restrict Q P hInext (B (n + 1)) w huw)
  have hgapSq := pow_le_pow_left₀ bot_le hgapNorm 2
  have hbound : ENNReal.ofReal ((level (n + 1) - level n) ^ 2) * indicatorNorm (n + 1) ^ 2 ≤
      ENNReal.ofReal (Cs * (C * (radius n - mid n) ^ (-D))) *
        (mass n + ENNReal.ofReal (level n ^ 2) * indicatorNorm n ^ (2 * (1 + κ))) := by
    calc
      _ = (ENNReal.ofReal (level (n + 1) - level n) * indicatorNorm (n + 1)) ^ 2 := by
        rw [mul_pow, ENNReal.ofReal_pow (sub_pos.mpr hlevelNext).le]
      _ ≤ ENNReal.ofReal Cs *
          ((mixedLpNorm ∞ 2 (I n) univ w) ^ 2 +
            ∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) := hgapSq.trans crit.2
      _ ≤ ENNReal.ofReal Cs * (ENNReal.ofReal (C * (radius n - mid n) ^ (-D)) *
          (mass n + ENNReal.ofReal (level n ^ 2) * indicatorNorm n ^ (2 * (1 + κ)))) :=
        mul_le_mul_right energy.2.2 _
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hCs.1.le]
  have hdiv := positiveLevel_z_step_toReal (d := d) hκ.le hN (hkn n) hlevelNext hlevelUpperNext.le
    hCs.1.le hC.1.le (sub_pos.mpr hmidrho) hdeltaExact (hfinite n).1 (hfinite n).2 hbound
  have hYN : 0 ≤ Y n := ENNReal.toReal_nonneg
  have hZN : 0 ≤ Z n ^ (1 + κ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  change Z (n + 1) ≤
    (4 * Cs * C * ((radius n - mid n) ^ (-D) / ((1 / 2 : ℝ) ^ (n + 1)) ^ 2)) *
      (Y n + Z n ^ (1 + κ)) at hdiv
  rw [hgapExact, nested_z_dyadic_coefficient g D hg n] at hdiv
  have hD : D + 2 = (d : ℝ) + 4 := by dsimp [D]; ring
  rw [hD] at hdiv
  have hKZle : KZ * g ^ (-D) ≤ M :=
    mul_le_mul_of_nonneg_right (le_max_right 1 KZ) (Real.rpow_nonneg hg.le _)
  have hgrowth : 0 ≤ ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n := by positivity
  have hsum : 0 ≤ Y n + Z n ^ (1 + κ) := add_nonneg hYN hZN
  calc
    Z (n + 1) ≤ (KZ * g ^ (-D)) * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y n + Z n ^ (1 + κ)) := by
      convert hdiv using 1
      dsimp [KZ]
      ring
    _ ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n * (Y n + Z n ^ (1 + κ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKZle hgrowth) hsum

/-- The actual two-radius recurrences, with `M0` chosen before both radii
and all PDE data. The recurrence coefficient is exactly
`M0 * (sigma-rho)^(-(d+2))`; mass and mixed indicator are finite at every step. -/
theorem publicWeak_nested_positiveLevel_coupled_recurrences
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    let κ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
    let Q := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
    let P := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
    let δ := 2 * s / ((d : ℝ) + 2 * s)
    ∃ M0 : ℝ, 1 ≤ M0 ∧ ∀ rho sigma : ℝ,
      1 / 2 ≤ rho → rho < sigma → sigma ≤ 7 / 8 →
      let g := sigma - rho
      let M := M0 * g ^ (-((d : ℝ) + 2))
      1 ≤ M ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ N : ℝ, 0 < N →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal N →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal N) →
      let radius : ℕ → ℝ := fun n => rho + g * (1 / 2 : ℝ) ^ (n + 1)
      let level : ℕ → ℝ := fun n => N + N * (1 - (1 / 2 : ℝ) ^ n)
      let I : ℕ → Set ℝ := fun n => Ioo (-(radius n) ^ (2 * s)) 0
      let B : ℕ → Set (Space d) := fun n => Metric.ball (0 : Space d) (radius n)
      let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in I n ×ˢ B n,
        ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
      let indicatorNorm : ℕ → ℝ≥0∞ := fun n => mixedLpNorm Q P (I n) (B n)
        (fun z => if level n < u z then (1 : ℝ) else 0)
      let Y : ℕ → ℝ := fun n => ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass n).toReal
      let Z : ℕ → ℝ := fun n => (indicatorNorm n ^ (2 : ℕ)).toReal
      (∀ n, mass n < ∞ ∧ indicatorNorm n < ∞) ∧
      (∀ n, Y (n + 1) ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ)) ∧
      ∀ n, Z (n + 1) ≤ M * ((2 : ℝ) ^ ((d : ℝ) + 4)) ^ n *
        (Y n + Z n ^ (1 + κ)) := by
  intro κ Q P δ
  let p0 : ℝ := 2 * (1 + 2 * s / (d : ℝ))
  let a0 : ℝ := ((d : ℝ) + 2 * s) / s
  let p : ℝ≥0∞ := ENNReal.ofReal p0
  let a : ℝ≥0∞ := ENNReal.ofReal a0
  obtain ⟨hδ, hδ1, hpa, hp2, ha1, hcritical, hdeltaEq⟩ :=
    positiveLevel_critical_exponents hd hs0
  let : ENNReal.HolderTriple p a 2 := hpa
  have zproducer := nested_positiveLevel_z_recurrence hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine zproducer.elim ?_
  intro MZ hMZ
  have squared := parabolic_mixed_energy_squared s ⟨hs0, hs1⟩ hds
  refine squared.elim ?_
  intro Cs hCs
  have caccioppoli := publicWeak_unit_positiveLevel_caccioppoli_exists hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine caccioppoli.elim ?_
  intro C hC
  refine hC.2.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Ctime hCtime
  let D : ℝ := (d : ℝ) + 2
  let MY : ℝ := 4 * Cs * C * 2 ^ (3 * D + 2 * δ)
  let M0 : ℝ := max MZ (max 1 MY)
  have hMY0 : 0 ≤ MY := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCs.1.le) hC.1.le)
      (Real.rpow_nonneg (by norm_num) _)
  have hM0 : 1 ≤ M0 := (le_max_left 1 MY).trans (le_max_right MZ (max 1 MY))
  refine ⟨M0, hM0, ?_⟩
  intro rho sigma hhalf hrs hsigma g M
  have hg : 0 < g := sub_pos.mpr hrs
  have hg1 : g ≤ 1 := by dsimp [g]; linarith only [hhalf, hsigma]
  have hD0 : 0 ≤ D := by dsimp [D]; positivity
  have hgapOne : 1 ≤ g ^ (-D) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (neg_nonpos.mpr hD0)
  have hM : 1 ≤ M := by
    calc
      1 ≤ M0 := hM0
      _ = M0 * 1 := (mul_one _).symm
      _ ≤ M0 * g ^ (-D) := mul_le_mul_of_nonneg_left hgapOne (zero_le_one.trans hM0)
  have hMZle : MZ * g ^ (-D) ≤ M :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hg.le _)
  have hMYle : MY * g ^ (-D) ≤ M :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (Real.rpow_nonneg hg.le _)
  have zgeometry := hMZ.2 rho sigma hhalf hrs hsigma
  refine ⟨hM, ?_⟩
  intro Ω hΩ K hK u f hu hzero N hN hfheight htailheight radius level I B mass indicatorNorm Y Z
  have zdata := zgeometry.2 Ω hΩ K hK u f hu hzero N hN hfheight htailheight
  have hfinite : ∀ n, mass n < ∞ ∧ indicatorNorm n < ∞ := zdata.1
  have hY0 (n : ℕ) : 0 ≤ Y n := ENNReal.toReal_nonneg
  have hZ0 (n : ℕ) : 0 ≤ Z n := ENNReal.toReal_nonneg
  refine ⟨hfinite, ?_, ?_⟩
  · intro n
    let mid : ℝ := (radius n + radius (n + 1)) / 2
    have geom := unit_nested_iteration_geometry rho sigma N hhalf hrs hsigma hN
    rcases geom.2.2.2.1 n with ⟨hrnext, hrmid, hmidrho, hrho1, _h34, _hrgap, hgapExact,
      hNlevel, hlevelNext, hlevelUpperNext, hdeltaExact⟩
    have ht := geom.2.2.2.2.1 s hs0 n
    have hIunit : I n ⊆ Ioo (-1) 0 := ht.2.2.2.1.trans ht.2.2.2.2
    have hInext : I (n + 1) ⊆ I n := ht.2.1.trans ht.2.2.1
    have hBnext : B (n + 1) ⊆ B n := Metric.ball_subset_ball (hrmid.le.trans hmidrho.le)
    have huMeas := hu.2.2.2.1
    let um : SpaceTime d → ℝ := huMeas.mk u
    have hum : Measurable um := huMeas.measurable_mk
    have huEq : u =ᵐ[volume.restrict (I n ×ˢ B n)] um :=
      ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono hIunit (subset_univ (B n))) huMeas.ae_eq_mk
    have cutoff := hCtime.2 mid (radius n) (hhalf.trans (hrnext.le.trans hrmid.le))
      hmidrho (hrho1.le.trans (hsigma.trans (by norm_num)))
    obtain ⟨eta, zeta, heta, _hetarange, hetaone, _hetacompact, _hetasupport, _hetaLip,
      hzeta, _hzetarange, _hzetazero, hzetaone, _hzetaderiv, hactual⟩ := cutoff
    have hheight : N ≤ level (n + 1) := hNlevel.trans hlevelNext.le
    have hk : 0 < level (n + 1) := hN.trans_le hheight
    have htailLevel : ∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal (level (n + 1)) := by
      filter_upwards [htailheight] with t ht
      exact ht.trans (ENNReal.ofReal_le_ofReal hheight)
    have energy := hactual Ω hΩ K hK u f hu hzero (level (n + 1)) hk
      (hfheight.trans (ENNReal.ofReal_le_ofReal hheight)) htailLevel
    let w : SpaceTime d → ℝ := fun z =>
      zeta z.1 * (eta z.2 * levelPositivePart (level (n + 1)) (u z))
    let massHigh : ℝ≥0∞ := ∫⁻ z in I n ×ˢ B n,
      ENNReal.ofReal (levelPositivePart (level (n + 1)) (u z) ^ 2)
    let Hhigh : ℝ≥0∞ := mixedLpNorm Q P (I n) (B n)
      (fun z => if level (n + 1) < u z then (1 : ℝ) else 0)
    change mixedLpNorm ∞ 2 (I n) univ w < ∞ ∧
      (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
      (mixedLpNorm ∞ 2 (I n) univ w) ^ 2 +
        (∫⁻ t in I n, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
      ENNReal.ofReal (C * (radius n - mid) ^ (-D)) *
        (massHigh + ENNReal.ofReal (level (n + 1) ^ 2) * Hhigh ^ (2 * (1 + κ))) at energy
    have huw : AEStronglyMeasurable w (volume.restrict (I n ×ˢ univ)) := by
      have huI := huMeas.mono_measure (Measure.restrict_mono
        (Set.prod_mono hIunit Subset.rfl) le_rfl)
      exact (hzeta.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
        ((heta.continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul
          ((levelPositivePart_lipschitz (level (n + 1))).continuous.comp_aestronglyMeasurable huI))
    have crit := hCs.2 p p hp2 hp2 hcritical (I n) w huw energy.1 energy.2.1
    have hκ : 0 < κ :=
      (strict_mixed_iteration_holder_exponents (d : ℝ) s hs0 hds q r qprime rprime hgap).1
    have hinner (z : SpaceTime d) (hz : z ∈ I (n + 1) ×ˢ B (n + 1)) :
        w z = levelPositivePart (level (n + 1)) (u z) := by
      have hx := Metric.ball_subset_closedBall ((Metric.ball_subset_ball hrmid.le) hz.2)
      have htinner := ht.2.1 hz.1
      simp only [w, hetaone _ hx, hzetaone _ htinner.1.le, one_mul]
    have hwzero (z : SpaceTime d) (hz : u z ≤ level (n + 1)) : w z = 0 := by
      simp only [w, levelPositivePart, max_eq_right (sub_nonpos.mpr hz), mul_zero]
    have hcoeff0 : 0 ≤ Cs * (C * (radius n - mid) ^ (-D)) :=
      mul_nonneg hCs.1.le (mul_nonneg hC.1.le (Real.rpow_nonneg (sub_pos.mpr hmidrho).le _))
    have hBudget : mixedLpNorm p p (I n) univ w ^ 2 ≤
        ENNReal.ofReal (Cs * (C * (radius n - mid) ^ (-D))) *
          (massHigh + ENNReal.ofReal (level (n + 1) ^ 2) * Hhigh ^ (2 * (1 + κ))) := by
      have hc := crit.2.trans (mul_le_mul_right energy.2.2 _)
      simpa only [← mul_assoc, ← ENNReal.ofReal_mul hCs.1.le] using hc
    have hnormalized : Y (n + 1) ≤
        (4 * Cs * C * (radius n - mid) ^ (-D)) *
          (((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹ * Y n) ^ δ) *
          (Y n + Z n ^ (1 + κ)) := by
      simpa only [mul_assoc] using positiveLevel_y_cutoff_step hκ.le hδ.le hN hk.le
        hlevelUpperNext.le hcoeff0 hlevelNext hdeltaExact measure_Ioo_lt_top
        Metric.isBounded_ball.measure_lt_top measurableSet_Ioo Metric.isOpen_ball.measurableSet
        hInext hBnext ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top (le_trans (by norm_num) hp2)
        ha1 hdeltaEq hum huEq huw crit.1 hwzero hinner (hfinite n).1 (hfinite n).2 hBudget
    have hZpow0 : 0 ≤ Z n ^ (1 + κ) := Real.rpow_nonneg (hZ0 n) _
    have hsplit : Y n ^ δ * (Y n + Z n ^ (1 + κ)) =
        Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ := by
      rw [Real.rpow_add_of_nonneg (hY0 n) zero_le_one hδ.le, Real.rpow_one]
      ring
    have hnormalized' : Y (n + 1) ≤ (MY * g ^ (-D)) * ((2 : ℝ) ^ (D + 2 * δ)) ^ n *
        (Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ) := by
      calc
        Y (n + 1) ≤ _ := hnormalized
        _ = (4 * Cs * C *
            ((radius n - mid) ^ (-D) * (((((1 / 2 : ℝ) ^ (n + 1)) ^ 2)⁻¹) ^ δ))) *
            (Y n ^ δ * (Y n + Z n ^ (1 + κ))) := by
          rw [Real.mul_rpow (inv_nonneg.mpr (sq_nonneg _)) (hY0 n)]
          ring
        _ = _ := by
          rw [hgapExact, nested_coupled_dyadic_growth g D δ hg n, hsplit]
          dsimp [MY]
          ring
    have hbase : (2 : ℝ) ^ (D + 2 * δ) ≤ (2 : ℝ) ^ ((d : ℝ) + 4) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [D]
      linarith only [hδ1]
    have hbasePow := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hbase n
    have hsumPow : 0 ≤ Y n ^ (1 + δ) + Z n ^ (1 + κ) * Y n ^ δ :=
      add_nonneg (Real.rpow_nonneg (hY0 n) _)
        (mul_nonneg hZpow0 (Real.rpow_nonneg (hY0 n) _))
    exact hnormalized'.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hbasePow (mul_nonneg hMY0 (Real.rpow_nonneg hg.le _))).trans
        (mul_le_mul_of_nonneg_right hMYle (by positivity))) hsumPow)
  · intro n
    have hsum : 0 ≤ Y n + Z n ^ (1 + κ) :=
      add_nonneg (hY0 n) (Real.rpow_nonneg (hZ0 n) _)
    exact (zdata.2 n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hMZle (by positivity)) hsum)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
