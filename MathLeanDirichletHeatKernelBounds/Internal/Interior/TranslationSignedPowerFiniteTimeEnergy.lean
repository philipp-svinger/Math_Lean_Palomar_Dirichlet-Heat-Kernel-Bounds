/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerBalance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! Qualitative admissibility of the actual cutoff signed power.

Byun2023-main.tex:1312--1389 motivates the
cutoff signed power, but this is only a preliminary finiteness factory.
It uses the ORIGINAL weak local-energy class and bounded difference, not
the quantitative EI estimate or time integrability of a regional pairing.
Extended time-energy finiteness is established before taking `toReal`.
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory MeasureTheory.Measure Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

-- The existing public derivative lemma requires exponent >= 2. Here the
-- exponent q=(p+1)/2 can be 3/2, so prove the genuinely needed q>1 version.
private theorem finiteTime_hasDerivAt_signedPower_ne {q x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ => |y| ^ (q - 1) * y)
      (q * |x| ^ (q - 1)) x := by
  have hshift : |x| ^ (q - 1 - 1) * |x| = |x| ^ (q - 1) := by
    simpa only [sub_add_cancel] using
      (Real.rpow_add_one (abs_ne_zero.mpr hx) (q - 1 - 1)).symm
  rcases lt_or_gt_of_ne hx with hxneg | hxpos
  · have hd := ((hasDerivAt_abs_neg hxneg).rpow_const
        (p := q - 1) (Or.inl (abs_ne_zero.mpr hx))).mul (hasDerivAt_id x)
    have he : (-1 * (q - 1) * |x| ^ (q - 1 - 1)) * x +
        |x| ^ (q - 1) * 1 = q * |x| ^ (q - 1) := by
      calc
        _ = (q - 1) * (|x| ^ (q - 1 - 1) * |x|) + |x| ^ (q - 1) := by
          rw [abs_of_neg hxneg]
          ring
        _ = _ := by rw [hshift]; ring
    simpa only [Pi.mul_def, id_eq, he] using hd
  · have hd := ((hasDerivAt_abs_pos hxpos).rpow_const
        (p := q - 1) (Or.inl (abs_ne_zero.mpr hx))).mul (hasDerivAt_id x)
    have he : (1 * (q - 1) * |x| ^ (q - 1 - 1)) * x +
        |x| ^ (q - 1) * 1 = q * |x| ^ (q - 1) := by
      calc
        _ = (q - 1) * (|x| ^ (q - 1 - 1) * |x|) + |x| ^ (q - 1) := by
          rw [abs_of_pos hxpos]
          ring
        _ = _ := by rw [hshift]; ring
    simpa only [Pi.mul_def, id_eq, he] using hd

private theorem finiteTime_hasDerivAt_signedPower {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (fun y : ℝ => |y| ^ (q - 1) * y)
      (q * |x| ^ (q - 1)) x := by
  have hc : Continuous (fun y : ℝ => |y| ^ (q - 1)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith only [hq]))
  exact hasDerivAt_of_hasDerivAt_of_ne' (x := 0)
    (fun y hy => finiteTime_hasDerivAt_signedPower_ne (q := q) hy)
    (hc.mul continuous_id).continuousAt (continuous_const.mul hc).continuousAt x

private theorem finiteTime_clippedPower_lipschitz {q : ℝ} (hq : 1 < q) :
    let c : ℝ → ℝ := fun x => (projIcc (-2 : ℝ) 2 (by norm_num) x : ℝ)
    LipschitzWith (Real.toNNReal (q * (2 : ℝ) ^ (q - 1)))
      (fun x => |c x| ^ (q - 1) * c x) := by
  intro c
  have hq0 : 0 ≤ q := le_trans zero_le_one hq.le
  have hq1 : 0 ≤ q - 1 := sub_nonneg.mpr hq.le
  have hC : 0 ≤ q * (2 : ℝ) ^ (q - 1) := by positivity
  have hbase : LipschitzOnWith (Real.toNNReal (q * (2 : ℝ) ^ (q - 1)))
      (fun x : ℝ => |x| ^ (q - 1) * x) (Icc (-2) 2) := by
    refine (convex_Icc (-2 : ℝ) 2).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun x => q * |x| ^ (q - 1)) ?_ ?_
    · intro x _
      exact (finiteTime_hasDerivAt_signedPower hq x).hasDerivWithinAt
    · intro x hx
      have hb := Real.rpow_le_rpow (abs_nonneg x) (abs_le.mpr hx) hq1
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC, coe_nnNorm,
        Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hq0 (Real.rpow_nonneg (abs_nonneg x) _))]
      exact mul_le_mul_of_nonneg_left hb hq0
  have hc : LipschitzWith 1 c := by
    simpa only [c, coe_projIcc, id_eq] using
      ((LipschitzWith.id.const_min (2 : ℝ)).const_max (-2))
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_
  calc
    _ ≤ (Real.toNNReal (q * (2 : ℝ) ^ (q - 1)) : ℝ) * dist (c x) (c y) :=
      hbase.dist_le_mul _ (projIcc (-2 : ℝ) 2 (by norm_num) x).property
        _ (projIcc (-2 : ℝ) 2 (by norm_num) y).property
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [NNReal.coe_one, one_mul] using hc.dist_le_mul x y)
      (NNReal.coe_nonneg _)

private theorem finiteTime_energy_measurable {d : ℕ} (s : ℝ)
    (D U : Set (Space d)) (v : SpaceTime d → ℝ) (hv : Measurable v) :
    Measurable (fun t : ℝ => fractionalEnergy s D U (fun x => v (t, x))) := by
  unfold fractionalEnergy
  have hm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal ((v (z.1, z.2.1) - v (z.1, z.2.2)) ^ 2 /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by fun_prop
  exact hm.lintegral_prod_right

-- Generic analytic cutoff step. Its inputs are supplied below by the original
-- weak class and Lipschitz composition, never by a public PDE response premise.
private theorem finiteTime_cutoff_factory
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (v : SpaceTime d → ℝ) (hv : Measurable v)
    (hvL2 : MemLp v 2 (volume.restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 2))))
    (hvE : (∫⁻ t in Ioo (-1 : ℝ) 0, fractionalEnergy s
      (ball (0 : Space d) (1 / 2)) (ball 0 (1 / 2)) (fun x => v (t, x))) < ∞)
    (hvlocal : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      MemLocalEnergy s (ball (0 : Space d) (1 / 2)) (ball 0 (1 / 2))
        (fun x => v (t, x))) :
    let f : SpaceTime d → ℝ := fun z =>
      ballCutoff 0 (1 / 4) (by norm_num) z.2 * v z
    MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0), MemHs s (fun x => f (t, x))) ∧
      (∫⁻ t in Ioo (-1 : ℝ) 0,
        fractionalEnergy s univ univ (fun x => f (t, x))) < ∞ ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => f (t, x))).toReal) (volume.restrict (Ioo (-1 : ℝ) 0)) := by
  intro f
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let N : Set (Space d) := ball 0 (1 / 2)
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let S : Set (SpaceTime d) := univ ×ˢ N
  have hN : MeasurableSet N := measurableSet_ball
  have hS : MeasurableSet S := MeasurableSet.univ.prod hN
  have hrestrict : μ.restrict S = volume.restrict (I ×ˢ N) := by
    rw [Measure.restrict_restrict hS]
    congr 1
    ext z
    simp only [S, mem_inter_iff, mem_prod, mem_univ, and_true, true_and]
    exact and_comm
  have hi : MemLp (S.indicator v) 2 μ := by
    apply (memLp_indicator_iff_restrict hS.nullMeasurableSet).2
    rw [hrestrict]
    exact hvL2
  have hf : Measurable f :=
    ((ballCutoff_contDiff (0 : Space d) (1 / 4) (by norm_num)).continuous.measurable.comp
      measurable_snd).mul hv
  have hzero (x : Space d) (hx : x ∉ N) :
      ballCutoff 0 (1 / 4) (by norm_num) x = 0 := by
    by_contra hn
    have hsupp : x ∈ Function.support (ballCutoff 0 (1 / 4) (by norm_num)) := hn
    rw [ballCutoff_support] at hsupp
    exact hx (ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 1 / 2) hsupp)
  have hfL2 : MemLp f 2 μ := by
    apply hi.of_le hf.aestronglyMeasurable
    filter_upwards [] with z
    by_cases hz : z ∈ S
    · have hb := ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num) z.2
      simpa only [f, Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hb.1] using mul_le_of_le_one_left (abs_nonneg (v z)) hb.2
    · have hx : z.2 ∉ N := fun hx => hz ⟨mem_univ _, hx⟩
      simp only [f, hzero z.2 hx, zero_mul, Set.indicator_of_notMem hz, norm_zero, le_refl]
  have hfHs : ∀ᵐ t ∂volume.restrict I, MemHs s (fun x => f (t, x)) := by
    filter_upwards [hvlocal] with t ht
    have ht' : MemLocalEnergy s (ball (0 : Space d) (2 * (1 / 4)))
        (ball 0 (2 * (1 / 4))) (fun x => v (t, x)) := by
      simpa only [show 2 * ((1 : ℝ) / 4) = 1 / 2 by norm_num] using ht
    exact ht'.mul_cutoff_memHs hd hs0 hs1 0 (1 / 4) (by norm_num)
  have hmass : (∫⁻ t in I, ∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) < ∞ := by
    have hh := hvL2.integrable_sq.2
    have he : (fun z : SpaceTime d => ‖v z ^ 2‖ₑ) =
        (fun z => ENNReal.ofReal (v z ^ 2)) := by
      funext z
      exact Real.eNorm_eq_ofReal (sq_nonneg _)
    change (∫⁻ z : SpaceTime d, ‖v z ^ 2‖ₑ ∂volume.restrict (I ×ˢ N)) < ∞ at hh
    rw [spacetime_restrict_eq_prod, he,
      lintegral_prod _ ((hv.pow_const 2).ennreal_ofReal.aemeasurable)] at hh
    exact hh
  obtain ⟨C, hC, hbound⟩ := ballCutoff_regional_energy_bound hd hs0 hs1
  let A : ℝ := C * (1 / 4 : ℝ) ^ (-2 * s)
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _)
  have hpoint : ∀ᵐ t ∂volume.restrict I,
      fractionalEnergy s univ univ (fun x => f (t, x)) ≤
        ENNReal.ofReal 2 * fractionalEnergy s N N (fun x => v (t, x)) +
          ENNReal.ofReal A * (∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) := by
    filter_upwards [hvlocal, hfHs] with t ht hft
    have ht' : MemLocalEnergy s (ball (0 : Space d) (2 * (1 / 4)))
        (ball 0 (2 * (1 / 4))) (fun x => v (t, x)) := by
      simpa only [show 2 * ((1 : ℝ) / 4) = 1 / 2 by norm_num] using ht
    have hb := hbound 0 (1 / 4) (by norm_num) (fun x => v (t, x)) ht'
    have hb' : (fractionalEnergy s univ univ (fun x => f (t, x))).toReal ≤
        2 * (fractionalEnergy s N N (fun x => v (t, x))).toReal +
          A * (∫ x in N, v (t, x) ^ 2) := by
      simpa only [f, N, A, show 2 * ((1 : ℝ) / 4) = 1 / 2 by norm_num,
        mul_assoc] using hb
    have hm := ofReal_integral_eq_lintegral_ofReal ht.2.1.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg (v (t, x)))
    have he := ENNReal.ofReal_le_ofReal hb'
    rw [ENNReal.ofReal_add
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ENNReal.toReal_nonneg)
        (mul_nonneg hA (integral_nonneg fun x => sq_nonneg (v (t, x)))),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hft.2.ne,
      ENNReal.ofReal_toReal ht.2.2.ne, hm] at he
    exact he
  have hEm := finiteTime_energy_measurable s N N v hv
  have hMm : Measurable (fun t : ℝ => ∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2)) :=
    ((hv.pow_const 2).ennreal_ofReal).lintegral_prod_right
  have htotal : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => f (t, x))) < ∞ := by
    apply lt_of_le_of_lt (lintegral_mono_ae hpoint)
    have hfirst : Measurable (fun t => ENNReal.ofReal 2 *
        fractionalEnergy s N N (fun x => v (t, x))) := measurable_const.mul hEm
    rw [lintegral_add_left hfirst,
      lintegral_const_mul _ hEm, lintegral_const_mul _ hMm]
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvE,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩
  -- Only now is the real energy integral introduced.
  exact ⟨hfL2, hfHs, htotal,
    integrable_toReal_of_lintegral_ne_top
      (finiteTime_energy_measurable s univ univ f hf).aemeasurable htotal.ne⟩

/-- Qualitative factory from the actual original PDE. This supplies the joint
L² and global space/time energy needed to legalize later power tests. It is
not the quantitative signed-power EI estimate or a Besov bootstrap step.
No ellipticity, regional pairing response, or supplied regularity is needed. -/
theorem publicWeak_translation_signed_power_finite_time_energy
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0)
    (htrans : ∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (h : Space d) (hh : ‖h‖ ≤ (1 : ℝ) / 8) (p : ℝ) (hp : 2 ≤ p) :
    let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
    let f : SpaceTime d → ℝ := fun z =>
      ballCutoff 0 (1 / 4) (by norm_num) z.2 * (|w z| ^ ((p - 1) / 2) * w z)
    MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0), MemHs s (fun x => f (t, x))) ∧
      (∫⁻ t in Ioo (-1 : ℝ) 0,
        fractionalEnergy s univ univ (fun x => f (t, x))) < ∞ ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => f (t, x))).toReal) (volume.restrict (Ioo (-1 : ℝ) 0)) := by
  intro w f
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let N : Set (Space d) := ball 0 (1 / 2)
  let D : Set (Space d) := ball 0 (4 / 7)
  obtain ⟨hw, _, hwbound⟩ := publicWeak_translation_difference_tail
    hd hs0 hs1 hu htrans htail hlocal h hh
  have hND : N ⊆ D := ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 4 / 7)
  have hzero : w =ᵐ[volume.restrict (I ×ˢ (N \ D))] 0 := by
    rw [Set.sdiff_eq_empty.mpr hND, Set.prod_empty, Measure.restrict_empty]
    simp only [Filter.EventuallyEq, MeasureTheory.ae_zero, Filter.eventually_bot]
  obtain ⟨hwL2, hwE, hwlocal⟩ := publicWeak_localZero_regionalData
    hd hs0 (-1) 0 K D N w 0 hw measurableSet_ball hzero
  have hwm := hw.2.2.2.1
  let W : SpaceTime d → ℝ := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict (D := univ) hwm.ae_eq_mk
  have hwWL2 : MemLp W 2 (volume.restrict (I ×ˢ N)) :=
    hwL2.ae_eq (ae_restrict_of_ae_restrict_of_subset
      (prod_mono_right (subset_univ N)) hwm.ae_eq_mk)
  let q : ℝ := (p + 1) / 2
  have hq : 1 < q := by dsimp [q]; linarith only [hp]
  let c : ℝ → ℝ := fun x => (projIcc (-2 : ℝ) 2 (by norm_num) x : ℝ)
  let F : ℝ → ℝ := fun x => |c x| ^ (q - 1) * c x
  let L : ℝ≥0 := Real.toNNReal (q * (2 : ℝ) ^ (q - 1))
  have hFL : LipschitzWith L F := finiteTime_clippedPower_lipschitz hq
  have hc0 : c 0 = 0 := congrArg (fun z : Icc (-2 : ℝ) 2 => (z : ℝ))
    (projIcc_of_mem (by norm_num) (by norm_num : (0 : ℝ) ∈ Icc (-2) 2))
  have hF0 : F 0 = 0 := by simp only [F, hc0, mul_zero]
  let v : SpaceTime d → ℝ := F ∘ W
  have hv : Measurable v := hFL.continuous.measurable.comp hW
  have hvL2 : MemLp v 2 (volume.restrict (I ×ˢ N)) := hFL.comp_memLp hF0 hwWL2
  have hvlocal : ∀ᵐ t ∂volume.restrict I,
      MemLocalEnergy s N N (fun x => v (t, x)) := by
    filter_upwards [hwlocal, hsec] with t ht heq
    have heqN : (fun x => w (t, x)) =ᵐ[volume.restrict N]
        (fun x => W (t, x)) := ae_restrict_of_ae heq
    have hWE : fractionalEnergy s N N (fun x => W (t, x)) < ∞ := by
      rw [← fractionalEnergy_congr_ae s N N heq]
      exact ht.2.2
    refine ⟨(hv.comp (measurable_const.prodMk measurable_id)).aemeasurable.restrict,
      hFL.comp_memLp hF0 (ht.2.1.ae_eq heqN), ?_⟩
    exact lt_of_le_of_lt (fractionalEnergy_comp_lipschitz s N N
      (fun x => W (t, x)) hFL) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWE)
  have hvE : (∫⁻ t in I, fractionalEnergy s N N (fun x => v (t, x))) < ∞ := by
    have he : (∫⁻ t in I, fractionalEnergy s N N (fun x => W (t, x))) =
        ∫⁻ t in I, fractionalEnergy s N N (fun x => w (t, x)) := by
      apply lintegral_congr_ae
      filter_upwards [hsec] with t ht
      exact fractionalEnergy_congr_ae s N N ht.symm
    calc
      _ ≤ ∫⁻ t in I, ENNReal.ofReal ((L : ℝ) ^ 2) *
          fractionalEnergy s N N (fun x => W (t, x)) :=
        lintegral_mono fun t => fractionalEnergy_comp_lipschitz s N N
          (fun x => W (t, x)) hFL
      _ = ENNReal.ofReal ((L : ℝ) ^ 2) *
          (∫⁻ t in I, fractionalEnergy s N N (fun x => w (t, x))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, he]
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hwE
  obtain ⟨hgL2, hgHs, hgE, hgReal⟩ :=
    finiteTime_cutoff_factory hd hs0 hs1 v hv hvL2 hvE hvlocal
  let g : SpaceTime d → ℝ := fun z => ballCutoff 0 (1 / 4) (by norm_num) z.2 * v z
  have hfg : ∀ᵐ t ∂volume.restrict I,
      (fun x => f (t, x)) =ᵐ[volume] (fun x => g (t, x)) := by
    filter_upwards [hsec, hwbound] with t ht hb
    have hbN : ∀ᵐ x ∂(volume : Measure (Space d)).restrict N, |w (t, x)| ≤ 2 :=
      ae_restrict_of_ae_restrict_of_subset
        (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
    have hbAll := (ae_restrict_iff' measurableSet_ball).1 hbN
    filter_upwards [ht, hbAll] with x hx hbx
    by_cases hη : ballCutoff 0 (1 / 4) (by norm_num) x = 0
    · simp only [f, g, hη, zero_mul]
    · have hxN : x ∈ N := by
        have hhx : x ∈ Function.support (ballCutoff 0 (1 / 4) (by norm_num)) := hη
        rw [ballCutoff_support] at hhx
        exact ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 1 / 2) hhx
      have hc : c (W (t, x)) = w (t, x) := by
        rw [← hx]
        exact congrArg (fun z : Icc (-2 : ℝ) 2 => (z : ℝ))
          (projIcc_of_mem (by norm_num) (abs_le.mp (hbx hxN)))
      dsimp [f, g, v, F, Function.comp_def]
      rw [hc, show q - 1 = (p - 1) / 2 by dsimp [q]; ring]
  have hVcont : Continuous (fun a : ℝ => |a| ^ ((p - 1) / 2) * a) :=
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith only [hp]))).mul continuous_id
  have hfm : AEStronglyMeasurable f (volume.restrict (I ×ˢ univ)) :=
    (((ballCutoff_contDiff (0 : Space d) (1 / 4) (by norm_num)).continuous.measurable.comp
      measurable_snd).aestronglyMeasurable).mul
        (hVcont.comp_aestronglyMeasurable hwm)
  have hgm : Measurable g :=
    ((ballCutoff_contDiff (0 : Space d) (1 / 4) (by norm_num)).continuous.measurable.comp
      measurable_snd).mul hv
  have hfgJoint : f =ᵐ[volume.restrict (I ×ˢ univ)] g := by
    -- Reverse Fubini is applied only to genuinely measurable representatives.
    let f' : SpaceTime d → ℝ := hfm.mk f
    have hff' : f =ᵐ[volume.restrict (I ×ˢ univ)] f' := hfm.ae_eq_mk
    have hff's : ∀ᵐ t ∂volume.restrict I,
        (fun x => f (t, x)) =ᵐ[volume] (fun x => f' (t, x)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
        ae_slices_of_ae_spacetime_restrict (D := univ) hff'
    have hfg' : f' =ᵐ[volume.restrict (I ×ˢ univ)] g := by
      rw [spacetime_restrict_eq_prod]
      apply (ae_prod_iff_ae_ae (measurableSet_eq_fun hfm.measurable_mk hgm)).2
      filter_upwards [hfg, hff's] with t ht ht'
      have hstep := ht'.symm.trans ht
      change (∀ᵐ y ∂volume.restrict univ, f' (t, y) = g (t, y))
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using hstep
    exact hff'.trans hfg'
  have hEnergyEq : (fun t => fractionalEnergy s univ univ (fun x => f (t, x)))
      =ᵐ[volume.restrict I]
        (fun t => fractionalEnergy s univ univ (fun x => g (t, x))) := by
    filter_upwards [hfg] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht
  refine ⟨hgL2.ae_eq hfgJoint.symm, ?_, ?_, ?_⟩
  · filter_upwards [hgHs, hfg] with t ht heq
    refine ⟨ht.1.ae_eq heq.symm, ?_⟩
    rw [fractionalEnergy_congr_ae s univ univ heq]
    exact ht.2
  · rw [lintegral_congr_ae hEnergyEq]
    exact hgE
  · exact hgReal.congr (hEnergyEq.symm.mono fun t ht => congrArg ENNReal.toReal ht)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
