/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelHomogeneousCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Original signed normalized solution: quantitative fixed-cutoff base energy.
The proof uses the original weak class and extended energies before real conversion. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The small-s time containment uses exponent monotonicity on a base below one. -/
private theorem base_repair_inner_subset {s : ℝ} (hs1 : s < 1) :
    Ioo (-(1 : ℝ) / 4) 0 ⊆ Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 := by
  have hp : (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * s) := by
    have h := Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1)
      (by linarith only [hs1] : 2 * s ≤ (2 : ℝ))
    convert h using 1; norm_num
  exact Ioo_subset_Ioo (by linarith only [hp]) le_rfl

private theorem base_repair_norm_sq_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ)
    (hg : MemLp g 2 μ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂μ, |g x| ≤ M) :
    (eLpNorm g 2 μ) ^ 2 ≤ ENNReal.ofReal (μ.real univ * M ^ 2) := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    simpa [Real.sqrt_eq_rpow] using
      hg.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
        (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hi : Integrable (fun x => g x ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  have hb' : (∫ x, g x ^ 2 ∂μ) ≤ μ.real univ * M ^ 2 := by
    have hh := integral_mono_ae hi (integrable_const (M ^ 2))
      (hb.mono fun x hx => by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (g x)) hM).2 hx)
    simpa only [sq_abs, integral_const, smul_eq_mul] using hh
  rw [hnorm, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simpa only [Real.norm_eq_abs, sq_abs] using ENNReal.ofReal_le_ofReal hb'
  · exact integral_nonneg fun x => sq_nonneg ‖g x‖

private theorem base_repair_energy_measurable {d : ℕ} (s : ℝ)
    (D U : Set (Space d)) (v : SpaceTime d → ℝ) (hv : Measurable v) :
    Measurable (fun t : ℝ => fractionalEnergy s D U (fun x => v (t, x))) := by
  unfold fractionalEnergy
  have hm : Measurable (fun z : ℝ × Space d × Space d =>
      ENNReal.ofReal ((v (z.1, z.2.1) - v (z.1, z.2.2)) ^ 2 /
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by fun_prop
  exact hm.lintegral_prod_right

-- Generic analytic cutoff step. Its inputs are supplied below by the original
-- weak class and Lipschitz composition, never by a public PDE response premise.
private theorem base_repair_cutoff_factory
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (Ccut : ℝ) (hCcut : 0 < Ccut)
    (hbound : ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R) (v : Space d → ℝ),
      MemLocalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) v →
      (fractionalEnergy s univ univ
        (fun x => ballCutoff x₀ R hR x * v x)).toReal ≤
      2 * (fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) v).toReal +
        Ccut * R ^ (-2 * s) * (∫ x in ball x₀ (2 * R), v x ^ 2))
    (J : Set ℝ) (v : SpaceTime d → ℝ) (hv : Measurable v)
    (hvL2 : MemLp v 2 (volume.restrict
      (J ×ˢ ball (0 : Space d) (1 / 2))))
    (hvE : (∫⁻ t in J, fractionalEnergy s
      (ball (0 : Space d) (1 / 2)) (ball 0 (1 / 2)) (fun x => v (t, x))) < ∞)
    (hvlocal : ∀ᵐ t ∂volume.restrict (J),
      MemLocalEnergy s (ball (0 : Space d) (1 / 2)) (ball 0 (1 / 2))
        (fun x => v (t, x))) :
    let f : SpaceTime d → ℝ := fun z =>
      ballCutoff 0 (1 / 4) (by norm_num) z.2 * v z
    MemLp f 2 (volume.restrict (J ×ˢ univ)) ∧
      (∀ᵐ t ∂volume.restrict (J), MemHs s (fun x => f (t, x))) ∧
      (∫⁻ t in J,
        fractionalEnergy s univ univ (fun x => f (t, x))) < ∞ ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => f (t, x))).toReal) (volume.restrict J) ∧
      (∫⁻ t in J, fractionalEnergy s univ univ (fun x => f (t, x))) ≤
        ENNReal.ofReal 2 * (∫⁻ t in J, fractionalEnergy s
          (ball (0 : Space d) (1 / 2)) (ball 0 (1 / 2)) (fun x => v (t, x))) +
        ENNReal.ofReal (Ccut * (1 / 4 : ℝ) ^ (-2 * s)) *
          (∫⁻ t in J, ∫⁻ x in ball (0 : Space d) (1 / 2),
            ENNReal.ofReal (v (t, x) ^ 2)) := by
  intro f
  let I : Set ℝ := J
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
  let A : ℝ := Ccut * (1 / 4 : ℝ) ^ (-2 * s)
  have hA : 0 ≤ A := mul_nonneg hCcut.le (Real.rpow_nonneg (by norm_num) _)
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
      (Filter.Eventually.of_forall fun x => sq_nonneg (v (t, x)))
    have he := ENNReal.ofReal_le_ofReal hb'
    rw [ENNReal.ofReal_add
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ENNReal.toReal_nonneg)
        (mul_nonneg hA (integral_nonneg fun x => sq_nonneg (v (t, x)))),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal hft.2.ne,
      ENNReal.ofReal_toReal ht.2.2.ne, hm] at he
    exact he
  have hEm := base_repair_energy_measurable s N N v hv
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
  refine ⟨hfL2, hfHs, htotal,
    integrable_toReal_of_lintegral_ne_top
      (base_repair_energy_measurable s univ univ f hf).aemeasurable htotal.ne, ?_⟩
  calc
    _ ≤ ∫⁻ t in I, (ENNReal.ofReal 2 * fractionalEnergy s N N
        (fun x => v (t, x)) + ENNReal.ofReal A *
          (∫⁻ x in N, ENNReal.ofReal (v (t, x) ^ 2))) := lintegral_mono_ae hpoint
    _ = _ := by
      have hfirst : Measurable (fun t => ENNReal.ofReal 2 *
          fractionalEnergy s N N (fun x => v (t, x))) := measurable_const.mul hEm
      rw [lintegral_add_left hfirst,
        lintegral_const_mul _ hEm, lintegral_const_mul _ hMm]

private theorem base_repair_tail_budget {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s)
    (u U : SpaceTime d → ℝ) (hU : Measurable U) :
    let I := Ioo (-1 : ℝ) 0
    let c := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
    let k := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
    let T := c + k + 1
    let S := (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal
    let H := (1 + S) ^ 2
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ t ∂volume.restrict I, (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x))) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
    tailTimeNorm ∞ I s 1 (0 : Space d) u < ∞ →
    MemLp (fun t => (tail s (1 / 2) 0 u t).toReal) 2 (volume.restrict I) ∧
    (eLpNorm (fun t => (tail s (1 / 2) 0 u t).toReal) 2 (volume.restrict I)) ^ 2 ≤
      ENNReal.ofReal (T ^ 2 * H) := by
  intro I c k T S H huM hsec hlocal htail
  have hc : 0 ≤ c := (tail_radial_coefficient_pos hd hs0).le
  have hk : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have hT : 0 < T := by dsimp [T]; positivity
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using (measure_Ioo_lt_top : (volume : Measure ℝ)
      (Ioo (-1 : ℝ) 0) < ∞)⟩
  have hbuffer := ordinaryTailTimeNorm_top_buffered_center_bound hd hs0
    (by norm_num : (0 : ℝ) < 2) (0 : Space d) 0
    (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    I 1 (by norm_num) u huM hlocal (by simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using htail)
  have hhalfFinite : tailTimeNorm ∞ I s (1 / 2) 0 u < ∞ := hbuffer.1
  have hhalfReal : (tailTimeNorm ∞ I s (1 / 2) 0 u).toReal ≤ c + k * S := by
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, mul_one] using hbuffer.2
  obtain ⟨_, hhalfAE⟩ := ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
    I s (1 / 2) 0 u huM hhalfFinite
  have hTailMeas : AEMeasurable (fun t => tail s (1 / 2) 0 u t)
      (volume.restrict I) := by
    have hEq : (fun t => tail s (1 / 2) 0 U t) =ᵐ[volume.restrict I]
        (fun t => tail s (1 / 2) 0 u t) := by
      filter_upwards [hsec] with t ht
      exact tail_congr_ae s (1 / 2) 0 t ht.symm
    exact ((aemeasurable_tail_time s (1 / 2) 0 hU.aemeasurable).mono_measure
      Measure.restrict_le_self).congr hEq
  have hTailBound : ∀ᵐ t ∂volume.restrict I,
      |(tail s (1 / 2) 0 u t).toReal| ≤ T * (1 + S) := by
    filter_upwards [hhalfAE] with t ht
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
    rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg] at hh
    calc
      _ ≤ c + k * S := hh.trans hhalfReal
      _ ≤ T * (1 + S) := by
        dsimp [T]
        nlinarith only [hc, hk.le, hS, mul_nonneg hc hS]
  have hTailLp : MemLp (fun t => (tail s (1 / 2) 0 u t).toReal) 2
      (volume.restrict I) :=
    MemLp.of_bound hTailMeas.ennreal_toReal.aestronglyMeasurable
      (T * (1 + S)) (by simpa only [Real.norm_eq_abs] using hTailBound)
  have hTailNorm : (eLpNorm (fun t => (tail s (1 / 2) 0 u t).toReal) 2
      (volume.restrict I)) ^ 2 ≤ ENNReal.ofReal (T ^ 2 * H) := by
    have hh := base_repair_norm_sq_bound (volume.restrict I) _ hTailLp
      (T * (1 + S)) (by positivity) hTailBound
    have hμ : (volume.restrict I).real univ = (1 : ℝ) := by
      norm_num [I, Measure.real, Real.volume_Ioo]
    simpa only [hμ, one_mul, mul_pow, H] using hh
  exact ⟨hTailLp, hTailNorm⟩

private theorem base_repair_signed_regional_budget {d : ℕ} {s D H : ℝ}
    (u U : SpaceTime d → ℝ) (hU : Measurable U) (J : Set ℝ) :
    let Ih := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
    let N := ball (0 : Space d) (1 / 2)
    J ⊆ Ih →
    (∀ᵐ t ∂volume.restrict J, (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x))) →
    (∫⁻ t in Ih, fractionalEnergy s N N (fun x => levelPositivePart 0 (u (t, x)))) ≤
      ENNReal.ofReal (D * H) →
    (∫⁻ t in Ih, fractionalEnergy s N N (fun x => levelPositivePart 0 (-u (t, x)))) ≤
      ENNReal.ofReal (D * H) →
    (∫⁻ t in J, fractionalEnergy s N N (fun x => U (t, x))) ≤ ENNReal.ofReal (4 * D * H) := by
  intro Ih N hJIh hsecJ hpos hneg
  let P : SpaceTime d → ℝ := fun z => levelPositivePart 0 (U z)
  let M : SpaceTime d → ℝ := fun z => levelPositivePart 0 (-U z)
  have hP : Measurable P := (levelPositivePart_lipschitz 0).continuous.measurable.comp hU
  have hM : Measurable M :=
    (levelPositivePart_lipschitz 0).continuous.measurable.comp hU.neg
  have hposJ : (∫⁻ t in J, fractionalEnergy s N N (fun x => P (t, x))) ≤
      ENNReal.ofReal (D * H) := by
    have heq : (∫⁻ t in J, fractionalEnergy s N N (fun x => P (t, x))) =
        ∫⁻ t in J, fractionalEnergy s N N
          (fun x => levelPositivePart 0 (u (t, x))) := by
      apply lintegral_congr_ae
      filter_upwards [hsecJ] with t ht
      exact fractionalEnergy_congr_ae s N N
        (ht.symm.mono fun x hx => congrArg (levelPositivePart 0) hx)
    rw [heq]
    exact (lintegral_mono_set hJIh).trans hpos
  have hnegJ : (∫⁻ t in J, fractionalEnergy s N N (fun x => M (t, x))) ≤
      ENNReal.ofReal (D * H) := by
    have heq : (∫⁻ t in J, fractionalEnergy s N N (fun x => M (t, x))) =
        ∫⁻ t in J, fractionalEnergy s N N
          (fun x => levelPositivePart 0 (-u (t, x))) := by
      apply lintegral_congr_ae
      filter_upwards [hsecJ] with t ht
      exact fractionalEnergy_congr_ae s N N
        (ht.symm.mono fun x hx => congrArg (fun a => levelPositivePart 0 (-a)) hx)
    rw [heq]
    exact (lintegral_mono_set hJIh).trans hneg
  have hsplit (a : ℝ) : a = levelPositivePart 0 a + (-levelPositivePart 0 (-a)) := by
    unfold levelPositivePart
    simp only [sub_zero]
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), neg_zero, add_zero]
    · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), neg_neg, zero_add]
  have hpoint (t : ℝ) : fractionalEnergy s N N (fun x => U (t, x)) ≤
      2 * fractionalEnergy s N N (fun x => P (t, x)) +
        2 * fractionalEnergy s N N (fun x => M (t, x)) := by
    have huSplit : (fun x => U (t, x)) =
        (fun x => P (t, x) + (-1 : ℝ) * M (t, x)) := by
      funext x
      simpa only [neg_one_mul] using hsplit (U (t, x))
    rw [huSplit]
    have hh := fractionalEnergy_add_le s N N
      (v := fun x => P (t, x)) (w := fun x => (-1 : ℝ) * M (t, x))
      (hP.comp (measurable_const.prodMk measurable_id))
    simpa only [fractionalEnergy_smul, neg_one_sq, ENNReal.ofReal_one, one_mul] using hh
  have hRegional : (∫⁻ t in J, fractionalEnergy s N N (fun x => U (t, x))) ≤
      ENNReal.ofReal (4 * D * H) := by
    calc
      _ ≤ ∫⁻ t in J, (2 * fractionalEnergy s N N (fun x => P (t, x)) +
          2 * fractionalEnergy s N N (fun x => M (t, x))) := lintegral_mono hpoint
      _ = 2 * (∫⁻ t in J, fractionalEnergy s N N (fun x => P (t, x))) +
          2 * (∫⁻ t in J, fractionalEnergy s N N (fun x => M (t, x))) := by
        rw [lintegral_add_left ((base_repair_energy_measurable s N N P hP).const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * ENNReal.ofReal (D * H) + 2 * ENNReal.ofReal (D * H) :=
        add_le_add (mul_le_mul_of_nonneg_left hposJ (by norm_num : (0 : ℝ≥0∞) ≤ 2))
          (mul_le_mul_of_nonneg_left hnegJ (by norm_num : (0 : ℝ≥0∞) ≤ 2))
      _ = (4 : ℝ≥0∞) * ENNReal.ofReal (D * H) := by
        rw [← add_mul]
        norm_num
      _ = ENNReal.ofReal (4 * D * H) := by
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (4 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
        congr 1
        ring
  exact hRegional

private theorem base_repair_quant_cutoff_bound {d : ℕ} {s A D H : ℝ}
    {J : Set ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hH : 1 ≤ H)
    (U g : SpaceTime d → ℝ) (hU : Measurable U) :
    let I := Ioo (-1 : ℝ) 0
    let Q := I ×ˢ ball (0 : Space d) 1
    let V := (volume : Measure (SpaceTime d)).real Q
    let Cdata := 8 * D + A * V + 1
    let N := ball (0 : Space d) (1 / 2)
    J ⊆ I → (volume : Measure (SpaceTime d)) Q < ∞ →
    (∀ᵐ z ∂volume.restrict Q, |U z| ≤ 1) →
    (∫⁻ t in J, fractionalEnergy s N N (fun x => U (t, x))) ≤
      ENNReal.ofReal (4 * D * H) →
    (∫⁻ t in J, fractionalEnergy s univ univ (fun x => g (t, x))) ≤
      ENNReal.ofReal 2 * (∫⁻ t in J, fractionalEnergy s N N (fun x => U (t, x))) +
        ENNReal.ofReal A * (∫⁻ t in J, ∫⁻ x in N, ENNReal.ofReal (U (t, x) ^ 2)) →
    (∫⁻ t in J, fractionalEnergy s univ univ (fun x => g (t, x))) ≤
      ENNReal.ofReal (Cdata * H) := by
  intro I Q V Cdata N hJI hQfinite hUboundQ hRegional hgBound
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hMass : (∫⁻ t in J, ∫⁻ x in N, ENNReal.ofReal (U (t, x) ^ 2)) ≤
      ENNReal.ofReal (V * H) := by
    have hJNB : J ×ˢ N ⊆ Q := prod_mono hJI (ball_subset_ball (by norm_num))
    calc
      _ = ∫⁻ z : SpaceTime d in J ×ˢ N, ENNReal.ofReal (U z ^ 2) := by
        rw [spacetime_restrict_eq_prod,
          lintegral_prod _ ((hU.pow_const 2).ennreal_ofReal.aemeasurable)]
      _ ≤ ∫⁻ z : SpaceTime d in Q, ENNReal.ofReal (U z ^ 2) :=
        lintegral_mono_set hJNB
      _ ≤ ∫⁻ z : SpaceTime d in Q, (1 : ℝ≥0∞) := by
        apply lintegral_mono_ae
        filter_upwards [hUboundQ] with z hz
        have hh : U z ^ 2 ≤ (1 : ℝ) := by
          have hh' := (sq_le_sq₀ (abs_nonneg (U z)) (by norm_num : (0 : ℝ) ≤ 1)).2 hz
          simpa only [sq_abs, one_pow] using hh'
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hh
      _ = ENNReal.ofReal V := by
        simp only [lintegral_const, Measure.restrict_apply_univ, one_mul]
        exact (ENNReal.ofReal_toReal hQfinite.ne).symm
      _ ≤ ENNReal.ofReal (V * H) :=
        ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hV hH)
  have hgQuant : (∫⁻ t in J, fractionalEnergy s univ univ (fun x => g (t, x))) ≤
      ENNReal.ofReal (Cdata * H) := by
    calc
      _ ≤ ENNReal.ofReal 2 * (∫⁻ t in J, fractionalEnergy s N N (fun x => U (t, x))) +
          ENNReal.ofReal A * (∫⁻ t in J, ∫⁻ x in N, ENNReal.ofReal (U (t, x) ^ 2)) := hgBound
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (4 * D * H) +
          ENNReal.ofReal A * ENNReal.ofReal (V * H) :=
        add_le_add (mul_le_mul_of_nonneg_left hRegional bot_le) (mul_le_mul_of_nonneg_left hMass
          bot_le)
      _ = ENNReal.ofReal ((8 * D + A * V) * H) := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal (Cdata * H) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by dsimp [Cdata]; linarith only []) hH0)
  exact hgQuant

private theorem base_repair_transfer_cutoff {d : ℕ} {s bound : ℝ} {J : Set ℝ}
    (hbound : 0 ≤ bound) (f g : SpaceTime d → ℝ) (hgMeas : Measurable g)
    (hfgJoint : f =ᵐ[volume.restrict (J ×ˢ univ)] g)
    (hgLp : MemLp g 2 (volume.restrict (J ×ˢ univ)))
    (hgHs : ∀ᵐ t ∂volume.restrict J, MemHs s (fun x => g (t, x)))
    (hgFinite : (∫⁻ t in J, fractionalEnergy s univ univ (fun x => g (t, x))) < ∞)
    (hgQuant : (∫⁻ t in J, fractionalEnergy s univ univ (fun x => g (t, x))) ≤
      ENNReal.ofReal bound) :
    MemLp f 2 (volume.restrict (J ×ˢ univ)) ∧
    (∀ᵐ t ∂volume.restrict J, MemHs s (fun x => f (t, x))) ∧
    (∫⁻ t in J, fractionalEnergy s univ univ (fun x => f (t, x))) < ∞ ∧
    (∫⁻ t in J, fractionalEnergy s univ univ (fun x => f (t, x))) ≤ ENNReal.ofReal bound ∧
    Integrable (fun t => (fractionalEnergy s univ univ (fun x => f (t, x))).toReal)
      (volume.restrict J) ∧
    (∫ t in J, (fractionalEnergy s univ univ (fun x => f (t, x))).toReal) ≤ bound := by
  have hfg : ∀ᵐ t ∂volume.restrict J,
      (fun x => f (t, x)) =ᵐ[volume] (fun x => g (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict (D := univ) hfgJoint
  have hEnergyEq : (fun t => fractionalEnergy s univ univ (fun x => f (t, x)))
      =ᵐ[volume.restrict J]
      (fun t => fractionalEnergy s univ univ (fun x => g (t, x))) := by
    filter_upwards [hfg] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht
  have hfFinite : (∫⁻ t in J, fractionalEnergy s univ univ (fun x => f (t, x))) < ∞ := by
    rw [lintegral_congr_ae hEnergyEq]
    exact hgFinite
  have hfBound : (∫⁻ t in J, fractionalEnergy s univ univ (fun x => f (t, x))) ≤
      ENNReal.ofReal (bound) := by
    rw [lintegral_congr_ae hEnergyEq]
    exact hgQuant
  have hfHs : ∀ᵐ t ∂volume.restrict J, MemHs s (fun x => f (t, x)) := by
    filter_upwards [hgHs, hfg] with t ht heq
    refine ⟨ht.1.ae_eq heq.symm, ?_⟩
    rw [fractionalEnergy_congr_ae s univ univ heq]
    exact ht.2
  -- All extended finiteness statements have now been established for ORIGINAL f.
  have hfMeas : AEMeasurable (fun t => fractionalEnergy s univ univ
      (fun x => f (t, x))) (volume.restrict J) :=
    (base_repair_energy_measurable s univ univ g hgMeas).aemeasurable.congr hEnergyEq.symm
  have hfInt : Integrable (fun t => (fractionalEnergy s univ univ
      (fun x => f (t, x))).toReal) (volume.restrict J) :=
    integrable_toReal_of_lintegral_ne_top hfMeas hfFinite.ne
  refine ⟨hgLp.ae_eq hfgJoint.symm, hfHs, hfFinite, hfBound, hfInt, ?_⟩
  rw [integral_toReal hfMeas (hfHs.mono fun t ht => ht.2)]
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfBound
  rwa [ENNReal.toReal_ofReal hbound] at hh

/-- The original signed homogeneous solution produces a quantitative global
energy for the fixed cutoff. The data constant is chosen before kernel and solution. -/
theorem publicWeak_normalized_base_cutoff_energy
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cdata : ℝ, 0 < Cdata ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
      let J : Set ℝ := Ioo (-(1 : ℝ) / 4) 0
      let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
      let f : SpaceTime d → ℝ := fun z => eta z.2 * u z
      let Soriginal : ℝ := (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
      MemLp f 2 (volume.restrict (J ×ˢ univ)) ∧
      (∀ᵐ t ∂volume.restrict J, MemHs s (fun x => f (t, x))) ∧
      (∫⁻ t in J, fractionalEnergy s univ univ (fun x => f (t, x))) < ∞ ∧
      (∫⁻ t in J, fractionalEnergy s univ univ (fun x => f (t, x))) ≤
        ENNReal.ofReal (Cdata * (1 + Soriginal) ^ 2) ∧
      Integrable (fun t => (fractionalEnergy s univ univ
        (fun x => f (t, x))).toReal) (volume.restrict J) ∧
      (∫ t in J, (fractionalEnergy s univ univ (fun x => f (t, x))).toReal) ≤
        Cdata * (1 + Soriginal) ^ 2 := by
  obtain ⟨Cc, hCc, hcacc⟩ :=
    publicWeak_zero_ballCutoff_positiveLevel_caccioppoli_sq_finiteTail
      hd hs0 hs1 lambda Lambda hlambda hLambda
  obtain ⟨Ccut, hCcut, hcut⟩ := ballCutoff_regional_energy_bound hd hs0 hs1
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let B : Set (Space d) := ball 0 1
  let N : Set (Space d) := ball 0 (1 / 2)
  let Q : Set (SpaceTime d) := I ×ˢ B
  let V : ℝ := (volume : Measure (SpaceTime d)).real Q
  let c : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  let k : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let T : ℝ := c + k + 1
  let A : ℝ := Ccut * (1 / 4 : ℝ) ^ (-2 * s)
  let D : ℝ := Cc * (V + T ^ 2)
  let Cdata : ℝ := 8 * D + A * V + 1
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hc : 0 ≤ c := (tail_radial_coefficient_pos hd hs0).le
  have hk : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have hT : 0 < T := by dsimp [T]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hCdata : 0 < Cdata := by dsimp [Cdata]; positivity
  refine ⟨Cdata, hCdata, ?_⟩
  intro K hK u hu hlocal htail J eta f Soriginal
  have hJI : J ⊆ I := Ioo_subset_Ioo (by norm_num) le_rfl
  let Ih : Set ℝ := Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0
  have hJIh : J ⊆ Ih := base_repair_inner_subset hs1
  let S : ℝ := Soriginal
  let H : ℝ := (1 + S) ^ 2
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hH : 1 ≤ H := by dsimp [H]; nlinarith only [hS, sq_nonneg S]
  have hH0 : 0 ≤ H := le_trans (by norm_num) hH
  have huM := hu.2.2.2.1
  let U : SpaceTime d → ℝ := huM.mk u
  have hU : Measurable U := huM.measurable_mk
  have huU : u =ᵐ[volume.restrict (I ×ˢ univ)] U := huM.ae_eq_mk
  have hsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict (D := univ) huU
  have hQfinite : (volume : Measure (SpaceTime d)) Q < ∞ :=
    ((isBounded_Ioo (-1 : ℝ) 0).prod
      (isBounded_ball (x := (0 : Space d)) (r := (1 : ℝ)))).measure_lt_top
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict Q) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hQfinite⟩
  have hQB2 : Q ⊆ I ×ˢ ball (0 : Space d) 2 :=
    prod_mono_right (ball_subset_ball (by norm_num))
  have hboundQ : ∀ᵐ z ∂volume.restrict Q, |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset hQB2 hlocal
  have hUboundQ : ∀ᵐ z ∂volume.restrict Q, |U z| ≤ 1 := by
    filter_upwards [hboundQ, ae_restrict_of_ae_restrict_of_subset
      (prod_mono_right (subset_univ B)) huU] with z hz heq
    rwa [← heq]
  obtain ⟨hTailLp, hTailNorm⟩ := base_repair_tail_budget hd hs0 u U hU huM hsec hlocal htail
  have huB : IsWeakSolution s K I B u 0 :=
    IsWeakSolution.restrict_space s K I (ball 0 2) B u 0 hu
      isOpen_ball (ball_subset_ball (by norm_num))
  have hNeg : IsWeakSolution s K I B (fun z => -u z) 0 := by
    simpa only [Pi.zero_apply, neg_zero, Pi.zero_def] using publicWeak_neg s K I B u 0 huB
  have hlevel (v : SpaceTime d → ℝ) (hv : IsWeakSolution s K I B v 0)
      (hb : ∀ᵐ z ∂volume.restrict Q, |v z| ≤ 1)
      (ht : ∀ t, tail s (1 / 2) 0 v t = tail s (1 / 2) 0 u t) :
      (∫⁻ t in Ih, fractionalEnergy s N N
        (fun x => levelPositivePart 0 (v (t, x)))) ≤ ENNReal.ofReal (D * H) := by
    let vp : SpaceTime d → ℝ := fun z => levelPositivePart 0 (v z)
    have hvm : AEStronglyMeasurable v (volume.restrict Q) :=
      hv.2.2.2.1.mono_measure (Measure.restrict_mono_set _
        (prod_mono_right (subset_univ B)))
    have hvpm : AEStronglyMeasurable vp (volume.restrict Q) :=
      (levelPositivePart_lipschitz 0).continuous.comp_aestronglyMeasurable hvm
    have hvpb : ∀ᵐ z ∂volume.restrict Q, |vp z| ≤ 1 := by
      filter_upwards [hb] with z hz
      change |max (v z - 0) 0| ≤ 1
      rw [sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans hz) (by norm_num)
    have hvpLp : MemLp vp 2 (volume.restrict Q) :=
      MemLp.of_bound hvpm 1 (by simpa only [Real.norm_eq_abs] using hvpb)
    have hm : (eLpNorm vp 2 (volume.restrict Q)) ^ 2 ≤ ENNReal.ofReal (V * H) := by
      have hh := base_repair_norm_sq_bound (volume.restrict Q) vp hvpLp 1
        (by norm_num) hvpb
      have hh' : (eLpNorm vp 2 (volume.restrict Q)) ^ 2 ≤ ENNReal.ofReal V := by
        simpa only [measureReal_restrict_apply_univ, one_pow, mul_one] using hh
      exact hh'.trans (ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hV hH))
    have hzero : v =ᵐ[volume.restrict (I ×ˢ (B \ univ))] 0 := by
      simp only [sdiff_univ, prod_empty, Measure.restrict_empty, Filter.EventuallyEq,
        ae_zero, Filter.eventually_bot]
    have htv : MemLp (fun t => (tail s (1 / 2) 0 v t).toReal) 2
        (volume.restrict I) := by simpa only [ht] using hTailLp
    have he := hcacc 0 (0 : Space d) 1 (by norm_num) univ isOpen_univ
      K hK v (by simpa only [Real.one_rpow, zero_sub, univ_inter] using hv)
      (by simpa only [Real.one_rpow, zero_sub] using hzero)
      (by simpa only [Real.one_rpow, zero_sub] using htv) 0 le_rfl
    have he' : (∫⁻ t in Ih, fractionalEnergy s N N (fun x => vp (t, x))) ≤
        ENNReal.ofReal Cc * ((eLpNorm vp 2 (volume.restrict Q)) ^ 2 +
          (eLpNorm (fun t => (tail s (1 / 2) 0 u t).toReal) 2
            (volume.restrict I)) ^ 2) := by
      have hh := (le_add_left le_rfl).trans he
      simpa only [Real.one_rpow, zero_sub, ENNReal.ofReal_one,
        one_mul, ht, vp, Ih, I, Q, B, N] using hh
    calc
      _ ≤ ENNReal.ofReal Cc * ((eLpNorm vp 2 (volume.restrict Q)) ^ 2 +
          (eLpNorm (fun t => (tail s (1 / 2) 0 u t).toReal) 2
            (volume.restrict I)) ^ 2) := he'
      _ ≤ ENNReal.ofReal Cc * (ENNReal.ofReal (V * H) +
          ENNReal.ofReal (T ^ 2 * H)) := mul_le_mul_of_nonneg_left (add_le_add hm hTailNorm) bot_le
      _ = ENNReal.ofReal (D * H) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hV hH0) (mul_nonneg (sq_nonneg _) hH0),
          ← ENNReal.ofReal_mul hCc.le]
        congr 1
        dsimp [D]
        ring
  have hpos := hlevel u huB hboundQ (fun _ => rfl)
  have hneg := hlevel (fun z => -u z) hNeg
    (by simpa only [abs_neg] using hboundQ) (by intro t; unfold tail; simp only [abs_neg])
  have hsecJ := ae_restrict_of_ae_restrict_of_subset hJI hsec
  have hRegional := base_repair_signed_regional_budget u U hU J hJIh hsecJ hpos hneg
  have hzeroN : u =ᵐ[volume.restrict (I ×ˢ (N \ ball 0 2))] 0 := by
    have hN2 : N ⊆ ball (0 : Space d) 2 := ball_subset_ball (by norm_num)
    rw [sdiff_eq_empty.mpr hN2, prod_empty, Measure.restrict_empty]
    simp only [Filter.EventuallyEq, ae_zero, Filter.eventually_bot]
  obtain ⟨huN, _, huLocal⟩ := publicWeak_localZero_regionalData
    hd hs0 (-1) 0 K (ball 0 2) N u 0 hu measurableSet_ball hzeroN
  have hJN : J ×ˢ N ⊆ I ×ˢ N := prod_mono_left hJI
  have huUJ : u =ᵐ[volume.restrict (J ×ˢ N)] U :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono hJI (subset_univ N)) huU
  have hUN : MemLp U 2 (volume.restrict (J ×ˢ N)) :=
    (huN.mono_measure (Measure.restrict_mono_set volume hJN)).ae_eq huUJ
  have hULocal : ∀ᵐ t ∂volume.restrict J,
      MemLocalEnergy s N N (fun x => U (t, x)) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hJI huLocal, hsecJ] with t ht heq
    refine ⟨(hU.comp (measurable_const.prodMk measurable_id)).aemeasurable.restrict,
      ht.2.1.ae_eq (ae_restrict_of_ae heq), ?_⟩
    rw [← fractionalEnergy_congr_ae s N N heq]
    exact ht.2.2
  have hRegionalFinite : (∫⁻ t in J, fractionalEnergy s N N
      (fun x => U (t, x))) < ∞ := hRegional.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨hgLp, hgHs, hgFinite, _hgInt, hgBound⟩ :=
    base_repair_cutoff_factory hd hs0 hs1 Ccut hCcut hcut J U hU hUN
      hRegionalFinite hULocal
  let g : SpaceTime d → ℝ := fun z => eta z.2 * U z
  have hgQuant := base_repair_quant_cutoff_bound hA hD hH U g hU hJI
    hQfinite hUboundQ hRegional hgBound
  have hfgJoint : f =ᵐ[volume.restrict (J ×ˢ univ)] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (prod_mono_left hJI) huU] with z hz
    exact congrArg (fun a => eta z.2 * a) hz
  have hgMeas : Measurable g :=
    (((ballCutoff_contDiff (0 : Space d) (1 / 4) (by norm_num)).continuous.measurable.comp
        measurable_snd).mul hU)
  exact base_repair_transfer_cutoff (mul_nonneg hCdata.le hH0) f g hgMeas
    hfgJoint hgLp hgHs hgFinite hgQuant

end MathLeanDirichletHeatKernelBounds.Internal.Interior
end
