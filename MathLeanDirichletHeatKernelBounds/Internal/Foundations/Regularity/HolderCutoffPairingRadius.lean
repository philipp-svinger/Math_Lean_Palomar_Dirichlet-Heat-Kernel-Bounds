/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderCenteredTailRadius
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderNearPairing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrability of the squared-cutoff pairing from spatial Hölder data on a fixed
positive-radius ball. Fubini then identifies the pairing with the iterated energy form. See
`Byun2023-main.tex`, lines 1491–1656. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

/-- Unnormalize the actual fixed-radius centered-tail bound. The positive
normalization factor is cancelled only after deriving the real inequality. -/
theorem integral_sub_const_le_holder_centered_radius (hd : 0 < d)
    {s alpha : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ha0 : 0 < alpha) (ha : alpha < 2 * s)
    (Ldata : ℝ) (hLdata : 0 < Ldata) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (f : Space d → ℝ) (c H r : ℝ),
      AEStronglyMeasurable f volume → 0 ≤ H → 0 < r → r ≤ min Ldata 1 →
      (∀ᵐ y ∂(volume.restrict (ball x₀ Ldata)),
        |f y - c| ≤ H * ‖y - x₀‖ ^ alpha) →
      tail s Ldata x₀ (fun z => f z.2) 0 < ∞ →
      IntegrableOn
        (fun y => |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
        (ball x₀ r)ᶜ volume ∧
      (∫ y in (ball x₀ r)ᶜ,
        |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        C * (H + (tail s Ldata x₀ (fun z => f z.2) 0).toReal + |c|) *
          r ^ (alpha - 2 * s) := by
  obtain ⟨C, hC, hbound⟩ := tail_sub_const_le_holder_centered_radius hd hs hs1 ha0 ha Ldata hLdata
  refine ⟨C, hC, ?_⟩
  intro x₀ f c H r hf hH hr hrMin hHolder hTail
  obtain ⟨hi, ht⟩ := hbound x₀ f c H r hf hH hr hrMin hHolder hTail
  let B : ℝ := H + (tail s Ldata x₀ (fun z => f z.2) 0).toReal + |c|
  have hB : 0 ≤ B := add_nonneg (add_nonneg hH ENNReal.toReal_nonneg) (abs_nonneg c)
  have hn : ∀ᵐ y ∂(volume.restrict (ball x₀ r)ᶜ),
      0 ≤ |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
    Filter.Eventually.of_forall fun y =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hI : 0 ≤ ∫ y in (ball x₀ r)ᶜ,
      |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) := integral_nonneg_of_ae hn
  have he := ofReal_integral_eq_lintegral_ofReal hi hn
  have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  have hscaled : r ^ (2 * s) *
      (∫ y in (ball x₀ r)ᶜ,
        |f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤ C * B * r ^ alpha := by
    change (ENNReal.ofReal (r ^ (2 * s)) *
      (∫⁻ y in (ball x₀ r)ᶜ,
        ENNReal.ofReal (|f y - c| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)))).toReal ≤
      (ENNReal.ofReal (C * B * r ^ alpha)).toReal at ht'
    rw [← he, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _),
      ENNReal.toReal_ofReal hI,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hB)
        (Real.rpow_nonneg hr.le _))] at ht'
    exact ht'
  refine ⟨hi, (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr (2 * s))).mp ?_⟩
  calc
    _ ≤ C * B * r ^ alpha := hscaled
    _ = r ^ (2 * s) * (C * B * r ^ (alpha - 2 * s)) := by
      have hp : r ^ (2 * s) * r ^ (alpha - 2 * s) = r ^ alpha := by
        rw [← Real.rpow_add hr]
        congr 1
        ring
      rw [← hp]
      ring

/-- Actual exterior cross interaction for arbitrary fixed positive data radius.
The geometric comparison is the existing factor-four comparison. `C` may
depend on `Ldata` and precedes all kernel and function data. -/
theorem holder_ballCutoff_exterior_pair_integrable_bound_radius (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ldata : ℝ) (hLdata : 0 < Ldata) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (f : Space d → ℝ) (H : ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r),
      AEStronglyMeasurable f volume → 0 ≤ H → r ≤ min Ldata (1 / 8) →
      (∀ x ∈ ball x₀ Ldata, ∀ y ∈ ball x₀ Ldata,
        |f x - f y| ≤ H * ‖x - y‖ ^ alpha) →
      tail s Ldata x₀ (fun z => f z.2) 0 < ∞ →
      IntegrableOn (energyIntegrand K t f (ballCutoff x₀ r hr))
        (ball x₀ r ×ˢ (ball x₀ r)ᶜ) volume ∧
      (∫ z in ball x₀ r ×ˢ (ball x₀ r)ᶜ,
        |energyIntegrand K t f (ballCutoff x₀ r hr) z|) ≤
        C * (H + (tail s Ldata x₀ (fun z => f z.2) 0).toReal + |f x₀|) *
          r ^ ((d : ℝ) + alpha - 2 * s) := by
  have ha : alpha < 2 * s := lt_of_lt_of_le ha1 (min_le_left _ _)
  have hap : 0 < alpha := lt_of_le_of_lt (le_max_left _ _) ha0
  have hL : 0 < Lambda := hlambda.trans_le hLambda
  obtain ⟨Ct, hCt, hcenter⟩ := integral_sub_const_le_holder_centered_radius hd hs hs1 hap ha Ldata
    hLdata
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  let q : ℝ := (d : ℝ) + 2 * s
  let K0 : ℝ := (d : ℝ) * V / (2 * s)
  let A : ℝ := Lambda * (4 : ℝ) ^ q
  let C : ℝ := A * V * (K0 + Ct)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hK0 : 0 < K0 := div_pos (mul_pos (Nat.cast_pos.mpr hd) hV) (by linarith only [hs])
  have hA : 0 < A := mul_pos hL (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨C, mul_pos (mul_pos hA hV) (add_pos hK0 hCt), ?_⟩
  intro K hK t f H x₀ r hr hf hH hr8 hHolder hTail
  let D : Set (Space d) := ball x₀ r
  let E : Set (Space d) := Dᶜ
  let chi : Space d → ℝ := ballCutoff x₀ r hr
  let B : ℝ := H + (tail s Ldata x₀ (fun z => f z.2) 0).toReal + |f x₀|
  let G : Space d → ℝ := fun y =>
    H * r ^ alpha * ‖y - x₀‖ ^ (-q) + |f y - f x₀| / ‖y - x₀‖ ^ q
  let P : Space d × Space d → ℝ := energyIntegrand K t f chi
  have hB : 0 ≤ B := add_nonneg (add_nonneg hH ENNReal.toReal_nonneg) (abs_nonneg _)
  have hHB : H ≤ B := by
    have hT0 : 0 ≤ (tail s Ldata x₀ (fun z => f z.2) 0).toReal := ENNReal.toReal_nonneg
    dsimp [B]
    linarith only [hT0, abs_nonneg (f x₀)]
  have hrL : r ≤ Ldata := hr8.trans (min_le_left _ _)
  have hrOne : r ≤ 1 := (hr8.trans (min_le_right _ _)).trans (by norm_num)
  have hrMin : r ≤ min Ldata 1 := le_min hrL hrOne
  have hx₀ : x₀ ∈ ball x₀ Ldata := mem_ball_self hLdata
  have hcentered : ∀ᵐ y ∂(volume.restrict (ball x₀ Ldata)),
      |f y - f x₀| ≤ H * ‖y - x₀‖ ^ alpha := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hHolder y hy x₀ hx₀
  obtain ⟨hW, hWbound⟩ := hcenter x₀ f (f x₀) H r hf hH hr hrMin hcentered hTail
  have hqEq : (0 : ℝ) - (d : ℝ) - 2 * s = -q := by dsimp [q]; ring
  obtain ⟨hRad, hRadEq⟩ := holder_centered_radial_moment hd
    (show (0 : ℝ) < 2 * s by linarith only [hs]) hr x₀
  rw [hqEq] at hRad hRadEq
  have hRadEq' : (∫ y in E, ‖y - x₀‖ ^ (-q)) = K0 * r ^ (-2 * s) := by
    rw [hRadEq]
    dsimp only [K0, V]
    simp only [zero_sub, sub_zero]
    ring_nf
  have hG : IntegrableOn G E volume := (hRad.const_mul (H * r ^ alpha)).add hW
  have hGn (y : Space d) : 0 ≤ G y :=
    add_nonneg (mul_nonneg (mul_nonneg hH (Real.rpow_nonneg hr.le _))
      (Real.rpow_nonneg (norm_nonneg _) _))
      (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hGbound : (∫ y in E, G y) ≤ (K0 + Ct) * B * r ^ (alpha - 2 * s) := by
    rw [show (∫ y in E, G y) = H * r ^ alpha *
      (∫ y in E, ‖y - x₀‖ ^ (-q)) +
      (∫ y in E, |f y - f x₀| / ‖y - x₀‖ ^ q) by
        exact (integral_add (hRad.const_mul _) hW).trans (by rw [integral_const_mul])]
    rw [hRadEq']
    have hp : r ^ alpha * r ^ (-2 * s) = r ^ (alpha - 2 * s) := by
      rw [← Real.rpow_add hr]
      congr 1
      ring
    calc
      _ ≤ H * r ^ alpha * (K0 * r ^ (-2 * s)) + Ct * B * r ^ (alpha - 2 * s) :=
        add_le_add le_rfl hWbound
      _ = (K0 * H + Ct * B) * r ^ (alpha - 2 * s) := by rw [← hp]; ring
      _ ≤ (K0 * B + Ct * B) * r ^ (alpha - 2 * s) :=
        mul_le_mul_of_nonneg_right
          (add_le_add (mul_le_mul_of_nonneg_left hHB hK0.le) le_rfl)
          (Real.rpow_nonneg hr.le _)
      _ = _ := by ring
  have hChiZero (y : Space d) (hy : y ∈ E) : chi y = 0 := by
    by_contra hne
    have hy' : y ∈ ball x₀ (3 * r / 4) := by
      rw [← ballCutoff_support x₀ r hr]
      exact hne
    exact hy (ball_subset_ball (by linarith only [hr]) hy')
  have hPoint : ∀ z ∈ D ×ˢ E, |P z| ≤ A * G z.2 := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [show P (x, y) = (f x - f y) * chi x * (K t x y).toReal by
      simp only [P, energyIntegrand, hChiZero y hy, sub_zero]]
    by_cases hchi : chi x = 0
    · simpa only [hchi, mul_zero, zero_mul, abs_zero] using mul_nonneg hA.le (hGn y)
    have hxSupp : x ∈ ball x₀ (3 * r / 4) := by
      rw [← ballCutoff_support x₀ r hr]
      exact hchi
    have hyNorm : r ≤ ‖y - x₀‖ := by
      simpa only [E, D, mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hy
    have hyPos : 0 < ‖y - x₀‖ := hr.trans_le hyNorm
    have hsep := holder_cutoff_exterior_separation hxSupp hy
    have hxyPos : 0 < ‖x - y‖ := by linarith only [hyPos, hsep]
    have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxyPos)
    have hpow : ‖y - x₀‖ ^ q ≤ (4 : ℝ) ^ q * ‖x - y‖ ^ q := by
      have hq : 0 ≤ q := by dsimp [q]; positivity
      simpa only [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg _)] using
        Real.rpow_le_rpow (norm_nonneg _) hsep hq
    have hKernel : (K t x y).toReal ≤ A / ‖y - x₀‖ ^ q := by
      calc
        _ ≤ Lambda / ‖x - y‖ ^ q := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
        _ ≤ _ := by
          apply (div_le_div_iff₀ (Real.rpow_pos_of_pos hxyPos _)
            (Real.rpow_pos_of_pos hyPos _)).2
          dsimp [A]
          nlinarith only [mul_le_mul_of_nonneg_left hpow hL.le]
    have hx1 : x ∈ ball x₀ Ldata := ball_subset_ball hrL hx
    have hxNorm : ‖x - x₀‖ ≤ r := by
      exact (show ‖x - x₀‖ < r by simpa only [D, mem_ball, dist_eq_norm] using hx).le
    have hDiff : |f x - f y| ≤ H * r ^ alpha + |f y - f x₀| := by
      calc
        _ ≤ |f x - f x₀| + |f y - f x₀| := by
          have ht := abs_add_le (f x - f x₀) (f x₀ - f y)
          rw [show (f x - f x₀) + (f x₀ - f y) = f x - f y by ring,
            abs_sub_comm (f x₀) (f y)] at ht
          exact ht
        _ ≤ H * ‖x - x₀‖ ^ alpha + |f y - f x₀| :=
          add_le_add (hHolder x hx1 x₀ hx₀) le_rfl
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hxNorm hap.le) hH) le_rfl
    have hchi1 : |chi x| ≤ 1 := by
      have hc := ballCutoff_mem_Icc x₀ r hr x
      exact (abs_of_nonneg hc.1).trans_le hc.2
    calc
      _ = |f x - f y| * |chi x| * (K t x y).toReal := by
        rw [abs_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ (H * r ^ alpha + |f y - f x₀|) * 1 * (A / ‖y - x₀‖ ^ q) :=
        mul_le_mul (mul_le_mul hDiff hchi1 (abs_nonneg _) (by positivity))
          hKernel ENNReal.toReal_nonneg (by positivity)
      _ = A * G y := by
        dsimp [G]
        rw [Real.rpow_neg (norm_nonneg _)]
        ring
  have hMajor : IntegrableOn (fun z : Space d × Space d => A * G z.2)
      (D ×ˢ E) volume := by
    rw [IntegrableOn, space_pair_restrict_eq_prod]
    have hOne : Integrable (fun _ : Space d => (1 : ℝ)) (volume.restrict D) :=
      integrableOn_const measure_ball_lt_top.ne
    simpa only [one_mul] using (hOne.mul_prod hG).const_mul A
  have hPm : AEStronglyMeasurable P (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    have hm := hf.aemeasurable
    have hc : AEMeasurable (ballCutoff x₀ r hr) (volume : Measure (Space d)) :=
      (ballCutoff_contDiff x₀ r hr).continuous.measurable.aemeasurable
    exact (((hm.comp_fst.sub hm.comp_snd).mul
      (hc.comp_fst.sub hc.comp_snd)).mul
      (kernel_toReal_measurable_fixedTime hK t).aemeasurable).aestronglyMeasurable
  have hPi : IntegrableOn P (D ×ˢ E) volume := by
    apply Integrable.mono hMajor hPm.restrict
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball.compl)] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA.le (hGn z.2))] using
      hPoint z hz
  refine ⟨hPi, ?_⟩
  have hIntegral : (∫ z in D ×ˢ E, |P z|) ≤
      A * (volume : Measure (Space d)).real D * (∫ y in E, G y) := by
    calc
      _ ≤ ∫ z in D ×ˢ E, A * G z.2 := by
        apply integral_mono_ae hPi.abs hMajor
        filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball.compl)] with z
          hz
        exact hPoint z hz
      _ = _ := by
        rw [space_pair_restrict_eq_prod, integral_const_mul]
        have hh := integral_prod_mul (μ := (volume : Measure (Space d)).restrict D)
          (ν := (volume : Measure (Space d)).restrict E) (fun _ => (1 : ℝ)) G
        simp only [one_mul, integral_const, smul_eq_mul, mul_one,
          measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter] at hh
        rw [hh]
        ring
  calc
    _ ≤ A * (volume : Measure (Space d)).real D * (∫ y in E, G y) := hIntegral
    _ ≤ A * (volume : Measure (Space d)).real D *
        ((K0 + Ct) * B * r ^ (alpha - 2 * s)) :=
      mul_le_mul_of_nonneg_left hGbound (mul_nonneg hA.le ENNReal.toReal_nonneg)
    _ = C * B * r ^ ((d : ℝ) + alpha - 2 * s) := by
      rw [ball_volume_real_eq_radius_pow hd x₀ hr]
      have hp : r ^ d * r ^ (alpha - 2 * s) =
          r ^ ((d : ℝ) + alpha - 2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr]
        congr 1
        ring
      dsimp [C, V]
      calc
        _ = A * (volume : Measure (Space d)).real (ball 0 1) *
            (K0 + Ct) * B * (r ^ d * r ^ (alpha - 2 * s)) := by ring
        _ = _ := by rw [hp]

/-- Transfer the actual cross estimate to the squared cutoff using its
global range in `[0,1]`. Ordinary integrability is part of the conclusion. -/
theorem holder_ballCutoffSquared_exterior_pair_integrable_bound_radius (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ldata : ℝ) (hLdata : 0 < Ldata) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (f : Space d → ℝ) (H : ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r),
      AEStronglyMeasurable f volume → 0 ≤ H → r ≤ min Ldata (1 / 8) →
      (∀ x ∈ ball x₀ Ldata, ∀ y ∈ ball x₀ Ldata,
        |f x - f y| ≤ H * ‖x - y‖ ^ alpha) →
      tail s Ldata x₀ (fun z => f z.2) 0 < ∞ →
      IntegrableOn (energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2))
        (ball x₀ r ×ˢ (ball x₀ r)ᶜ) volume ∧
      (∫ z in ball x₀ r ×ˢ (ball x₀ r)ᶜ,
        |energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2) z|) ≤
        C * (H + (tail s Ldata x₀ (fun z => f z.2) 0).toReal + |f x₀|) *
          r ^ ((d : ℝ) + alpha - 2 * s) := by
  obtain ⟨C, hC, hCross⟩ :=
    holder_ballCutoff_exterior_pair_integrable_bound_radius
      hd hs hs1 ha0 ha1 hlambda hLambda Ldata hLdata
  refine ⟨2 * C, mul_pos (by norm_num) hC, ?_⟩
  intro K hK t f H x₀ r hr hf hH hr8 hHolder hTail
  obtain ⟨hi, hb⟩ := hCross hK t f H x₀ r hr hf hH hr8 hHolder hTail
  let P : Space d × Space d → ℝ :=
    energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2)
  have hm : AEStronglyMeasurable P (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    have hf' := hf.aemeasurable
    have hc : AEMeasurable (fun x => (ballCutoff x₀ r hr x) ^ 2)
        (volume : Measure (Space d)) :=
      ((ballCutoff_contDiff x₀ r hr).continuous.pow 2).measurable.aemeasurable
    exact (((hf'.comp_fst.sub hf'.comp_snd).mul (hc.comp_fst.sub hc.comp_snd)).mul
      (kernel_toReal_measurable_fixedTime hK t).aemeasurable).aestronglyMeasurable
  have hpi : IntegrableOn P (ball x₀ r ×ˢ (ball x₀ r)ᶜ) volume := by
    apply Integrable.mono (hi.abs.const_mul 2) hm.restrict
    exact Filter.Eventually.of_forall fun z => by
      have hnon : 0 ≤ 2 * |energyIntegrand K t f (ballCutoff x₀ r hr) z| :=
        mul_nonneg (by norm_num) (abs_nonneg _)
      simpa only [Real.norm_eq_abs, abs_of_nonneg hnon] using
        energyIntegrand_ballCutoff_sq_abs_le K t f x₀ r hr z
  refine ⟨hpi, ?_⟩
  calc
    _ ≤ ∫ z in ball x₀ r ×ˢ (ball x₀ r)ᶜ,
        2 * |energyIntegrand K t f (ballCutoff x₀ r hr) z| := by
      apply integral_mono_ae hpi.abs (hi.abs.const_mul 2)
      exact Filter.Eventually.of_forall fun z =>
        energyIntegrand_ballCutoff_sq_abs_le K t f x₀ r hr z
    _ = 2 * (∫ z in ball x₀ r ×ˢ (ball x₀ r)ᶜ,
        |energyIntegrand K t f (ballCutoff x₀ r hr) z|) := integral_const_mul _ _
    _ ≤ _ := by nlinarith only [hb]

/-- Full ordinary pair integrability and the public energy-form estimate
from actual spatial Hölder and finite extended tail data at `Ldata`.
The near estimate consumes Hölder data only on the actual small ball.
The constant is chosen before kernel, time, function, size, center and radius. -/
theorem holder_ballCutoffSquared_pairing_integrable_bound_radius (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ldata : ℝ) (hLdata : 0 < Ldata) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (f : Space d → ℝ) (H : ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r),
      AEStronglyMeasurable f volume → 0 ≤ H → r ≤ min Ldata (1 / 8) →
      (∀ x ∈ ball x₀ Ldata, ∀ y ∈ ball x₀ Ldata,
        |f x - f y| ≤ H * ‖x - y‖ ^ alpha) →
      tail s Ldata x₀ (fun z => f z.2) 0 < ∞ →
      Integrable (energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2))
        (volume : Measure (Space d × Space d)) ∧
      |energyForm K t f (fun x => (ballCutoff x₀ r hr x) ^ 2)| ≤
        C * (H + (tail s Ldata x₀ (fun z => f z.2) 0).toReal + |f x₀|) *
          r ^ ((d : ℝ) + alpha - 2 * s) := by
  obtain ⟨Cn, hCn, hNear⟩ :=
    holder_ballCutoffSquared_near_pair_integrable_bound_on_ball
      hd hs hs1 ha0 ha1 hlambda hLambda
  obtain ⟨Cc, hCc, hCross⟩ :=
    holder_ballCutoffSquared_exterior_pair_integrable_bound_radius
      hd hs hs1 ha0 ha1 hlambda hLambda Ldata hLdata
  refine ⟨Cn / 2 + Cc, add_pos (half_pos hCn) hCc, ?_⟩
  intro K hK t f H x₀ r hr hf hH hr8 hHolder hTail
  have hrL : r ≤ Ldata := hr8.trans (min_le_left _ _)
  have hHolderNear : ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      |f x - f y| ≤ H * ‖x - y‖ ^ alpha := by
    intro x hx y hy
    exact hHolder x (ball_subset_ball hrL hx) y (ball_subset_ball hrL hy)
  obtain ⟨hNi, hNb⟩ := hNear hK t f H x₀ r hr hf hH hHolderNear
  obtain ⟨hCi, hCb⟩ := hCross hK t f H x₀ r hr hf hH hr8 hHolder hTail
  let D : Set (Space d) := ball x₀ r
  let psi : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  let P : Space d × Space d → ℝ := energyIntegrand K t f psi
  let B : ℝ := H + (tail s Ldata x₀ (fun z => f z.2) 0).toReal + |f x₀|
  let p : ℝ := (d : ℝ) + alpha - 2 * s
  have hHB : H ≤ B := by
    dsimp [B]
    linarith only [show 0 ≤ (tail s Ldata x₀ (fun z => f z.2) 0).toReal from
      ENNReal.toReal_nonneg, abs_nonneg (f x₀)]
  have hFlip : P ∘ Prod.swap = P := by
    funext z
    simp only [P, Function.comp_apply, Prod.swap, energyIntegrand]
    rw [kernel_toReal_symm hK t z.2 z.1]
    ring
  have hCiProd : Integrable P
      (((volume : Measure (Space d)).restrict D).prod (volume.restrict Dᶜ)) := by
    simpa only [IntegrableOn, space_pair_restrict_eq_prod] using hCi
  have hOi : IntegrableOn P (Dᶜ ×ˢ D) volume := by
    rw [IntegrableOn, space_pair_restrict_eq_prod]
    simpa only [hFlip] using hCiProd.swap
  have hPsiZero (x : Space d) (hx : x ∈ Dᶜ) : psi x = 0 := by
    have hc : ballCutoff x₀ r hr x = 0 := by
      by_contra hn
      have hxs : x ∈ ball x₀ (3 * r / 4) := by
        rw [← ballCutoff_support x₀ r hr]
        exact hn
      exact hx (ball_subset_ball (by linarith only [hr]) hxs)
    simp only [psi, hc, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
  have hZi : IntegrableOn P (Dᶜ ×ˢ Dᶜ) volume := by
    apply (integrable_zero (Space d × Space d) ℝ ((volume : Measure (Space d × Space d)).restrict
      (Dᶜ ×ˢ Dᶜ)) : Integrable (0 : Space d × Space d → ℝ) _).congr
    filter_upwards [ae_restrict_mem (measurableSet_ball.compl.prod
      measurableSet_ball.compl)] with z hz
    simp only [P, energyIntegrand, hPsiZero z.1 hz.1, hPsiZero z.2 hz.2,
      sub_self, mul_zero, zero_mul, Pi.zero_apply]
  have hCover : ((D ×ˢ D) ∪ (D ×ˢ Dᶜ)) ∪
      ((Dᶜ ×ˢ D) ∪ (Dᶜ ×ˢ Dᶜ)) = univ := by
    ext z
    by_cases hx : z.1 ∈ D <;> by_cases hy : z.2 ∈ D <;>
      simp only [Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
        Set.mem_univ, hx, hy, and_true, and_false,
        or_true, or_false, not_true_eq_false, not_false_eq_true]
  have hFull : Integrable P (volume : Measure (Space d × Space d)) := by
    have hi := (hNi.union hCi).union (hOi.union hZi)
    rw [hCover] at hi
    exact integrableOn_univ.mp hi
  refine ⟨hFull, ?_⟩
  have hDecomp := localEnergy_full_integral_decomposition hK t D D
    measurableSet_ball (Subset.refl D) f psi
    (by
      filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
      exact hPsiZero x hx) hFull
  have hForm : energyForm K t f psi = (1 / 2 : ℝ) *
      (∫ z : Space d × Space d, P z) := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated P hFull]
    rfl
  have hNabs : |∫ z in D ×ˢ D, P z| ≤ Cn * H * r ^ p :=
    (abs_integral_le_integral_abs).trans hNb
  have hCabs : |∫ z in D ×ˢ Dᶜ, P z| ≤ Cc * B * r ^ p :=
    (abs_integral_le_integral_abs).trans hCb
  have hNbudget : Cn * H * r ^ p ≤ Cn * B * r ^ p :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHB hCn.le)
      (Real.rpow_nonneg hr.le _)
  change |energyForm K t f psi| ≤ _
  rw [hForm, hDecomp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (|∫ z in D ×ˢ D, P z| +
        |2 * (∫ z in D ×ˢ Dᶜ, P z)|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ = (1 / 2 : ℝ) * (|∫ z in D ×ˢ D, P z| +
        2 * |∫ z in D ×ˢ Dᶜ, P z|) := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ (1 / 2 : ℝ) * (Cn * B * r ^ p + 2 * (Cc * B * r ^ p)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (hNabs.trans hNbudget)
          (mul_le_mul_of_nonneg_left hCabs (by norm_num))) (by norm_num)
    _ = _ := by dsimp [B, p]; ring

end MathLeanDirichletHeatKernelBounds.Internal
