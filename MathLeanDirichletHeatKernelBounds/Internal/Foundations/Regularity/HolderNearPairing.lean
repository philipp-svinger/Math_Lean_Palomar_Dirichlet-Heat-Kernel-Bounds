/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderCutoffPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrability of the near-field pairing with the squared spatial cutoff. See the gluing step
in `Byun2023-main.tex`, lines 1491–1656. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

/-- The actual global range of the cutoff makes squaring cost at most two. -/
theorem ballCutoff_sq_increment_le (x₀ : Space d) (r : ℝ) (hr : 0 < r)
    (x y : Space d) :
    |(ballCutoff x₀ r hr x) ^ 2 - (ballCutoff x₀ r hr y) ^ 2| ≤
      2 * |ballCutoff x₀ r hr x - ballCutoff x₀ r hr y| := by
  have hx := ballCutoff_mem_Icc x₀ r hr x
  have hy := ballCutoff_mem_Icc x₀ r hr y
  have hsum : ballCutoff x₀ r hr x + ballCutoff x₀ r hr y ≤ 2 := by
    linarith only [hx.2, hy.2]
  rw [show (ballCutoff x₀ r hr x) ^ 2 - (ballCutoff x₀ r hr y) ^ 2 =
    (ballCutoff x₀ r hr x - ballCutoff x₀ r hr y) *
      (ballCutoff x₀ r hr x + ballCutoff x₀ r hr y) by ring,
    abs_mul, abs_of_nonneg (add_nonneg hx.1 hy.1)]
  calc
    _ ≤ |ballCutoff x₀ r hr x - ballCutoff x₀ r hr y| * 2 :=
      mul_le_mul_of_nonneg_left hsum (abs_nonneg _)
    _ = _ := by ring

theorem energyIntegrand_ballCutoff_sq_abs_le (K : Kernel d) (t : ℝ)
    (f : Space d → ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r)
    (z : Space d × Space d) :
    |energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2) z| ≤
      2 * |energyIntegrand K t f (ballCutoff x₀ r hr) z| := by
  simp only [energyIntegrand, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ballCutoff_sq_increment_le x₀ r hr z.1 z.2)
      (abs_nonneg (f z.1 - f z.2)))
    (show 0 ≤ (K t z.1 z.2).toReal from ENNReal.toReal_nonneg)
  nlinarith only [h]

/-- A radial majorant is genuinely integrable on the near pair domain. The
inner ball is centered at the other point, with radius twice the given radius.
The only singularity condition is `-d < a`. -/
theorem holder_near_radial_pair (hd : 0 < d) {a : ℝ} (ha : -(d : ℝ) < a)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : Space d × Space d => ‖z.1 - z.2‖ ^ a)
      (ball x₀ r ×ˢ ball x₀ r) volume ∧
    (∫ z in ball x₀ r ×ˢ ball x₀ r, ‖z.1 - z.2‖ ^ a) ≤
      (volume : Measure (Space d)).real (ball x₀ r) *
        ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          ((2 * r) ^ ((d : ℝ) + a) / ((d : ℝ) + a))) := by
  let D : Set (Space d) := ball x₀ r
  let R : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
    ((2 * r) ^ ((d : ℝ) + a) / ((d : ℝ) + a))
  let F : Space d × Space d → ℝ := fun z => ‖z.1 - z.2‖ ^ a
  have hR : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
      (div_nonneg (Real.rpow_nonneg (by linarith only [hr]) _)
        (by linarith only [ha]))
  have hsub (x : Space d) (hx : x ∈ D) : D ⊆ ball x (2 * r) := by
    intro y hy
    have ht := dist_triangle y x₀ x
    have hxx : dist x₀ x < r := by simpa only [D, mem_ball, dist_comm] using hx
    change dist y x₀ < r at hy
    change dist y x < 2 * r
    linarith only [ht, hy, hxx]
  have hInner (x : Space d) (hx : x ∈ D) :
      IntegrableOn (fun y : Space d => ‖x - y‖ ^ a) D volume := by
    have hi := (integrableOn_norm_rpow_ball hd ha x
      (show 0 < 2 * r by linarith only [hr])).mono_set (hsub x hx)
    simpa only [norm_sub_rev] using hi
  have hInnerBound (x : Space d) (hx : x ∈ D) :
      (∫ y in D, ‖x - y‖ ^ a) ≤ R := by
    have hi := integrableOn_norm_rpow_ball hd ha x
      (show 0 < 2 * r by linarith only [hr])
    calc
      _ = ∫ y in D, ‖y - x‖ ^ a := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change ‖x - y‖ ^ a = ‖y - x‖ ^ a
          rw [norm_sub_rev]
      _ ≤ ∫ y in ball x (2 * r), ‖y - x‖ ^ a :=
        setIntegral_mono_set hi
          (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)
          (Filter.Eventually.of_forall fun y hy => hsub x hx hy)
      _ = R := integral_norm_rpow_ball hd ha x (by linarith only [hr])
  have hFm : AEStronglyMeasurable F
      (((volume : Measure (Space d)).restrict D).prod (volume.restrict D)) := by
    have hm : Measurable F := by dsimp [F]; fun_prop
    exact hm.aestronglyMeasurable
  have hFi : Integrable F
      (((volume : Measure (Space d)).restrict D).prod (volume.restrict D)) := by
    apply (integrable_prod_iff hFm).2
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hInner x hx
    · have hConst : Integrable (fun _ : Space d => R) (volume.restrict D) :=
        integrableOn_const measure_ball_lt_top.ne
      apply hConst.mono' hFm.norm.integral_prod_right'
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hn : 0 ≤ ∫ y in D, ‖F (x, y)‖ := integral_nonneg fun y => norm_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hn]
      simpa only [F, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using hInnerBound x hx
  refine ⟨?_, ?_⟩
  · simpa only [IntegrableOn, space_pair_restrict_eq_prod] using hFi
  · rw [space_pair_restrict_eq_prod, integral_prod F hFi]
    calc
      _ ≤ ∫ _x in D, R := by
        apply integral_mono_ae hFi.integral_prod_left
          (integrableOn_const measure_ball_lt_top.ne)
        filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact hInnerBound x hx
      _ = _ := by
        simp only [integral_const, smul_eq_mul, measureReal_restrict_apply
          MeasurableSet.univ, Set.univ_inter, D, R]

/-- The genuine near ordinary pair integral for the squared test. Constants
precede all kernel, time, function, Hölder size, center and radius data. -/
theorem holder_ballCutoffSquared_near_pair_integrable_bound_on_ball (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (_hs : 0 < s) (_hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (_ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (f : Space d → ℝ) (H : ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r),
      AEStronglyMeasurable f volume → 0 ≤ H →
      (∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
        |f x - f y| ≤ H * ‖x - y‖ ^ alpha) →
      IntegrableOn (energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2))
        (ball x₀ r ×ˢ ball x₀ r) volume ∧
      (∫ z in ball x₀ r ×ˢ ball x₀ r,
        |energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2) z|) ≤
        C * H * r ^ ((d : ℝ) + alpha - 2 * s) := by
  obtain ⟨L, hLip⟩ := ballCutoff_lipschitz_scale (d := d)
  let b : ℝ := alpha + 1 - 2 * s
  let a : ℝ := alpha + 1 - (d : ℝ) - 2 * s
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  let A : ℝ := 2 * ((L : ℝ) + 1) * Lambda
  let C : ℝ := A * V * ((d : ℝ) * V / b) * (2 : ℝ) ^ b
  have hb : 0 < b := by
    have h := (le_max_right 0 (2 * s - 1)).trans_lt ha0
    dsimp [b]
    linarith only [h]
  have ha : -(d : ℝ) < a := by dsimp [a]; dsimp [b] at hb; linarith only [hb]
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (mul_pos (by norm_num) (by positivity)) (hlambda.trans_le hLambda)
  refine ⟨C, mul_pos (mul_pos (mul_pos hA hV)
    (div_pos (mul_pos (Nat.cast_pos.mpr hd) hV) hb))
    (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
  intro K hK t f H x₀ r hr hf hH hHolder
  let D : Set (Space d) := ball x₀ r
  let P : Space d × Space d → ℝ :=
    energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2)
  let M : ℝ := A * H / r
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hA.le hH) hr.le
  have hSqLip (x y : Space d) :
      |(ballCutoff x₀ r hr x) ^ 2 - (ballCutoff x₀ r hr y) ^ 2| ≤
        (2 * ((L : ℝ) + 1) / r) * ‖x - y‖ := by
    have hl : |ballCutoff x₀ r hr x - ballCutoff x₀ r hr y| ≤
        ((L : ℝ) / r) * ‖x - y‖ := by
      simpa only [Real.dist_eq, NNReal.coe_mul, coe_nnNorm,
        Real.norm_eq_abs, abs_inv, abs_of_pos hr, dist_eq_norm, div_eq_mul_inv,
        mul_assoc] using (hLip x₀ r hr).dist_le_mul x y
    calc
      _ ≤ 2 * |ballCutoff x₀ r hr x - ballCutoff x₀ r hr y| :=
        ballCutoff_sq_increment_le x₀ r hr x y
      _ ≤ 2 * (((L : ℝ) / r) * ‖x - y‖) := mul_le_mul_of_nonneg_left hl (by norm_num)
      _ ≤ _ := by
        have hcoef : (L : ℝ) / r ≤ ((L : ℝ) + 1) / r :=
          div_le_div_of_nonneg_right (by linarith only : (L : ℝ) ≤ (L : ℝ) + 1) hr.le
        calc
          _ = (2 * ((L : ℝ) / r)) * ‖x - y‖ := by ring
          _ ≤ (2 * (((L : ℝ) + 1) / r)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcoef (by norm_num)) (norm_nonneg _)
          _ = _ := by ring
  have hPoint : ∀ z ∈ D ×ˢ D, |P z| ≤ M * ‖z.1 - z.2‖ ^ a := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    by_cases hxy : x = y
    · subst y
      simpa only [P, energyIntegrand, sub_self, zero_mul, abs_zero] using
        mul_nonneg hM (Real.rpow_nonneg (norm_nonneg (x - x)) a)
    have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hk := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
    have hfxy := hHolder x hx y hy
    have hpn : 0 ≤ (2 * ((L : ℝ) + 1) / r) * ‖x - y‖ := by positivity
    calc
      _ = |f x - f y| *
          |(ballCutoff x₀ r hr x) ^ 2 - (ballCutoff x₀ r hr y) ^ 2| *
          (K t x y).toReal := by
        simp only [P, energyIntegrand, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      _ ≤ (H * ‖x - y‖ ^ alpha) *
          ((2 * ((L : ℝ) + 1) / r) * ‖x - y‖) *
          (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul (mul_le_mul hfxy (hSqLip x y) (abs_nonneg _) (by positivity))
          hk ENNReal.toReal_nonneg (mul_nonneg (by positivity) hpn)
      _ = M * ‖x - y‖ ^ a := by
        have he : a = (alpha + 1) - ((d : ℝ) + 2 * s) := by dsimp [a]; ring
        rw [he, Real.rpow_sub hn, Real.rpow_add hn alpha 1, Real.rpow_one]
        dsimp [M, A]
        ring
  obtain ⟨hRad, hRadBound⟩ := holder_near_radial_pair hd ha x₀ hr
  have hMajor : IntegrableOn (fun z : Space d × Space d => M * ‖z.1 - z.2‖ ^ a)
      (D ×ˢ D) volume := hRad.const_mul M
  have hPm : AEStronglyMeasurable P (volume : Measure (Space d × Space d)) := by
    rw [space_pair_volume_eq_prod]
    have hm := hf.aemeasurable
    have hc : AEMeasurable (fun x => (ballCutoff x₀ r hr x) ^ 2)
        (volume : Measure (Space d)) :=
      ((ballCutoff_contDiff x₀ r hr).continuous.pow 2).measurable.aemeasurable
    exact (((hm.comp_fst.sub hm.comp_snd).mul (hc.comp_fst.sub hc.comp_snd)).mul
      (kernel_toReal_measurable_fixedTime hK t).aemeasurable).aestronglyMeasurable
  have hPi : IntegrableOn P (D ×ˢ D) volume := by
    apply hMajor.mono' hPm.restrict
    filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with z hz
    simpa only [Real.norm_eq_abs] using hPoint z hz
  refine ⟨hPi, ?_⟩
  calc
    _ ≤ ∫ z in D ×ˢ D, M * ‖z.1 - z.2‖ ^ a := by
      apply integral_mono_ae hPi.abs hMajor
      filter_upwards [ae_restrict_mem (measurableSet_ball.prod measurableSet_ball)] with z hz
      exact hPoint z hz
    _ = M * (∫ z in D ×ˢ D, ‖z.1 - z.2‖ ^ a) := integral_const_mul _ _
    _ ≤ M * ((volume : Measure (Space d)).real D *
        ((d : ℝ) * V * ((2 * r) ^ ((d : ℝ) + a) / ((d : ℝ) + a)))) :=
      mul_le_mul_of_nonneg_left hRadBound hM
    _ = C * H * r ^ ((d : ℝ) + alpha - 2 * s) := by
      have he : (d : ℝ) + a = b := by dsimp [a, b]; ring
      rw [he, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le,
        ball_volume_real_eq_radius_pow hd x₀ hr]
      have hp : r ^ d * r ^ b / r = r ^ ((d : ℝ) + alpha - 2 * s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr]
        have hdiv := Real.rpow_sub hr ((d : ℝ) + b) 1
        rw [Real.rpow_one] at hdiv
        rw [← hdiv]
        congr 1
        dsimp [b]
        ring
      dsimp [M, C, V]
      calc
        _ = A * (volume : Measure (Space d)).real (ball 0 1) *
            ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / b) *
            (2 : ℝ) ^ b * H * (r ^ d * r ^ b / r) := by ring
        _ = _ := by rw [hp]

/-- Unit-data-ball specialization of the actual near-pair estimate. -/
theorem holder_ballCutoffSquared_near_pair_integrable_bound (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (f : Space d → ℝ) (H : ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r),
      AEStronglyMeasurable f volume → 0 ≤ H → r ≤ 1 / 8 →
      (∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
        |f x - f y| ≤ H * ‖x - y‖ ^ alpha) →
      IntegrableOn (energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2))
        (ball x₀ r ×ˢ ball x₀ r) volume ∧
      (∫ z in ball x₀ r ×ˢ ball x₀ r,
        |energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2) z|) ≤
        C * H * r ^ ((d : ℝ) + alpha - 2 * s) := by
  obtain ⟨C, hC, hNear⟩ :=
    holder_ballCutoffSquared_near_pair_integrable_bound_on_ball
      hd hs hs1 ha0 ha1 hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro K hK t f H x₀ r hr hf hH hr8 hHolder
  apply hNear hK t f H x₀ r hr hf hH
  intro x hx y hy
  have hr1 : r ≤ 1 := by linarith only [hr8]
  exact hHolder x (ball_subset_ball hr1 hx) y (ball_subset_ball hr1 hy)

/-- The existing actual cross-cutoff estimate transfers globally to its
square, with no repeated centered-tail argument. -/
theorem holder_ballCutoffSquared_exterior_pair_integrable_bound (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (f : Space d → ℝ) (H : ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r),
      AEStronglyMeasurable f volume → 0 ≤ H → r ≤ 1 / 8 →
      (∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
        |f x - f y| ≤ H * ‖x - y‖ ^ alpha) →
      tail s 1 x₀ (fun z => f z.2) 0 < ∞ →
      IntegrableOn (energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2))
        (ball x₀ r ×ˢ (ball x₀ r)ᶜ) volume ∧
      (∫ z in ball x₀ r ×ˢ (ball x₀ r)ᶜ,
        |energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2) z|) ≤
        C * (H + (tail s 1 x₀ (fun z => f z.2) 0).toReal + |f x₀|) *
          r ^ ((d : ℝ) + alpha - 2 * s) := by
  obtain ⟨C, hC, hCross⟩ :=
    holder_ballCutoff_exterior_pair_integrable_bound hd hs hs1 ha0 ha1 hlambda hLambda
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
    apply (hi.abs.const_mul 2).mono' hm.restrict
    exact Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using energyIntegrand_ballCutoff_sq_abs_le K t f x₀ r hr z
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

/-- The full actual ordinary pair integrability precedes the Fubini bridge
to the public half-iterated energy form. This is a spatial analytic theorem.
It supplies no PDE identity and makes no claim about time regularity. -/
theorem holder_ballCutoffSquared_pairing_integrable_bound (hd : 0 < d)
    {s alpha lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (ha0 : max 0 (2 * s - 1) < alpha) (ha1 : alpha < min (2 * s) 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (f : Space d → ℝ) (H : ℝ) (x₀ : Space d) (r : ℝ) (hr : 0 < r),
      AEStronglyMeasurable f volume → 0 ≤ H → r ≤ 1 / 8 →
      (∀ x ∈ ball x₀ 1, ∀ y ∈ ball x₀ 1,
        |f x - f y| ≤ H * ‖x - y‖ ^ alpha) →
      tail s 1 x₀ (fun z => f z.2) 0 < ∞ →
      Integrable (energyIntegrand K t f (fun x => (ballCutoff x₀ r hr x) ^ 2))
        (volume : Measure (Space d × Space d)) ∧
      |energyForm K t f (fun x => (ballCutoff x₀ r hr x) ^ 2)| ≤
        C * (H + (tail s 1 x₀ (fun z => f z.2) 0).toReal + |f x₀|) *
          r ^ ((d : ℝ) + alpha - 2 * s) := by
  obtain ⟨Cn, hCn, hNear⟩ :=
    holder_ballCutoffSquared_near_pair_integrable_bound hd hs hs1 ha0 ha1 hlambda hLambda
  obtain ⟨Cc, hCc, hCross⟩ :=
    holder_ballCutoffSquared_exterior_pair_integrable_bound hd hs hs1 ha0 ha1 hlambda hLambda
  refine ⟨Cn / 2 + Cc, add_pos (half_pos hCn) hCc, ?_⟩
  intro K hK t f H x₀ r hr hf hH hr8 hHolder hTail
  obtain ⟨hNi, hNb⟩ := hNear hK t f H x₀ r hr hf hH hr8 hHolder
  obtain ⟨hCi, hCb⟩ := hCross hK t f H x₀ r hr hf hH hr8 hHolder hTail
  let D : Set (Space d) := ball x₀ r
  let psi : Space d → ℝ := fun x => (ballCutoff x₀ r hr x) ^ 2
  let P : Space d × Space d → ℝ := energyIntegrand K t f psi
  let B : ℝ := H + (tail s 1 x₀ (fun z => f z.2) 0).toReal + |f x₀|
  let p : ℝ := (d : ℝ) + alpha - 2 * s
  have hHB : H ≤ B := by
    dsimp [B]
    linarith only [show 0 ≤ (tail s 1 x₀ (fun z => f z.2) 0).toReal from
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
