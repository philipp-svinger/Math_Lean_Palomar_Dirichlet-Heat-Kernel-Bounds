/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedPowerSpatialEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Signed spatial cutoff energy with the positive exterior-tail term retained. See
`Kassmann2024-v2-main.tex`, lines 797–896. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem measurable_rpow_of_positive {d : ℕ} {f : Space d → ℝ}
    (hf : Measurable f) (hpos : ∀ x, 0 < f x) (p : ℝ) :
    Measurable (fun x => f x ^ p) := by
  have hEq : (fun x => f x ^ p) = fun x => Real.exp (p * Real.log (f x)) := by
    funext x
    simpa only [mul_comm] using Real.rpow_def_of_pos (hpos x) p
  rw [hEq]
  exact Real.measurable_exp.comp (measurable_const.mul (Real.measurable_log.comp hf))

/-- Finiteness is established in ENNReal before taking any real values. -/
private theorem retained_tail_weight
    {d : ℕ} {s R : ℝ} (hR : 0 < R) (x₀ : Space d)
    (v : Space d → ℝ) (hv : Measurable v) (hv0 : ∀ x, 0 ≤ v x)
    (htail : tail s R x₀ (fun z => v z.2) 0 < ⊤) :
    IntegrableOn (fun y => v y / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
        (Metric.ball x₀ R)ᶜ volume ∧
      (tail s R x₀ (fun z => v z.2) 0).toReal = R ^ (2 * s) *
        (∫ y in (Metric.ball x₀ R)ᶜ,
          v y / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
  let f : Space d → ℝ := fun y => v y / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hf0 (y) : 0 ≤ f y := div_nonneg (hv0 y) (Real.rpow_nonneg (norm_nonneg _) _)
  have hpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hfac : ENNReal.ofReal (R ^ (2 * s)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpow
  have hdef : tail s R x₀ (fun z => v z.2) 0 =
      ENNReal.ofReal (R ^ (2 * s)) *
        ∫⁻ y in (Metric.ball x₀ R)ᶜ, ENNReal.ofReal (f y) := by
    unfold tail
    congr 1
    apply lintegral_congr_ae
    exact ae_of_all _ (fun y => by dsimp [f]; rw [abs_of_nonneg (hv0 y)])
  have hfin : (∫⁻ y in (Metric.ball x₀ R)ᶜ, ENNReal.ofReal (f y)) ≠ ⊤ := by
    intro htop
    rw [hdef, htop, ENNReal.mul_top hfac] at htail
    exact (lt_irrefl _ htail)
  have hint : IntegrableOn f (Metric.ball x₀ R)ᶜ volume :=
    (lintegral_ofReal_ne_top_iff_integrable
      hf.aestronglyMeasurable.restrict (ae_of_all _ hf0)).mp hfin
  refine ⟨hint, ?_⟩
  rw [hdef, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf0),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow.le,
    ENNReal.toReal_ofReal (integral_nonneg hf0)]

/-- Upper comparison uses only a separated support/exterior pair. -/
private theorem retained_kernel_upper {d : ℕ} {s lambda Lambda R : ℝ}
    (hs : 0 < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (x₀ : Space d) (hR : 0 < R) (x y : Space d)
    (hx : x ∈ Metric.ball x₀ (3 * R / 4)) (hy : y ∉ Metric.ball x₀ R) :
    (K t x y).toReal ≤
      Lambda * (4 : ℝ) ^ ((d : ℝ) + 2 * s) / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) := by
  let k : ℝ := (d : ℝ) + 2 * s
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hx' : ‖x - x₀‖ < 3 * R / 4 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hy' : R ≤ ‖y - x₀‖ := by simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hy
  have htri : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    calc
      _ = ‖(y - x) + (x - x₀)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev y x]
  have hgap : ‖y - x₀‖ / 4 ≤ ‖x - y‖ := by linarith only [hx', hy', htri]
  have hypos : 0 < ‖y - x₀‖ := hR.trans_le hy'
  have hxyp : 0 < ‖x - y‖ := lt_of_lt_of_le (by positivity) hgap
  have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxyp)
  have hp := Real.rpow_le_rpow (by positivity : 0 ≤ ‖y - x₀‖ / 4) hgap hk
  rw [Real.div_rpow (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 4) k] at hp
  have hp4 : 0 < (4 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) _
  have hpcenter : 0 < ‖y - x₀‖ ^ k := Real.rpow_pos_of_pos hypos _
  have hppair : 0 < ‖x - y‖ ^ k := Real.rpow_pos_of_pos hxyp _
  have hscale : ‖y - x₀‖ ^ k ≤ ‖x - y‖ ^ k * 4 ^ k :=
    (div_le_iff₀ hp4).mp hp
  have hquot : Lambda / ‖x - y‖ ^ k ≤ Lambda * 4 ^ k / ‖y - x₀‖ ^ k := by
    apply (div_le_div_iff₀ hppair hpcenter).2
    have h := mul_le_mul_of_nonneg_left hscale (hlambda.le.trans hLambda)
    nlinarith only [h]
  exact (kernel_toReal_bounds hK hlambda hLambda t hxy).2.trans hquot

/-- Lower comparison on the core/exterior rectangle, away from the diagonal. -/
private theorem retained_kernel_lower {d : ℕ} {s lambda Lambda R : ℝ}
    (hs : 0 < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (x₀ : Space d) (hR : 0 < R) (x y : Space d)
    (hx : x ∈ Metric.ball x₀ (R / 2)) (hy : y ∉ Metric.ball x₀ R) :
    (lambda / (2 : ℝ) ^ ((d : ℝ) + 2 * s)) / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) ≤
      (K t x y).toReal := by
  let k : ℝ := (d : ℝ) + 2 * s
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hx' : ‖x - x₀‖ < R / 2 := by simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hy' : R ≤ ‖y - x₀‖ := by simpa only [Metric.mem_ball, dist_eq_norm, not_lt] using hy
  have hxB : x ∈ Metric.ball x₀ R := by
    simpa only [Metric.mem_ball, dist_eq_norm] using (show ‖x - x₀‖ < R by linarith)
  have hxy : x ≠ y := by intro h; exact hy (h ▸ hxB)
  have htri : ‖x - y‖ ≤ ‖x - x₀‖ + ‖y - x₀‖ := by
    calc
      _ = ‖(x - x₀) + (x₀ - y)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀ - y‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev x₀ y]
  have hdist : ‖x - y‖ ≤ 2 * ‖y - x₀‖ := by linarith only [htri, hx', hy', hR]
  have hp := Real.rpow_le_rpow (norm_nonneg _) hdist hk
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)] at hp
  have hppair : 0 < ‖x - y‖ ^ k := Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hpcenter : 0 < ‖y - x₀‖ ^ k := Real.rpow_pos_of_pos (hR.trans_le hy') _
  have hp2 : 0 < (2 : ℝ) ^ k := Real.rpow_pos_of_pos (by norm_num) _
  have hquot : (lambda / (2 : ℝ) ^ k) / ‖y - x₀‖ ^ k ≤ lambda / ‖x - y‖ ^ k := by
    apply (div_le_div_iff₀ hpcenter hppair).2
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp2).2
    have h := mul_le_mul_of_nonneg_left hp hlambda.le
    nlinarith only [h]
  exact hquot.trans (kernel_toReal_bounds hK hlambda hLambda t hxy).1

private theorem retained_tail_split_form
    {d : ℕ} {s lambda Lambda : ℝ} {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (B : Set (Space d)) (eta v : Space d → ℝ) (eps : ℝ)
    (hZeroB : ∀ x ∉ B, eta x = 0)
    (hpair : Integrable (energyIntegrand K t v
      (fun x => -(eta x) ^ 2 * (v x + eps) ^ (-1 / 2 : ℝ))) volume)
    (hP : Integrable (fun z : Space d × Space d =>
      (eta z.1) ^ 2 * (v z.1 + eps) ^ (-1 / 2 : ℝ) *
        Bᶜ.indicator v z.2 * (K t z.1 z.2).toReal) volume) :
    let vB := B.indicator v
    let testB := fun x => -(eta x) ^ 2 * (vB x + eps) ^ (-1 / 2 : ℝ)
    let test := fun x => -(eta x) ^ 2 * (v x + eps) ^ (-1 / 2 : ℝ)
    Integrable (energyIntegrand K t vB testB) volume ∧
      energyForm K t v test = energyForm K t vB testB +
        ∫ z : Space d × Space d, (eta z.1) ^ 2 * (v z.1 + eps) ^ (-1 / 2 : ℝ) *
          Bᶜ.indicator v z.2 * (K t z.1 z.2).toReal := by
  let vB := B.indicator v
  let w := Bᶜ.indicator v
  let invU : Space d → ℝ := fun x => (v x + eps) ^ (-1 / 2 : ℝ)
  let a : Space d → ℝ := fun x => (eta x) ^ 2 * invU x
  let test : Space d → ℝ := fun x => -(eta x) ^ 2 * invU x
  let testB : Space d → ℝ := fun x => -(eta x) ^ 2 * (vB x + eps) ^ (-1 / 2 : ℝ)
  let P : Space d × Space d → ℝ := fun z => a z.1 * w z.2 * (K t z.1 z.2).toReal
  -- Both orientations are now integrable, before using the signed identity.
  have hPswap : Integrable (fun z : Space d × Space d => P z.swap) volume := by
    rw [space_pair_volume_eq_prod] at hP ⊢
    exact hP.swap
  have hswapIntegral : (∫ z : Space d × Space d, P z.swap) = ∫ z, P z := by
    rw [space_pair_volume_eq_prod]
    exact integral_prod_swap P
  have htestEq : testB = test := by
    funext x
    by_cases hx : x ∈ B
    · simp [testB, test, invU, vB, Set.indicator_of_mem hx]
    · simp [testB, test, hZeroB x hx]
  have hvSplit (x : Space d) : v x = vB x + w x := by
    by_cases hx : x ∈ B <;> simp [vB, w, hx]
  have hdisjoint (x : Space d) : a x * w x = 0 := by
    by_cases hx : x ∈ B
    · simp [w, hx]
    · simp [a, hZeroB x hx]
  have hidentity : energyIntegrand K t vB testB =
      fun z => energyIntegrand K t v test z - (P z + P z.swap) := by
    funext z
    rw [htestEq]
    have hsym : (K t z.2 z.1).toReal = (K t z.1 z.2).toReal :=
      kernel_toReal_symm hK t _ _
    have hdx := hdisjoint z.1
    have hdy := hdisjoint z.2
    have htx (x : Space d) : test x = -a x := by dsimp [test, a]; ring
    simp only [energyIntegrand, htx, P, Prod.fst_swap, Prod.snd_swap, hsym]
    rw [hvSplit z.1, hvSplit z.2]
    linear_combination (K t z.1 z.2).toReal * hdx +
      (K t z.1 z.2).toReal * hdy
  have hpairB : Integrable (energyIntegrand K t vB testB) volume := by
    rw [hidentity]
    exact hpair.sub (hP.add hPswap)
  have henergyIdentity : energyForm K t v test = energyForm K t vB testB + ∫ z, P z := by
    have htotal : (∫ z, energyIntegrand K t vB testB z) =
        ∫ z, energyIntegrand K t v test z - (P z + P z.swap) :=
      integral_congr_ae (ae_of_all _ (congrFun hidentity))
    have hsub : (∫ z, energyIntegrand K t v test z - (P z + P z.swap)) =
        (∫ z, energyIntegrand K t v test z) - ∫ z, P z + P z.swap := by
      simpa only [Pi.sub_def, Pi.add_def] using integral_sub hpair (hP.add hPswap)
    have hadd : (∫ z, P z + P z.swap) = (∫ z, P z) +
        ∫ z : Space d × Space d, P z.swap := by
      simpa only [Pi.add_def] using integral_add hP hPswap
    rw [hsub, hadd, hswapIntegral] at htotal
    have hvForm : energyForm K t v test = (1 / 2 : ℝ) * ∫ z, energyIntegrand K t v test z := by
      rw [integral_space_pair_eq_iterated _ hpair]
      rfl
    have hvBForm : energyForm K t vB testB = (1 / 2 : ℝ) * ∫ z, energyIntegrand K t vB testB z := by
      rw [integral_space_pair_eq_iterated _ hpairB]
      rfl
    rw [hvForm, hvBForm]
    linarith only [htotal]
  exact ⟨hpairB, henergyIdentity⟩

/-- Reconstructed fixed-power spatial signed test.  All constants are selected
before the kernel, location, radius, cutoff, function, and regularization.
The exponent is fixed at `1/2`; this statement makes no assertion for a
variable small-power exponent. -/
theorem retained_positive_tail_energy_exists
    (hd : 0 < d) {s lambda Lambda Cchi : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hCchi : 0 ≤ Cchi) :
    ∃ Cdata : ℝ, 0 < Cdata ∧ ∃ ctail : ℝ, 0 < ctail ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (t : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (eta : Space d → ℝ), Measurable eta →
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) →
        Metric.closedBall x₀ (R / 2) ⊆ {x | eta x = 1} →
        Function.support eta ⊆ Metric.ball x₀ (3 * R / 4) →
        LipschitzWith (Real.toNNReal (Cchi / R)) eta →
        ∀ (v : Space d → ℝ), Measurable v → (∀ x, 0 ≤ v x) →
        MemLp v 2 (volume.restrict (Metric.ball x₀ R)) →
        ∀ (eps : ℝ), 0 < eps →
        Integrable (energyIntegrand K t v
          (fun x => -(eta x) ^ 2 * (v x + eps) ^ (-1 / 2 : ℝ))) volume →
        tail s R x₀ (fun z => v z.2) 0 < ⊤ →
        ctail * R ^ (-2 * s) *
            (tail s R x₀ (fun z => v z.2) 0).toReal *
            (∫ x in Metric.ball x₀ (R / 2), (v x + eps) ^ (-1 / 2 : ℝ)) ≤
          energyForm K t v
              (fun x => -(eta x) ^ 2 * (v x + eps) ^ (-1 / 2 : ℝ)) +
            Cdata * R ^ (-2 * s) *
              (∫ x in Metric.ball x₀ R, (v x + eps) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cbuf, hCbuf, hbuffered⟩ :=
    buffered_power_spatial_energy_exists hd hs0 hs1 hlambda hLambda
      (Cchi := Cchi / 4) (by positivity)
  let k : ℝ := (d : ℝ) + 2 * s
  let ctail : ℝ := lambda / (2 : ℝ) ^ k
  let Cdata : ℝ := Cbuf * 5 * (4 : ℝ) ^ (2 * s)
  have hctail : 0 < ctail := div_pos hlambda (Real.rpow_pos_of_pos (by norm_num) _)
  have hCdata : 0 < Cdata := by dsimp [Cdata]; positivity
  refine ⟨Cdata, hCdata, ctail, hctail, ?_⟩
  intro K hK t x₀ R hR eta heta hrange hcore hsupport hlip v hv hv0 hv2 eps heps hpair htail
  let B : Set (Space d) := Metric.ball x₀ R
  let S : Set (Space d) := Metric.ball x₀ (3 * R / 4)
  let H : Set (Space d) := Metric.ball x₀ (R / 2)
  let vB : Space d → ℝ := B.indicator v
  let w : Space d → ℝ := Bᶜ.indicator v
  let invU : Space d → ℝ := fun x => (v x + eps) ^ (-1 / 2 : ℝ)
  let a : Space d → ℝ := fun x => (eta x) ^ 2 * invU x
  let test : Space d → ℝ := fun x => -(eta x) ^ 2 * invU x
  let testB : Space d → ℝ := fun x => -(eta x) ^ 2 * (vB x + eps) ^ (-1 / 2 : ℝ)
  let q : Space d → ℝ := Bᶜ.indicator (fun y => v y / ‖y - x₀‖ ^ k)
  let P : Space d × Space d → ℝ := fun z => a z.1 * w z.2 * (K t z.1 z.2).toReal
  let core : Space d → ℝ := H.indicator invU
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hH : MeasurableSet H := Metric.isOpen_ball.measurableSet
  have hSB : S ⊆ B := Metric.ball_subset_ball (by linarith)
  have hZero {x : Space d} (hx : x ∉ S) : eta x = 0 :=
    Function.notMem_support.mp (fun hne => hx (hsupport hne))
  have hZeroB {x : Space d} (hx : x ∉ B) : eta x = 0 :=
    hZero (fun h => hx (hSB h))
  have hUpos (x : Space d) : 0 < v x + eps := add_pos_of_nonneg_of_pos (hv0 x) heps
  have hinv : Measurable invU :=
    measurable_rpow_of_positive (hv.add measurable_const) hUpos _
  have hinv0 (x : Space d) : 0 ≤ invU x := Real.rpow_nonneg (hUpos x).le _
  have hepspow : 0 ≤ eps ^ (-1 / 2 : ℝ) := Real.rpow_nonneg heps.le _
  have hinvBound (x : Space d) : invU x ≤ eps ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos heps (by linarith only [hv0 x]) (by norm_num)
  have ha : Measurable a := (heta.pow_const 2).mul hinv
  have ha0 (x : Space d) : 0 ≤ a x := mul_nonneg (sq_nonneg _) (hinv0 x)
  have haBound (x : Space d) : a x ≤ eps ^ (-1 / 2 : ℝ) := by
    have hetaSq : (eta x) ^ 2 ≤ 1 := by
      simpa only [pow_two, one_mul] using mul_self_le_mul_self (hrange x).1 (hrange x).2
    exact (mul_le_of_le_one_left (hinv0 x) hetaSq).trans (hinvBound x)
  have hw : Measurable w := hv.indicator hB.compl
  have hw0 (x : Space d) : 0 ≤ w x := by
    by_cases hx : x ∈ B <;> simp [w, hx, hv0 x]
  have hPmeas : Measurable P :=
    ((ha.comp measurable_fst).mul (hw.comp measurable_snd)).mul
      (kernel_toReal_measurable_fixedTime hK t)
  have hP0 (z : Space d × Space d) : 0 ≤ P z :=
    mul_nonneg (mul_nonneg (ha0 _) (hw0 _)) ENNReal.toReal_nonneg
  obtain ⟨hweight, htailReal⟩ := retained_tail_weight hR x₀ v hv hv0 htail
  have hq : Integrable q volume := (integrable_indicator_iff hB.compl).2 hweight
  let G : ℝ := eps ^ (-1 / 2 : ℝ) * (Lambda * (4 : ℝ) ^ k)
  have hg : Integrable (S.indicator (fun _ : Space d => G)) volume :=
    (integrable_indicator_iff hS).2 (integrableOn_const measure_ball_lt_top.ne)
  have hmajor : Integrable (fun z : Space d × Space d =>
      S.indicator (fun _ : Space d => G) z.1 * q z.2) volume := by
    rw [space_pair_volume_eq_prod]
    exact hg.mul_prod hq
  have hPupper (z : Space d × Space d) : P z ≤
      S.indicator (fun _ : Space d => G) z.1 * q z.2 := by
    by_cases hx : z.1 ∈ S
    · rw [Set.indicator_of_mem hx]
      by_cases hy : z.2 ∈ B
      · simp [P, w, q, hy]
      · have hku := retained_kernel_upper hs0 hlambda hLambda hK t x₀ hR _ _ hx hy
        have h := mul_le_mul (mul_le_mul_of_nonneg_right (haBound z.1) (hv0 z.2))
          hku ENNReal.toReal_nonneg (mul_nonneg hepspow (hv0 z.2))
        simp only [P, w, q, Set.indicator_of_mem (show z.2 ∈ Bᶜ from hy)]
        calc
          _ ≤ eps ^ (-1 / 2 : ℝ) * v z.2 *
              (Lambda * (4 : ℝ) ^ k / ‖z.2 - x₀‖ ^ k) := h
          _ = G * (v z.2 / ‖z.2 - x₀‖ ^ k) := by dsimp [G]; ring
    · have hz : eta z.1 = 0 := hZero hx
      simp [P, a, hz, Set.indicator_of_notMem hx]
  have hP : Integrable P volume := by
    apply hmajor.mono' hPmeas.aestronglyMeasurable
    exact ae_of_all _ (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hP0 z)]
      exact hPupper z)
  obtain ⟨hpairB, henergyIdentity⟩ := retained_tail_split_form hK t B eta v eps
    (fun _ hx => hZeroB hx) hpair hP
  -- The existing coarse estimate pays the full zero-extension error once.
  have hvBmeas : Measurable vB := hv.indicator hB
  have hvB0 (x : Space d) : 0 ≤ vB x := by
    by_cases hx : x ∈ B <;> simp [vB, hx, hv0 x]
  have hvBae : vB =ᵐ[volume.restrict B] v := indicator_ae_eq_restrict hB.nullMeasurableSet
  have hvB2 : MemLp vB 2 (volume.restrict B) := hv2.ae_eq hvBae.symm
  have hsupp' : Function.support eta ⊆ Metric.ball x₀ (R - R / 4) := by
    simpa only [show R - R / 4 = 3 * R / 4 by ring] using hsupport
  have hlip' : LipschitzWith (Real.toNNReal ((Cchi / 4) / (R / 4))) eta := by
    have heq : (Cchi / 4) / (R / 4) = Cchi / R := by
      field_simp [ne_of_gt hR]
    simpa only [heq] using hlip
  have htestExp : (fun x => -(eta x) ^ 2 * (vB x + eps) ^ ((1 / 2 : ℝ) - 1)) = testB := by
    norm_num [testB]
  have hpairB' : Integrable (energyIntegrand K t vB
      (fun x => -(eta x) ^ 2 * (vB x + eps) ^ ((1 / 2 : ℝ) - 1))) volume := by
    rwa [htestExp]
  obtain ⟨_, _, hcoarse⟩ := hbuffered (1 / 2) (by norm_num) (by norm_num)
    K hK t x₀ R hR (R / 4) (by positivity) (by linarith only [hR])
    eta heta hrange hsupp' hlip' vB hvBmeas.aemeasurable (ae_of_all _ hvB0)
    hvB2 eps heps hpairB'
  have hmass := integral_congr_ae (hvBae.mono
    (fun _ hx => congrArg (fun y : ℝ => (y + eps) ^ (1 / 2 : ℝ)) hx))
  rw [htestExp, hmass] at hcoarse
  simp only [show (1 : ℝ) + 2 / (1 - 1 / 2) = 5 by norm_num] at hcoarse
  have hscale : (R / 4) ^ (-2 * s) = (4 : ℝ) ^ (2 * s) * R ^ (-2 * s) := by
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg (by positivity : 0 ≤ R / 4),
      Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 4),
      Real.rpow_neg hR.le]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  have herror : -Cdata * R ^ (-2 * s) *
      (∫ x in B, (v x + eps) ^ (1 / 2 : ℝ)) ≤ energyForm K t vB testB := by
    rw [hscale] at hcoarse
    dsimp only [Cdata]
    nlinarith only [hcoarse]
  -- Factor the retained core/exterior lower comparison over the whole product.
  have hcoreInt : Integrable core volume := by
    apply (integrable_indicator_iff hH).2
    apply (integrableOn_const (C := eps ^ (-1 / 2 : ℝ)) measure_ball_lt_top.ne).mono'
      hinv.aestronglyMeasurable.restrict
    exact ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hinv0 x)]
      exact hinvBound x)
  have hproductInt : Integrable (fun z : Space d × Space d => ctail * (core z.1 * q z.2))
    volume := by
    rw [space_pair_volume_eq_prod]
    exact (hcoreInt.mul_prod hq).const_mul ctail
  have hlowerPoint (z : Space d × Space d) : ctail * (core z.1 * q z.2) ≤ P z := by
    by_cases hx : z.1 ∈ H
    · by_cases hy : z.2 ∈ B
      · simpa [q, hy] using hP0 z
      · have hetaOne : eta z.1 = 1 := hcore (Metric.ball_subset_closedBall hx)
        have hkl := retained_kernel_lower hs0 hlambda hLambda hK t x₀ hR _ _ hx hy
        have h := mul_le_mul_of_nonneg_left hkl
          (mul_nonneg (hinv0 z.1) (hv0 z.2))
        simp only [core, Set.indicator_of_mem hx, q, w,
          Set.indicator_of_mem (show z.2 ∈ Bᶜ from hy), P, a, hetaOne,
          one_pow, one_mul]
        dsimp only [ctail, k]
        convert h using 1; ring
    · simpa only [core, Set.indicator_of_notMem hx, zero_mul, mul_zero] using hP0 z
  have hretained : ctail *
      (∫ x in H, (v x + eps) ^ (-1 / 2 : ℝ)) *
      (∫ y in Bᶜ, v y / ‖y - x₀‖ ^ k) ≤ ∫ z, P z := by
    have hfactor : (∫ z : Space d × Space d, core z.1 * q z.2) =
        (∫ x in H, invU x) * (∫ y in Bᶜ, v y / ‖y - x₀‖ ^ k) := by
      rw [space_pair_volume_eq_prod, integral_prod_mul]
      change (∫ x, H.indicator invU x) *
        (∫ y, Bᶜ.indicator (fun y => v y / ‖y - x₀‖ ^ k) y) = _
      rw [integral_indicator hH, integral_indicator hB.compl]
    have hm := integral_mono hproductInt hP hlowerPoint
    rw [integral_const_mul, hfactor] at hm
    simpa only [invU, mul_assoc] using hm
  have htailCancel : R ^ (-2 * s) * (tail s R x₀ (fun z => v z.2) 0).toReal =
      ∫ y in Bᶜ, v y / ‖y - x₀‖ ^ k := by
    rw [htailReal, show -2 * s = -(2 * s) by ring, Real.rpow_neg hR.le]
    have hRpow : R ^ (2 * s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR _)
    change (R ^ (2 * s))⁻¹ * (R ^ (2 * s) * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hRpow, one_mul]
  have htarget : ctail * R ^ (-2 * s) *
      (tail s R x₀ (fun z => v z.2) 0).toReal *
      (∫ x in H, (v x + eps) ^ (-1 / 2 : ℝ)) ≤ ∫ z, P z := by
    calc
      _ = ctail * (∫ x in H, (v x + eps) ^ (-1 / 2 : ℝ)) *
          (R ^ (-2 * s) * (tail s R x₀ (fun z => v z.2) 0).toReal) := by ring
      _ = _ := by rw [htailCancel]
      _ ≤ _ := hretained
  change ctail * R ^ (-2 * s) * _ * _ ≤ energyForm K t v test + _
  change energyForm K t v test = energyForm K t vB testB + ∫ z, P z at henergyIdentity
  rw [henergyIdentity]
  change _ ≤ energyForm K t vB testB + (∫ z, P z) +
    Cdata * R ^ (-2 * s) * (∫ x in B, (v x + eps) ^ (1 / 2 : ℝ))
  linarith only [htarget, herror]

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
