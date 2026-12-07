/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive-level coercivity with a fixed-parent exterior tail.

The far commutator is split into an intermediate annulus and the complement of
one fixed parent ball. Only the annular term loses the cutoff weight. The
exterior term retains exactly the mass paired with a spatially constant source.
This is the static ingredient of Kassmann2024-v2-main.tex, lines 736–794.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

variable {d : ℕ}

/-- Finite ordinary tail at a smaller radius gives actual integrability at a
larger radius, with the exact project tail normalization. -/
private theorem signedSplitTail_integrable_eq
    {s r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ)
    (hum : Measurable (fun y : Space d => u (t, y)))
    (htail : tail s r x₀ u t < ∞) :
    tail s R x₀ u t < ∞ ∧
    IntegrableOn (fun y : Space d =>
      u (t, y) / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))
      (Metric.ball x₀ R)ᶜ volume ∧
    ((∀ y, 0 ≤ u (t, y)) →
    (∫ y in (Metric.ball x₀ R)ᶜ,
      u (t, y) / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) =
      R ^ (-2 * s) * (tail s R x₀ u t).toReal) := by
  let p : ℝ := (d : ℝ) + 2 * s
  let q : Space d → ℝ := fun y => |u (t, y)| / ‖y - x₀‖ ^ p
  let Lr : ℝ≥0∞ := ∫⁻ y in (Metric.ball x₀ r)ᶜ, ENNReal.ofReal (q y)
  let LR : ℝ≥0∞ := ∫⁻ y in (Metric.ball x₀ R)ᶜ, ENNReal.ofReal (q y)
  have hcoefr : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hLr : Lr ≠ ∞ := by
    have hfin : ENNReal.ofReal (r ^ (2 * s)) * Lr < ∞ := htail
    intro htop
    rw [htop] at hfin
    have hne : ENNReal.ofReal (r ^ (2 * s)) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr hcoefr)
    simp [hne] at hfin
  have hsub : (Metric.ball x₀ R)ᶜ ⊆ (Metric.ball x₀ r)ᶜ := by
    intro y hy hyr
    exact hy (Metric.ball_subset_ball hrR hyr)
  have hLR : LR ≠ ∞ :=
    ne_of_lt ((lintegral_mono_set hsub).trans_lt (lt_top_iff_ne_top.mpr hLr))
  have hqmeas : AEStronglyMeasurable q (volume.restrict (Metric.ball x₀ R)ᶜ) := by
    apply AEMeasurable.aestronglyMeasurable
    exact ((continuous_abs.measurable.comp hum).div (by fun_prop : Measurable (fun y : Space d =>
      ‖y - x₀‖ ^ p))).aemeasurable
  have hqnonneg : ∀ y, 0 ≤ q y := fun y =>
    div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hq : IntegrableOn q (Metric.ball x₀ R)ᶜ volume :=
    (lintegral_ofReal_ne_top_iff_integrable hqmeas
      (Filter.Eventually.of_forall hqnonneg)).mp hLR
  have hraw : IntegrableOn (fun y : Space d =>
      u (t, y) / ‖y - x₀‖ ^ p) (Metric.ball x₀ R)ᶜ volume := by
    apply Integrable.mono' hq
    · exact (hum.div (by fun_prop : Measurable (fun y : Space d =>
        ‖y - x₀‖ ^ p))).aestronglyMeasurable
    · filter_upwards [] with y
      simpa only [Real.norm_eq_abs, abs_div,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), q] using le_refl (q y)
  have hRtail : tail s R x₀ u t < ∞ := by
    change ENNReal.ofReal (R ^ (2 * s)) * LR < ∞
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hLR)
  refine ⟨hRtail, hraw, ?_⟩
  intro hnonneg
  have hInt : (∫ y in (Metric.ball x₀ R)ᶜ, q y) = LR.toReal := by
    have hh := ofReal_integral_eq_lintegral_ofReal hq
      (Filter.Eventually.of_forall hqnonneg)
    have hreal := congrArg ENNReal.toReal hh
    simpa only [LR, ENNReal.toReal_ofReal (integral_nonneg hqnonneg)] using hreal
  have htailReal : (tail s R x₀ u t).toReal = R ^ (2 * s) * LR.toReal := by
    simp only [tail, LR, q, p, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hscale : R ^ (-2 * s) * (tail s R x₀ u t).toReal = LR.toReal := by
    rw [htailReal, show -2 * s = -(2 * s) by ring, Real.rpow_neg hR.le]
    have hcoefR : R ^ (2 * s) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hR _)
    field_simp [hcoefR]
  calc
    _ = ∫ y in (Metric.ball x₀ R)ᶜ, q y := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [q, p, abs_of_nonneg (hnonneg y)]
    _ = LR.toReal := hInt
    _ = _ := hscale.symm

private theorem split_far_region {N B : Set (Space d)} (hN : MeasurableSet N)
    (hB : MeasurableSet B) (hNB : N ⊆ B) (F : Space d × Space d → ℝ)
    (hfar : IntegrableOn F (N ×ˢ Nᶜ) volume) :
    let A := B \ N
    IntegrableOn F (N ×ˢ A) volume ∧ IntegrableOn F (N ×ˢ Bᶜ) volume ∧
      (∫ z in N ×ˢ Nᶜ, F z) = (∫ z in N ×ˢ A, F z) + ∫ z in N ×ˢ Bᶜ, F z := by
  let A := B \ N
  have hsubA : N ×ˢ A ⊆ N ×ˢ Nᶜ := by
    rintro z ⟨hx, hy⟩
    exact ⟨hx, hy.2⟩
  have hsubO : N ×ˢ Bᶜ ⊆ N ×ˢ Nᶜ := by
    rintro z ⟨hx, hy⟩
    exact ⟨hx, fun hyN => hy (hNB hyN)⟩
  have hFI : IntegrableOn F (N ×ˢ A) volume := hfar.mono_set hsubA
  have hFO : IntegrableOn F (N ×ˢ Bᶜ) volume := hfar.mono_set hsubO
  have hsplit : N ×ˢ Nᶜ = (N ×ˢ A) ∪ (N ×ˢ Bᶜ) := by
    ext z
    simp only [Set.mem_prod, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, A]
    constructor
    · rintro ⟨hx, hy⟩
      by_cases hzB : z.2 ∈ B
      · exact Or.inl ⟨hx, hzB, hy⟩
      · exact Or.inr ⟨hx, hzB⟩
    · rintro (⟨hx, _, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨hx, hy⟩
      · exact ⟨hx, fun hyN => hy (hNB hyN)⟩
  have hdisj : Disjoint (N ×ˢ A) (N ×ˢ Bᶜ) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨_, hy⟩ ⟨_, hy'⟩
    exact hy' hy.1
  have hsplitInt : (∫ z in N ×ˢ Nᶜ, F z) =
      (∫ z in N ×ˢ A, F z) + ∫ z in N ×ˢ Bᶜ, F z := by
    rw [hsplit]
    exact setIntegral_union hdisj (hN.prod hB.compl) hFI hFO
  exact ⟨hFI, hFO, hsplitInt⟩

/-- Split the *actual* far commutator. The integrability input is supplied by
`nestedBallCutoff_signed_energy_identity_global_lower_bound` at the consumer.
No estimate or factorization is assumed here. -/
private theorem signed_split_positive_far_bound
    {s lambda Lambda : ℝ} (hs0 : 0 < s) {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (x₀ : Space d) {R rho sigma : ℝ}
    (hR : 0 < R) (hsigma : 0 < sigma) (hrhosigma : rho < sigma)
    (hbuffer : sigma ≤ 3 * R / 4)
    (eta : Space d → ℝ) (heta : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (houter : tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2))
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hum : Measurable (fun x : Space d => u (t, x)))
    (hunonneg : ∀ x, 0 ≤ u (t, x))
    (hu : MemLp (fun x : Space d => u (t, x)) 2
      (volume.restrict (Metric.ball x₀ R)))
    (htail : tail s (sigma / 2) x₀ u t < ∞)
    (v : Space d → ℝ) (hv0 : ∀ x, 0 ≤ v x)
    (hvu : ∀ x, v x ≤ u (t, x))
    (hv : MemLp v 2 (volume.restrict (Metric.ball x₀ sigma)))
    (hfar : IntegrableOn (fun z : Space d × Space d =>
      eta z.1 ^ 2 * v z.1 * v z.2 * (K t z.1 z.2).toReal)
      (Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ) volume) :
    (∫ z : Space d × Space d in
      Metric.ball x₀ sigma ×ˢ (Metric.ball x₀ sigma)ᶜ,
      eta z.1 ^ 2 * v z.1 * v z.2 * (K t z.1 z.2).toReal) ≤
    Lambda * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
      (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball x₀ sigma, v x) *
      (∫ y in Metric.ball x₀ R, u (t, y)) +
    Lambda * (4 : ℝ) ^ ((d : ℝ) + 2 * s) *
      R ^ (-2 * s) * (tail s R x₀ u t).toReal *
      (∫ x in Metric.ball x₀ sigma, eta x ^ 2 * v x) := by
  let p : ℝ := (d : ℝ) + 2 * s
  let N := Metric.ball x₀ sigma
  let B := Metric.ball x₀ R
  let A := B \ N
  let F : Space d × Space d → ℝ := fun z =>
    eta z.1 ^ 2 * v z.1 * v z.2 * (K t z.1 z.2).toReal
  let g : Space d → ℝ := fun x => eta x ^ 2 * v x
  let q : Space d → ℝ := fun y => u (t, y) / ‖y - x₀‖ ^ p
  let a : ℝ := Lambda / (((sigma - rho) / 2) ^ p)
  let b : ℝ := Lambda * (4 : ℝ) ^ p
  have hΛ : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hgap : 0 < sigma - rho := sub_pos.mpr hrhosigma
  have hsigR : sigma ≤ R := by linarith
  have hNB : N ⊆ B := Metric.ball_subset_ball hsigR
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hA : MeasurableSet A := hB.diff hN
  obtain ⟨hFI, hFO, hsplitInt⟩ := split_far_region hN hB hNB F hfar
  have hvI : IntegrableOn v N volume := by
    let : IsFiniteMeasure (volume.restrict N) :=
      (isFiniteMeasure_restrict).2 Metric.isBounded_ball.measure_lt_top.ne
    exact memLp_one_iff_integrable.mp (hv.mono_exponent (by norm_num))
  have huI : IntegrableOn (fun y : Space d => u (t, y)) B volume := by
    let : IsFiniteMeasure (volume.restrict B) :=
      (isFiniteMeasure_restrict).2 Metric.isBounded_ball.measure_lt_top.ne
    exact memLp_one_iff_integrable.mp (hu.mono_exponent (by norm_num))
  have hgI : IntegrableOn g N volume := by
    apply Integrable.mono' hvI
    · exact ((heta.pow_const 2).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    · filter_upwards [] with x
      have hsquare : eta x ^ 2 ≤ 1 := by
        nlinarith [(hrange x).1, (hrange x).2]
      dsimp [g]
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hv0 x))]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hsquare (hv0 x)
  have htailData := signedSplitTail_integrable_eq (half_pos hsigma) hR
    (by linarith : sigma / 2 ≤ R) x₀ u t hum htail
  have hqI : IntegrableOn q Bᶜ volume := htailData.2.1
  have hqEq : (∫ y in Bᶜ, q y) = R ^ (-2 * s) *
      (tail s R x₀ u t).toReal := htailData.2.2 hunonneg
  have hprodI : IntegrableOn (fun z : Space d × Space d =>
      a * (v z.1 * u (t, z.2))) (N ×ˢ A) volume := by
    rw [IntegrableOn, space_pair_restrict_eq_prod]
    exact (hvI.mul_prod (huI.mono_set Set.sdiff_subset)).const_mul a
  have hprodO : IntegrableOn (fun z : Space d × Space d =>
      b * (g z.1 * q z.2)) (N ×ˢ Bᶜ) volume := by
    rw [IntegrableOn, space_pair_restrict_eq_prod]
    exact (hgI.mul_prod hqI).const_mul b
  have hkernel {x y : Space d} (hxy : 0 < ‖x - y‖) :
      (K t x y).toReal ≤ Lambda / ‖x - y‖ ^ p := by
    have hne : x ≠ y := by
      intro heq
      simp only [heq, sub_self, norm_zero, lt_self_iff_false] at hxy
    exact ENNReal.toReal_le_of_le_ofReal
      (div_nonneg hΛ (Real.rpow_nonneg (norm_nonneg _) _))
      (hK.2.2 t x y hne).2
  have hsupport {x : Space d} (hx : eta x ≠ 0) :
      ‖x - x₀‖ < (rho + sigma) / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      houter (subset_tsupport eta (Function.mem_support.mpr hx))
  have hp0 : 0 ≤ p := by
    dsimp [p]
    positivity
  have hpointI : ∀ z ∈ N ×ˢ A,
      F z ≤ a * (v z.1 * u (t, z.2)) := by
    rintro z ⟨hx, hy⟩
    by_cases he : eta z.1 = 0
    · have ha0 : 0 ≤ a := div_nonneg hΛ (Real.rpow_nonneg (by positivity) _)
      simp only [F, he, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact mul_nonneg ha0 (mul_nonneg (hv0 _) (hunonneg _))
    · have hxmid := hsupport he
      have hyσ : sigma ≤ ‖z.2 - x₀‖ := by
        simpa only [dist_eq_norm] using (le_of_not_gt hy.2 : sigma ≤ dist z.2 x₀)
      have htri : ‖z.2 - x₀‖ ≤ ‖z.1 - z.2‖ + ‖z.1 - x₀‖ := by
        simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle z.2 z.1 x₀
      have hsep : (sigma - rho) / 2 ≤ ‖z.1 - z.2‖ := by linarith
      have hxy : 0 < ‖z.1 - z.2‖ := (half_pos hgap).trans_le hsep
      have hpow := Real.rpow_le_rpow (half_pos hgap).le hsep hp0
      have hKer : (K t z.1 z.2).toReal ≤ a := by
        calc
          _ ≤ Lambda / ‖z.1 - z.2‖ ^ p := hkernel hxy
          _ ≤ a := div_le_div_of_nonneg_left hΛ
            (Real.rpow_pos_of_pos (half_pos hgap) _) hpow
      have hsq : eta z.1 ^ 2 ≤ 1 := by
        nlinarith [(hrange z.1).1, (hrange z.1).2]
      have hw : eta z.1 ^ 2 * v z.1 * v z.2 ≤ v z.1 * u (t, z.2) := by
        calc
          _ ≤ (1 * v z.1) * u (t, z.2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsq (hv0 _))
              (hvu _) (hv0 _) (by simpa using hv0 z.1)
          _ = _ := by ring
      calc
        F z ≤ (v z.1 * u (t, z.2)) * a :=
          mul_le_mul hw hKer ENNReal.toReal_nonneg
            (mul_nonneg (hv0 _) (hunonneg _))
        _ = _ := by ring
  have hpointO : ∀ z ∈ N ×ˢ Bᶜ,
      F z ≤ b * (g z.1 * q z.2) := by
    rintro z ⟨hx, hy⟩
    by_cases he : eta z.1 = 0
    · simpa only [F, g, he, zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero]
        using (le_refl (0 : ℝ))
    · have hxmid := hsupport he
      have hyR : R ≤ ‖z.2 - x₀‖ := by
        simpa only [dist_eq_norm] using (le_of_not_gt hy : R ≤ dist z.2 x₀)
      have htri : ‖z.2 - x₀‖ ≤ ‖z.1 - z.2‖ + ‖z.1 - x₀‖ := by
        simpa only [dist_eq_norm, norm_sub_rev] using dist_triangle z.2 z.1 x₀
      have hgeom : ‖z.2 - x₀‖ ≤ 4 * ‖z.1 - z.2‖ := by linarith
      have hypos : 0 < ‖z.2 - x₀‖ := hR.trans_le hyR
      have hxy : 0 < ‖z.1 - z.2‖ := by linarith
      have hpow : ‖z.2 - x₀‖ ^ p ≤ (4 : ℝ) ^ p * ‖z.1 - z.2‖ ^ p := by
        calc
          _ ≤ (4 * ‖z.1 - z.2‖) ^ p := Real.rpow_le_rpow (norm_nonneg _) hgeom hp0
          _ = _ := Real.mul_rpow (by norm_num) (norm_nonneg _)
      have hInv : 1 / ‖z.1 - z.2‖ ^ p ≤ (4 : ℝ) ^ p / ‖z.2 - x₀‖ ^ p :=
        (div_le_div_iff₀ (Real.rpow_pos_of_pos hxy _) (Real.rpow_pos_of_pos hypos _)).2
          (by simpa only [one_mul] using hpow)
      have hKer : (K t z.1 z.2).toReal ≤ b / ‖z.2 - x₀‖ ^ p := by
        calc
          _ ≤ Lambda * (1 / ‖z.1 - z.2‖ ^ p) := by
            simpa only [div_eq_mul_inv, one_mul] using hkernel hxy
          _ ≤ Lambda * ((4 : ℝ) ^ p / ‖z.2 - x₀‖ ^ p) :=
            mul_le_mul_of_nonneg_left hInv hΛ
          _ = _ := by dsimp [b]; ring
      have hw : eta z.1 ^ 2 * v z.1 * v z.2 ≤ g z.1 * u (t, z.2) :=
        mul_le_mul_of_nonneg_left (hvu _) (mul_nonneg (sq_nonneg _) (hv0 _))
      calc
        F z ≤ (g z.1 * u (t, z.2)) * (b / ‖z.2 - x₀‖ ^ p) :=
          mul_le_mul hw hKer ENNReal.toReal_nonneg
            (mul_nonneg (mul_nonneg (sq_nonneg _) (hv0 _)) (hunonneg _))
        _ = _ := by dsimp [g, q]; ring
  have hboundI : (∫ z in N ×ˢ A, F z) ≤
      a * (∫ x in N, v x) * (∫ y in B, u (t, y)) := by
    have hbound := integral_mono_ae hFI hprodI
      (ae_restrict_of_forall_mem (hN.prod hA) hpointI)
    have hmass : (∫ y in A, u (t, y)) ≤ ∫ y in B, u (t, y) :=
      setIntegral_mono_set huI (Filter.Eventually.of_forall hunonneg)
        (Filter.Eventually.of_forall fun _ hy => hy.1)
    calc
      _ ≤ ∫ z in N ×ˢ A, a * (v z.1 * u (t, z.2)) := hbound
      _ = a * (∫ x in N, v x) * (∫ y in A, u (t, y)) := by
        rw [integral_const_mul, space_pair_restrict_eq_prod]
        rw [integral_prod_mul v (fun y : Space d => u (t, y))]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass
        (mul_nonneg (div_nonneg hΛ (Real.rpow_nonneg (by positivity) _))
          (integral_nonneg hv0))
  have hboundO : (∫ z in N ×ˢ Bᶜ, F z) ≤
      b * (∫ x in N, g x) * (R ^ (-2 * s) * (tail s R x₀ u t).toReal) := by
    calc
      _ ≤ ∫ z in N ×ˢ Bᶜ, b * (g z.1 * q z.2) :=
        integral_mono_ae hFO hprodO
          (ae_restrict_of_forall_mem (hN.prod hB.compl) hpointO)
      _ = b * (∫ x in N, g x) * (∫ y in Bᶜ, q y) := by
        rw [integral_const_mul, space_pair_restrict_eq_prod, integral_prod_mul]
        ring
      _ = _ := by rw [hqEq]
  have haEq : a = Lambda * (2 : ℝ) ^ p * (sigma - rho) ^ (-p) := by
    dsimp [a]
    rw [Real.div_rpow hgap.le (by norm_num), Real.rpow_neg hgap.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hgap p),
      ne_of_gt (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p)]
  change (∫ z in N ×ˢ Nᶜ, F z) ≤ _
  rw [hsplitInt]
  have hh := add_le_add hboundI hboundO
  rw [haEq] at hh
  convert hh using 1; dsimp [N, B, b, g, p]; ring

/-- Static positive-level coercivity for a signed original function, with constants fixed before
the kernel,
time, geometry, function, level and cutoff. The fixed-parent exterior error
retains its actual cutoff-weighted mass, allowing cancellation against a
spatially constant time-primitive source at a later PDE application. -/
theorem givenCutoff_split_signed_positive_tail_energy_lower_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {lambda Lambda : ℝ} (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
    ∀ (t : ℝ) (x₀ : Space d) (R rho sigma : ℝ),
    0 < R → 0 < sigma → sigma / 2 ≤ rho → rho < sigma → sigma ≤ 3 * R / 4 →
    ∀ (u : SpaceTime d → ℝ), Measurable (fun x : Space d => u (t, x)) →
    MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) (fun x => u (t, x)) →
    weightedTailNorm s (fun x => u (t, x)) < ∞ →
    tail s (sigma / 2) x₀ u t < ∞ →
    ∀ (k : ℝ), 0 ≤ k →
    ∀ (eta : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) eta →
    (∀ x, eta x ∈ Icc (0 : ℝ) 1) →
    (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) →
    tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) →
    LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta →
    MemHs s (fun x => eta x * levelPositivePart k (u (t, x))) ∧
    MemHs s (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ∧
    Integrable (energyIntegrand K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
    Integrable (energyIntegrand K t
      (fun x => eta x * levelPositivePart k (u (t, x)))
      (fun x => eta x * levelPositivePart k (u (t, x)))) volume ∧
    energyForm K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ≥
    (lambda / 2) * (fractionalEnergy s Set.univ Set.univ
      (fun x => eta x * levelPositivePart k (u (t, x)))).toReal -
    C * (sigma - rho) ^ (-2 * s) *
      (∫ x in Metric.ball x₀ sigma, (levelPositivePart k (u (t, x))) ^ 2) -
    C * (sigma - rho) ^ (-((d : ℝ) + 2 * s)) *
      (∫ x in Metric.ball x₀ sigma, levelPositivePart k (u (t, x))) *
      (∫ y in Metric.ball x₀ R, |u (t, y)|) -
    C * R ^ (-2 * s) * (tail s R x₀ u t).toReal *
      (∫ x in Metric.ball x₀ sigma, eta x ^ 2 * levelPositivePart k (u (t, x))) := by
  let p : ℝ := (d : ℝ) + 2 * s
  let Cnear : ℝ := (Cchi ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
      ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  let C : ℝ := 1 + |Cnear * Lambda| + Lambda * (2 : ℝ) ^ p + Lambda * (4 : ℝ) ^ p
  have hΛ : 0 ≤ Lambda := hlambda.le.trans hLambda
  have h2 : 0 ≤ Lambda * (2 : ℝ) ^ p := mul_nonneg hΛ (Real.rpow_nonneg (by norm_num) _)
  have h4 : 0 ≤ Lambda * (4 : ℝ) ^ p := mul_nonneg hΛ (Real.rpow_nonneg (by norm_num) _)
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg (Cnear * Lambda)]
  have hCN : Cnear * Lambda ≤ C := by
    have hh := le_abs_self (Cnear * Lambda)
    dsimp [C]
    linarith only [hh, h2, h4]
  have hCI : Lambda * (2 : ℝ) ^ p ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg (Cnear * Lambda), h4]
  have hCO : Lambda * (4 : ℝ) ^ p ≤ C := by
    dsimp [C]
    linarith only [abs_nonneg (Cnear * Lambda), h2]
  refine ⟨C, hC, ?_⟩
  intro K hK t x₀ R rho sigma hR hsigma hrho hrhosigma hbuffer
    u hum hu hweighted htail k hk eta heta hrange hone houter hlip
  let N := Metric.ball x₀ sigma
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let v : Space d → ℝ := fun x => levelPositivePart k (uₜ x)
  let vST : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
  let w : Space d → ℝ := fun x => eta x * v x
  let g : Space d → ℝ := fun x => eta x ^ 2 * v x
  have hsigR : sigma ≤ R := by linarith
  have hNB : N ⊆ Metric.ball x₀ R := Metric.ball_subset_ball hsigR
  have huN : MemLocalEnergy s N N uₜ := by
    refine ⟨hu.1.mono_measure (Measure.restrict_mono hNB le_rfl),
      hu.2.1.mono_measure (Measure.restrict_mono hNB le_rfl), ?_⟩
    exact (fractionalEnergy_mono s uₜ hNB hNB).trans_lt hu.2.2
  have hext : AEMeasurable uₜ (volume.restrict Nᶜ) := hum.aemeasurable
  have hprepared := givenCutoff_level_energy_lower_bound hd hs0 hs1 Cchi hCchi
    x₀ sigma rho sigma hsigma hrho hrhosigma le_rfl eta heta hrange hone houter hlip
    hlambda hLambda hK t u k hk huN hext hweighted htail
  rcases hprepared with ⟨hw, hg, hraw, hself, _⟩
  have hv0 : ∀ x, 0 ≤ v x := fun x => le_max_right _ _
  have hvu : ∀ x, v x ≤ |uₜ x| := by
    intro x
    exact (le_abs_self _).trans (levelPositivePart_abs_le_abs k (uₜ x) hk)
  have hvm : AEMeasurable v (volume.restrict N) :=
    (levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable huN.1
  have hvLp : MemLp v 2 (volume.restrict N) := by
    apply MemLp.of_le_mul (c := 1) huN.2.1 hvm.aestronglyMeasurable
    filter_upwards [] with x
    simpa only [Real.norm_eq_abs, one_mul] using
      levelPositivePart_abs_le_abs k (uₜ x) hk
  have hvlocal : MemLocalEnergy s N N v := by
    refine ⟨hvm, hvLp, ?_⟩
    exact (fractionalEnergy_levelPositivePart_le s N N uₜ k).trans_lt huN.2.2
  have hvext : AEMeasurable v (volume.restrict Nᶜ) :=
    (levelPositivePart_lipschitz k).continuous.measurable.comp_aemeasurable hext
  have hvweighted : weightedTailNorm s v < ∞ := by
    apply lt_of_le_of_lt _ hweighted
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (levelPositivePart_abs_le_abs k (uₜ x) hk) (by positivity))
  have hvtail : tail s (sigma / 2) x₀ vST t < ∞ := by
    apply lt_of_le_of_lt _ htail
    unfold tail
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono
    intro y
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (levelPositivePart_abs_le_abs k (u (t, y)) hk)
      (Real.rpow_nonneg (norm_nonneg _) _))
  have hactual := nestedBallCutoff_signed_energy_identity_global_lower_bound
    hd hs0 hs1 Cchi hCchi x₀ sigma rho sigma hsigma hrho hrhosigma le_rfl
    eta hrange hone houter hlip hlambda hLambda hK t vST hvlocal
    hvext hvweighted hvtail hw hg
  rcases hactual with ⟨_, _, _, hlevelPair, _, hfar, hidentity, hnear, _, _⟩
  have hfarSplit := signed_split_positive_far_bound hs0 hlambda hLambda hK x₀ hR hsigma
    hrhosigma hbuffer eta heta.continuous.measurable hrange houter
    (fun z => |u z|) t (by simpa only [Real.norm_eq_abs] using hum.norm) (fun x => abs_nonneg _)
      hu.2.1.norm
    (by simpa only [tail, abs_abs] using htail) v hv0 hvu hvLp hfar
  change _ ≤ _ + Lambda * (4 : ℝ) ^ ((d : ℝ) + 2 * s) * R ^ (-2 * s) *
    (tail s R x₀ (fun z => |u z|) t).toReal * _ at hfarSplit
  have habsTail : tail s R x₀ (fun z => |u z|) t = tail s R x₀ u t := by
    simp only [tail, abs_abs]
  rw [habsTail] at hfarSplit
  have hcomparePoint : ∀ z : Space d × Space d,
      energyIntegrand K t v g z ≤ energyIntegrand K t uₜ g z := by
    intro z
    change (v z.1 - v z.2) *
        (eta z.1 ^ 2 * v z.1 - eta z.2 ^ 2 * v z.2) *
        (K t z.1 z.2).toReal ≤
      (uₜ z.1 - uₜ z.2) *
        (eta z.1 ^ 2 * v z.1 - eta z.2 ^ 2 * v z.2) *
        (K t z.1 z.2).toReal
    exact mul_le_mul_of_nonneg_right
      (levelPositivePart_squared_cutoff_monotone k
        (uₜ z.1) (uₜ z.2) (eta z.1) (eta z.2)) ENNReal.toReal_nonneg
  have hcompare : energyForm K t v g ≤ energyForm K t uₜ g := by
    have hformv : energyForm K t v g = (1 / 2 : ℝ) *
        ∫ z : Space d × Space d, energyIntegrand K t v g z := by
      unfold energyForm
      rw [integral_space_pair_eq_iterated _ hlevelPair]
      rfl
    have hformu : energyForm K t uₜ g = (1 / 2 : ℝ) *
        ∫ z : Space d × Space d, energyIntegrand K t uₜ g z := by
      unfold energyForm
      rw [integral_space_pair_eq_iterated _ hraw]
      rfl
    rw [hformv, hformu]
    exact mul_le_mul_of_nonneg_left
      (integral_mono hlevelPair hraw hcomparePoint) (by norm_num)
  have hcoercivity := energyForm_lower_bound hd hK hlambda hLambda t w hw
  have hnearUpper := (le_abs_self _).trans hnear
  have hm2 : 0 ≤ ∫ x in N, (v x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hm1 : 0 ≤ ∫ x in N, v x := integral_nonneg hv0
  have hmu : 0 ≤ ∫ x in Metric.ball x₀ R, |u (t, x)| :=
    integral_nonneg fun _ => abs_nonneg _
  have hmg : 0 ≤ ∫ x in N, g x :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hv0 x)
  have hgap0 : 0 ≤ sigma - rho := (sub_pos.mpr hrhosigma).le
  have hnearEnlarge : Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
      (∫ x in N, (v x) ^ 2) ≤
      C * (sigma - rho) ^ (-2 * s) * (∫ x in N, (v x) ^ 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCN (Real.rpow_nonneg hgap0 _)) hm2
  have hannEnlarge : Lambda * (2 : ℝ) ^ p * (sigma - rho) ^ (-p) *
      (∫ x in N, v x) * (∫ y in Metric.ball x₀ R, |u (t, y)|) ≤
      C * (sigma - rho) ^ (-p) * (∫ x in N, v x) *
        (∫ y in Metric.ball x₀ R, |u (t, y)|) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCI (Real.rpow_nonneg hgap0 _)) hm1) hmu
  have hextEnlarge : Lambda * (4 : ℝ) ^ p * R ^ (-2 * s) *
      (tail s R x₀ u t).toReal * (∫ x in N, g x) ≤
      C * R ^ (-2 * s) * (tail s R x₀ u t).toReal * (∫ x in N, g x) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCO (Real.rpow_nonneg hR.le _))
        ENNReal.toReal_nonneg) hmg
  refine ⟨hw, hg, hraw, hself, ?_⟩
  change energyForm K t uₜ g ≥ _
  have hidentity' : energyForm K t v g = energyForm K t w w -
      (1 / 2 : ℝ) * (∫ z : Space d × Space d in N ×ˢ N,
        v z.1 * v z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal) -
      (∫ z : Space d × Space d in N ×ˢ Nᶜ,
        eta z.1 ^ 2 * v z.1 * v z.2 * (K t z.1 z.2).toReal) := hidentity
  change (1 / 2 : ℝ) * (∫ z : Space d × Space d in N ×ˢ N,
    v z.1 * v z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal) ≤
      Cnear * Lambda * (sigma - rho) ^ (-2 * s) * (∫ x in N, (v x) ^ 2)
      at hnearUpper
  dsimp only [N, v, uₜ, g, w, p] at hnearEnlarge hannEnlarge hextEnlarge
  dsimp only [N, v, uₜ, g, w, p] at hfarSplit hidentity' hcoercivity hcompare hnearUpper
  dsimp only [N, v, uₜ, g, w, p]
  linarith only [hidentity', hcoercivity, hcompare, hnearUpper, hfarSplit,
    hnearEnlarge, hannEnlarge, hextEnlarge]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
