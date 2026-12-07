/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.CutoffAlgebra
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Regional integrability and the mass coefficient for the mixed positive-negative term in Liao's
Corollary 1. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

private theorem mixedCross_pn_le_sq (a b : ℝ) :
    positivePart a * negativePart b ≤ (a - b) ^ 2 := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · simp only [negativePart, max_eq_right (neg_nonpos.mpr hb), mul_zero]
      exact sq_nonneg _
    · have hb' : b ≤ 0 := le_of_not_ge hb
      simp only [positivePart, negativePart, max_eq_left ha,
        max_eq_left (neg_nonneg.mpr hb')]
      nlinarith only [sq_nonneg a, sq_nonneg b, mul_nonpos_of_nonneg_of_nonpos ha hb']
  · have ha' : a ≤ 0 := le_of_not_ge ha
    simp only [positivePart, max_eq_right ha', zero_mul]
    exact sq_nonneg _

private theorem mixedCross_orthogonal (a : ℝ) : positivePart a * negativePart a = 0 := by
  apply le_antisymm
  · simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using mixedCross_pn_le_sq a a
  · exact mul_nonneg (le_max_right _ _) (le_max_right _ _)

private theorem mixedCross_mass_integral_lower {d : ℕ}
    (B b : Set (Space d)) (hb : MeasurableSet b) (hsub : b ⊆ B) (c : ℝ)
    (P N : Space d → ℝ) (C : Space d × Space d → ℝ)
    (hP : Integrable P (volume.restrict b)) (hN : Integrable N (volume.restrict b))
    (hC : IntegrableOn C (B ×ˢ B) volume) (hC0 : ∀ z, 0 ≤ C z)
    (hpoint : ∀ x ∈ b, ∀ y ∈ b, c * (P x * N y) ≤ C (x, y)) :
    c * ((∫ x in b, P x) * ∫ y in b, N y) ≤ ∫ z in B ×ˢ B, C z := by
  have hsmall : b ×ˢ b ⊆ B ×ˢ B := Set.prod_mono hsub hsub
  have hprod : Integrable (fun z : Space d × Space d => P z.1 * N z.2)
      (volume.restrict (b ×ˢ b)) := by
    rw [space_pair_restrict_eq_prod]
    exact hP.mul_prod hN
  have hconst : Integrable (fun z : Space d × Space d => c * (P z.1 * N z.2))
      (volume.restrict (b ×ˢ b)) := hprod.const_mul c
  have hmass : (∫ z in b ×ˢ b, c * (P z.1 * N z.2)) =
      c * ((∫ x in b, P x) * ∫ y in b, N y) := by
    rw [integral_const_mul, space_pair_restrict_eq_prod, integral_prod_mul]
  calc
    _ = ∫ z in b ×ˢ b, c * (P z.1 * N z.2) := hmass.symm
    _ ≤ ∫ z in b ×ˢ b, C z := integral_mono_ae hconst (hC.mono_set hsmall) (by
      filter_upwards [ae_restrict_mem (hb.prod hb)] with z hz
      exact hpoint z.1 hz.1 z.2 hz.2)
    _ ≤ ∫ z in B ×ˢ B, C z := setIntegral_mono_set hC
      (Filter.Eventually.of_forall hC0) hsmall.eventuallySubset

private theorem mixedCross_half_sum (A B M : ℝ) (hA : M ≤ A) (hB : M ≤ B) :
    M ≤ (1 / 2 : ℝ) * (A + B) := by linarith only [hA, hB]

/-- Both oriented mixed terms are integrable from actual regional energy and
L² alone. Their half-sum controls the product of positive and negative masses
on the inner ball with the literal coefficient λ/(2r)^(d+2s). Arbitrary real
levels and arbitrary measurable cutoffs valued in [0,1] are allowed. -/
theorem mixedCross_regional_mass_lower_bound {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} (hs0 : 0 < s) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x0 : Space d) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (u : Space d → ℝ) (hu : MemLp u 2 (volume.restrict (Metric.ball x0 R)))
    (henergy : fractionalEnergy s (Metric.ball x0 R) (Metric.ball x0 R) u < ∞)
    (k : ℝ) (eta : Space d → ℝ) (heta : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.ball x0 r, eta x = 1) :
    let B := Metric.ball x0 R
    let b := Metric.ball x0 r
    let P := fun x => positivePart (u x - k)
    let N := fun x => negativePart (u x - k)
    let C1 := fun z : Space d × Space d =>
      eta z.1 ^ 2 * P z.1 * N z.2 * (K t z.1 z.2).toReal
    let C2 := fun z : Space d × Space d =>
      eta z.2 ^ 2 * P z.2 * N z.1 * (K t z.1 z.2).toReal
    IntegrableOn C1 (B ×ˢ B) volume ∧ IntegrableOn C2 (B ×ˢ B) volume ∧
      (lambda / (2 * r) ^ ((d : ℝ) + 2 * s)) *
        (∫ x in b, P x) * (∫ y in b, N y) ≤
          (1 / 2 : ℝ) * ((∫ z in B ×ˢ B, C1 z) + ∫ z in B ×ˢ B, C2 z) := by
  dsimp only
  let B : Set (Space d) := Metric.ball x0 R
  let b : Set (Space d) := Metric.ball x0 r
  let P : Space d → ℝ := fun x => positivePart (u x - k)
  let N : Space d → ℝ := fun x => negativePart (u x - k)
  let C1 : Space d × Space d → ℝ := fun z =>
    eta z.1 ^ 2 * P z.1 * N z.2 * (K t z.1 z.2).toReal
  let C2 : Space d × Space d → ℝ := fun z =>
    eta z.2 ^ 2 * P z.2 * N z.1 * (K t z.1 z.2).toReal
  let J : Space d × Space d → ℝ := fun z => (u z.1 - u z.2) ^ 2 * (K t z.1 z.2).toReal
  let c : ℝ := lambda / (2 * r) ^ ((d : ℝ) + 2 * s)
  have hR : 0 < R := hr.trans hrR
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hb : MeasurableSet b := Metric.isOpen_ball.measurableSet
  have hbB : b ⊆ B := Metric.ball_subset_ball hrR.le
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict b) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hshift : MemLp (fun x => u x - k) 2 (volume.restrict B) := hu.sub (memLp_const k)
  have hP : MemLp P 2 (volume.restrict B) :=
    positivePart_lipschitz.comp_memLp (by simp [positivePart]) hshift
  have hN : MemLp N 2 (volume.restrict B) :=
    negativePart_lipschitz.comp_memLp (by simp [negativePart]) hshift
  have hp0 (x : Space d) : 0 ≤ P x := le_max_right _ _
  have hn0 (x : Space d) : 0 ≤ N x := le_max_right _ _
  have hK0 (z : Space d × Space d) : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
  have hC10 (z : Space d × Space d) : 0 ≤ C1 z :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hp0 _)) (hn0 _)) (hK0 z)
  have hC20 (z : Space d × Space d) : 0 ≤ C2 z :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (hp0 _)) (hn0 _)) (hK0 z)
  have hKm : AEStronglyMeasurable (fun z : Space d × Space d => (K t z.1 z.2).toReal)
      (volume.restrict (B ×ˢ B)) :=
    (kernel_toReal_measurable_fixedTime hK t).aestronglyMeasurable.restrict
  have hJm : AEStronglyMeasurable J (volume.restrict (B ×ˢ B)) := by
    rw [space_pair_restrict_eq_prod] at hKm ⊢
    exact ((hu.aestronglyMeasurable.comp_fst.sub hu.aestronglyMeasurable.comp_snd).pow 2).mul hKm
  have hC1m : AEStronglyMeasurable C1 (volume.restrict (B ×ˢ B)) := by
    rw [space_pair_restrict_eq_prod] at hKm ⊢
    have hm : AEStronglyMeasurable eta (volume.restrict B) := heta.aestronglyMeasurable.restrict
    exact (((hm.comp_fst.pow 2).mul hP.aestronglyMeasurable.comp_fst).mul
      hN.aestronglyMeasurable.comp_snd).mul hKm
  have hC2m : AEStronglyMeasurable C2 (volume.restrict (B ×ˢ B)) := by
    rw [space_pair_restrict_eq_prod] at hKm ⊢
    have hm : AEStronglyMeasurable eta (volume.restrict B) := heta.aestronglyMeasurable.restrict
    exact (((hm.comp_snd.pow 2).mul hP.aestronglyMeasurable.comp_snd).mul
      hN.aestronglyMeasurable.comp_fst).mul hKm
  have hlocal : MemLocalEnergy s B B u := ⟨hu.aestronglyMeasurable.aemeasurable, hu, henergy⟩
  have hG := integrableOn_ball_gagliardo_sq hR hlocal
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hJbound (z : Space d × Space d) : |J z| ≤ Lambda * (gagliardoDifference s u z) ^ 2 := by
    by_cases hxy : z.1 = z.2
    · simp only [J, hxy, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, abs_zero]
      exact mul_nonneg hLambda0 (sq_nonneg _)
    · have hk := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
      have hj0 : 0 ≤ J z := mul_nonneg (sq_nonneg _) (hK0 z)
      rw [abs_of_nonneg hj0, gagliardoDifference_sq]
      exact (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans_eq (by ring)
  have hJi : IntegrableOn J (B ×ˢ B) volume :=
    (hG.const_mul Lambda).mono' hJm (Filter.Eventually.of_forall hJbound)
  have hC1bound (z : Space d × Space d) : C1 z ≤ J z := by
    have he : eta z.1 ^ 2 ≤ 1 := by nlinarith only [(hrange z.1).1, (hrange z.1).2]
    have hp := mixedCross_pn_le_sq (u z.1 - k) (u z.2 - k)
    have hsq : ((u z.1 - k) - (u z.2 - k)) ^ 2 = (u z.1 - u z.2) ^ 2 := by ring
    rw [hsq] at hp
    have hcut : eta z.1 ^ 2 * (P z.1 * N z.2) ≤ P z.1 * N z.2 :=
      mul_le_of_le_one_left (mul_nonneg (hp0 _) (hn0 _)) he
    have hnum : eta z.1 ^ 2 * P z.1 * N z.2 ≤ (u z.1 - u z.2) ^ 2 := by
      simpa only [mul_assoc] using hcut.trans hp
    exact mul_le_mul_of_nonneg_right hnum (hK0 z)
  have hC2bound (z : Space d × Space d) : C2 z ≤ J z := by
    have hs : C1 (z.2, z.1) = C2 z :=
      congrArg (fun q : ℝ => eta z.2 ^ 2 * P z.2 * N z.1 * q)
        (kernel_toReal_symm hK t z.2 z.1)
    have hj : J (z.2, z.1) = J z := by
      dsimp [J]
      rw [kernel_toReal_symm hK t z.2 z.1]
      ring
    exact hs.symm.le.trans ((hC1bound (z.2, z.1)).trans_eq hj)
  have hC1i : IntegrableOn C1 (B ×ˢ B) volume := hJi.mono' hC1m
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hC10 z)]
      exact hC1bound z)
  have hC2i : IntegrableOn C2 (B ×ˢ B) volume := hJi.mono' hC2m
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hC20 z)]
      exact hC2bound z)
  have hcoef (x y : Space d) (hx : x ∈ b) (hy : y ∈ b) (hxy : x ≠ y) :
      c ≤ (K t x y).toReal := by
    have hdist : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have htri := dist_triangle x x0 y
    rw [dist_comm x0 y] at htri
    have hdiam : ‖x - y‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      have hx' : dist x x0 < r := hx
      have hy' : dist y x0 < r := hy
      linarith only [htri, hx', hy']
    have hpower := Real.rpow_le_rpow (norm_nonneg (x - y)) hdiam
      (show 0 ≤ (d : ℝ) + 2 * s by positivity)
    have hd1 : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hdist _
    have hd2 : 0 < (2 * r) ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos (by positivity) _
    have hl : c ≤ lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      (div_le_div_iff₀ hd2 hd1).2 (mul_le_mul_of_nonneg_left hpower hlambda.le)
    exact hl.trans (kernel_toReal_bounds hK hlambda hLambda t hxy).1
  have hpoint1 (x : Space d) (hx : x ∈ b) (y : Space d) (hy : y ∈ b) :
      c * (P x * N y) ≤ C1 (x, y) := by
    by_cases hxy : x = y
    · subst y
      have hz : P x * N x = 0 := mixedCross_orthogonal (u x - k)
      have hzero : C1 (x, x) = 0 := by
        change eta x ^ 2 * P x * N x * (K t x x).toReal = 0
        rw [mul_assoc (eta x ^ 2) (P x) (N x), hz, mul_zero, zero_mul]
      rw [hzero, hz, mul_zero]
    · have hc := mul_le_mul_of_nonneg_right (hcoef x y hx hy hxy)
        (mul_nonneg (hp0 x) (hn0 y))
      simpa only [C1, hone x hx, one_pow, one_mul, mul_comm (K t x y).toReal] using hc
  have hpoint2 (x : Space d) (hx : x ∈ b) (y : Space d) (hy : y ∈ b) :
      c * (N x * P y) ≤ C2 (x, y) := by
    have hh := hpoint1 y hy x hx
    simpa only [C1, C2, kernel_toReal_symm hK t y x, mul_comm (P y) (N x)] using hh
  have hPi : Integrable P (volume.restrict b) := memLp_one_iff_integrable.mp
    ((hP.mono_measure (Measure.restrict_mono hbB le_rfl)).mono_exponent (by norm_num))
  have hNi : Integrable N (volume.restrict b) := memLp_one_iff_integrable.mp
    ((hN.mono_measure (Measure.restrict_mono hbB le_rfl)).mono_exponent (by norm_num))
  have hL1 := mixedCross_mass_integral_lower B b hb hbB c P N C1 hPi hNi hC1i hC10 hpoint1
  have hL2 := mixedCross_mass_integral_lower B b hb hbB c N P C2 hNi hPi hC2i hC20 hpoint2
  have hL2' : c * ((∫ x in b, P x) * ∫ y in b, N y) ≤ ∫ z in B ×ˢ B, C2 z := by
    simpa only [mul_comm (∫ x in b, N x) (∫ y in b, P y)] using hL2
  refine ⟨hC1i, hC2i, ?_⟩
  simpa only [B, b, P, N, C1, C2, c, mul_assoc] using mixedCross_half_sum _ _ _ hL1 hL2'

private theorem mixedCross_pair_integral {d : ℕ} (B : Set (Space d))
    (g : Space d × Space d → ℝ) (hg : IntegrableOn g (B ×ˢ B) volume) :
    (∫ z in B ×ˢ B, g z) = ∫ x in B, ∫ y in B, g (x, y) := by
  have hi : Integrable g ((volume.restrict B).prod (volume.restrict B)) := by
    rw [← space_pair_restrict_eq_prod]
    exact hg
  rw [space_pair_restrict_eq_prod]
  exact integral_prod _ hi

private theorem mixedCross_combine (A E Q C1 C2 M : ℝ)
    (hid : Q = A - E + C1 + C2) (hmass : M ≤ (1 / 2 : ℝ) * (C1 + C2)) :
    (1 / 2 : ℝ) * A + M ≤ (1 / 2 : ℝ) * Q + (1 / 2 : ℝ) * E := by
  linarith only [hid, hmass]

/-- The exact half-normalized cutoff inequality, conditional on integrability
of the three displayed regional densities. Both cross terms are derived and
retained through `cutoff_positivePart_identity`, and their mixed mass is
controlled by the preceding natural-data theorem. This adapter does NOT
assert that a merely Lipschitz cutoff has already discharged these three
integrability hypotheses. -/
theorem mixedCross_cutoff_coercivity_of_integrable {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} (hs0 : 0 < s) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x0 : Space d) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (u : Space d → ℝ) (hu : MemLp u 2 (volume.restrict (Metric.ball x0 R)))
    (henergy : fractionalEnergy s (Metric.ball x0 R) (Metric.ball x0 R) u < ∞)
    (k : ℝ) (eta : Space d → ℝ) (heta : Measurable eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.ball x0 r, eta x = 1)
    (hcut : IntegrableOn (fun z : Space d × Space d =>
      (eta z.1 * positivePart (u z.1 - k) - eta z.2 * positivePart (u z.2 - k)) ^ 2 *
        (K t z.1 z.2).toReal) (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume)
    (hraw : IntegrableOn (fun z : Space d × Space d =>
      (u z.1 - u z.2) * (eta z.1 ^ 2 * positivePart (u z.1 - k) -
        eta z.2 ^ 2 * positivePart (u z.2 - k)) * (K t z.1 z.2).toReal)
      (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume)
    (herror : IntegrableOn (fun z : Space d × Space d =>
      positivePart (u z.1 - k) * positivePart (u z.2 - k) *
        (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal)
      (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume) :
    (1 / 2 : ℝ) * (∫ x in Metric.ball x0 R, ∫ y in Metric.ball x0 R,
      (eta x * positivePart (u x - k) - eta y * positivePart (u y - k)) ^ 2 *
        (K t x y).toReal) +
      (lambda / (2 * r) ^ ((d : ℝ) + 2 * s)) *
        (∫ x in Metric.ball x0 r, positivePart (u x - k)) *
        (∫ y in Metric.ball x0 r, negativePart (u y - k)) ≤
    (1 / 2 : ℝ) * (∫ x in Metric.ball x0 R, ∫ y in Metric.ball x0 R,
      (u x - u y) * (eta x ^ 2 * positivePart (u x - k) -
        eta y ^ 2 * positivePart (u y - k)) * (K t x y).toReal) +
    (1 / 2 : ℝ) * (∫ x in Metric.ball x0 R, ∫ y in Metric.ball x0 R,
      positivePart (u x - k) * positivePart (u y - k) * (eta x - eta y) ^ 2 *
        (K t x y).toReal) := by
  let B : Set (Space d) := Metric.ball x0 R
  let P : Space d → ℝ := fun x => positivePart (u x - k)
  let N : Space d → ℝ := fun x => negativePart (u x - k)
  let A : Space d × Space d → ℝ := fun z =>
    (eta z.1 * P z.1 - eta z.2 * P z.2) ^ 2 * (K t z.1 z.2).toReal
  let E : Space d × Space d → ℝ := fun z =>
    P z.1 * P z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal
  let Q : Space d × Space d → ℝ := fun z =>
    (u z.1 - u z.2) * (eta z.1 ^ 2 * P z.1 - eta z.2 ^ 2 * P z.2) *
      (K t z.1 z.2).toReal
  let C1 : Space d × Space d → ℝ := fun z =>
    eta z.1 ^ 2 * P z.1 * N z.2 * (K t z.1 z.2).toReal
  let C2 : Space d × Space d → ℝ := fun z =>
    eta z.2 ^ 2 * P z.2 * N z.1 * (K t z.1 z.2).toReal
  have cross := mixedCross_regional_mass_lower_bound hd hs0 hK hlambda hLambda
    t x0 r R hr hrR u hu henergy k eta heta hrange hone
  have hpoint (z : Space d × Space d) : Q z = A z - E z + C1 z + C2 z := by
    have hid := cutoff_positivePart_identity (u z.1 - k) (u z.2 - k) (eta z.1) (eta z.2)
    have hdiff : (u z.1 - k) - (u z.2 - k) = u z.1 - u z.2 := by ring
    rw [hdiff] at hid
    have hm := congrArg (fun q : ℝ => q * (K t z.1 z.2).toReal) hid
    exact hm.trans (by dsimp [A, E, C1, C2, P, N]; ring)
  have hAi : Integrable A (volume.restrict (B ×ˢ B)) := hcut
  have hEi : Integrable E (volume.restrict (B ×ˢ B)) := herror
  have hC1i : Integrable C1 (volume.restrict (B ×ˢ B)) := cross.1
  have hC2i : Integrable C2 (volume.restrict (B ×ˢ B)) := cross.2.1
  have hi : (∫ z in B ×ˢ B, Q z) =
      (∫ z in B ×ˢ B, A z) - (∫ z in B ×ˢ B, E z) +
        (∫ z in B ×ˢ B, C1 z) + (∫ z in B ×ˢ B, C2 z) := by
    calc
      _ = ∫ z in B ×ˢ B, A z - E z + C1 z + C2 z :=
        integral_congr_ae (Filter.Eventually.of_forall hpoint)
      _ = _ := by
        have hsum := integral_add ((hAi.sub hEi).add hC1i) hC2i
        have hsum1 := integral_add (hAi.sub hEi) hC1i
        have hsub := integral_sub hAi hEi
        simp only [Pi.add_apply, Pi.sub_apply] at hsum hsum1 hsub
        rw [hsum, hsum1, hsub]
  have hfinal := mixedCross_combine _ _ _ _ _ _ hi cross.2.2
  rw [mixedCross_pair_integral B A hcut, mixedCross_pair_integral B Q hraw,
    mixedCross_pair_integral B E herror] at hfinal
  exact hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
