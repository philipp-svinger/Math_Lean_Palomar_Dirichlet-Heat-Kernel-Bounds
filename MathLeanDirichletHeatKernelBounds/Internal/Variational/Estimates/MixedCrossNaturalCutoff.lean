/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.MixedCrossCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Natural regional integrability for the mixed-sign cutoff inequality.
Only boundedness and Lipschitz regularity of the given cutoff are used. No
support or global energy assumption is needed for these regional integrals. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal NNReal

/-- The sum of the two cutoff-increment square densities is integrable.
The radial majorant is globalized using only the zero extension of local L²
data; the original function is never asserted to be globally L². -/
private theorem mixedNatural_increment_integrable {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x0 : Space d) (R delta Cchi : ℝ)
    (hdelta : 0 < delta) (hCchi : 0 ≤ Cchi)
    (v eta : Space d → ℝ)
    (hv : MemLp v 2 (volume.restrict (Metric.ball x0 R)))
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / delta)) eta) :
    IntegrableOn (fun z : Space d × Space d =>
      ((v z.1) ^ 2 + (v z.2) ^ 2) * (eta z.1 - eta z.2) ^ 2 *
        (K t z.1 z.2).toReal) (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume := by
  let B := Metric.ball x0 R
  let v0 : Space d → ℝ := B.indicator v
  let M : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let H : Space d × Space d → ℝ := fun z =>
    ((v z.1) ^ 2 + (v z.2) ^ 2) * M z
  let Q : Space d × Space d → ℝ := fun z =>
    ((v z.1) ^ 2 + (v z.2) ^ 2) * (eta z.1 - eta z.2) ^ 2 *
      (K t z.1 z.2).toReal
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hv0 : MemLp v0 2 volume := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hv
  have hf := integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hdelta hv0
  have hg := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hdelta hv0
  have hH : IntegrableOn H (B ×ˢ B) volume := by
    apply (hf.add hg).integrableOn.congr_fun _ (hB.prod hB)
    intro z hz
    simp only [Pi.add_apply, v0, Set.indicator_of_mem hz.1, Set.indicator_of_mem hz.2, H, M]
    ring
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hcoef : 0 ≤ Lambda * (Cchi ^ 2 + 1) :=
    mul_nonneg hLambda0 (by positivity)
  have hterm (x y : Space d) :
      (eta x - eta y) ^ 2 * (K t x y).toReal ≤
        Lambda * (Cchi ^ 2 + 1) * cutoffEnergyRadialMajorant s delta (x - y) := by
    by_cases hxy : x = y
    · subst y
      simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact mul_nonneg hcoef (cutoffEnergyRadialMajorant_nonneg s delta _)
    · have hk := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
      have hi := cutoff_increment_sq_div_le_majorant (s := s) hCchi hdelta eta hrange hlip x y
      calc
        _ ≤ (eta x - eta y) ^ 2 * (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
          mul_le_mul_of_nonneg_left hk (sq_nonneg _)
        _ = Lambda * ((eta x - eta y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
        _ ≤ Lambda * ((Cchi ^ 2 + 1) * cutoffEnergyRadialMajorant s delta (x - y)) :=
          mul_le_mul_of_nonneg_left hi hLambda0
        _ = _ := by ring
  have hQm : AEStronglyMeasurable Q (volume.restrict (B ×ˢ B)) := by
    have hk : AEStronglyMeasurable
        (fun z : Space d × Space d => (K t z.1 z.2).toReal)
        (volume.restrict (B ×ˢ B)) :=
      (kernel_toReal_measurable_fixedTime hK t).aestronglyMeasurable.restrict
    have he : AEStronglyMeasurable eta (volume.restrict B) :=
      hlip.continuous.measurable.aestronglyMeasurable.restrict
    rw [space_pair_restrict_eq_prod] at hk ⊢
    exact (((hv.aestronglyMeasurable.comp_fst.pow 2).add
      (hv.aestronglyMeasurable.comp_snd.pow 2)).mul
      ((he.comp_fst.sub he.comp_snd).pow 2)).mul hk
  apply (hH.const_mul (Lambda * (Cchi ^ 2 + 1))).mono' hQm
  filter_upwards [] with z
  have hsum : 0 ≤ (v z.1) ^ 2 + (v z.2) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hQ0 : 0 ≤ Q z := mul_nonneg (mul_nonneg hsum (sq_nonneg _)) ENNReal.toReal_nonneg
  rw [Real.norm_eq_abs, abs_of_nonneg hQ0]
  calc
    Q z = ((v z.1) ^ 2 + (v z.2) ^ 2) *
        ((eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal) := by dsimp [Q]; ring
    _ ≤ ((v z.1) ^ 2 + (v z.2) ^ 2) *
        (Lambda * (Cchi ^ 2 + 1) * M z) :=
      mul_le_mul_of_nonneg_left (hterm z.1 z.2) hsum
    _ = Lambda * (Cchi ^ 2 + 1) * H z := by dsimp [H]; ring

/-- Regional square differences paired with the actual kernel are integrable,
including its possibly infinite diagonal (where the difference vanishes). -/
private theorem mixedNatural_square_integrable {d : ℕ}
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x0 : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ) (hv : MemLp v 2 (volume.restrict (Metric.ball x0 R)))
    (he : fractionalEnergy s (Metric.ball x0 R) (Metric.ball x0 R) v < ∞) :
    IntegrableOn (fun z : Space d × Space d =>
      (v z.1 - v z.2) ^ 2 * (K t z.1 z.2).toReal)
      (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume := by
  let B := Metric.ball x0 R
  let J : Space d × Space d → ℝ := fun z =>
    (v z.1 - v z.2) ^ 2 * (K t z.1 z.2).toReal
  have hlocal : MemLocalEnergy s B B v := ⟨hv.aestronglyMeasurable.aemeasurable, hv, he⟩
  have hG := integrableOn_ball_gagliardo_sq hR hlocal
  have hm : AEStronglyMeasurable J (volume.restrict (B ×ˢ B)) := by
    have hk : AEStronglyMeasurable
        (fun z : Space d × Space d => (K t z.1 z.2).toReal)
        (volume.restrict (B ×ˢ B)) :=
      (kernel_toReal_measurable_fixedTime hK t).aestronglyMeasurable.restrict
    rw [space_pair_restrict_eq_prod] at hk ⊢
    exact ((hv.aestronglyMeasurable.comp_fst.sub hv.aestronglyMeasurable.comp_snd).pow 2).mul hk
  apply (hG.const_mul Lambda).mono' hm
  filter_upwards [] with z
  by_cases hxy : z.1 = z.2
  · simp only [J, hxy, sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, Real.norm_eq_abs, abs_zero]
    exact mul_nonneg (hlambda.le.trans hLambda) (sq_nonneg _)
  · have hk := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
    have hJ0 : 0 ≤ J z := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hJ0, gagliardoDifference_sq]
    exact (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans_eq (by ring)

/-- All three regional densities in the mixed-sign cutoff identity are
integrable from local L² and regional energy, for every real level. -/
theorem mixedCross_cutoff_densities_integrable {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x0 : Space d) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (u : Space d → ℝ) (hu : MemLp u 2 (volume.restrict (Metric.ball x0 R)))
    (henergy : fractionalEnergy s (Metric.ball x0 R) (Metric.ball x0 R) u < ∞)
    (k : ℝ) (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.ball x0 r, eta x = 1)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (R - r))) eta) :
    IntegrableOn (fun z : Space d × Space d =>
      (eta z.1 * positivePart (u z.1 - k) - eta z.2 * positivePart (u z.2 - k)) ^ 2 *
        (K t z.1 z.2).toReal) (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume ∧
    IntegrableOn (fun z : Space d × Space d =>
      (u z.1 - u z.2) * (eta z.1 ^ 2 * positivePart (u z.1 - k) -
        eta z.2 ^ 2 * positivePart (u z.2 - k)) * (K t z.1 z.2).toReal)
      (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume ∧
    IntegrableOn (fun z : Space d × Space d =>
      positivePart (u z.1 - k) * positivePart (u z.2 - k) *
        (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal)
      (Metric.ball x0 R ×ˢ Metric.ball x0 R) volume := by
  let B := Metric.ball x0 R
  let P : Space d → ℝ := fun x => positivePart (u x - k)
  let N : Space d → ℝ := fun x => negativePart (u x - k)
  let J : Space d × Space d → ℝ := fun z => (P z.1 - P z.2) ^ 2 * (K t z.1 z.2).toReal
  let Q : Space d × Space d → ℝ := fun z =>
    ((P z.1) ^ 2 + (P z.2) ^ 2) * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal
  let A : Space d × Space d → ℝ := fun z =>
    (eta z.1 * P z.1 - eta z.2 * P z.2) ^ 2 * (K t z.1 z.2).toReal
  let E : Space d × Space d → ℝ := fun z =>
    P z.1 * P z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal
  let Raw : Space d × Space d → ℝ := fun z =>
    (u z.1 - u z.2) * (eta z.1 ^ 2 * P z.1 - eta z.2 ^ 2 * P z.2) *
      (K t z.1 z.2).toReal
  let C1 : Space d × Space d → ℝ := fun z =>
    eta z.1 ^ 2 * P z.1 * N z.2 * (K t z.1 z.2).toReal
  let C2 : Space d × Space d → ℝ := fun z =>
    eta z.2 ^ 2 * P z.2 * N z.1 * (K t z.1 z.2).toReal
  have hR : 0 < R := hr.trans hrR
  let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hshift : MemLp (fun x => u x - k) 2 (volume.restrict B) := hu.sub (memLp_const k)
  have hP : MemLp P 2 (volume.restrict B) :=
    positivePart_lipschitz.comp_memLp (by simp [positivePart]) hshift
  have hPE : fractionalEnergy s B B P < ∞ := by
    have he := fractionalEnergy_levelPositivePart_le s B B u k
    have he' : fractionalEnergy s B B P ≤ fractionalEnergy s B B u := by
      simpa only [P, Function.comp_def, levelPositivePart, positivePart] using he
    exact he'.trans_lt henergy
  have hJi : IntegrableOn J (B ×ˢ B) volume :=
    mixedNatural_square_integrable hK hlambda hLambda t x0 R hR P hP hPE
  have hQi : IntegrableOn Q (B ×ˢ B) volume :=
    mixedNatural_increment_integrable hd hs0 hs1 hK hlambda hLambda t x0 R
      (R - r) Cchi (sub_pos.mpr hrR) hCchi P eta hP hrange hlip
  have heta : Measurable eta := hlip.continuous.measurable
  have hKm : AEStronglyMeasurable (fun z : Space d × Space d => (K t z.1 z.2).toReal)
      (volume.restrict (B ×ˢ B)) :=
    (kernel_toReal_measurable_fixedTime hK t).aestronglyMeasurable.restrict
  have hAm : AEStronglyMeasurable A (volume.restrict (B ×ˢ B)) := by
    have hm : AEStronglyMeasurable eta (volume.restrict B) := heta.aestronglyMeasurable.restrict
    rw [space_pair_restrict_eq_prod] at hKm ⊢
    exact (((hm.comp_fst.mul hP.aestronglyMeasurable.comp_fst).sub
      (hm.comp_snd.mul hP.aestronglyMeasurable.comp_snd)).pow 2).mul hKm
  have hEm : AEStronglyMeasurable E (volume.restrict (B ×ˢ B)) := by
    have hm : AEStronglyMeasurable eta (volume.restrict B) := heta.aestronglyMeasurable.restrict
    rw [space_pair_restrict_eq_prod] at hKm ⊢
    exact ((hP.aestronglyMeasurable.comp_fst.mul hP.aestronglyMeasurable.comp_snd).mul
      ((hm.comp_fst.sub hm.comp_snd).pow 2)).mul hKm
  have hAi : IntegrableOn A (B ×ˢ B) volume := by
    apply ((hJi.const_mul 2).add (hQi.const_mul 2)).mono' hAm
    filter_upwards [] with z
    have hK0 : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
    have hA0 : 0 ≤ A z := mul_nonneg (sq_nonneg _) hK0
    rw [Real.norm_eq_abs, abs_of_nonneg hA0]
    have hnum := cutoff_product_sq_le (P z.1) (P z.2) (eta z.1) (eta z.2)
      1 |eta z.1 - eta z.2|
      (by rw [abs_of_nonneg (hrange z.1).1]; exact (hrange z.1).2) le_rfl
    simp only [one_pow, mul_one, sq_abs] at hnum
    have hscaled := mul_le_mul_of_nonneg_right hnum hK0
    have hrest := mul_nonneg
      (mul_nonneg (sq_nonneg (P z.1)) (sq_nonneg (eta z.1 - eta z.2))) hK0
    dsimp [A, J, Q]
    nlinarith only [hscaled, hrest]
  have hEi : IntegrableOn E (B ×ˢ B) volume := by
    apply hQi.mono' hEm
    filter_upwards [] with z
    have hP0 (x : Space d) : 0 ≤ P x := le_max_right _ _
    have hE0 : 0 ≤ E z := mul_nonneg
      (mul_nonneg (mul_nonneg (hP0 _) (hP0 _)) (sq_nonneg _)) ENNReal.toReal_nonneg
    rw [Real.norm_eq_abs, abs_of_nonneg hE0]
    have hprod : P z.1 * P z.2 ≤ (P z.1) ^ 2 + (P z.2) ^ 2 := by
      nlinarith only [sq_nonneg (P z.1 - P z.2), sq_nonneg (P z.1), sq_nonneg (P z.2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprod (sq_nonneg _)) ENNReal.toReal_nonneg
  have cross := mixedCross_regional_mass_lower_bound hd hs0 hK hlambda hLambda
    t x0 r R hr hrR u hu henergy k eta heta hrange hone
  have hpoint (z : Space d × Space d) : Raw z = A z - E z + C1 z + C2 z := by
    have hid := cutoff_positivePart_identity (u z.1 - k) (u z.2 - k) (eta z.1) (eta z.2)
    have hdiff : (u z.1 - k) - (u z.2 - k) = u z.1 - u z.2 := by ring
    rw [hdiff] at hid
    have hm := congrArg (fun q : ℝ => q * (K t z.1 z.2).toReal) hid
    exact hm.trans (by dsimp [Raw, A, E, C1, C2, P, N]; ring)
  have hRaw : IntegrableOn Raw (B ×ˢ B) volume :=
    (((hAi.sub hEi).add cross.1).add cross.2.1).congr
      (Filter.Eventually.of_forall fun z => (hpoint z).symm)
  exact ⟨hAi, hRaw, hEi⟩

/-- The natural-data, half-normalized regional cutoff coercivity inequality.
The two mixed-sign terms yield the exact coefficient `lambda / (2*r)^(d+2*s)`.
All density integrabilities are derived; the level is an arbitrary real number.
This is a spatial inequality, without a time-PDE or Hölder conclusion. -/
theorem mixedCross_cutoff_coercivity {d : ℕ} (hd : 0 < d)
    {s lambda Lambda : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x0 : Space d) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
    (u : Space d → ℝ) (hu : MemLp u 2 (volume.restrict (Metric.ball x0 R)))
    (henergy : fractionalEnergy s (Metric.ball x0 R) (Metric.ball x0 R) u < ∞)
    (k : ℝ) (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.ball x0 r, eta x = 1)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (R - r))) eta) :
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
  have hi := mixedCross_cutoff_densities_integrable hd hs0 hs1 hK hlambda hLambda
    t x0 r R hr hrR u hu henergy k eta hrange hone Cchi hCchi hlip
  exact mixedCross_cutoff_coercivity_of_integrable hd hs0 hK hlambda hLambda
    t x0 r R hr hrR u hu henergy k eta hlip.continuous.measurable hrange hone
    hi.1 hi.2.1 hi.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
