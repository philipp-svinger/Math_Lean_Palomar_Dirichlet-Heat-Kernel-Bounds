/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelDifference
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelNearEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Separated spatial kernel estimates and integrability for frozen-kernel errors. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

private theorem frozenKernel_exterior_separation {x₀ x y : Space d} {R : ℝ}
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2)) (hRsmall : R ≤ 1 / 8)
    (hx : x ∈ ball x₀ R) (hy : y ∈ (ball (0 : Space d) 1)ᶜ) :
    ‖y‖ ≤ 4 * ‖x - y‖ := by
  let B := ball x₀ R
  let Y := (ball (0 : Space d) 1)ᶜ
  change x ∈ B at hx
  change y ∈ Y at hy
  have hx₀norm : ‖x₀‖ < 1 / 2 := by
    simpa only [mem_ball, dist_zero_right] using hx₀
  have hxcenter : ‖x - x₀‖ < R := by
    simpa only [B, mem_ball, dist_eq_norm] using hx
  have hxnorm : ‖x‖ < 5 / 8 := by
    calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ < 5 / 8 := by linarith
  have hyNorm : 1 ≤ ‖y‖ := by
    simpa only [Y, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy
  have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    calc
      ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
  have hxnormLe : ‖x‖ ≤ (5 / 8 : ℝ) * ‖y‖ := by
    have hscaled : (5 / 8 : ℝ) ≤ (5 / 8 : ℝ) * ‖y‖ := by
      nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 8)
        (sub_nonneg.mpr hyNorm)]
    exact (le_of_lt hxnorm).trans hscaled
  have hdist : (3 / 8 : ℝ) * ‖y‖ ≤ ‖x - y‖ := by
    linarith
  nlinarith [norm_nonneg (x - y)]

theorem frozenKernel_exterior_radial_integrals (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    let q : ℝ := (d : ℝ) + 2 * s
    let Y := (ball (0 : Space d) 1)ᶜ
    let μy := (volume : Measure (Space d)).restrict Y
    let Hrad : Space d → ℝ := fun y => ‖y‖ ^ (-q)
    Integrable Hrad μy ∧
      (∫ y, Hrad y ∂μy) = (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) := by
  intro q Y μy Hrad
  let unitVol := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let Crad := (d : ℝ) * unitVol / (2 * s)
  have ha : -((d : ℝ) + 2 * s) < -(d : ℝ) := by
    linarith
  have hRadialInt : Integrable Hrad μy := by
    simpa only [IntegrableOn, Hrad, μy, Y, q, sub_zero] using
      (integrableOn_norm_rpow_compl_ball hd ha (0 : Space d)
        (R := 1) (by norm_num))
  have hRadialIntegral : (∫ y, Hrad y ∂μy) = Crad := by
    calc
      (∫ y, Hrad y ∂μy) =
          ∫ y : Space d in (ball (0 : Space d) 1)ᶜ,
            ‖y - (0 : Space d)‖ ^ (-((d : ℝ) + 2 * s)) := by
        simp only [Hrad, μy, Y, q, sub_zero]
      _ = (d : ℝ) * unitVol *
            (1 ^ ((d : ℝ) + -((d : ℝ) + 2 * s)) /
              (-(d : ℝ) - -((d : ℝ) + 2 * s))) := by
        rw [integral_norm_rpow_compl_ball hd ha
          (0 : Space d) (R := 1) (by norm_num)]
      _ = Crad := by
        dsimp [Crad, unitVol]
        rw [Real.one_rpow]
        have hden : -(d : ℝ) - -((d : ℝ) + 2 * s) = 2 * s := by ring
        rw [hden]
        ring
  exact ⟨hRadialInt, hRadialIntegral⟩

theorem frozenKernel_exterior_difference_bound {s lambda Lambda R t₀ t : ℝ}
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hLambda : 0 ≤ Lambda) (hq : 0 ≤ (d : ℝ) + 2 * s)
    {x₀ x y : Space d}
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2)) (hRsmall : R ≤ 1 / 8)
    (hx : x ∈ ball x₀ R) (hy : y ∈ (ball (0 : Space d) 1)ᶜ) :
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤
      Lambda * 4 ^ ((d : ℝ) + 2 * s) * ‖y‖ ^ (-((d : ℝ) + 2 * s)) := by
  let q : ℝ := (d : ℝ) + 2 * s
  let Hrad : Space d → ℝ := fun y => ‖y‖ ^ (-q)
  change _ ≤ Lambda * 4 ^ q * Hrad y
  have hxy := frozenKernel_exterior_separation hx₀ hRsmall hx hy
  have hxyNe : x ≠ y := by
    intro hEq
    have hdistZero : ‖x - y‖ = 0 := by rw [hEq, sub_self, norm_zero]
    rw [hdistZero] at hxy
    have hyNorm : 1 ≤ ‖y‖ := by
      simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy
    linarith
  have hdistPos : 0 < ‖x - y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hxyNe)
  have hyPos : 0 < ‖y‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by
    simpa only [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy)
  have hdiffPow : 0 < ‖x - y‖ ^ q :=
    Real.rpow_pos_of_pos hdistPos _
  have hyPow : 0 < ‖y‖ ^ q := Real.rpow_pos_of_pos hyPos _
  have hpowGeom : ‖y‖ ^ q ≤ 4 ^ q * ‖x - y‖ ^ q := by
    calc
      ‖y‖ ^ q ≤ (4 * ‖x - y‖) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) hxy hq
      _ = 4 ^ q * ‖x - y‖ ^ q := by
        rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
  have hrecip : 1 / ‖x - y‖ ^ q ≤ 4 ^ q / ‖y‖ ^ q := by
    exact (div_le_div_iff₀ hdiffPow hyPow).2
      (by simpa only [one_mul] using hpowGeom)
  have hkernel := frozenKernel_difference_le_uniform
    hK hLambda t₀ t x₀ x y hxyNe
  calc
    |(frozenKernel K t₀ x₀ t x y).toReal - (K t x y).toReal| ≤ Lambda / ‖x - y‖ ^ q := by
      simpa only [q] using hkernel
    _ = Lambda * (1 / ‖x - y‖ ^ q) := by ring
    _ ≤ Lambda * (4 ^ q / ‖y‖ ^ q) :=
      mul_le_mul_of_nonneg_left hrecip hLambda
    _ = Lambda * 4 ^ q * Hrad y := by
      dsimp [Hrad]
      rw [Real.rpow_neg (norm_nonneg _) q]
      ring

theorem frozenKernel_exterior_aestronglyMeasurable
    (u w : Space d → ℝ) (delta : Space d × Space d → ℝ) {P : Set (Space d × Space d)}
    (hu : AEMeasurable u volume) (hw : AEMeasurable w volume)
    (hdeltaMeas : Measurable delta) :
    AEStronglyMeasurable (fun z => |u z.1 - u z.2| * |w z.1| * |delta z|)
      ((volume : Measure (Space d × Space d)).restrict P) := by
  let μ := (volume : Measure (Space d × Space d)).restrict P
  let F : Space d × Space d → ℝ := fun z => |u z.1 - u z.2| * |w z.1| * |delta z|
  change AEStronglyMeasurable F μ
  let u' : Space d → ℝ := hu.mk u
  let w' : Space d → ℝ :=
    hw.mk w
  have huPair : ∀ᵐ z ∂μ,
      u z.1 = u' z.1 ∧ u z.2 = u' z.2 := by
    have h := ae_pair_of_ae hu.ae_eq_mk hu.ae_eq_mk
    rw [← space_pair_volume_eq_prod] at h
    exact ae_restrict_of_ae h
  have hwPair : ∀ᵐ z ∂μ, w z.1 = w' z.1 := by
    have h := ae_pair_of_ae
      (hw.ae_eq_mk)
      (Filter.EventuallyEq.rfl : (fun x : Space d => x) =ᵐ[
        (volume : Measure (Space d))] fun x => x)
    rw [← space_pair_volume_eq_prod] at h
    have h' := ae_restrict_of_ae (s := P) h
    filter_upwards [h'] with z hz
    exact hz.1
  let Frep : Space d × Space d → ℝ := fun z =>
    |u' z.1 - u' z.2| * |w' z.1| * |delta z|
  have hFrepMeas : Measurable Frep := by
    dsimp [Frep]
    exact ((continuous_abs.measurable.comp
      ((hu.measurable_mk.comp measurable_fst).sub
        (hu.measurable_mk.comp measurable_snd))).mul
      (continuous_abs.measurable.comp
        (hw.measurable_mk.comp
          measurable_fst))).mul
      (continuous_abs.measurable.comp hdeltaMeas)
  have hFrepEq : F =ᵐ[μ] Frep := by
    filter_upwards [huPair, hwPair] with z huEq hwEq
    simp [F, Frep, huEq.1, huEq.2, hwEq]
  exact hFrepMeas.aestronglyMeasurable.congr hFrepEq.symm

theorem frozenKernel_prod_integrable_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μx : Measure X} {μy : Measure Y} [SFinite μx] [SFinite μy]
    {F : X × Y → ℝ} {G : X → ℝ} {H : Y → ℝ} {c : ℝ}
    (hGint : Integrable G μx) (hHint : Integrable H μy)
    (hFmeas : AEStronglyMeasurable F (μx.prod μy))
    (hFnonneg : ∀ z, 0 ≤ F z)
    (hPointwise : ∀ᵐ z ∂μx.prod μy, F z ≤ c * (G z.1 * H z.2)) :
    Integrable F (μx.prod μy) ∧
      (∫ z, F z ∂μx.prod μy) ≤ c * ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := by
  let M : X × Y → ℝ := fun z => c * (G z.1 * H z.2)
  have hMInt : Integrable M (μx.prod μy) := (hGint.mul_prod hHint).const_mul c
  have hFint : Integrable F (μx.prod μy) := by
    apply Integrable.mono' hMInt hFmeas
    filter_upwards [hPointwise] with z hzF
    rw [Real.norm_eq_abs, abs_of_nonneg (hFnonneg z)]
    exact hzF
  have hMIntegral : (∫ z, M z ∂μx.prod μy) =
      c * ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := by
    dsimp only [M]
    rw [integral_const_mul, integral_prod_mul]
  exact ⟨hFint, (integral_mono_ae hFint hMInt hPointwise).trans_eq hMIntegral⟩

theorem frozenKernel_exterior_young_budget {s R epsilon A Lambda U Ew I : ℝ}
    (d : ℕ) (hR : 0 < R) (hepsilon : 0 < epsilon) (hEwNonneg : 0 ≤ Ew)
    (hbase : I ≤ (A / 2) * (Lambda * U * R ^ ((d : ℝ) / 2 + s)) * Real.sqrt Ew) :
    2 * I ≤ epsilon * Ew +
      ((A ^ 2 / 4) * Lambda ^ 2 / epsilon) * R ^ ((d : ℝ) + 2 * s) * U ^ 2 := by
  have hRadiusSq :
      (R ^ ((d : ℝ) / 2 + s)) ^ 2 = R ^ ((d : ℝ) + 2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    ring
  have hdataSq : (Lambda * U * R ^ ((d : ℝ) / 2 + s)) ^ 2 =
      Lambda ^ 2 * U ^ 2 * R ^ ((d : ℝ) + 2 * s) := by
    rw [mul_pow, mul_pow, hRadiusSq]
  have hYoung := nearYoung_product_le epsilon A
    (Lambda * U * R ^ ((d : ℝ) / 2 + s)) (Real.sqrt Ew) hepsilon
  calc
    2 * I ≤ 2 * ((A / 2) *
        (Lambda * U * R ^ ((d : ℝ) / 2 + s)) * Real.sqrt Ew) :=
      mul_le_mul_of_nonneg_left hbase (by norm_num)
    _ = A * (Lambda * U * R ^ ((d : ℝ) / 2 + s)) * Real.sqrt Ew := by ring
    _ ≤ epsilon * (Real.sqrt Ew) ^ 2 +
        (A ^ 2 * (Lambda * U * R ^ ((d : ℝ) / 2 + s)) ^ 2) /
          (4 * epsilon) := hYoung
    _ = epsilon * Ew +
        ((A ^ 2 / 4) * Lambda ^ 2 / epsilon) *
          R ^ ((d : ℝ) + 2 * s) * U ^ 2 := by
      rw [Real.sq_sqrt hEwNonneg, hdataSq]
      field_simp [ne_of_gt hepsilon]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
