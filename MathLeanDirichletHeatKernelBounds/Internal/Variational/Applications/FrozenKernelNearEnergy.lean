/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelDifference
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! The actual spatial near-field Young estimate for the difference between
the literal frozen kernel and the original kernel. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- The algebraic identity between a product of raw differences and the two
totalized Gagliardo differences. The diagonal is treated before any division. -/
theorem gagliardoDifference_product_identity (s : ℝ) (v w : Space d → ℝ)
    (z : Space d × Space d) :
    (v z.1 - v z.2) * (w z.1 - w z.2) =
      gagliardoDifference s v z * gagliardoDifference s w z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
  by_cases h : z.1 = z.2
  · simp [h, gagliardoDifference]
  · have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hp : 0 < ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s) :=
      Real.rpow_pos_of_pos hn _
    rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
        (‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn)]
      congr 1
      ring]
    simp only [gagliardoDifference]
    field_simp

/-- Young's inequality in the coefficient form used by the near-field estimate. -/
theorem nearYoung_product_le (epsilon c a b : ℝ) (hepsilon : 0 < epsilon) :
    c * a * b ≤ epsilon * b ^ 2 + (c ^ 2 * a ^ 2) / (4 * epsilon) := by
  have hsquare : 0 ≤ (2 * epsilon * b - c * a) ^ 2 := sq_nonneg _
  have hmul : (c * a * b - epsilon * b ^ 2) * (4 * epsilon) ≤ c ^ 2 * a ^ 2 := by
    nlinarith [hsquare]
  have hdiv : c * a * b - epsilon * b ^ 2 ≤
      (c ^ 2 * a ^ 2) / (4 * epsilon) :=
    (le_div_iff₀ (by positivity : 0 < 4 * epsilon)).2 hmul
  nlinarith [hdiv]

/-- The unnormalized actual absolute near-field kernel-difference integrand is
integrable and satisfies the quantitative Young bound from regional energy of
`u` and full-space energy of `w`. This is the spatial `I₁` estimate only. -/
theorem frozenKernel_nearDifference_young_integral
    {s alpha lambda Lambda : ℝ} {K : Kernel d}
    (hs : 0 < s) (halpha : 0 ≤ alpha) (hLambda : 0 ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hHolder : IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K)
    (t₀ t : ℝ) (x₀ : Space d) (R epsilon : ℝ)
    (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (ht : t ∈ Ioo (t₀ - R ^ (2 * s)) t₀)
    (hepsilon : 0 < epsilon)
    (u w : Space d → ℝ)
    (hu : MemLocalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) u)
    (hw : MemHs s w) :
    Integrable (fun z : Space d × Space d =>
      |(u z.1 - u z.2) * (w z.1 - w z.2) *
        ((frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal)|)
      ((volume : Measure (Space d × Space d)).restrict
        (ball x₀ (2 * R) ×ˢ ball x₀ (2 * R))) ∧
    (∫ z in ball x₀ (2 * R) ×ˢ ball x₀ (2 * R),
      |(u z.1 - u z.2) * (w z.1 - w z.2) *
        ((frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal)|) ≤
      epsilon * (∫ z : Space d × Space d, (gagliardoDifference s w z) ^ 2) +
        (((Lambda * (2 ^ alpha + 1)) ^ 2) / (4 * epsilon)) *
          R ^ (2 * alpha) *
          (∫ z in ball x₀ (2 * R) ×ˢ ball x₀ (2 * R),
            (gagliardoDifference s u z) ^ 2) := by
  let B : Set (Space d) := ball x₀ (2 * R)
  let P : Set (Space d × Space d) := B ×ˢ B
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict P
  let F : Space d × Space d → ℝ := fun z =>
    (u z.1 - u z.2) * (w z.1 - w z.2) *
      ((frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal)
  let C₀ : ℝ := Lambda * (2 ^ alpha + 1)
  let C : ℝ := C₀ * R ^ alpha
  let Cenergy : ℝ := (C₀ ^ 2 / (4 * epsilon)) * R ^ (2 * alpha)
  have hEset : energyInteraction B B = P := by simp [energyInteraction_eq_cross, P]
  have huG : MemLp (gagliardoDifference s u) 2 μ := by
    simpa only [hEset, B, μ, P] using
      (memLp_gagliardo_localInteraction s B B hu.1 hu.2.2)
  have hwGglobal : MemLp (gagliardoDifference s w) 2
      (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hwG : MemLp (gagliardoDifference s w) 2 μ :=
    hwGglobal.mono_measure Measure.restrict_le_self
  have hprod : Integrable (fun z : Space d × Space d =>
      gagliardoDifference s u z * gagliardoDifference s w z) μ := by
    simpa only [hEset, B, μ, P] using
      (localEnergy_nearDifference_integrable s B B u w hu hw)
  let u' : Space d → ℝ := hu.1.mk u
  let w' : Space d → ℝ := hw.1.aestronglyMeasurable.aemeasurable.mk w
  have hupair : ∀ᵐ z ∂μ, u z.1 = u' z.1 ∧ u z.2 = u' z.2 := by
    simpa only [μ, P, B] using
      (ae_pair_of_ae_restrict hu.1.ae_eq_mk hu.1.ae_eq_mk)
  have hwpair : ∀ᵐ z ∂μ, w z.1 = w' z.1 ∧ w z.2 = w' z.2 := by
    have h := ae_pair_of_ae
      (hw.1.aestronglyMeasurable.aemeasurable.ae_eq_mk)
      (hw.1.aestronglyMeasurable.aemeasurable.ae_eq_mk)
    rw [← space_pair_volume_eq_prod] at h
    exact ae_restrict_of_ae h
  have hkernelDiffMeas : Measurable (fun z : Space d × Space d =>
      (frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal) := by
    exact (kernel_toReal_measurable_fixedTime
      (frozenKernel_isElliptic hK t₀ x₀) t).sub
      (kernel_toReal_measurable_fixedTime hK t)
  have heq : F =ᵐ[μ] (fun z : Space d × Space d =>
      (u' z.1 - u' z.2) * (w' z.1 - w' z.2) *
        ((frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal)) := by
    filter_upwards [hupair, hwpair] with z huPair hwPair
    simp [F, huPair.1, huPair.2, hwPair.1, hwPair.2]
  have hmeasRep : Measurable (fun z : Space d × Space d =>
      (u' z.1 - u' z.2) * (w' z.1 - w' z.2) *
        ((frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal)) := by
    exact (((hu.1.measurable_mk.comp measurable_fst).sub
      (hu.1.measurable_mk.comp measurable_snd)).mul
        ((hw.1.aestronglyMeasurable.aemeasurable.measurable_mk.comp
          measurable_fst).sub
        (hw.1.aestronglyMeasurable.aemeasurable.measurable_mk.comp
          measurable_snd))).mul hkernelDiffMeas
  have hmeas : AEStronglyMeasurable F μ := hmeasRep.aestronglyMeasurable.congr heq.symm
  have hmajor : Integrable (fun z : Space d × Space d =>
      C * |gagliardoDifference s u z * gagliardoDifference s w z|) μ := by
    exact hprod.abs.const_mul C
  have hpoint : ∀ z ∈ P, ‖F z‖ ≤
      C * |gagliardoDifference s u z * gagliardoDifference s w z| := by
    intro z hz
    rcases hz with ⟨hx, hy⟩
    by_cases hxy : z.1 = z.2
    · simp [F, hxy, gagliardoDifference]
    · have hnorm : 0 < ‖z.1 - z.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hden : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos hnorm _
      have hkernel := frozenKernel_difference_le_on_nearBall
        hs halpha hLambda hK hHolder t₀ t x₀ z.1 z.2 R hR hRsmall
        ht₀ hx₀ ht hx hy hxy
      have hkernelScaled :
          ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
            |(frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal| ≤ C := by
        calc
          _ ≤ ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
              (Lambda * (2 ^ alpha + 1) * R ^ alpha /
                ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_left hkernel hden.le
          _ = C := by
            dsimp [C, C₀]
            field_simp [ne_of_gt hden]
      have hid := gagliardoDifference_product_identity s u w z
      calc
        ‖F z‖ = |gagliardoDifference s u z * gagliardoDifference s w z *
            ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
              ((frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal)| := by
          rw [Real.norm_eq_abs]
          dsimp [F]
          rw [hid]
        _ = (|gagliardoDifference s u z| * |gagliardoDifference s w z|) *
              (‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
                |(frozenKernel K t₀ x₀ t z.1 z.2).toReal -
                  (K t z.1 z.2).toReal|) := by
          simp only [abs_mul, abs_of_pos hden]
          ring
        _ ≤ (|gagliardoDifference s u z| * |gagliardoDifference s w z|) * C :=
          mul_le_mul_of_nonneg_left hkernelScaled
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = C * |gagliardoDifference s u z * gagliardoDifference s w z| := by
          rw [abs_mul]
          ring
  have hF : Integrable F μ := by
    apply Integrable.mono' hmajor hmeas
    filter_upwards [ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)] with z hz
    exact hpoint z hz
  have hRpow : (R ^ alpha) ^ 2 = R ^ (2 * alpha) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    ring
  have hyoungPoint : ∀ᵐ z ∂μ, |F z| ≤
      epsilon * (gagliardoDifference s w z) ^ 2 +
        Cenergy * (gagliardoDifference s u z) ^ 2 := by
    filter_upwards [ae_restrict_mem
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)] with z hz
    have hbase := hpoint z hz
    calc
      |F z| ≤ C * (|gagliardoDifference s u z| *
          |gagliardoDifference s w z|) := by
        simpa only [Real.norm_eq_abs, abs_mul] using hbase
      _ = (Lambda * (2 ^ alpha + 1)) *
          (R ^ alpha * |gagliardoDifference s u z|) *
          |gagliardoDifference s w z| := by
        dsimp [C, C₀]
        ring
      _ ≤ epsilon * |gagliardoDifference s w z| ^ 2 +
          ((Lambda * (2 ^ alpha + 1)) ^ 2 *
            (R ^ alpha * |gagliardoDifference s u z|) ^ 2) / (4 * epsilon) :=
        nearYoung_product_le epsilon
          (Lambda * (2 ^ alpha + 1))
          (R ^ alpha * |gagliardoDifference s u z|)
          (|gagliardoDifference s w z|) hepsilon
      _ = epsilon * (gagliardoDifference s w z) ^ 2 +
          Cenergy * (gagliardoDifference s u z) ^ 2 := by
        dsimp [Cenergy, C₀]
        simp only [mul_pow, sq_abs, hRpow]
        ring
  have hwSq : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2)
      (volume : Measure (Space d × Space d)) := hwGglobal.integrable_sq
  have hwSqOn : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s w z) ^ 2) μ := hwG.integrable_sq
  have huSqOn : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s u z) ^ 2) μ := huG.integrable_sq
  have hYoungIntegrable : Integrable (fun z : Space d × Space d =>
      epsilon * (gagliardoDifference s w z) ^ 2 +
        Cenergy * (gagliardoDifference s u z) ^ 2) μ :=
    (hwSqOn.const_mul epsilon).add (huSqOn.const_mul Cenergy)
  have hIntegral := integral_mono_ae hF.abs hYoungIntegrable hyoungPoint
  have hsum :
      (∫ z in P, epsilon * (gagliardoDifference s w z) ^ 2 +
        Cenergy * (gagliardoDifference s u z) ^ 2) =
        epsilon * (∫ z in P, (gagliardoDifference s w z) ^ 2) +
          Cenergy * (∫ z in P, (gagliardoDifference s u z) ^ 2) := by
    rw [integral_add (hwSqOn.const_mul epsilon) (huSqOn.const_mul Cenergy),
      integral_const_mul, integral_const_mul]
  have hwSq_mono :
      (∫ z in P, (gagliardoDifference s w z) ^ 2) ≤
        ∫ z : Space d × Space d, (gagliardoDifference s w z) ^ 2 :=
    integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun z => sq_nonneg (gagliardoDifference s w z)) hwSq
  refine ⟨hF.abs, ?_⟩
  calc
    (∫ z in P, |F z|) ≤
        ∫ z in P, epsilon * (gagliardoDifference s w z) ^ 2 +
          Cenergy * (gagliardoDifference s u z) ^ 2 := hIntegral
    _ = epsilon * (∫ z in P, (gagliardoDifference s w z) ^ 2) +
          Cenergy * (∫ z in P, (gagliardoDifference s u z) ^ 2) := hsum
    _ ≤ epsilon * (∫ z : Space d × Space d,
          (gagliardoDifference s w z) ^ 2) +
        Cenergy * (∫ z in P, (gagliardoDifference s u z) ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hwSq_mono hepsilon.le) (le_of_eq rfl)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
