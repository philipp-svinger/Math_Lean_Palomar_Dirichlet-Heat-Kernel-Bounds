/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! Exact-radius near-field cutoff error bounds from local L² data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem abs_mul_le_half_sq (a b : ℝ) :
    |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- The signed near cutoff commutator is integrable on the exact-radius ball
product and has the scale-correct bound. The constant depends only on `d,s`;
the input is assumed square-integrable only on the ball. -/
theorem ballCutoff_near_error_bound_exactRadius (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
        {Λ : ℝ} {K : Kernel d} (_hΛ : 0 ≤ Λ) (t : ℝ)
        (_hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
        (_hK : ∀ x y, x ≠ y →
          K t x y ≤ ENNReal.ofReal
            (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
        (u : Space d → ℝ),
        MemLp u 2 (volume.restrict (Metric.ball x₀ R)) →
        IntegrableOn
          (fun z : Space d × Space d =>
            u z.1 * u z.2 *
              (ballCutoff x₀ R hR z.1 - ballCutoff x₀ R hR z.2) ^ 2 *
                (K t z.1 z.2).toReal)
          (Metric.ball x₀ R ×ˢ Metric.ball x₀ R) volume ∧
        |(1 / 2 : ℝ) *
            ∫ z : Space d × Space d in Metric.ball x₀ R ×ˢ Metric.ball x₀ R,
              u z.1 * u z.2 *
                (ballCutoff x₀ R hR z.1 - ballCutoff x₀ R hR z.2) ^ 2 *
                  (K t z.1 z.2).toReal| ≤
          C * Λ * R ^ (-2 * s) *
            (∫ x : Space d in Metric.ball x₀ R, (u x) ^ 2) := by
  obtain ⟨Cη, hCη⟩ := ballCutoff_increment_sq_div_le_majorant (d := d)
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  let D : ℝ := (Cη : ℝ) ^ 2 + 1
  let C : ℝ := D * A
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR Λ K hΛ t hKm hK u hu
  let B : Set (Space d) := Metric.ball x₀ R
  let P : Set (Space d × Space d) := B ×ˢ B
  let u₀ : Space d → ℝ := B.indicator u
  let η : Space d → ℝ := ballCutoff x₀ R hR
  let M : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s R (z.1 - z.2)
  let coeff : ℝ := Λ * D / 2
  let F : Space d × Space d → ℝ := fun z =>
    u z.1 * u z.2 * (η z.1 - η z.2) ^ 2 * (K t z.1 z.2).toReal
  let F₀ : Space d × Space d → ℝ := fun z =>
    u₀ z.1 * u₀ z.2 * (η z.1 - η z.2) ^ 2 * (K t z.1 z.2).toReal
  let G : Space d × Space d → ℝ := fun z => coeff *
    ((u₀ z.1) ^ 2 * M z + (u₀ z.2) ^ 2 * M z)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hB.prod hB
  have hu₀ : MemLp u₀ 2 volume := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hu
  have hfst : Integrable (fun z : Space d × Space d =>
      (u₀ z.1) ^ 2 * M z) volume := by
    simpa only [M] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hR hu₀)
  have hsnd : Integrable (fun z : Space d × Space d =>
      (u₀ z.2) ^ 2 * M z) volume := by
    simpa only [M] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hR hu₀)
  have hG : Integrable G volume := (hfst.add hsnd).const_mul coeff
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hMnonneg (z : Space d × Space d) : 0 ≤ M z := by
    exact cutoffEnergyRadialMajorant_nonneg s R (z.1 - z.2)
  have hGnonneg (z : Space d × Space d) : 0 ≤ G z := by
    dsimp [G]
    exact mul_nonneg hcoeff (add_nonneg
      (mul_nonneg (sq_nonneg _) (hMnonneg z))
      (mul_nonneg (sq_nonneg _) (hMnonneg z)))
  have hηm : Measurable η :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
  have hFmeas : AEStronglyMeasurable F₀
      (volume : Measure (Space d × Space d)) := by
    have hu₀m : AEStronglyMeasurable u₀ volume := hu₀.aestronglyMeasurable
    have hKreal : AEStronglyMeasurable
        (fun z : Space d × Space d => (K t z.1 z.2).toReal) volume :=
      hKm.ennreal_toReal.aestronglyMeasurable
    rw [space_pair_volume_eq_prod] at hKreal ⊢
    exact ((hu₀m.comp_fst.mul hu₀m.comp_snd).mul
      (((hηm.comp measurable_fst).sub (hηm.comp measurable_snd)).pow_const
        2).aestronglyMeasurable).mul hKreal
  have hFpoint (z : Space d × Space d) : |F₀ z| ≤ G z := by
    by_cases hxy : z.1 = z.2
    · have hzero : F₀ z = 0 := by simp [F₀, hxy]
      rw [hzero, abs_zero]
      exact hGnonneg z
    · have hdist : 0 < ‖z.1 - z.2‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hden : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos hdist _
      have hkernel : (K t z.1 z.2).toReal ≤
          Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
        ENNReal.toReal_le_of_le_ofReal
          (div_nonneg hΛ hden.le) (hK z.1 z.2 hxy)
      have hinc : (η z.1 - η z.2) ^ 2 /
          ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤
          D * M z := by
        simpa only [η, D, M] using hCη s x₀ R hR z.1 z.2
      have hterm : (η z.1 - η z.2) ^ 2 *
          (K t z.1 z.2).toReal ≤ Λ * (D * M z) := by
        calc
          _ ≤ (η z.1 - η z.2) ^ 2 *
              (Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_left hkernel (sq_nonneg _)
          _ = Λ * ((η z.1 - η z.2) ^ 2 /
              ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
          _ ≤ Λ * (D * M z) :=
            mul_le_mul_of_nonneg_left hinc hΛ
      calc
        |F₀ z| = |u₀ z.1 * u₀ z.2| *
            ((η z.1 - η z.2) ^ 2 * (K t z.1 z.2).toReal) := by
          simp only [F₀, abs_mul, abs_of_nonneg (sq_nonneg (η z.1 - η z.2)),
            abs_of_nonneg (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (K t z.1 z.2).toReal)]
          ring
        _ ≤ |u₀ z.1 * u₀ z.2| * (Λ * (D * M z)) :=
          mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
        _ = Λ * D * (|u₀ z.1 * u₀ z.2| * M z) := by ring
        _ ≤ Λ * D * (((u₀ z.1) ^ 2 + (u₀ z.2) ^ 2) / 2 * M z) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_right
              (abs_mul_le_half_sq (u₀ z.1) (u₀ z.2)) (hMnonneg z)
          · exact mul_nonneg hΛ hD.le
        _ = G z := by dsimp [G, coeff]; ring
  have hF₀ : Integrable F₀ volume := by
    apply Integrable.mono' hG hFmeas
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    exact hFpoint z
  have hF : IntegrableOn F P volume := by
    apply hF₀.integrableOn.congr_fun _ hP
    intro z hz
    rcases hz with ⟨hx, hy⟩
    simp [F, F₀, u₀, B, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  have hFae : F =ᵐ[volume.restrict P] F₀ := by
    filter_upwards [ae_restrict_mem hP] with z hz
    rcases hz with ⟨hx, hy⟩
    simp [F, F₀, u₀, B, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  have hIntegral :
      (∫ z : Space d × Space d in P, F z) =
        ∫ z : Space d × Space d, P.indicator F₀ z := by
    calc
      _ = ∫ z : Space d × Space d in P, F₀ z := integral_congr_ae hFae
      _ = ∫ z : Space d × Space d, P.indicator F₀ z :=
        (integral_indicator hP).symm
  have hIndicator : Integrable (P.indicator F₀) volume := hF₀.indicator hP
  have hIndicatorPoint (z : Space d × Space d) :
      |P.indicator F₀ z| ≤ G z := by
    by_cases hz : z ∈ P
    · rw [Set.indicator_of_mem hz]
      exact hFpoint z
    · rw [Set.indicator_of_notMem hz, abs_zero]
      exact hGnonneg z
  have hGint : (∫ z : Space d × Space d, G z) =
      C * Λ * R ^ (-2 * s) * (∫ y in B, (u y) ^ 2) := by
    dsimp only [G, M]
    rw [integral_const_mul,
      integral_sum_sq_mul_cutoffEnergyRadialMajorant_indicator hd hs0 hs1 hR hB hu₀,
      integral_cutoffEnergyRadialMajorant hd hs0 hs1 hR]
    dsimp only [coeff, C, A]
    ring
  have hIabs :
      |∫ z : Space d × Space d in P, F z| ≤
        C * Λ * R ^ (-2 * s) * (∫ y : Space d in B, (u y) ^ 2) := by
    rw [hIntegral]
    calc
      _ ≤ ∫ z : Space d × Space d, |P.indicator F₀ z| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ z : Space d × Space d, G z :=
        integral_mono_ae hIndicator.abs hG (Filter.Eventually.of_forall hIndicatorPoint)
      _ = _ := hGint
  have hbound :
      |(1 / 2 : ℝ) * ∫ z : Space d × Space d in P, F z| ≤
        C * Λ * R ^ (-2 * s) * (∫ y : Space d in B, (u y) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) *
          (C * Λ * R ^ (-2 * s) * (∫ y : Space d in B, (u y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hIabs (by norm_num)
      _ ≤ C * Λ * R ^ (-2 * s) *
          (∫ y : Space d in B, (u y) ^ 2) := by
        have hmassNonneg :
            0 ≤ ∫ y : Space d in B, (u y) ^ 2 :=
          integral_nonneg (fun y : Space d => sq_nonneg (u y))
        have hrpow : 0 < R ^ (-2 * s) := Real.rpow_pos_of_pos hR _
        have hfactor : 0 ≤ C * Λ * R ^ (-2 * s) :=
          mul_nonneg (mul_nonneg hC.le hΛ) hrpow.le
        have hproductNonneg :
            0 ≤ C * Λ * R ^ (-2 * s) *
              (∫ y : Space d in B, (u y) ^ 2) :=
          mul_nonneg hfactor hmassNonneg
        nlinarith
  refine ⟨?_, ?_⟩
  · simpa [F, B, P, η] using hF
  · simpa [F, B, P, η] using hbound

/-- The inner regional energy is contained in the global energy of the actual
ball-cutoff function, since the cutoff equals one on the half-radius ball. -/
theorem ballCutoff_controls_inner_regionalEnergy
    {s : ℝ} (x₀ : Space d) (R : ℝ) (hR : 0 < R) (u : Space d → ℝ) :
    fractionalEnergy s (Metric.ball x₀ (R / 2))
        (Metric.ball x₀ (R / 2)) u ≤
      fractionalEnergy s Set.univ Set.univ
        (fun x => ballCutoff x₀ R hR x * u x) := by
  let H : Set (Space d) := Metric.ball x₀ (R / 2)
  have hEq : u =ᵐ[(volume : Measure (Space d)).restrict H]
      (fun x => ballCutoff x₀ R hR x * u x) := by
    apply (ae_restrict_iff' Metric.isOpen_ball.measurableSet).2
    filter_upwards [] with x hx
    rw [ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hx)]
    ring
  have henergy := fractionalEnergy_congr_ae_restrict s H H hEq
  calc
    fractionalEnergy s H H u =
        fractionalEnergy s H H (fun x => ballCutoff x₀ R hR x * u x) := henergy
    _ ≤ fractionalEnergy s Set.univ Set.univ
        (fun x => ballCutoff x₀ R hR x * u x) :=
      fractionalEnergy_mono s _ (Set.subset_univ H) (Set.subset_univ H)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
