/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoff

/-! The actual nested-ball cutoff has an integrable signed near commutator,
with the explicit cost of the radius gap. -/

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

/-- A bounded gap-scaled Lipschitz cutoff has the integrable radial majorant
used in both the near commutator and the localized fractional energy. -/
theorem cutoff_increment_sq_div_le_majorant
    {s Cchi delta : ℝ} (hCchi : 0 ≤ Cchi) (hdelta : 0 < delta)
    (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / delta)) eta)
    (x y : Space d) :
    (eta x - eta y) ^ 2 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
      (Cchi ^ 2 + 1) * cutoffEnergyRadialMajorant s delta (x - y) := by
  let r := ‖x - y‖
  let q := (d : ℝ) + 2 * s
  by_cases hr : r = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp hr)
    subst y
    have hzero :
        (eta x - eta x) ^ 2 / ‖x - x‖ ^ ((d : ℝ) + 2 * s) = 0 := by
      simp
    rw [hzero]
    simpa only [sub_self] using
      mul_nonneg (by positivity : 0 ≤ Cchi ^ 2 + 1)
        (cutoffEnergyRadialMajorant_nonneg s delta (0 : Space d))
  have hrpos : 0 < r := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  have hqpos : 0 < r ^ q := Real.rpow_pos_of_pos hrpos _
  have hratio : 0 ≤ Cchi / delta := div_nonneg hCchi hdelta.le
  have hδ : |eta x - eta y| ≤ (Cchi / delta) * r := by
    simpa only [Real.dist_eq, Real.coe_toNNReal _ hratio, dist_eq_norm,
      Real.norm_eq_abs] using
      hlip.dist_le_mul x y
  have hnearBound : (eta x - eta y) ^ 2 ≤ ((Cchi / delta) * r) ^ 2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact hδ
  have habs : |eta x - eta y| ≤ 1 := by
    rcases hrange x with ⟨hx0, hx1⟩
    rcases hrange y with ⟨hy0, hy1⟩
    rw [abs_le]
    constructor <;> linarith
  have hfarBound : (eta x - eta y) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hdeltaInvNorm : ‖delta⁻¹‖ = delta⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hdelta.le)]
  have hscale : Cchi / delta = Cchi * ‖delta⁻¹‖ := by
    rw [hdeltaInvNorm]
    field_simp
  change _ / r ^ q ≤ _
  by_cases hnear : r < delta
  · have hmem : x - y ∈ Metric.ball (0 : Space d) delta := by
      simpa [Metric.mem_ball, r] using hnear
    simp only [cutoffEnergyRadialMajorant, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hmem), add_zero]
    rw [show 2 - (d : ℝ) - 2 * s = 2 - q by simp [q]; ring,
      Real.rpow_sub hrpos]
    calc
      _ ≤ ((Cchi / delta) * r) ^ 2 / r ^ q :=
        div_le_div_of_nonneg_right hnearBound hqpos.le
      _ = Cchi ^ 2 * (‖delta⁻¹‖ ^ 2 * (r ^ 2 / r ^ q)) := by
        rw [hscale]
        ring
      _ ≤ (Cchi ^ 2 + 1) * (‖delta⁻¹‖ ^ 2 * (r ^ 2 / r ^ q)) := by
        gcongr
        norm_num
    simp
  · have hnot : x - y ∉ Metric.ball (0 : Space d) delta := by
      simpa [Metric.mem_ball, r] using hnear
    simp only [cutoffEnergyRadialMajorant, Set.indicator_of_notMem hnot,
      Set.indicator_of_mem (Set.mem_compl hnot), zero_add]
    rw [show -(d : ℝ) - 2 * s = -q by simp [q]; ring,
      Real.rpow_neg hrpos.le]
    calc
      _ ≤ 1 / r ^ q := div_le_div_of_nonneg_right hfarBound hqpos.le
      _ = (r ^ q)⁻¹ := by ring
      _ ≤ (Cchi ^ 2 + 1) * (r ^ q)⁻¹ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right
            (show (1 : ℝ) ≤ Cchi ^ 2 + 1 by nlinarith [sq_nonneg Cchi])
            (inv_nonneg.mpr hqpos.le)

theorem arbitraryCutoff_near_error_bound
    (hd : 0 < d) {s Cchi rho sigma Cnear : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hCchi : 0 ≤ Cchi)
    (x0 : Space d) (hrs : rho < sigma)
    (hCnear : Cnear = (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)))
    (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    (Λ : ℝ) (K : Kernel d) (hΛ : 0 ≤ Λ) (t : ℝ)
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u : Space d → ℝ)
    (hu : MemLp u 2 (volume.restrict (Metric.ball x0 sigma))) :
    IntegrableOn
      (fun z : Space d × Space d =>
        u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal)
      (Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma) volume ∧
    |(1 / 2 : ℝ) *
        ∫ z : Space d × Space d in
          Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma,
          u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 *
            (K t z.1 z.2).toReal| ≤
      Cnear * Λ * (sigma - rho) ^ (-2 * s) *
        (∫ x : Space d in Metric.ball x0 sigma, (u x) ^ 2) := by
  let delta : ℝ := sigma - rho
  have hdelta : 0 < delta := sub_pos.mpr hrs
  have hA : 0 < (d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) := by
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  have hD : 0 < Cchi ^ 2 + 1 := by positivity
  have hCnearPos : 0 < Cnear := by rw [hCnear]; exact mul_pos hD hA
  let B : Set (Space d) := Metric.ball x0 sigma
  let P : Set (Space d × Space d) := B ×ˢ B
  let u₀ : Space d → ℝ := B.indicator u
  let M : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant s delta (z.1 - z.2)
  let coeff : ℝ := Λ * (Cchi ^ 2 + 1) / 2
  let F : Space d × Space d → ℝ := fun z =>
    u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal
  let F₀ : Space d × Space d → ℝ := fun z =>
    u₀ z.1 * u₀ z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal
  let G : Space d × Space d → ℝ := fun z => coeff *
    ((u₀ z.1) ^ 2 * M z + (u₀ z.2) ^ 2 * M z)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hB.prod hB
  have hu₀ : MemLp u₀ 2 volume := (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hu
  have hfst : Integrable (fun z : Space d × Space d =>
      (u₀ z.1) ^ 2 * M z) volume := by
    simpa only [M] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1 hdelta hu₀)
  have hsnd : Integrable (fun z : Space d × Space d =>
      (u₀ z.2) ^ 2 * M z) volume := by
    simpa only [M] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 hdelta hu₀)
  have hG : Integrable G volume := (hfst.add hsnd).const_mul coeff
  have hcoeff : 0 ≤ coeff := by dsimp [coeff]; positivity
  have hMnonneg (z : Space d × Space d) : 0 ≤ M z := by
    exact cutoffEnergyRadialMajorant_nonneg s delta (z.1 - z.2)
  have hGnonneg (z : Space d × Space d) : 0 ≤ G z := by
    dsimp [G]
    exact mul_nonneg hcoeff (add_nonneg
      (mul_nonneg (sq_nonneg _) (hMnonneg z))
      (mul_nonneg (sq_nonneg _) (hMnonneg z)))
  have hηm : Measurable eta := hlip.continuous.measurable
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
      have hinc : (eta z.1 - eta z.2) ^ 2 /
          ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤
          (Cchi ^ 2 + 1) * M z := by
        simpa only [M] using
          cutoff_increment_sq_div_le_majorant
            hCchi hdelta eta hrange hlip z.1 z.2
      have hterm : (eta z.1 - eta z.2) ^ 2 *
          (K t z.1 z.2).toReal ≤ Λ * ((Cchi ^ 2 + 1) * M z) := by
        calc
          _ ≤ (eta z.1 - eta z.2) ^ 2 *
              (Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_left hkernel (sq_nonneg _)
          _ = Λ * ((eta z.1 - eta z.2) ^ 2 /
              ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
          _ ≤ Λ * ((Cchi ^ 2 + 1) * M z) :=
            mul_le_mul_of_nonneg_left hinc hΛ
      calc
        |F₀ z| = |u₀ z.1 * u₀ z.2| *
            ((eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal) := by
          simp only [F₀, abs_mul, abs_of_nonneg (sq_nonneg (eta z.1 - eta z.2)),
            abs_of_nonneg (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (K t z.1 z.2).toReal)]
          ring
        _ ≤ |u₀ z.1 * u₀ z.2| * (Λ * ((Cchi ^ 2 + 1) * M z)) :=
          mul_le_mul_of_nonneg_left hterm (abs_nonneg _)
        _ = Λ * (Cchi ^ 2 + 1) * (|u₀ z.1 * u₀ z.2| * M z) := by ring
        _ ≤ Λ * (Cchi ^ 2 + 1) *
            (((u₀ z.1) ^ 2 + (u₀ z.2) ^ 2) / 2 * M z) := by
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
      Cnear * Λ * delta ^ (-2 * s) * (∫ y in B, (u y) ^ 2) := by
    dsimp only [G, M]
    rw [integral_const_mul,
      integral_sum_sq_mul_cutoffEnergyRadialMajorant_indicator hd hs0 hs1 hdelta hB hu₀,
      integral_cutoffEnergyRadialMajorant hd hs0 hs1 hdelta]
    rw [hCnear]
    dsimp only [coeff]
    ring
  have hIabs :
      |∫ z : Space d × Space d in P, F z| ≤
        Cnear * Λ * delta ^ (-2 * s) * (∫ y : Space d in B, (u y) ^ 2) := by
    rw [hIntegral]
    calc
      _ ≤ ∫ z : Space d × Space d, |P.indicator F₀ z| :=
        abs_integral_le_integral_abs
      _ ≤ ∫ z : Space d × Space d, G z :=
        integral_mono_ae hIndicator.abs hG (Filter.Eventually.of_forall hIndicatorPoint)
      _ = _ := hGint
  have hbound :
      |(1 / 2 : ℝ) * ∫ z : Space d × Space d in P, F z| ≤
        Cnear * Λ * delta ^ (-2 * s) * (∫ y : Space d in B, (u y) ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc
      _ ≤ (1 / 2 : ℝ) *
          (Cnear * Λ * delta ^ (-2 * s) *
            (∫ y : Space d in B, (u y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hIabs (by norm_num)
      _ ≤ Cnear * Λ * delta ^ (-2 * s) *
          (∫ y : Space d in B, (u y) ^ 2) := by
        have hmassNonneg :
            0 ≤ ∫ y : Space d in B, (u y) ^ 2 :=
          integral_nonneg (fun y : Space d => sq_nonneg (u y))
        have hrpow : 0 < delta ^ (-2 * s) := Real.rpow_pos_of_pos hdelta _
        have hfactor : 0 ≤ Cnear * Λ * delta ^ (-2 * s) :=
          mul_nonneg (mul_nonneg hCnearPos.le hΛ) hrpow.le
        have hproductNonneg :
            0 ≤ Cnear * Λ * delta ^ (-2 * s) *
              (∫ y : Space d in B, (u y) ^ 2) :=
          mul_nonneg hfactor hmassNonneg
        nlinarith
  constructor
  · simpa only [F, B, P, delta] using hF
  · simpa only [F, B, P, delta] using hbound

/-- A single pair of constants controls both the actual nested spatial cutoff
and its signed near commutator for every nested pair of balls. The constants
are fixed before the center and radii. The estimate uses only the L² norm on
the outer ball, and its explicit radius-gap cost is `(sigma - rho)^(-2s)`. -/
theorem exists_nested_ball_cutoff_near_error_bound (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        ∀ (x0 : Space d) (rho sigma : ℝ),
          0 ≤ rho → rho < sigma →
          ∃ eta : Space d → ℝ,
            ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
            (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
            (∀ x ∈ Metric.closedBall x0 rho, eta x = 1) ∧
            HasCompactSupport eta ∧
            tsupport eta ⊆ Metric.ball x0 sigma ∧
            LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
            ∀ (Λ : ℝ) (K : Kernel d), 0 ≤ Λ → ∀ t : ℝ,
              Measurable (fun z : Space d × Space d => K t z.1 z.2) →
              (∀ x y, x ≠ y →
                K t x y ≤ ENNReal.ofReal
                  (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) →
              ∀ u : Space d → ℝ,
                MemLp u 2 (volume.restrict (Metric.ball x0 sigma)) →
                IntegrableOn
                  (fun z : Space d × Space d =>
                    u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 *
                      (K t z.1 z.2).toReal)
                  (Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma) volume ∧
                |(1 / 2 : ℝ) *
                    ∫ z : Space d × Space d in
                      Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma,
                      u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 *
                        (K t z.1 z.2).toReal| ≤
                  Cnear * Λ * (sigma - rho) ^ (-2 * s) *
                    (∫ x : Space d in Metric.ball x0 sigma, (u x) ^ 2) := by
  obtain ⟨Cchi, hCchi, hgeometry⟩ := exists_nested_ball_cutoff (d := d)
  let A : ℝ := (d : ℝ) * (volume : Measure (Space d)).real
    (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  let D : ℝ := Cchi ^ 2 + 1
  let Cnear : ℝ := D * A
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  have hD : 0 < D := by dsimp [D]; positivity
  have hCnear : 0 < Cnear := by dsimp [Cnear]; exact mul_pos hD hA
  refine ⟨Cchi, hCchi, Cnear, hCnear, ?_⟩
  intro x0 rho sigma hrho hrs
  obtain ⟨eta, heta, hrange, hone, hcompact, hsupport, hlip⟩ :=
    hgeometry x0 rho sigma hrho hrs
  refine ⟨eta, heta, hrange, hone, hcompact, hsupport, hlip, ?_⟩
  intro Λ K hΛ t hKm hK u hu
  have hbound := arbitraryCutoff_near_error_bound hd hs0 hs1
    hCchi.le x0 hrs rfl
    eta hrange hlip Λ K hΛ t hKm hK u hu
  exact hbound

/-- The near error bound with the actual specified cutoff. -/
theorem givenCutoff_near_error_bound
    (hd : 0 < d) {s Cchi rho sigma Cnear : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hCchi : 0 ≤ Cchi)
    (x0 : Space d) (hrs : rho < sigma)
    (hCnear : Cnear = (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)))
    (eta : Space d → ℝ)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    (Λ : ℝ) (K : Kernel d) (hΛ : 0 ≤ Λ) (t : ℝ)
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u : Space d → ℝ)
    (hu : MemLp u 2 (volume.restrict (Metric.ball x0 sigma))) :
    IntegrableOn
      (fun z : Space d × Space d =>
        u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal)
      (Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma) volume ∧
    |(1 / 2 : ℝ) *
        ∫ z : Space d × Space d in
          Metric.ball x0 sigma ×ˢ Metric.ball x0 sigma,
          u z.1 * u z.2 * (eta z.1 - eta z.2) ^ 2 *
            (K t z.1 z.2).toReal| ≤
      Cnear * Λ * (sigma - rho) ^ (-2 * s) *
        (∫ x : Space d in Metric.ball x0 sigma, (u x) ^ 2) :=
  arbitraryCutoff_near_error_bound hd hs0 hs1 hCchi x0 hrs hCnear eta hrange hlip
    Λ K hΛ t hKm hK u hu

end MathLeanDirichletHeatKernelBounds.Internal.Variational
