/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SpatialCampanatoHolder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A whole-space supercritical Gagliardo–Nirenberg endpoint. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Filter Set
open scoped Topology ENNReal

variable {d : ℕ}

private theorem ball_ae_closedBall_of_posDim (hd : 0 < d) (x : Space d) (r : ℝ) :
    ball x r =ᵐ[(volume : Measure (Space d))] closedBall x r := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have htop : (volume : Measure (Space d)) (closedBall x r) < ∞ := by
    calc
      (volume : Measure (Space d)) (closedBall x r) ≤
          (volume : Measure (Space d)) (ball x (r + 1)) :=
        measure_mono (closedBall_subset_ball (by linarith : r < r + 1))
      _ < ∞ := measure_ball_lt_top
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (by rw [Measure.addHaar_closedBall_eq_addHaar_ball
      (volume : Measure (Space d)) x r])
    measurableSet_ball.nullMeasurableSet htop.ne

/-- For actual concrete `Hˢ` data, the averages over the shrinking open dyadic
balls converge almost everywhere to the given function.  The proof applies
Mathlib's differentiation theorem to the closed balls and then uses the
Lebesgue-null sphere to identify open-ball averages. -/
private theorem ae_tendsto_dyadic_openBall_average
    (hd : 0 < d) {s R : ℝ} (hR : 0 < R) (f : Space d → ℝ)
    (hf : MemHs s f) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto
        (fun n : ℕ => ⨍ y in ball x (R * (1 / 2 : ℝ) ^ n), f y ∂volume)
        atTop (𝓝 (f x)) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let δ : ℕ → ℝ := fun n => R * (1 / 2 : ℝ) ^ n
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using tendsto_const_nhds.mul hpow
  have hδ : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hδ0, Filter.Eventually.of_forall fun n => ?_⟩
    change 0 < δ n
    exact mul_pos hR (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)
  have hLoc : LocallyIntegrable f (volume : Measure (Space d)) :=
    hf.1.locallyIntegrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average
    (μ := (volume : Measure (Space d))) (f := f) hLoc (1 : ℝ)
  have hclosed :
      ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto
          (fun n : ℕ => ⨍ y in closedBall x (δ n), f y ∂volume)
          atTop (𝓝 (f x)) := by
    filter_upwards [hdiff] with x hx
    apply hx (fun _ : ℕ => x) δ hδ
    filter_upwards with n
    simp only [Metric.mem_closedBall, dist_self, one_mul]
    exact (mul_pos hR (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n)).le
  filter_upwards [hclosed] with x hx
  have hseq :
      (fun n : ℕ => ⨍ y in ball x (δ n), f y ∂volume) =ᶠ[atTop]
        (fun n : ℕ => ⨍ y in closedBall x (δ n), f y ∂volume) := by
    filter_upwards with n
    exact setAverage_congr (ball_ae_closedBall_of_posDim hd x (δ n))
  exact Tendsto.congr' hseq.symm hx

/-- Concrete fractional Poincaré and Cauchy–Schwarz give the L¹ oscillation
used in the dyadic comparison. Finiteness is established before `toReal`. -/
private theorem hs_ball_l1_oscillation
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (f : Space d → ℝ) (hf : MemHs s f)
    (x : Space d) {r : ℝ} (hr : 0 < r) :
    (∫ z in ball x r, |f z - (⨍ w in ball x r, f w ∂volume)| ∂volume) ≤
      (((2 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^ (1 / 2 : ℝ) *
        ((volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^ (1 / 2 : ℝ)) *
      (fractionalEnergy s univ univ f).toReal ^ (1 / 2 : ℝ) *
      r ^ ((d : ℝ) + (s - (d : ℝ) / 2)) := by
  let μ : Measure (Space d) := volume.restrict (ball x r)
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let P : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s) / V
  let E : ℝ := (fractionalEnergy s univ univ f).toReal
  let a : ℝ := ⨍ w in ball x r, f w ∂volume
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hball := ball_volume_pos_finite x hr
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hball.2.ne
  have hf2 : MemLp f 2 μ := hf.1.mono_measure Measure.restrict_le_self
  have hg2 : MemLp (fun z => |f z - a|) 2 μ :=
    (hf2.sub (memLp_const a)).abs
  have hone : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := memLp_const _
  have hg2' : MemLp (fun z => |f z - a|) (ENNReal.ofReal (2 : ℝ)) μ := by
    simpa using hg2
  have hone' : MemLp (fun _ : Space d => (1 : ℝ))
      (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hone
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (f := fun z => |f z - a|) (g := fun _ : Space d => (1 : ℝ))
    Real.HolderConjugate.two_two
    (Eventually.of_forall fun z => abs_nonneg (f z - a))
    (Eventually.of_forall fun _ => show (0 : ℝ) ≤ 1 by norm_num)
    hg2' hone'
  have hcs' : (∫ z in ball x r, |f z - a| ∂volume) ≤
      (∫ z in ball x r, (f z - a) ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
      ((volume : Measure (Space d)).real (ball x r)) ^ (1 / 2 : ℝ) := by
    simpa only [μ, mul_one, Real.rpow_two, one_pow, integral_const,
      smul_eq_mul, sq_abs, measureReal_restrict_apply_univ] using hcs
  have hmono := fractionalEnergy_mono s f
    (subset_univ (ball x r)) (subset_univ (ball x r))
  have hfinite : fractionalEnergy s (ball x r) (ball x r) f < ∞ :=
    hmono.trans_lt hf.2
  have hlocal : MemLocalEnergy s (ball x r) (ball x r) f :=
    ⟨hf.1.aestronglyMeasurable.aemeasurable.restrict, hf2, hfinite⟩
  have hp : (∫ z in ball x r, (f z - a) ^ 2 ∂volume) ≤
      P * r ^ (2 * s) * E := by
    have hp0 := poincare_mean_ball hd hs x hr f hlocal
    have he : (fractionalEnergy s (ball x r) (ball x r) f).toReal ≤ E :=
      ENNReal.toReal_mono hf.2.ne hmono
    exact hp0.trans (mul_le_mul_of_nonneg_left he
      (mul_nonneg hP (Real.rpow_nonneg hr.le _)))
  have hsqrt := Real.rpow_le_rpow
    (integral_nonneg fun z => sq_nonneg (f z - a)) hp
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hscale : (P * r ^ (2 * s) * E) ^ (1 / 2 : ℝ) *
      ((volume : Measure (Space d)).real (ball x r)) ^ (1 / 2 : ℝ) =
      (P ^ (1 / 2 : ℝ) * V ^ (1 / 2 : ℝ)) * E ^ (1 / 2 : ℝ) *
        r ^ ((d : ℝ) + (s - (d : ℝ) / 2)) := by
    rw [ball_volume_real_eq_radius_pow hd x hr,
      Real.mul_rpow (mul_nonneg hP (Real.rpow_nonneg hr.le _)) hE,
      Real.mul_rpow hP (Real.rpow_nonneg hr.le _),
      Real.mul_rpow (pow_nonneg hr.le _) hV.le,
      ← Real.rpow_natCast r d, ← Real.rpow_mul hr.le,
      ← Real.rpow_mul hr.le]
    rw [show (2 * s) * (1 / 2 : ℝ) = s by ring,
      show (d : ℝ) * (1 / 2 : ℝ) = (d : ℝ) / 2 by ring,
      show (d : ℝ) + (s - (d : ℝ) / 2) = s + (d : ℝ) / 2 by ring,
      Real.rpow_add hr]
    ring
  calc
    _ ≤ (∫ z in ball x r, (f z - a) ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
        ((volume : Measure (Space d)).real (ball x r)) ^ (1 / 2 : ℝ) := hcs'
    _ ≤ (P * r ^ (2 * s) * E) ^ (1 / 2 : ℝ) *
        ((volume : Measure (Space d)).real (ball x r)) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt (Real.rpow_nonneg (by positivity) _)
    _ = _ := hscale

/-- The dyadic comparison follows from the actual fractional energy, not a
Campanato-response premise. The limit is the given function almost everywhere. -/
private theorem hs_ae_value_mean_bound
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hsc : (d : ℝ) < 2 * s)
    (f : Space d → ℝ) (hf : MemHs s f) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      |f x - (⨍ z in ball x R, f z ∂volume)| ≤
      (((((2 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^ (1 / 2 : ℝ) *
        ((volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^ (1 / 2 : ℝ)) /
        ((volume : Measure (Space d)).real (ball (0 : Space d) 1) *
          (1 / 2 : ℝ) ^ d)) / (1 - (1 / 2 : ℝ) ^ (s - (d : ℝ) / 2))) *
        R ^ (s - (d : ℝ) / 2) *
        (fractionalEnergy s univ univ f).toReal ^ (1 / 2 : ℝ) := by
  let β : ℝ := s - (d : ℝ) / 2
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let A : ℝ := ((2 : ℝ) ^ ((d : ℝ) + 2 * s) / V) ^ (1 / 2 : ℝ) *
    V ^ (1 / 2 : ℝ)
  let E : ℝ := (fractionalEnergy s univ univ f).toReal ^ (1 / 2 : ℝ)
  let M : ℝ := A * E
  let q : ℝ := (1 / 2 : ℝ) ^ β
  let K : ℝ := M / (V * (1 / 2 : ℝ) ^ d) * R ^ β
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * R
  have hβ : 0 < β := by dsimp [β]; linarith only [hsc]
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hhalf : 0 < (1 / 2 : ℝ) ^ d := pow_pos (by norm_num) _
  have hM : 0 ≤ M := by dsimp [M, A, E]; positivity
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : ∀ n, 0 < r n := fun n => mul_pos (pow_pos (by norm_num) _) hR
  have hosc : ∀ x : Space d, ∀ t : ℝ, 0 < t →
      (∫ z in ball x t, |f z - (⨍ w in ball x t, f w ∂volume)| ∂volume) ≤
        M * t ^ ((d : ℝ) + β) := by
    intro x t ht
    exact hs_ball_l1_oscillation hd hs f hf x ht
  have hint : ∀ (x : Space d) (t : ℝ), 0 < t → IntegrableOn f (ball x t) volume := by
    intro x t ht
    have : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x t)) :=
      isFiniteMeasure_restrict.mpr (ball_volume_pos_finite x ht).2.ne
    exact (hf.1.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hscale : ∀ n, (r n) ^ β = q ^ n * R ^ β := by
    intro n
    dsimp [r, q]
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hR.le,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring_nf
  filter_upwards [ae_tendsto_dyadic_openBall_average hd hR f hf] with x hx
  let a : ℕ → ℝ := fun n => ⨍ z in ball x (r n), f z ∂volume
  have hinc : ∀ n, |a (n + 1) - a n| ≤ K * q ^ n := by
    intro n
    have hrn : 0 < r n := hr n
    have hn := spatial_campanato_nested_means hd f x x
      ((1 / 2 : ℝ) * r n) (r n) M β (by positivity) hrn
      (ball_subset_ball (by linarith only [hrn])) (hint x (r n) hrn)
      (hosc x (r n) hrn)
    have heq : (((1 / 2 : ℝ) * r n) ^ d * V) *
        ((M / (V * (1 / 2 : ℝ) ^ d)) * (r n) ^ β) =
          M * (r n) ^ ((d : ℝ) + β) := by
      rw [Real.rpow_add (hr n), Real.rpow_natCast, mul_pow]
      field_simp [ne_of_gt hV, ne_of_gt hhalf]
    change (((1 / 2 : ℝ) * r n) ^ d * V) * _ ≤ _ at hn
    rw [← heq] at hn
    have hh := (mul_le_mul_iff_right₀
      (mul_pos (pow_pos (by positivity : 0 < (1 / 2 : ℝ) * r n) _) hV)).1 hn
    rw [hscale n] at hh
    simpa [a, r, K, pow_succ, mul_comm, mul_left_comm, mul_assoc] using hh
  obtain ⟨L, hL, hrate⟩ := geometric_increment_limit q K a hq0 hq1 hK hinc
  have htrue : Tendsto a atTop (𝓝 (f x)) := by
    simpa only [a, r, mul_comm] using hx
  have heq : L = f x := tendsto_nhds_unique hL htrue
  have hh := hrate 0
  rw [heq] at hh
  change |f x - (⨍ z in ball x R, f z ∂volume)| ≤
    (A / (V * (1 / 2 : ℝ) ^ d) / (1 - q)) * R ^ β * E
  have hh' : |f x - (⨍ z in ball x R, f z ∂volume)| ≤ K / (1 - q) := by
    simpa only [a, r, pow_zero, one_mul, mul_one, abs_sub_comm] using hh
  calc
    _ ≤ K / (1 - q) := hh'
    _ = _ := by dsimp [K, M]; ring


/-- Cauchy–Schwarz bounds the ball mean using the actual whole-space L² mass.
This is the global-data replacement for the exterior-shell mean estimate. -/
private theorem hs_global_l2_ball_average_bound
    (hd : 0 < d) {s : ℝ} (f : Space d → ℝ) (hf : MemHs s f)
    (x : Space d) {R : ℝ} (hR : 0 < R) :
    |(⨍ z in ball x R, f z ∂volume)| ≤
      ((volume : Measure (Space d)).real (ball (0 : Space d) 1)) ^
        (-(1 / 2 : ℝ)) *
        R ^ (-(d : ℝ) / 2) *
        (∫ z : Space d, (f z) ^ 2) ^ (1 / 2 : ℝ) := by
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let M : ℝ := ∫ z : Space d, (f z) ^ 2
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hM : 0 ≤ M := integral_nonneg fun z => sq_nonneg (f z)
  have hvol : 0 < (volume : Measure (Space d)).real (ball x R) := by
    rw [ball_volume_real_eq_radius_pow hd x hR]
    exact mul_pos (pow_pos hR _) hV
  have hL1 := ball_l1_le_radius_l2 hd x hR f hf
  have hlocal : (∫ z in ball x R, (f z) ^ 2 ∂volume) ≤ M :=
    setIntegral_le_integral hf.1.integrable_sq
      (Eventually.of_forall fun z => sq_nonneg (f z))
  have hlocalRoot :
      (∫ z in ball x R, (f z) ^ 2 ∂volume) ^ (1 / 2 : ℝ) ≤
        M ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (integral_nonneg fun z => sq_nonneg (f z)) hlocal
      (by norm_num)
  have hcoef : 0 ≤ V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hR.le _)
  have hL1' :
      (∫ z in ball x R, |f z| ∂volume) ≤
        V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * M ^ (1 / 2 : ℝ) :=
    hL1.trans (mul_le_mul_of_nonneg_left hlocalRoot hcoef)
  have habs : |∫ z in ball x R, f z ∂volume| ≤
      ∫ z in ball x R, |f z| ∂volume := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm
        (μ := (volume : Measure (Space d)).restrict (ball x R)) f)
  have hRpow :
      (R ^ d)⁻¹ * R ^ ((d : ℝ) / 2) = R ^ (-(d : ℝ) / 2) := by
    calc
      (R ^ d)⁻¹ * R ^ ((d : ℝ) / 2) =
          R ^ (-(d : ℝ)) * R ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast R d, ← Real.rpow_neg hR.le (d : ℝ)]
      _ = R ^ (-(d : ℝ) + (d : ℝ) / 2) :=
        (Real.rpow_add hR _ _).symm
      _ = R ^ (-(d : ℝ) / 2) := by congr 1; ring
  have hVpow :
      V⁻¹ * V ^ (1 / 2 : ℝ) = V ^ (-(1 / 2 : ℝ)) := by
    have hVinv : V⁻¹ = V ^ (-1 : ℝ) := by
      calc
        V⁻¹ = (V ^ (1 : ℝ))⁻¹ := by rw [Real.rpow_one]
        _ = V ^ (-1 : ℝ) := (Real.rpow_neg hV.le 1).symm
    calc
      V⁻¹ * V ^ (1 / 2 : ℝ) = V ^ (-1 : ℝ) * V ^ (1 / 2 : ℝ) := by rw [hVinv]
      _ = V ^ ((-1 : ℝ) + (1 / 2 : ℝ)) := (Real.rpow_add hV _ _).symm
      _ = V ^ (-(1 / 2 : ℝ)) := by congr 1; norm_num
  have hscale :
      ((volume : Measure (Space d)).real (ball x R))⁻¹ *
        (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * M ^ (1 / 2 : ℝ)) =
      V ^ (-(1 / 2 : ℝ)) * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) := by
    rw [ball_volume_real_eq_radius_pow hd x hR]
    calc
      _ = ((R ^ d)⁻¹ * R ^ ((d : ℝ) / 2)) *
          (V⁻¹ * V ^ (1 / 2 : ℝ)) * M ^ (1 / 2 : ℝ) := by
            ring
      _ = _ := by rw [hRpow, hVpow]; ring
  calc
    _ = ((volume : Measure (Space d)).real (ball x R))⁻¹ *
        |∫ z in ball x R, f z ∂volume| := by
      rw [setAverage_eq, smul_eq_mul, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hvol.le)]
    _ ≤ ((volume : Measure (Space d)).real (ball x R))⁻¹ *
        (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2) * M ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (habs.trans hL1')
        (inv_nonneg.mpr hvol.le)
    _ = _ := hscale

private theorem supercritical_infinity_decay_zero {P K a : ℝ}
    (hK : 0 ≤ K) (ha : 0 < a)
    (hbound : ∀ r : ℝ, 0 < r → P ≤ K * r ^ (-a)) : P ≤ 0 := by
  by_contra hP
  have hPpos : 0 < P := lt_of_not_ge hP
  let t : ℝ := K / P + 1
  have ht : 0 < t := by
    dsimp only [t]
    exact add_pos_of_nonneg_of_pos (div_nonneg hK hPpos.le) zero_lt_one
  let r : ℝ := t ^ (1 / a)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hexp : (1 / a) * (-a) = -1 := by
    field_simp [ha.ne']
  have hpow : r ^ (-a) = t⁻¹ := by
    dsimp only [r]
    rw [← Real.rpow_mul ht.le, hexp, Real.rpow_neg_one]
  have h := hbound r hr
  rw [hpow] at h
  have hmul : P * t ≤ K :=
    (le_div_iff₀ ht).mp (by simpa only [div_eq_mul_inv] using h)
  have hcancel : P * (K / P) = K := by
    field_simp [hPpos.ne']
  dsimp only [t] at hmul
  nlinarith only [hmul, hcancel, hPpos]

private theorem supercritical_infinity_optimize_positive
    {P E M C s θ : ℝ} (hE : 0 < E) (hM : 0 < M) (hs : 0 < s)
    (hbound : ∀ r : ℝ, 0 < r →
      P ≤ C * (r ^ (2 * s - 2 * θ) * E + r ^ (-2 * θ) * M)) :
    P ≤ (2 * C) * E ^ (θ / s) * M ^ (1 - θ / s) := by
  let t : ℝ := M / E
  have ht : 0 < t := div_pos hM hE
  let r : ℝ := t ^ (1 / (2 * s))
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have htwoS : 2 * s ≠ 0 := mul_ne_zero (by norm_num) hs.ne'
  have hrs : r ^ (2 * s) = t := by
    dsimp only [r]
    rw [← Real.rpow_mul ht.le]
    rw [show (1 / (2 * s)) * (2 * s) = 1 by field_simp [htwoS],
      Real.rpow_one]
  have hrθ : r ^ (2 * θ) = t ^ (θ / s) := by
    dsimp only [r]
    rw [← Real.rpow_mul ht.le]
    congr 1
    field_simp [hs.ne']
  have hfirst : r ^ (2 * s - 2 * θ) * E =
      E ^ (θ / s) * M ^ (1 - θ / s) := by
    rw [Real.rpow_sub hr, hrs, hrθ]
    dsimp only [t]
    rw [Real.div_rpow hM.le hE.le, Real.rpow_sub hM, Real.rpow_one]
    have hEp : E ^ (θ / s) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
    have hMp : M ^ (θ / s) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    field_simp [hE.ne', hEp, hMp]
  have hsecond : r ^ (-2 * θ) * M =
      E ^ (θ / s) * M ^ (1 - θ / s) := by
    rw [show -2 * θ = -(2 * θ) by ring,
      Real.rpow_neg hr.le, hrθ]
    dsimp only [t]
    rw [Real.div_rpow hM.le hE.le, Real.rpow_sub hM, Real.rpow_one]
    have hEp : E ^ (θ / s) ≠ 0 := (Real.rpow_pos_of_pos hE _).ne'
    have hMp : M ^ (θ / s) ≠ 0 := (Real.rpow_pos_of_pos hM _).ne'
    field_simp [hE.ne', hEp, hMp]
  calc
    P ≤ C * (r ^ (2 * s - 2 * θ) * E + r ^ (-2 * θ) * M) :=
      hbound r hr
    _ = C * (E ^ (θ / s) * M ^ (1 - θ / s) +
        E ^ (θ / s) * M ^ (1 - θ / s)) := by rw [hfirst, hsecond]
    _ = _ := by ring

private theorem supercritical_infinity_squared_bound
    (d s : ℝ) {A D M E R : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hM : 0 ≤ M) (hE : 0 ≤ E) (hR : 0 < R) {n : ℝ≥0∞}
    (hnormR : n ≤ ENNReal.ofReal
      (A * R ^ (-d / 2) * M ^ (1 / 2 : ℝ) + D * R ^ (s - d / 2) * E ^ (1 / 2 : ℝ))) :
    n.toReal ^ 2 ≤ 2 * (A ^ 2 + D ^ 2) *
      (R ^ (2 * s - d) * E + R ^ (-d) * M) := by
  let β := s - d / 2
  let P : ℝ := n.toReal ^ 2
  have hrealR :
      n.toReal ≤
        A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) +
          D * R ^ β * E ^ (1 / 2 : ℝ) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnormR
    have hnonneg : 0 ≤ A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) +
        D * R ^ β * E ^ (1 / 2 : ℝ) := by positivity
    rw [ENNReal.toReal_ofReal hnonneg] at h
    exact h
  have hfirst : (A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ)) ^ 2 =
      A ^ 2 * R ^ (-(d : ℝ)) * M := by
    rw [show A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) =
      A * (R ^ (-(d : ℝ) / 2)) * M ^ (1 / 2 : ℝ) by ring]
    rw [mul_pow, mul_pow,
      ← Real.rpow_mul_natCast hR.le (-(d : ℝ) / 2) 2]
    have hexp : (-(d : ℝ) / 2) * (↑(2 : ℕ) : ℝ) = -(d : ℝ) := by
      push_cast
      ring
    rw [hexp]
    have hMsqrt : (M ^ (1 / 2 : ℝ)) ^ 2 = M := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hM]
    rw [hMsqrt]
  have hsecond :
      (D * R ^ β * E ^ (1 / 2 : ℝ)) ^ 2 =
        D ^ 2 * R ^ (2 * s - (d : ℝ)) * E := by
    rw [show D * R ^ β * E ^ (1 / 2 : ℝ) =
      D * (R ^ β) * E ^ (1 / 2 : ℝ) by ring]
    rw [mul_pow, mul_pow,
      ← Real.rpow_mul_natCast hR.le β 2]
    have hβpow : β * (↑(2 : ℕ) : ℝ) = 2 * s - (d : ℝ) := by
      dsimp only [β]
      push_cast
      ring
    rw [hβpow]
    have hEsqrt : (E ^ (1 / 2 : ℝ)) ^ 2 = E := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hE]
    rw [hEsqrt]
  let U : ℝ := A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ)
  let W : ℝ := D * R ^ β * E ^ (1 / 2 : ℝ)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hNreal : 0 ≤ n.toReal :=
    ENNReal.toReal_nonneg
  have hPbound : P ≤ (U + W) ^ 2 := by
    dsimp only [P, U, W]
    nlinarith only [hrealR, hNreal, hU, hW, sq_nonneg
      (n.toReal -
        (A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) +
          D * R ^ β * E ^ (1 / 2 : ℝ)))]
  have hadd : (U + W) ^ 2 ≤ 2 * U ^ 2 + 2 * W ^ 2 := by
    nlinarith only [sq_nonneg (U - W)]
  have hmassTerm : 0 ≤ R ^ (-(d : ℝ)) * M :=
    mul_nonneg (Real.rpow_nonneg hR.le _) hM
  have henergyTerm : 0 ≤ R ^ (2 * s - (d : ℝ)) * E :=
    mul_nonneg (Real.rpow_nonneg hR.le _) hE
  have hcross :
      A ^ 2 * (R ^ (-(d : ℝ)) * M) +
        D ^ 2 * (R ^ (2 * s - (d : ℝ)) * E) ≤
      (A ^ 2 + D ^ 2) *
        (R ^ (-(d : ℝ)) * M + R ^ (2 * s - (d : ℝ)) * E) := by
    nlinarith only [mul_nonneg (sq_nonneg A) henergyTerm,
      mul_nonneg (sq_nonneg D) hmassTerm]
  calc
    P ≤ (U + W) ^ 2 := hPbound
    _ ≤ 2 * U ^ 2 + 2 * W ^ 2 := hadd
    _ = 2 * (A ^ 2 * (R ^ (-(d : ℝ)) * M) +
        D ^ 2 * (R ^ (2 * s - (d : ℝ)) * E)) := by
      rw [show U ^ 2 =
        (A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ)) ^ 2 by rfl,
        show W ^ 2 = (D * R ^ β * E ^ (1 / 2 : ℝ)) ^ 2 by rfl,
        hfirst, hsecond]
      ring
    _ ≤ 2 * (A ^ 2 + D ^ 2) *
        (R ^ (2 * s - (d : ℝ)) * E + R ^ (-(d : ℝ)) * M) := by
      have := mul_le_mul_of_nonneg_left hcross (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith only [this]

/-- Whole-space supercritical Sobolev data have an actual spatial L∞ norm.
The constant is chosen from d,s alone, before the function. -/
theorem supercritical_global_gagliardo_nirenberg_infinity_exists
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    (hsc : (d : ℝ) < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ, MemHs s f →
      MemLp f ∞ (volume : Measure (Space d)) ∧
        (eLpNorm f ∞ (volume : Measure (Space d))).toReal ^ 2 ≤
          C * (fractionalEnergy s Set.univ Set.univ f).toReal ^
              ((d : ℝ) / (2 * s)) *
            (∫ x : Space d, (f x) ^ 2) ^
              (1 - (d : ℝ) / (2 * s)) := by
  let β : ℝ := s - (d : ℝ) / 2
  let V : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let A : ℝ := V ^ (-(1 / 2 : ℝ))
  let q : ℝ := (1 / 2 : ℝ) ^ β
  let D : ℝ :=
    (((2 : ℝ) ^ ((d : ℝ) + 2 * s) / V) ^ (1 / 2 : ℝ) *
      V ^ (1 / 2 : ℝ)) /
        (V * (1 / 2 : ℝ) ^ d) / (1 - q)
  let C₀ : ℝ := 2 * (A ^ 2 + D ^ 2)
  let C : ℝ := 2 * C₀ + 1
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hβ : 0 < β := by
    dsimp only [β]
    linarith only [hsc]
  have hq : q < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hden : 0 < 1 - q := sub_pos.mpr hq
  have hA : 0 < A := by
    dsimp only [A]
    exact Real.rpow_pos_of_pos hV _
  have hD : 0 ≤ D := by
    dsimp only [D]
    positivity
  have hC₀ : 0 < C₀ := by
    dsimp only [C₀]
    positivity
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro f hf
  let M : ℝ := ∫ x : Space d, (f x) ^ 2
  let E : ℝ := (fractionalEnergy s Set.univ Set.univ f).toReal
  let P : ℝ := (eLpNorm f ∞ (volume : Measure (Space d))).toReal ^ 2
  have hM : 0 ≤ M := integral_nonneg fun x => sq_nonneg (f x)
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hnormBound : ∀ R : ℝ, 0 < R →
      eLpNorm f ∞ (volume : Measure (Space d)) ≤
        ENNReal.ofReal
          (A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) +
            D * R ^ β * E ^ (1 / 2 : ℝ)) := by
    intro R hR
    have hae : ∀ᵐ x ∂(volume : Measure (Space d)),
        ‖f x‖ ≤ A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) +
          D * R ^ β * E ^ (1 / 2 : ℝ) := by
      filter_upwards [hs_ae_value_mean_bound hd hs0 hsc f hf hR] with x hx
      have hosc :
          |f x - (⨍ z in ball x R, f z ∂volume)| ≤
            D * R ^ β * E ^ (1 / 2 : ℝ) := by
        simpa only [D, β, E, Real.sqrt_eq_rpow] using hx
      have hmean :
          |(⨍ z in ball x R, f z ∂volume)| ≤
            A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) := by
        simpa only [A, M, Real.sqrt_eq_rpow] using
          hs_global_l2_ball_average_bound hd f hf x hR
      have htriangle : |f x| ≤
          |f x - (⨍ z in ball x R, f z ∂volume)| +
            |(⨍ z in ball x R, f z ∂volume)| := by
        simpa only [sub_add_cancel] using
          (abs_add_le (f x - (⨍ z in ball x R, f z ∂volume))
            (⨍ z in ball x R, f z ∂volume))
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |f x - (⨍ z in ball x R, f z ∂volume)| +
            |(⨍ z in ball x R, f z ∂volume)| := htriangle
        _ ≤ D * R ^ β * E ^ (1 / 2 : ℝ) +
            A * R ^ (-(d : ℝ) / 2) * M ^ (1 / 2 : ℝ) :=
          add_le_add hosc hmean
        _ = _ := by ring
    rw [eLpNorm_exponent_top hf.1.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hae
  have hfinite : eLpNorm f ∞ (volume : Measure (Space d)) < ∞ := by
    exact (hnormBound 1 zero_lt_one).trans_lt ENNReal.ofReal_lt_top
  have hmem : MemLp f ∞ (volume : Measure (Space d)) :=
      (memLp_iff_eLpNorm_of_ne_zero (by simp)).2 hfinite
  have hscale : ∀ R : ℝ, 0 < R →
      P ≤ 2 * (A ^ 2 + D ^ 2) *
        (R ^ (2 * s - (d : ℝ)) * E + R ^ (-(d : ℝ)) * M) := by
    intro R hR
    exact supercritical_infinity_squared_bound d s hA.le hD hM hE hR (hnormBound R hR)
  have hα : 0 < (d : ℝ) / (2 * s) :=
    div_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs0)
  have hγ : 0 < 1 - (d : ℝ) / (2 * s) := by
    apply sub_pos.mpr
    exact (div_lt_one (mul_pos (by norm_num) hs0)).2 (by exact_mod_cast hsc)
  by_cases hMz : M = 0
  · have hPzero : P = 0 := by
      have hsqzero : (fun x : Space d => (f x) ^ 2) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (f x))
          hf.1.integrable_sq).mp (by simpa only [M] using hMz)
      have hfzero : f =ᵐ[volume] (0 : Space d → ℝ) := by
        filter_upwards [hsqzero] with x hx
        change (f x) ^ 2 = 0 at hx
        exact sq_eq_zero_iff.mp hx
      dsimp only [P]
      rw [eLpNorm_congr_ae hfzero, eLpNorm_zero, ENNReal.toReal_zero]
      norm_num
    refine ⟨hmem, ?_⟩
    change P ≤ C * E ^ ((d : ℝ) / (2 * s)) *
      M ^ (1 - (d : ℝ) / (2 * s))
    rw [hMz, Real.zero_rpow hγ.ne']
    simpa only [mul_zero] using hPzero.le
  · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hMz)
    by_cases hEz : E = 0
    · have hPzero : P ≤ 0 := by
        apply supercritical_infinity_decay_zero
          (K := C₀ * M) (a := (d : ℝ))
          (mul_nonneg (by positivity) hM)
          (Nat.cast_pos.mpr hd)
        intro R hR
        have h := hscale R hR
        rw [hEz, mul_zero, zero_add] at h
        calc
          P ≤ C₀ * (R ^ (-(d : ℝ)) * M) := h
          _ = (C₀ * M) * R ^ (-(d : ℝ)) := by ring
      refine ⟨hmem, ?_⟩
      change P ≤ C * E ^ ((d : ℝ) / (2 * s)) *
        M ^ (1 - (d : ℝ) / (2 * s))
      rw [hEz, Real.zero_rpow hα.ne']
      simpa only [P, mul_zero, zero_mul] using hPzero
    · have hEpos : 0 < E := lt_of_le_of_ne hE (Ne.symm hEz)
      let θ : ℝ := (d : ℝ) / 2
      have hθs : θ < s := by
        dsimp only [θ]
        linarith only [hsc]
      have hbound :
          ∀ r : ℝ, 0 < r →
            P ≤ C₀ *
              (r ^ (2 * s - 2 * θ) * E + r ^ (-2 * θ) * M) := by
        intro r hr
        have h := hscale r hr
        have hθid : 2 * θ = (d : ℝ) := by dsimp only [θ]; ring
        have hθneg : -2 * θ = -(d : ℝ) := by dsimp only [θ]; ring
        rw [hθid, hθneg]
        change P ≤ 2 * (A ^ 2 + D ^ 2) *
          (r ^ (2 * s - (d : ℝ)) * E + r ^ (-(d : ℝ)) * M)
        exact h
      have hopt := supercritical_infinity_optimize_positive
        hEpos hMpos hs0 hbound
      have hθexp : θ / s = (d : ℝ) / (2 * s) := by
        dsimp only [θ]
        field_simp [hs0.ne']
      have hmassExp : 1 - θ / s = 1 - (d : ℝ) / (2 * s) := by
        rw [hθexp]
      have hshape :
          P ≤ (2 * C₀) * E ^ ((d : ℝ) / (2 * s)) *
            M ^ (1 - (d : ℝ) / (2 * s)) := by
        simpa only [hθexp, hmassExp] using hopt
      have hcoef : 2 * C₀ ≤ C := by dsimp only [C]; linarith
      have hfactor :
          0 ≤ E ^ ((d : ℝ) / (2 * s)) *
            M ^ (1 - (d : ℝ) / (2 * s)) :=
        mul_nonneg (Real.rpow_nonneg hE _) (Real.rpow_nonneg hM _)
      refine ⟨hmem, ?_⟩
      change P ≤ C * E ^ ((d : ℝ) / (2 * s)) *
        M ^ (1 - (d : ℝ) / (2 * s))
      calc
        _ ≤ (2 * C₀) * E ^ ((d : ℝ) / (2 * s)) *
            M ^ (1 - (d : ℝ) / (2 * s)) := hshape
        _ ≤ C * E ^ ((d : ℝ) / (2 * s)) *
            M ^ (1 - (d : ℝ) / (2 * s)) :=
          by
            simpa only [mul_assoc] using
              (mul_le_mul_of_nonneg_right hcoef hfactor)

end MathLeanDirichletHeatKernelBounds.Internal
