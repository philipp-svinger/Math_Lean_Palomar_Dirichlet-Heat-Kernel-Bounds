/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalSobolev

/-! Lowering the differentiability order in the Gagliardo energy. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

/-- At distances below one the higher order kernel dominates. At larger distances
the lower order difference is controlled by two copies of an integrable radial
kernel times the squared values. -/
theorem lowerOrder_gagliardo_sq_le (s θ : ℝ) (hθ : 0 < θ) (hθs : θ < s)
    (v : Space d → ℝ) (z : Space d × Space d) :
    (gagliardoDifference θ v z) ^ 2 ≤
      (gagliardoDifference s v z) ^ 2 +
      2 * (v z.1) ^ 2 * cutoffEnergyRadialMajorant θ 1 (z.1 - z.2) +
      2 * (v z.2) ^ 2 * cutoffEnergyRadialMajorant θ 1 (z.1 - z.2) := by
  let r := ‖z.1 - z.2‖
  have hqθ : 0 ≤ r ^ ((d : ℝ) + 2 * θ) := by positivity
  have hqs : 0 ≤ r ^ ((d : ℝ) + 2 * s) := by positivity
  by_cases hz : z.1 = z.2
  · simp only [gagliardoDifference, hz, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0),
      zero_add]
    have hrad := cutoffEnergyRadialMajorant_nonneg θ 1 (0 : Space d)
    have hterm : 0 ≤ 2 * (v z.2) ^ 2 * cutoffEnergyRadialMajorant θ 1 0 :=
      mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hrad
    exact add_nonneg hterm hterm
  rw [gagliardoDifference_sq, gagliardoDifference_sq]
  by_cases hr : r < 1
  · have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    have hpow : r ^ ((d : ℝ) + 2 * s) ≤ r ^ ((d : ℝ) + 2 * θ) :=
      Real.rpow_le_rpow_of_exponent_ge hr0 (le_of_lt hr) (by linarith)
    have hmain : (v z.1 - v z.2) ^ 2 / r ^ ((d : ℝ) + 2 * θ) ≤
        (v z.1 - v z.2) ^ 2 / r ^ ((d : ℝ) + 2 * s) := by
      gcongr
    have hK := cutoffEnergyRadialMajorant_nonneg θ 1 (z.1 - z.2)
    nlinarith [mul_nonneg (sq_nonneg (v z.1)) hK,
      mul_nonneg (sq_nonneg (v z.2)) hK]
  · have hr1 : 1 ≤ r := le_of_not_gt hr
    have hrpos : 0 < r := lt_of_lt_of_le one_pos hr1
    have hqpos : 0 < r ^ ((d : ℝ) + 2 * θ) := Real.rpow_pos_of_pos hrpos _
    have hqone : 1 ≤ r ^ ((d : ℝ) + 2 * θ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr1 (show (0 : ℝ) ≤ (d : ℝ) + 2 *
        θ by positivity)
    have hK : cutoffEnergyRadialMajorant θ 1 (z.1 - z.2) =
        1 / r ^ ((d : ℝ) + 2 * θ) := by
      have hnot : z.1 - z.2 ∉ Metric.ball (0 : Space d) 1 := by
        simpa [Metric.mem_ball, r] using hr
      simp only [cutoffEnergyRadialMajorant, Set.indicator_of_notMem hnot,
        Set.indicator_of_mem (Set.mem_compl hnot), zero_add, one_div]
      rw [show -(d : ℝ) - 2 * θ = -((d : ℝ) + 2 * θ) by ring,
        Real.rpow_neg (norm_nonneg _)]
    rw [hK]
    have hsq : (v z.1 - v z.2) ^ 2 ≤
        2 * (v z.1) ^ 2 + 2 * (v z.2) ^ 2 := by nlinarith [sq_nonneg (v z.1 + v z.2)]
    have hdiv := div_le_div_of_nonneg_right hsq hqpos.le
    have hsnonneg : 0 ≤ (v z.1 - v z.2) ^ 2 / r ^ ((d : ℝ) + 2 * s) := div_nonneg (sq_nonneg _) hqs
    calc
      _ ≤ (2 * (v z.1) ^ 2 + 2 * (v z.2) ^ 2) / r ^ ((d : ℝ) + 2 * θ) := hdiv
      _ = 2 * (v z.1) ^ 2 * (1 / r ^ ((d : ℝ) + 2 * θ)) +
          2 * (v z.2) ^ 2 * (1 / r ^ ((d : ℝ) + 2 * θ)) := by ring
      _ ≤ _ := by dsimp [r] at hsnonneg ⊢; linarith

/-- The finite lower-order energy is quantitatively bounded by higher-order
energy and L² mass, with an explicit radial constant. -/
theorem lowerOrder_energy_bound (hd : 0 < d) (s θ : ℝ)
    (hθ : 0 < θ) (hθs : θ < s) (hs1 : s < 1) :
    ∀ v : Space d → ℝ, MemHs s v → MemHs θ v ∧
      (fractionalEnergy θ Set.univ Set.univ v).toReal ≤
        (fractionalEnergy s Set.univ Set.univ v).toReal +
          4 * ((d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
            ((2 - 2 * θ)⁻¹ + (2 * θ)⁻¹)) *
            (∫ x : Space d, (v x) ^ 2) := by
  intro v hv
  let K : Space d × Space d → ℝ := fun z =>
    cutoffEnergyRadialMajorant θ 1 (z.1 - z.2)
  have hG : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2) volume := by
    have h := ((memHs_iff_memLp_gagliardo s v).1 hv).2
    simpa only [Real.norm_eq_abs, sq_abs] using
      h.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hK1 : Integrable (fun z : Space d × Space d => (v z.1) ^ 2 * K z) volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hθ (by linarith) (by norm_num) hv.1
  have hK2 : Integrable (fun z : Space d × Space d => (v z.2) ^ 2 * K z) volume :=
    integrable_sq_mul_cutoffEnergyRadialMajorant hd hθ (by linarith) (by norm_num) hv.1
  have hsum : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference s v z) ^ 2 +
        2 * (v z.1) ^ 2 * K z + 2 * (v z.2) ^ 2 * K z) volume := by
    convert (hG.add (hK1.const_mul 2)).add (hK2.const_mul 2) using 1
    funext z; simp only [Pi.add_apply]; ring
  have hθmeas : AEStronglyMeasurable (fun z : Space d × Space d =>
      (gagliardoDifference θ v z) ^ 2) volume :=
    (((measurable_gagliardoDifference θ hv.1.aemeasurable.measurable_mk).aemeasurable.congr
      (gagliardoDifference_congr_ae θ hv.1.aemeasurable.ae_eq_mk).symm).pow_const
        2).aestronglyMeasurable
  have hθI : Integrable (fun z : Space d × Space d =>
      (gagliardoDifference θ v z) ^ 2) volume := by
    apply Integrable.mono' hsum hθmeas
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact lowerOrder_gagliardo_sq_le s θ hθ hθs v z
  have hθG : MemLp (gagliardoDifference θ v) 2 volume :=
    (memLp_two_iff_integrable_sq
      ((measurable_gagliardoDifference θ hv.1.aemeasurable.measurable_mk).aemeasurable.congr
        (gagliardoDifference_congr_ae θ hv.1.aemeasurable.ae_eq_mk).symm).aestronglyMeasurable).2
          hθI
  have hvθ : MemHs θ v := (memHs_iff_memLp_gagliardo θ v).2 ⟨hv.1, hθG⟩
  refine ⟨hvθ, ?_⟩
  have hbound := integral_mono hθI hsum (lowerOrder_gagliardo_sq_le s θ hθ hθs v)
  have hK1eq : (∫ z : Space d × Space d, (v z.1) ^ 2 * K z) =
      (∫ x : Space d, (v x) ^ 2) *
        (∫ x : Space d, cutoffEnergyRadialMajorant θ 1 x) := by
    let f : Space d × Space d → ℝ := fun z =>
      (v z.2) ^ 2 * cutoffEnergyRadialMajorant θ 1 (z.1 - z.2)
    have hmp := Measure.measurePreserving_swap
      (μ := (volume : Measure (Space d))) (ν := (volume : Measure (Space d)))
    have hswap := hmp.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f
    rw [← space_pair_volume_eq_prod] at hswap
    have hEq : (∫ z : Space d × Space d, (v z.1) ^ 2 * K z) =
        ∫ z : Space d × Space d, f z := by
      calc
        _ = ∫ z : Space d × Space d, f z.swap := by
          congr 1; funext z
          dsimp [f, K]
          rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
            cutoffEnergyRadialMajorant_neg]
        _ = _ := hswap
    rw [hEq]
    exact integral_sq_mul_cutoffEnergyRadialMajorant hd hθ (by linarith)
      (by norm_num) hv.1
  have hK2eq := integral_sq_mul_cutoffEnergyRadialMajorant hd hθ
    (by linarith : θ < 1) (by norm_num : (0 : ℝ) < 1) hv.1
  rw [fractionalEnergy_toReal_eq_integral_gagliardo_sq θ v hθI,
    fractionalEnergy_toReal_eq_integral_gagliardo_sq s v hG]
  calc
    _ ≤ ∫ z : Space d × Space d,
      (gagliardoDifference s v z) ^ 2 +
        2 * (v z.1) ^ 2 * K z + 2 * (v z.2) ^ 2 * K z := hbound
    _ = (∫ z : Space d × Space d, (gagliardoDifference s v z) ^ 2) +
        2 * (∫ z : Space d × Space d, (v z.1) ^ 2 * K z) +
        2 * (∫ z : Space d × Space d, (v z.2) ^ 2 * K z) := by
      have hA : Integrable (fun z : Space d × Space d =>
          2 * (v z.1) ^ 2 * K z) volume := by
        convert hK1.const_mul 2 using 1
        funext z; ring
      have hB : Integrable (fun z : Space d × Space d =>
          2 * (v z.2) ^ 2 * K z) volume := by
        convert hK2.const_mul 2 using 1
        funext z; ring
      have houter := integral_add (hG.add hA) hB
      have hinner := integral_add hG hA
      simp only [Pi.add_apply] at houter hinner
      rw [houter, hinner]
      have hAeq : (∫ z : Space d × Space d, 2 * (v z.1) ^ 2 * K z) =
          2 * (∫ z : Space d × Space d, (v z.1) ^ 2 * K z) := by
        calc
          _ = ∫ z : Space d × Space d, 2 * ((v z.1) ^ 2 * K z) := by
            congr 1; funext z; ring
          _ = _ := integral_const_mul _ _
      have hBeq : (∫ z : Space d × Space d, 2 * (v z.2) ^ 2 * K z) =
          2 * (∫ z : Space d × Space d, (v z.2) ^ 2 * K z) := by
        calc
          _ = ∫ z : Space d × Space d, 2 * ((v z.2) ^ 2 * K z) := by
            congr 1; funext z; ring
          _ = _ := integral_const_mul _ _
      rw [hAeq, hBeq]
    _ = _ := by
      rw [hK1eq, hK2eq,
        integral_cutoffEnergyRadialMajorant hd hθ (by linarith : θ < 1)
          (by norm_num : (0 : ℝ) < 1)]
      norm_num
      ring

/-- The lower-order comparison and sharp Sobolev estimate yield a finite
exponent with a bound by the full higher-order Hˢ mass. -/
theorem lowerOrder_sobolev (hd : 0 < d) (s θ : ℝ)
    (hθ : 0 < θ) (hθs : θ < s) (hs1 : s < 1)
    (hdθ : 2 * θ < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space d → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * θ))) volume ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * θ))) volume).toReal ^ 2 ≤
        C * ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space d, (v x) ^ 2) := by
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * θ)⁻¹ + (2 * θ)⁻¹)
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  obtain ⟨C₀, hC₀, hSob⟩ := fractionalSobolev_real θ ⟨hθ, by linarith⟩ hdθ
  refine ⟨C₀ * (1 + 4 * A), by positivity, ?_⟩
  intro v hv
  obtain ⟨hvθ, henergy⟩ := lowerOrder_energy_bound hd s θ hθ hθs hs1 v hv
  obtain ⟨hLp, hLpBound⟩ := hSob v hvθ
  refine ⟨hLp, ?_⟩
  have hE : 0 ≤ (fractionalEnergy s Set.univ Set.univ v).toReal := ENNReal.toReal_nonneg
  have hL2 : 0 ≤ (∫ x : Space d, (v x) ^ 2) :=
    integral_nonneg fun x => sq_nonneg _
  calc
    _ ≤ C₀ * (fractionalEnergy θ Set.univ Set.univ v).toReal := hLpBound
    _ ≤ C₀ * ((fractionalEnergy s Set.univ Set.univ v).toReal +
        4 * A * (∫ x : Space d, (v x) ^ 2)) :=
      mul_le_mul_of_nonneg_left (by simpa only [A] using henergy) hC₀.le
    _ ≤ C₀ * (1 + 4 * A) *
        ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space d, (v x) ^ 2) := by
      nlinarith [mul_nonneg (mul_nonneg hC₀.le (by positivity : 0 ≤ 4 * A)) hE,
        mul_nonneg hC₀.le hL2]

/-- A single finite Sobolev exponent above two exists in every dimension,
including dimension one, by lowering the order to `s/2`. -/
theorem dimensionSafe_sobolev (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    2 < 2 * (d : ℝ) / ((d : ℝ) - s) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space d → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - s))) volume ∧
      (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - s))) volume).toReal ^ 2 ≤
        C * ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space d, (v x) ^ 2) := by
  have hdreal : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hds : s < (d : ℝ) := by linarith
  have hden : 0 < (d : ℝ) - s := by linarith
  constructor
  · apply (lt_div_iff₀ hden).2
    nlinarith
  · simpa only [show 2 * (s / 2) = s by ring] using
      lowerOrder_sobolev hd s (s / 2) (by linarith) (by linarith) hs1
        (by nlinarith)

/-- In dimension one, every prescribed finite exponent strictly above two
is the sharp exponent of a suitable lower order below `1/2`. -/
theorem oneDim_finiteLp (s p : ℝ) (hscritical : (1 / 2 : ℝ) ≤ s)
    (hs1 : s < 1) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space 1 → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal p) volume ∧
      (eLpNorm v (ENNReal.ofReal p) volume).toReal ^ 2 ≤
        C * ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space 1, (v x) ^ 2) := by
  let θ : ℝ := (p - 2) / (2 * p)
  have hp0 : 0 < p := by linarith
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθhalf : θ < (1 / 2 : ℝ) := by
    dsimp [θ]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * p)).2
    nlinarith
  have hq : 2 * (1 : ℝ) / ((1 : ℝ) - 2 * θ) = p := by
    dsimp [θ]
    field_simp
    nlinarith
  simpa only [Nat.cast_one, hq] using
    lowerOrder_sobolev (d := 1) (by norm_num) s θ hθ
      (lt_of_lt_of_le hθhalf hscritical) hs1 (by norm_num at hθhalf ⊢; linarith)

/-- Including the endpoint `p = 2`, every prescribed finite exponent at least
two is attained in the critical and supercritical one-dimensional range. -/
theorem oneDim_finiteLp_ge_two (s p : ℝ) (hscritical : (1 / 2 : ℝ) ≤ s)
    (hs1 : s < 1) (hp : 2 ≤ p) (v : Space 1 → ℝ) (hv : MemHs s v) :
    MemLp v (ENNReal.ofReal p) volume := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · simpa using hv.1
  · obtain ⟨C, hC, hLp⟩ := oneDim_finiteLp s p hscritical hs1 hp'
    exact (hLp v hv).1

/-- The real squared L² norm is exactly the real L² mass for concrete inputs. -/
theorem eLpNorm_two_toReal_sq_eq_integral_sq (v : Space d → ℝ)
    (hv : MemLp v 2 volume) :
    (eLpNorm v 2 volume).toReal ^ 2 = ∫ x : Space d, (v x) ^ 2 := by
  have hI : 0 ≤ (∫ x : Space d, (v x) ^ 2) := integral_nonneg fun x => sq_nonneg _
  have h := hv.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ENNReal) ≠ 0)
    (by norm_num : (2 : ENNReal) ≠ ∞)
  norm_num at h
  rw [h, ENNReal.toReal_ofReal]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hI]
    norm_num
  · exact Real.rpow_nonneg hI _

/-- The one-dimensional finite-exponent embedding is quantitative also at
the endpoint `p = 2`, where it is the defining L² part of `MemHs`. -/
theorem oneDim_finiteLp_ge_two_bound (s p : ℝ)
    (hscritical : (1 / 2 : ℝ) ≤ s) (hs1 : s < 1) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space 1 → ℝ, MemHs s v →
      MemLp v (ENNReal.ofReal p) volume ∧
      (eLpNorm v (ENNReal.ofReal p) volume).toReal ^ 2 ≤
        C * ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space 1, (v x) ^ 2) := by
  rcases eq_or_lt_of_le hp with rfl | hp'
  · refine ⟨1, by norm_num, ?_⟩
    intro v hv
    have hLp : MemLp v (ENNReal.ofReal (2 : ℝ)) volume := by simpa using hv.1
    refine ⟨hLp, ?_⟩
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [htwo, eLpNorm_two_toReal_sq_eq_integral_sq v hv.1]
    have hE : 0 ≤ (fractionalEnergy s Set.univ Set.univ v).toReal := ENNReal.toReal_nonneg
    nlinarith
  · exact oneDim_finiteLp s p hscritical hs1 hp'

/-- The concrete L⁴ estimate holds at and above the one-dimensional critical
order. It uses the fixed lower order `1/4`. -/
theorem oneDim_L4 (s : ℝ) (hscritical : (1 / 2 : ℝ) ≤ s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space 1 → ℝ, MemHs s v →
      MemLp v 4 volume ∧
      (eLpNorm v 4 volume).toReal ^ 2 ≤
        C * ((fractionalEnergy s Set.univ Set.univ v).toReal +
          ∫ x : Space 1, (v x) ^ 2) := by
  simpa using oneDim_finiteLp s 4 hscritical hs1 (by norm_num)

theorem oneDim_L4_half :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space 1 → ℝ, MemHs (1 / 2 : ℝ) v →
      MemLp v 4 volume ∧
      (eLpNorm v 4 volume).toReal ^ 2 ≤
        C * ((fractionalEnergy (1 / 2 : ℝ) Set.univ Set.univ v).toReal +
          ∫ x : Space 1, (v x) ^ 2) := by
  exact oneDim_L4 (1 / 2) le_rfl (by norm_num)

theorem oneDim_L4_threeQuarters :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Space 1 → ℝ, MemHs (3 / 4 : ℝ) v →
      MemLp v 4 volume ∧
      (eLpNorm v 4 volume).toReal ^ 2 ≤
        C * ((fractionalEnergy (3 / 4 : ℝ) Set.univ Set.univ v).toReal +
          ∫ x : Space 1, (v x) ^ 2) := by
  exact oneDim_L4 (3 / 4) (by norm_num) (by norm_num)

/-- The cutoff's L² mass is bounded by the mass on the larger ball. -/
theorem ballCutoff_sq_integral_le_ball (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ)
    (hv : MemLp v 2 (volume.restrict (Metric.ball x₀ (2 * R)))) :
    (∫ x : Space d, (ballCutoff x₀ R hR x * v x) ^ 2) ≤
      ∫ x : Space d in Metric.ball x₀ (2 * R), (v x) ^ 2 := by
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hw : MemLp w 2 volume := ballCutoff_mul_memLp_of_ball x₀ R hR hv
  have hInd : MemLp (B.indicator v) 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 hv
  have hwI : Integrable (fun x : Space d => (w x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hw.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hIndI : Integrable (fun x : Space d => (B.indicator v x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hInd.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hpoint (x : Space d) : (w x) ^ 2 ≤ (B.indicator v x) ^ 2 := by
    by_cases hx : x ∈ B
    · have hη := ballCutoff_mem_Icc x₀ R hR x
      have hηsq : (ballCutoff x₀ R hR x) ^ 2 ≤ 1 := by
        calc
          _ = ballCutoff x₀ R hR x * ballCutoff x₀ R hR x := pow_two _
          _ ≤ ballCutoff x₀ R hR x * 1 :=
            mul_le_mul_of_nonneg_left hη.2 hη.1
          _ ≤ 1 := by simpa using hη.2
      simp only [Set.indicator_of_mem hx]
      calc
        (w x) ^ 2 = (ballCutoff x₀ R hR x) ^ 2 * (v x) ^ 2 := by dsimp [w]; ring
        _ ≤ 1 * (v x) ^ 2 := mul_le_mul_of_nonneg_right hηsq (sq_nonneg _)
        _ = _ := by ring
    · have hwzero : w x = 0 := by
        by_contra hn
        have hx' := ballCutoff_mul_support x₀ R hR v hn
        have hxB : x ∈ B := by
          change dist x x₀ < 2 * R
          have h : dist x x₀ < 3 * R / 4 := hx'
          linarith
        exact hx hxB
      simp [hwzero, Set.indicator, hx]
  have hmono := integral_mono hwI hIndI hpoint
  change (∫ x : Space d, (w x) ^ 2) ≤ _
  have hEq : (∫ x : Space d, (B.indicator v x) ^ 2) =
      ∫ x : Space d in B, (v x) ^ 2 := by
    rw [← integral_indicator hB]
    congr 1
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [← hEq]
  exact hmono

/-- A regional Hˢ input has the lower-order Sobolev bound on the smaller ball.
Both constants are fixed before the center, radius and function. -/
theorem lowerOrder_sobolev_regional (hd : 0 < d) (s θ : ℝ)
    (hθ : 0 < θ) (hθs : θ < s) (hs1 : s < 1)
    (hdθ : 2 * θ < (d : ℝ)) :
    ∃ C Ccut : ℝ, 0 < C ∧ 0 < Ccut ∧
      ∀ (x₀ : Space d) (R : ℝ) (_hR : 0 < R) (v : Space d → ℝ),
        MemLocalEnergy s (Metric.ball x₀ (2 * R))
          (Metric.ball x₀ (2 * R)) v →
        MemLp v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * θ)))
          (volume.restrict (Metric.ball x₀ (R / 2))) ∧
        (eLpNorm v (ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * θ)))
          (volume.restrict (Metric.ball x₀ (R / 2)))).toReal ^ 2 ≤
          C * (2 * (fractionalEnergy s (Metric.ball x₀ (2 * R))
            (Metric.ball x₀ (2 * R)) v).toReal +
            Ccut * R ^ (-2 * s) *
              (∫ x : Space d in Metric.ball x₀ (2 * R), (v x) ^ 2) +
            (∫ x : Space d in Metric.ball x₀ (2 * R), (v x) ^ 2)) := by
  obtain ⟨C, hC, hSob⟩ := lowerOrder_sobolev hd s θ hθ hθs hs1 hdθ
  obtain ⟨Ccut, hCcut, hCut⟩ := ballCutoff_regional_energy_bound hd
    (lt_trans hθ hθs) hs1
  refine ⟨C, Ccut, hC, hCcut, ?_⟩
  intro x₀ R hR v hv
  let w : Space d → ℝ := fun x => ballCutoff x₀ R hR x * v x
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let S : Set (Space d) := Metric.ball x₀ (R / 2)
  let q : ENNReal := ENNReal.ofReal (2 * (d : ℝ) / ((d : ℝ) - 2 * θ))
  have hw : MemHs s w := hv.mul_cutoff_memHs hd (lt_trans hθ hθs) hs1 x₀ R hR
  obtain ⟨hwLp, hwBound⟩ := hSob w hw
  have heq : v =ᵐ[volume.restrict S] w :=
    ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet (fun x hx => by
      have hxclosed : x ∈ Metric.closedBall x₀ (R / 2) := Metric.ball_subset_closedBall hx
      simp [w, ballCutoff_one x₀ R hR hxclosed])
  have hlocal : MemLp v q (volume.restrict S) :=
    (memLp_congr_ae heq).2 (hwLp.restrict S)
  have hnorm : eLpNorm v q (volume.restrict S) ≤ eLpNorm w q volume := by
    calc
      _ = eLpNorm w q (volume.restrict S) := eLpNorm_congr_ae heq
      _ ≤ _ := eLpNorm_mono_measure w Measure.restrict_le_self
  have hfinite : eLpNorm w q volume ≠ ∞ := hwLp.eLpNorm_ne_top
  have hnormreal := ENNReal.toReal_mono hfinite hnorm
  have hnormsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hnormreal 2
  have hCutBound := hCut x₀ R hR v hv
  have hMass := ballCutoff_sq_integral_le_ball x₀ R hR v hv.2.1
  have hMass' : (∫ x : Space d, (w x) ^ 2) ≤
      ∫ x : Space d in B, (v x) ^ 2 := hMass
  refine ⟨hlocal, ?_⟩
  calc
    _ ≤ (eLpNorm w q volume).toReal ^ 2 := hnormsq
    _ ≤ C * ((fractionalEnergy s Set.univ Set.univ w).toReal +
      ∫ x : Space d, (w x) ^ 2) := hwBound
    _ ≤ C * (2 * (fractionalEnergy s B B v).toReal +
        Ccut * R ^ (-2 * s) * (∫ x : Space d in B, (v x) ^ 2) +
        (∫ x : Space d in B, (v x) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith [hCutBound]

/-- The one-dimensional local L⁴ estimate, valid at the critical order and
above it, uses regional energy and L² mass on the larger ball. -/
theorem oneDim_regional_L4 (s : ℝ) (hscritical : (1 / 2 : ℝ) ≤ s)
    (hs1 : s < 1) :
    ∃ C Ccut : ℝ, 0 < C ∧ 0 < Ccut ∧
      ∀ (x₀ : Space 1) (R : ℝ) (_hR : 0 < R) (v : Space 1 → ℝ),
        MemLocalEnergy s (Metric.ball x₀ (2 * R))
          (Metric.ball x₀ (2 * R)) v →
        MemLp v 4 (volume.restrict (Metric.ball x₀ (R / 2))) ∧
        (eLpNorm v 4 (volume.restrict (Metric.ball x₀ (R / 2)))).toReal ^ 2 ≤
          C * (2 * (fractionalEnergy s (Metric.ball x₀ (2 * R))
            (Metric.ball x₀ (2 * R)) v).toReal +
            Ccut * R ^ (-2 * s) *
              (∫ x : Space 1 in Metric.ball x₀ (2 * R), (v x) ^ 2) +
            (∫ x : Space 1 in Metric.ball x₀ (2 * R), (v x) ^ 2)) := by
  have hθs : (1 / 4 : ℝ) < s := by linarith
  have hq : ENNReal.ofReal (2 * (1 : ℝ) / ((1 : ℝ) - 2 * (1 / 4 : ℝ))) = 4 := by
    norm_num
  simpa only [Nat.cast_one, hq] using
    lowerOrder_sobolev_regional (d := 1) (by norm_num) s (1 / 4)
      (by norm_num) hθs hs1 (by norm_num)

end MathLeanDirichletHeatKernelBounds.Internal
