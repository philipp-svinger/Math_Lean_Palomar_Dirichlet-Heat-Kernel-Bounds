/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Algebra and representative invariance for the public tail functionals. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric
open scoped ENNReal

variable {d : ℕ}

/-- The spatial weighted tail is independent of the representative. -/
theorem weightedTailNorm_congr_ae (s : ℝ) {v w : Space d → ℝ}
    (h : v =ᵐ[volume] w) : weightedTailNorm s v = weightedTailNorm s w := by
  unfold weightedTailNorm
  apply lintegral_congr_ae
  filter_upwards [h] with y hy
  rw [hy]

/-- Scaling a spatial function scales its weighted tail by the absolute scalar. -/
theorem weightedTailNorm_smul (s c : ℝ) (v : Space d → ℝ) :
    weightedTailNorm s (fun y => c * v y) =
      ENNReal.ofReal |c| * weightedTailNorm s v := by
  unfold weightedTailNorm
  have hp (y : Space d) :
      ENNReal.ofReal (|c * v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) =
        ENNReal.ofReal |c| *
          ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg c), abs_mul]
    ring_nf
  simp_rw [hp]
  exact lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)

/-- The weighted norm obeys the triangle inequality for measurable representatives. -/
theorem weightedTailNorm_add_le (s : ℝ) {v w : Space d → ℝ}
    (hv : Measurable v) :
    weightedTailNorm s (fun y => v y + w y) ≤
      weightedTailNorm s v + weightedTailNorm s w := by
  unfold weightedTailNorm
  have hpoint (y : Space d) :
      ENNReal.ofReal (|v y + w y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) +
          ENNReal.ofReal (|w y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
    have hd : 0 ≤ (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_nonneg (by positivity) _
    have ha : 0 ≤ |v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (abs_nonneg _) hd
    have hb : 0 ≤ |w y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (abs_nonneg _) hd
    calc
      _ ≤ ENNReal.ofReal ((|v y| + |w y|) /
          (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (abs_add_le _ _) hd)
      _ = _ := by rw [add_div, ENNReal.ofReal_add ha hb]
  calc
    _ ≤ ∫⁻ y, (ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) +
        ENNReal.ofReal (|w y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) :=
      lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_add_left]
      have hden : Measurable (fun y : Space d =>
          (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by fun_prop
      exact ENNReal.measurable_ofReal.comp
        ((continuous_abs.measurable.comp hv).div hden)

/-- Triangle inequality for almost-everywhere measurable spatial data. -/
theorem weightedTailNorm_add_le_ae (s : ℝ) {v w : Space d → ℝ}
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hw : AEMeasurable w (volume : Measure (Space d))) :
    weightedTailNorm s (fun y => v y + w y) ≤
      weightedTailNorm s v + weightedTailNorm s w := by
  let v' := hv.mk v
  let w' := hw.mk w
  calc
    weightedTailNorm s (fun y => v y + w y) =
        weightedTailNorm s (fun y => v' y + w' y) :=
      weightedTailNorm_congr_ae s (hv.ae_eq_mk.fun_add hw.ae_eq_mk)
    _ ≤ weightedTailNorm s v' + weightedTailNorm s w' :=
      weightedTailNorm_add_le s hv.measurable_mk
    _ = _ := by rw [← weightedTailNorm_congr_ae s hv.ae_eq_mk,
                    ← weightedTailNorm_congr_ae s hw.ae_eq_mk]

/-- The weighted tail of measurable space-time data is measurable in time. -/
theorem measurable_weightedTailNorm_time (s : ℝ) {u : SpaceTime d → ℝ}
    (hu : Measurable u) :
    Measurable (fun t => weightedTailNorm s (fun y => u (t, y))) := by
  have hden : Measurable (fun z : SpaceTime d =>
      (1 + ‖z.2‖) ^ ((d : ℝ) + 2 * s)) := by fun_prop
  have hinner : Measurable (fun z : SpaceTime d =>
      ENNReal.ofReal (|u z| / (1 + ‖z.2‖) ^ ((d : ℝ) + 2 * s))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu).div hden)
  simpa only [weightedTailNorm] using
    (Measurable.lintegral_prod_right (ν := (volume : Measure (Space d))) hinner)


/-- Finite weighted tail supplies local `L¹` on every ball. -/
theorem weightedTailNorm_integrableOn_ball (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    {v : Space d → ℝ} (hv : AEMeasurable v volume)
    (hfin : weightedTailNorm s v < ∞) (x : Space d) (R : ℝ) (hR : 0 < R) :
    IntegrableOn v (ball x R) volume := by
  let C : ℝ := (1 + R + ‖x‖) ^ ((d : ℝ) + 2 * s)
  have hm : 0 ≤ (d : ℝ) + 2 * s := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  have hp (y : Space d) (hy : y ∈ ball x R) :
      ENNReal.ofReal |v y| ≤ ENNReal.ofReal C *
        ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
    have hnorm : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - x) x
    have hyr : ‖y - x‖ < R := by simpa only [mem_ball, dist_eq_norm] using hy
    have hbase : 1 + ‖y‖ ≤ 1 + R + ‖x‖ := by linarith
    have hdenpos : 0 < (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow : (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) ≤ C :=
      Real.rpow_le_rpow (by positivity) hbase hm
    have hratio : 0 ≤ |v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (abs_nonneg _) hdenpos.le
    have hreal : |v y| ≤ C *
        (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
      calc
        _ = (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) *
            (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow hratio
    calc
      _ ≤ ENNReal.ofReal (C *
          (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = _ := ENNReal.ofReal_mul hC
  have hlin : (∫⁻ y in ball x R, ENNReal.ofReal |v y|) ≤
      ENNReal.ofReal C * weightedTailNorm s v := by
    calc
      _ ≤ ∫⁻ y in ball x R,
          ENNReal.ofReal C *
            ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        exact hp y hy
      _ = ENNReal.ofReal C *
          (∫⁻ y in ball x R,
            ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
      _ ≤ _ := by
        unfold weightedTailNorm
        apply mul_le_mul_of_nonneg_left _ bot_le
        simpa only [Measure.restrict_univ] using
          (lintegral_mono_set (Set.subset_univ (ball x R)) :
            (∫⁻ y in ball x R,
              ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) ≤
              ∫⁻ y in Set.univ,
                ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)))
  have hlt : (∫⁻ y in ball x R, ENNReal.ofReal |v y|) < ∞ :=
    lt_of_le_of_lt hlin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hmabs : AEStronglyMeasurable (fun y : Space d => |v y|)
      (volume.restrict (ball x R)) :=
    (continuous_abs.measurable.comp_aemeasurable hv.restrict).aestronglyMeasurable
  have hint : Integrable (fun y : Space d => |v y|)
      (volume.restrict (ball x R)) :=
    (lintegral_ofReal_ne_top_iff_integrable hmabs
      (Filter.Eventually.of_forall fun y => abs_nonneg (v y))).mp hlt.ne
  exact (integrable_norm_iff hv.restrict.aestronglyMeasurable).mp
    (by simpa only [Real.norm_eq_abs] using hint)

/-- A finite weighted tail gives a finite ordinary tail at every positive radius and center. -/
theorem tail_lt_top_of_weightedTailNorm_lt_top (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    {v : Space d → ℝ} (hfin : weightedTailNorm s v < ∞)
    (x : Space d) (R : ℝ) (hR : 0 < R) :
    tail s R x (fun z => v z.2) 0 < ∞ := by
  let K : ℝ := 1 + (1 + ‖x‖) / R
  have hK : 0 < K := by dsimp [K]; positivity
  have hm : 0 ≤ (d : ℝ) + 2 * s := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    linarith
  have hp (y : Space d) (hy : y ∈ (ball x R)ᶜ) :
      ENNReal.ofReal (|v y| / ‖y - x‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) *
          ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
    have hdist : R ≤ ‖y - x‖ := by
      have hnot : ¬ ‖y - x‖ < R := by
        simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hy
      exact le_of_not_gt hnot
    have hdistpos : 0 < ‖y - x‖ := lt_of_lt_of_le hR hdist
    have hnorm : ‖y‖ ≤ ‖y - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using norm_add_le (y - x) x
    have hratio : 1 + ‖x‖ ≤ ((1 + ‖x‖) / R) * ‖y - x‖ := by
      calc
        _ = ((1 + ‖x‖) / R) * R := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdist (by positivity)
    have hbase : 1 + ‖y‖ ≤ K * ‖y - x‖ := by
      dsimp [K]
      nlinarith
    have hA : 0 < ‖y - x‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos hdistpos _
    have hW : 0 < (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (by positivity) _
    have hpow : (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) ≤
        K ^ ((d : ℝ) + 2 * s) * ‖y - x‖ ^ ((d : ℝ) + 2 * s) := by
      calc
        _ ≤ (K * ‖y - x‖) ^ ((d : ℝ) + 2 * s) :=
          Real.rpow_le_rpow (by positivity) hbase hm
        _ = _ := Real.mul_rpow hK.le hdistpos.le
    have hreal : |v y| / ‖y - x‖ ^ ((d : ℝ) + 2 * s) ≤
        K ^ ((d : ℝ) + 2 * s) *
          (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
      calc
        _ ≤ (K ^ ((d : ℝ) + 2 * s) * |v y|) /
            (1 + ‖y‖) ^ ((d : ℝ) + 2 * s) := by
          apply (div_le_div_iff₀ hA hW).2
          nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg (v y))]
        _ = _ := by ring
    calc
      _ ≤ ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s) *
          (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = _ := ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)
  have hlin : (∫⁻ y in (ball x R)ᶜ,
      ENNReal.ofReal (|v y| / ‖y - x‖ ^ ((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) * weightedTailNorm s v := by
    calc
      _ ≤ ∫⁻ y in (ball x R)ᶜ,
          ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) *
            ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
        exact hp y hy
      _ = ENNReal.ofReal (K ^ ((d : ℝ) + 2 * s)) *
          (∫⁻ y in (ball x R)ᶜ,
            ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
      _ ≤ _ := by
        unfold weightedTailNorm
        apply mul_le_mul_of_nonneg_left _ bot_le
        simpa only [Measure.restrict_univ] using
          (lintegral_mono_set (Set.subset_univ ((ball x R)ᶜ)) :
            (∫⁻ y in (ball x R)ᶜ,
              ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))) ≤
              ∫⁻ y in Set.univ,
                ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s)))
  unfold tail
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (lt_of_le_of_lt hlin (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))

/-- At a fixed time, the ordinary tail is independent of the spatial representative. -/
theorem tail_congr_ae (s R : ℝ) (x₀ : Space d) {u v : SpaceTime d → ℝ} (t : ℝ)
    (h : (fun y => u (t, y)) =ᵐ[volume] (fun y => v (t, y))) :
    tail s R x₀ u t = tail s R x₀ v t := by
  unfold tail
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  rw [hy]

/-- Scaling the space-time function scales each tail by the absolute scalar. -/
theorem tail_smul (s R c : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s R x₀ (fun z => c * u z) t = ENNReal.ofReal |c| * tail s R x₀ u t := by
  unfold tail
  have hp (y : Space d) :
      ENNReal.ofReal (|c * u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) =
        ENNReal.ofReal |c| *
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg c), abs_mul]
    ring_nf
  simp_rw [hp]
  rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  ac_rfl

/-- At a fixed time, the ordinary tail is subadditive for measurable spatial data. -/
theorem tail_add_le (s R : ℝ) (x₀ : Space d) {u v : SpaceTime d → ℝ} (t : ℝ)
    (hu : Measurable (fun y : Space d => u (t, y))) :
    tail s R x₀ (fun z => u z + v z) t ≤
      tail s R x₀ u t + tail s R x₀ v t := by
  unfold tail
  have hpoint (y : Space d) :
      ENNReal.ofReal (|u (t, y) + v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) +
          ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
    have hd : 0 ≤ ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_nonneg (norm_nonneg _) _
    have ha : 0 ≤ |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (abs_nonneg _) hd
    have hb : 0 ≤ |v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (abs_nonneg _) hd
    calc
      _ ≤ ENNReal.ofReal ((|u (t, y)| + |v (t, y)|) /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (abs_add_le _ _) hd)
      _ = _ := by rw [add_div, ENNReal.ofReal_add ha hb]
  have hmeas : Measurable (fun y : Space d =>
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
    have hden : Measurable (fun y : Space d => ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) :=
      by fun_prop
    exact ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu).div hden)
  calc
    _ ≤ ENNReal.ofReal (R ^ (2 * s)) * (∫⁻ y in (ball x₀ R)ᶜ,
        (ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) +
          ENNReal.ofReal (|v (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)))) := by
      gcongr
      exact hpoint y
    _ = _ := by rw [lintegral_add_left hmeas, mul_add]

/-- Tail subadditivity for almost-everywhere measurable spatial slices. -/
theorem tail_add_le_ae (s R : ℝ) (x₀ : Space d) {u v : SpaceTime d → ℝ} (t : ℝ)
    (hu : AEMeasurable (fun y : Space d => u (t, y)) volume)
    (hv : AEMeasurable (fun y : Space d => v (t, y)) volume) :
    tail s R x₀ (fun z => u z + v z) t ≤
      tail s R x₀ u t + tail s R x₀ v t := by
  let u' : SpaceTime d → ℝ := fun z => hu.mk (fun y => u (t, y)) z.2
  let v' : SpaceTime d → ℝ := fun z => hv.mk (fun y => v (t, y)) z.2
  have hueq : (fun y => u (t, y)) =ᵐ[volume] (fun y => u' (t, y)) :=
    hu.ae_eq_mk
  have hveq : (fun y => v (t, y)) =ᵐ[volume] (fun y => v' (t, y)) :=
    hv.ae_eq_mk
  calc
    tail s R x₀ (fun z => u z + v z) t =
        tail s R x₀ (fun z => u' z + v' z) t :=
      tail_congr_ae s R x₀ t (hueq.fun_add hveq)
    _ ≤ tail s R x₀ u' t + tail s R x₀ v' t :=
      tail_add_le s R x₀ t hu.measurable_mk
    _ = _ := by rw [← tail_congr_ae s R x₀ t hueq,
                    ← tail_congr_ae s R x₀ t hveq]

/-- The ordinary tail of measurable space-time data is measurable in time. -/
theorem measurable_tail_time (s R : ℝ) (x₀ : Space d) {u : SpaceTime d → ℝ}
    (hu : Measurable u) : Measurable (fun t => tail s R x₀ u t) := by
  have hden : Measurable (fun z : SpaceTime d =>
      ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s)) := by fun_prop
  have hinner : Measurable (fun z : SpaceTime d =>
      ENNReal.ofReal (|u z| / ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu).div hden)
  have hint := Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d)).restrict (ball x₀ R)ᶜ) hinner
  unfold tail
  exact Measurable.mul measurable_const hint


/-- Space-time representative equality gives equality of tails on almost every time slice. -/
theorem tail_congr_ae_time (s R : ℝ) (x₀ : Space d) {u v : SpaceTime d → ℝ}
    (h : u =ᵐ[volume] v) :
    (fun t => tail s R x₀ u t) =ᵐ[volume] (fun t => tail s R x₀ v t) := by
  filter_upwards [ae_slices_of_ae_spacetime h] with t ht
  exact tail_congr_ae s R x₀ t ht

/-- Space-time a.e. equality gives weighted-tail equality a.e. in time. -/
theorem weightedTailNorm_congr_ae_time (s : ℝ) {u v : SpaceTime d → ℝ}
    (h : u =ᵐ[volume] v) :
    (fun t => weightedTailNorm s (fun y => u (t, y))) =ᵐ[volume]
      (fun t => weightedTailNorm s (fun y => v (t, y))) := by
  filter_upwards [ae_slices_of_ae_spacetime h] with t ht
  exact weightedTailNorm_congr_ae s ht

/-- The tail restricted to a region, with the power modified by kernel Hölder regularity. -/
def modifiedTail (s σ : ℝ) (B : Set (Space d)) (R : ℝ) (x₀ : Space d)
    (u : SpaceTime d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (2 * s - σ)) *
    ∫⁻ y in B \ ball x₀ R,
      ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))

/-- Measurability in time of the modified tail for measurable data. -/
theorem measurable_modifiedTail_time (s σ : ℝ) (B : Set (Space d)) (R : ℝ)
    (x₀ : Space d) {u : SpaceTime d → ℝ} (hu : Measurable u) :
    Measurable (fun t => modifiedTail s σ B R x₀ u t) := by
  have hpow : Measurable (fun z : SpaceTime d =>
      ‖z.2 - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) := by fun_prop
  have hinner : Measurable (fun z : SpaceTime d =>
      ENNReal.ofReal (|u z| * ‖z.2 - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu).mul hpow)
  have hint := Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d)).restrict (B \ ball x₀ R)) hinner
  unfold modifiedTail
  exact Measurable.mul measurable_const hint


/-- Scalar homogeneity also holds for the modified tail. -/
theorem modifiedTail_smul (s σ c : ℝ) (B : Set (Space d)) (R : ℝ)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B R x₀ (fun z => c * u z) t =
      ENNReal.ofReal |c| * modifiedTail s σ B R x₀ u t := by
  unfold modifiedTail
  have hp (y : Space d) :
      ENNReal.ofReal (|c * u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) =
        ENNReal.ofReal |c| *
          ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) := by
    rw [← ENNReal.ofReal_mul (abs_nonneg c), abs_mul]
    ring_nf
  simp_rw [hp]
  rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  ac_rfl

/-- The modified tail is subadditive for measurable spatial slices. -/
theorem modifiedTail_add_le (s σ : ℝ) (B : Set (Space d)) (R : ℝ)
    (x₀ : Space d) {u v : SpaceTime d → ℝ} (t : ℝ)
    (hu : Measurable (fun y : Space d => u (t, y))) :
    modifiedTail s σ B R x₀ (fun z => u z + v z) t ≤
      modifiedTail s σ B R x₀ u t + modifiedTail s σ B R x₀ v t := by
  unfold modifiedTail
  have hpoint (y : Space d) :
      ENNReal.ofReal (|u (t, y) + v (t, y)| *
          ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) ≤
        ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) +
          ENNReal.ofReal (|v (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) := by
    have hd : 0 ≤ ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ) :=
      Real.rpow_nonneg (norm_nonneg _) _
    have ha : 0 ≤ |u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ) :=
      mul_nonneg (abs_nonneg _) hd
    have hb : 0 ≤ |v (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ) :=
      mul_nonneg (abs_nonneg _) hd
    calc
      _ ≤ ENNReal.ofReal ((|u (t, y)| + |v (t, y)|) *
          ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (abs_add_le _ _) hd)
      _ = _ := by rw [add_mul, ENNReal.ofReal_add ha hb]
  have hmeas : Measurable (fun y : Space d =>
      ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) := by
    have hpow : Measurable (fun y : Space d =>
        ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) := by fun_prop
    exact ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu).mul hpow)
  calc
    _ ≤ ENNReal.ofReal (R ^ (2 * s - σ)) *
        (∫⁻ y in B \ ball x₀ R,
          (ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) +
            ENNReal.ofReal (|v (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)))) := by
      gcongr
      exact hpoint y
    _ = _ := by rw [lintegral_add_left hmeas, mul_add]

/-- The modified tail is independent of the spatial representative at a fixed time. -/
theorem modifiedTail_congr_ae (s σ : ℝ) (B : Set (Space d)) (R : ℝ)
    (x₀ : Space d) {u v : SpaceTime d → ℝ} (t : ℝ)
    (h : (fun y => u (t, y)) =ᵐ[volume] (fun y => v (t, y))) :
    modifiedTail s σ B R x₀ u t = modifiedTail s σ B R x₀ v t := by
  unfold modifiedTail
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae h] with y hy
  rw [hy]

/-- Modified-tail subadditivity for almost-everywhere measurable spatial slices. -/
theorem modifiedTail_add_le_ae (s σ : ℝ) (B : Set (Space d)) (R : ℝ)
    (x₀ : Space d) {u v : SpaceTime d → ℝ} (t : ℝ)
    (hu : AEMeasurable (fun y : Space d => u (t, y)) volume)
    (hv : AEMeasurable (fun y : Space d => v (t, y)) volume) :
    modifiedTail s σ B R x₀ (fun z => u z + v z) t ≤
      modifiedTail s σ B R x₀ u t + modifiedTail s σ B R x₀ v t := by
  let u' : SpaceTime d → ℝ := fun z => hu.mk (fun y => u (t, y)) z.2
  let v' : SpaceTime d → ℝ := fun z => hv.mk (fun y => v (t, y)) z.2
  have hueq : (fun y => u (t, y)) =ᵐ[volume] (fun y => u' (t, y)) :=
    hu.ae_eq_mk
  have hveq : (fun y => v (t, y)) =ᵐ[volume] (fun y => v' (t, y)) :=
    hv.ae_eq_mk
  calc
    modifiedTail s σ B R x₀ (fun z => u z + v z) t =
        modifiedTail s σ B R x₀ (fun z => u' z + v' z) t :=
      modifiedTail_congr_ae s σ B R x₀ t (hueq.fun_add hveq)
    _ ≤ modifiedTail s σ B R x₀ u' t + modifiedTail s σ B R x₀ v' t :=
      modifiedTail_add_le s σ B R x₀ t hu.measurable_mk
    _ = _ := by rw [← modifiedTail_congr_ae s σ B R x₀ t hueq,
                    ← modifiedTail_congr_ae s σ B R x₀ t hveq]

/-- Modified tails also agree for almost every time under space-time a.e. equality. -/
theorem modifiedTail_congr_ae_time (s σ : ℝ) (B : Set (Space d)) (R : ℝ)
    (x₀ : Space d) {u v : SpaceTime d → ℝ} (h : u =ᵐ[volume] v) :
    (fun t => modifiedTail s σ B R x₀ u t) =ᵐ[volume]
      (fun t => modifiedTail s σ B R x₀ v t) := by
  filter_upwards [ae_slices_of_ae_spacetime h] with t ht
  exact modifiedTail_congr_ae s σ B R x₀ t ht

/-- On a bounded cutoff region, the modified tail is controlled by the ordinary tail. -/
theorem modifiedTail_le_tail_of_subset_ball (s σ : ℝ) (hσ : 0 ≤ σ)
    (B : Set (Space d)) (hBmeas : MeasurableSet B)
    (R : ℝ) (hR : 0 < R) (x₀ : Space d)
    (M : ℝ) (hM : 0 < M) (hB : B ⊆ ball x₀ M)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B R x₀ u t ≤
      ENNReal.ofReal (M ^ σ) * ENNReal.ofReal (R ^ (-σ)) * tail s R x₀ u t := by
  have hp (y : Space d) (hy : y ∈ B \ ball x₀ R) :
      ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) ≤
        ENNReal.ofReal (M ^ σ) *
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
    have hdy : R ≤ ‖y - x₀‖ := by
      simpa only [mem_ball, dist_eq_norm] using (not_lt.mp hy.2)
    have hpos : 0 < ‖y - x₀‖ := lt_of_lt_of_le hR hdy
    have hupper : ‖y - x₀‖ ≤ M := le_of_lt (by
      simpa only [mem_ball, dist_eq_norm] using hB hy.1)
    have hpow : ‖y - x₀‖ ^ σ ≤ M ^ σ :=
      Real.rpow_le_rpow (norm_nonneg _) hupper hσ
    have hbase : 0 ≤ |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have heq : |u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ) =
        (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) *
          ‖y - x₀‖ ^ σ := by
      have he : -(d : ℝ) - 2 * s + σ = σ - ((d : ℝ) + 2 * s) := by ring
      rw [he, Real.rpow_sub hpos]
      ring
    calc
      _ = ENNReal.ofReal ((|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) *
          ‖y - x₀‖ ^ σ) := by rw [heq]
      _ ≤ ENNReal.ofReal ((|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) *
          M ^ σ) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hbase)
      _ = _ := by
        rw [mul_comm, ENNReal.ofReal_mul (Real.rpow_nonneg hM.le _)]
  have hi : (∫⁻ y in B \ ball x₀ R,
      ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) ≤
      ENNReal.ofReal (M ^ σ) *
        (∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
    calc
      _ ≤ ∫⁻ y in B \ ball x₀ R,
          (ENNReal.ofReal (M ^ σ) *
            ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hBmeas.diff isOpen_ball.measurableSet)] with y hy
        exact hp y hy
      _ = ENNReal.ofReal (M ^ σ) *
          (∫⁻ y in B \ ball x₀ R,
            ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
        rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left
          (lintegral_mono_set (by intro y hy; exact hy.2)) bot_le
  have hRpow : ENNReal.ofReal (R ^ (2 * s - σ)) =
      ENNReal.ofReal (R ^ (-σ)) * ENNReal.ofReal (R ^ (2 * s)) := by
    have he : 2 * s - σ = -σ + 2 * s := by ring
    rw [he, Real.rpow_add hR, ENNReal.ofReal_mul
      (Real.rpow_nonneg hR.le (-σ))]
  unfold modifiedTail tail
  rw [hRpow]
  calc
    _ ≤ ENNReal.ofReal (R ^ (-σ)) * ENNReal.ofReal (R ^ (2 * s)) *
        (ENNReal.ofReal (M ^ σ) *
          ∫⁻ y in (ball x₀ R)ᶜ,
            ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
      gcongr
    _ = _ := by ac_rfl

/-- For a center in the half-ball, the modified tail is bounded by the ordinary tail times
`(3/2)^σ * R^(-σ)`. -/
theorem modifiedTail_unit_le_tail (s σ : ℝ) (hσ : 0 < σ) (_hσs : σ < s)
    (R : ℝ) (hR : 0 < R) (x₀ : Space d)
    (hbuffer : x₀ ∈ ball 0 (1 / 2)) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ (ball 0 1) R x₀ u t ≤
      ENNReal.ofReal ((3 / 2 : ℝ) ^ σ * R ^ (-σ)) * tail s R x₀ u t := by
  have hB : ball (0 : Space d) 1 ⊆ ball x₀ (3 / 2) := by
    intro y hy
    have hy' : ‖y‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hy
    have hx' : ‖x₀‖ < 1 / 2 := by
      simpa only [mem_ball, dist_zero_right] using hbuffer
    have htri : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := by
      simpa only [sub_eq_add_neg, norm_neg] using norm_add_le y (-x₀)
    have hdist : ‖y - x₀‖ < 3 / 2 := by linarith
    simpa only [mem_ball, dist_eq_norm] using hdist
  have h := modifiedTail_le_tail_of_subset_ball s σ hσ.le (ball 0 1)
    isOpen_ball.measurableSet R hR x₀ (3 / 2) (by norm_num) hB u t
  simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) σ)]
    using h

/-- On the cutoff region itself, the ordinary tail integrand is bounded by the modified one. -/
theorem restricted_tail_le_modifiedTail (s σ : ℝ) (hσ : 0 ≤ σ)
    (B : Set (Space d)) (hB : MeasurableSet B) (R : ℝ) (hR : 0 < R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    ENNReal.ofReal (R ^ (2 * s)) *
      (∫⁻ y in B \ ball x₀ R,
        ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) ≤
      modifiedTail s σ B R x₀ u t := by
  have hpoint (y : Space d) (hy : y ∈ B \ ball x₀ R) :
      ENNReal.ofReal (R ^ (2 * s)) *
        ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
      ENNReal.ofReal (R ^ (2 * s - σ)) *
        ENNReal.ofReal (|u (t, y)| *
          ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) := by
    have hdist : R ≤ ‖y - x₀‖ := by
      have hnot : ¬ ‖y - x₀‖ < R := by
        simpa only [mem_ball, dist_eq_norm] using hy.2
      exact le_of_not_gt hnot
    have hpos : 0 < ‖y - x₀‖ := lt_of_lt_of_le hR hdist
    have hpow : R ^ σ ≤ ‖y - x₀‖ ^ σ :=
      Real.rpow_le_rpow hR.le hdist hσ
    have hbase : 0 ≤ |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have heq : |u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ) =
        (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) *
          ‖y - x₀‖ ^ σ := by
      have he : -(d : ℝ) - 2 * s + σ = σ - ((d : ℝ) + 2 * s) := by ring
      rw [he, Real.rpow_sub hpos]
      ring
    have hRpow : R ^ (2 * s) = R ^ (2 * s - σ) * R ^ σ := by
      rw [Real.rpow_sub hR, div_mul_cancel₀]
      exact (Real.rpow_pos_of_pos hR σ).ne'
    have hreal : R ^ (2 * s) *
        (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        R ^ (2 * s - σ) *
          (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) := by
      rw [hRpow, heq]
      calc
        _ = R ^ (2 * s - σ) *
            ((|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) * R ^ σ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hpow hbase)
          (Real.rpow_nonneg hR.le _)
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    exact ENNReal.ofReal_le_ofReal hreal
  unfold modifiedTail
  rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (hB.diff isOpen_ball.measurableSet)] with y hy
  exact hpoint y hy

/-- Splitting at a measurable cutoff region leaves only the exterior tail to estimate. -/
theorem tail_le_modifiedTail_add_exterior (s σ : ℝ) (hσ : 0 ≤ σ)
    (B : Set (Space d)) (hB : MeasurableSet B) (R : ℝ) (hR : 0 < R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s R x₀ u t ≤ modifiedTail s σ B R x₀ u t +
      ENNReal.ofReal (R ^ (2 * s)) *
        (∫⁻ y in (ball x₀ R)ᶜ \ B,
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
  have hset : (ball x₀ R)ᶜ ∩ B = B \ ball x₀ R := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  have hsplit := lintegral_inter_add_sdiff
    (μ := (volume : Measure (Space d)))
    (fun y : Space d =>
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)))
    (ball x₀ R)ᶜ hB
  rw [hset] at hsplit
  unfold tail
  rw [← hsplit, mul_add]
  exact add_le_add_left (restricted_tail_le_modifiedTail s σ hσ B hB R hR x₀ u t) _

/-- Exterior forcing for any cutoff containing a fixed ball around its center. -/
theorem buffered_exterior_tail_bound (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (B : Set (Space d)) (hB : MeasurableSet B) (δ : ℝ) (hδ : 0 < δ)
    (R : ℝ) (x₀ : Space d) (hinner : ball x₀ δ ⊆ B)
    (u : SpaceTime d → ℝ) (t M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)), |u (t, y)| ≤ M) :
    (∫⁻ y in (ball x₀ R)ᶜ \ B,
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal M *
        ENNReal.ofReal ((d : ℝ) *
          (volume : Measure (Space d)).real (ball 0 1) *
            (δ ^ (-2 * s) / (2 * s))) := by
  let A : Set (Space d) := (ball x₀ R)ᶜ \ B
  have hA : MeasurableSet A := isOpen_ball.measurableSet.compl.diff
    hB
  have hsub : A ⊆ (ball x₀ δ)ᶜ := by
    intro y hy
    exact fun hmem => hy.2 (hinner hmem)
  have ha : -(d : ℝ) - 2 * s < -(d : ℝ) := by linarith
  have hrad : (∫⁻ y in (ball x₀ δ)ᶜ,
      ENNReal.ofReal (‖y - x₀‖ ^ (-(d : ℝ) - 2 * s))) =
      ENNReal.ofReal ((d : ℝ) *
        (volume : Measure (Space d)).real (ball 0 1) *
          (δ ^ (-2 * s) / (2 * s))) := by
    rw [lintegral_norm_rpow_compl_ball hd ha x₀ hδ]
    congr 1
    have he : (d : ℝ) + (-(d : ℝ) - 2 * s) = -2 * s := by ring
    have he' : -(d : ℝ) - (-(d : ℝ) - 2 * s) = 2 * s := by ring
    rw [he, he']
  have hp : ∀ᵐ y ∂(volume.restrict A),
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal M *
          ENNReal.ofReal (‖y - x₀‖ ^ (-(d : ℝ) - 2 * s)) := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hbound] with y hy hb
    have hdist : 0 < ‖y - x₀‖ := by
      have hnot : ¬ ‖y - x₀‖ < δ := by
        simpa only [Set.mem_compl_iff, mem_ball, dist_eq_norm] using hsub hy
      exact lt_of_lt_of_le hδ (le_of_not_gt hnot)
    have hreal : |u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) ≤
        M * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s) := by
      have he : -(d : ℝ) - 2 * s = -((d : ℝ) + 2 * s) := by ring
      rw [he, Real.rpow_neg hdist.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr
        (Real.rpow_nonneg (norm_nonneg _) _))
    calc
      _ ≤ ENNReal.ofReal (M * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = _ := ENNReal.ofReal_mul hM
  calc
    _ ≤ ∫⁻ y in A,
        ENNReal.ofReal M *
          ENNReal.ofReal (‖y - x₀‖ ^ (-(d : ℝ) - 2 * s)) := by
      exact lintegral_mono_ae hp
    _ = ENNReal.ofReal M *
        (∫⁻ y in A, ENNReal.ofReal (‖y - x₀‖ ^ (-(d : ℝ) - 2 * s))) := by
      rw [lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
    _ ≤ _ := by
      rw [← hrad]
      exact mul_le_mul_of_nonneg_left (lintegral_mono_set hsub) bot_le

/-- A ball of radius one half stays inside the unit cutoff at a buffered center. -/
theorem ball_half_subset_unit_of_center_half (x₀ : Space d)
    (hbuffer : x₀ ∈ ball 0 (1 / 2)) : ball x₀ (1 / 2) ⊆ ball 0 1 := by
  intro y hy
  have hy' : ‖y - x₀‖ < 1 / 2 := by
    simpa only [mem_ball, dist_eq_norm] using hy
  have hx' : ‖x₀‖ < 1 / 2 := by
    simpa only [mem_ball, dist_zero_right] using hbuffer
  have htri : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (y - x₀) x₀
  have hnorm : ‖y‖ < 1 := by linarith
  simpa only [mem_ball, dist_zero_right] using hnorm

/-- Exterior forcing for a unit cutoff with its strict center buffer. -/
theorem unit_exterior_tail_bound (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (R : ℝ) (x₀ : Space d) (hbuffer : x₀ ∈ ball 0 (1 / 2))
    (u : SpaceTime d → ℝ) (t M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)), |u (t, y)| ≤ M) :
    (∫⁻ y in (ball x₀ R)ᶜ \ ball (0 : Space d) 1,
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal M *
        ENNReal.ofReal ((d : ℝ) *
          (volume : Measure (Space d)).real (ball 0 1) *
            ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s))) :=
  buffered_exterior_tail_bound hd s hs (ball 0 1) isOpen_ball.measurableSet
    (1 / 2) (by norm_num) R x₀
    (ball_half_subset_unit_of_center_half x₀ hbuffer) u t M hM hbound

/-- A buffered region controls the full tail with an exterior `L∞` error. -/
theorem tail_buffered_le_modifiedTail_add_sup (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (σ : ℝ) (hσ : 0 ≤ σ) (B : Set (Space d)) (hB : MeasurableSet B)
    (δ : ℝ) (hδ : 0 < δ) (R : ℝ) (hR : 0 < R)
    (x₀ : Space d) (hinner : ball x₀ δ ⊆ B)
    (u : SpaceTime d → ℝ) (t M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)), |u (t, y)| ≤ M) :
    tail s R x₀ u t ≤ modifiedTail s σ B R x₀ u t +
      ENNReal.ofReal ((d : ℝ) *
        (volume : Measure (Space d)).real (ball 0 1) *
          (δ ^ (-2 * s) / (2 * s))) *
        ENNReal.ofReal (R ^ (2 * s)) * ENNReal.ofReal M := by
  calc
    _ ≤ modifiedTail s σ B R x₀ u t +
        ENNReal.ofReal (R ^ (2 * s)) *
          (∫⁻ y in (ball x₀ R)ᶜ \ B,
            ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) :=
      tail_le_modifiedTail_add_exterior s σ hσ B hB R hR x₀ u t
    _ ≤ modifiedTail s σ B R x₀ u t +
        ENNReal.ofReal (R ^ (2 * s)) *
          (ENNReal.ofReal M *
            ENNReal.ofReal ((d : ℝ) *
              (volume : Measure (Space d)).real (ball 0 1) *
                (δ ^ (-2 * s) / (2 * s)))) := by
      gcongr
      exact buffered_exterior_tail_bound hd s hs B hB δ hδ R x₀ hinner u t M hM hbound
    _ = _ := by ac_rfl

/-- For a center in the half-ball, the ordinary tail is bounded by the modified tail plus an error
from the spatial essential supremum. -/
theorem tail_unit_le_modifiedTail_add_sup (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (σ : ℝ) (hσ : 0 < σ) (_hσs : σ < s) (R : ℝ) (hR : 0 < R)
    (x₀ : Space d) (hbuffer : x₀ ∈ ball 0 (1 / 2))
    (u : SpaceTime d → ℝ) (t M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂(volume : Measure (Space d)), |u (t, y)| ≤ M) :
    tail s R x₀ u t ≤ modifiedTail s σ (ball 0 1) R x₀ u t +
      ENNReal.ofReal ((d : ℝ) *
        (volume : Measure (Space d)).real (ball 0 1) *
          ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s))) *
        ENNReal.ofReal (R ^ (2 * s)) * ENNReal.ofReal M := by
  calc
    _ ≤ modifiedTail s σ (ball 0 1) R x₀ u t +
        ENNReal.ofReal (R ^ (2 * s)) *
          (∫⁻ y in (ball x₀ R)ᶜ \ ball (0 : Space d) 1,
            ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) :=
      tail_le_modifiedTail_add_exterior s σ hσ.le (ball 0 1)
        isOpen_ball.measurableSet R hR x₀ u t
    _ ≤ modifiedTail s σ (ball 0 1) R x₀ u t +
        ENNReal.ofReal (R ^ (2 * s)) *
          (ENNReal.ofReal M *
            ENNReal.ofReal ((d : ℝ) *
              (volume : Measure (Space d)).real (ball 0 1) *
                ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s)))) := by
      gcongr
      exact unit_exterior_tail_bound hd s hs R x₀ hbuffer u t M hM hbound
    _ = _ := by ac_rfl

/-- The reverse unit comparison with the actual essential supremum norm of the slice. -/
theorem tail_unit_le_modifiedTail_add_Linf (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (σ : ℝ) (hσ : 0 < σ) (hσs : σ < s) (R : ℝ) (hR : 0 < R)
    (x₀ : Space d) (hbuffer : x₀ ∈ ball 0 (1 / 2))
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hLinf : eLpNormEssSup (fun y : Space d => u (t, y)) volume < ∞) :
    tail s R x₀ u t ≤ modifiedTail s σ (ball 0 1) R x₀ u t +
      ENNReal.ofReal ((d : ℝ) *
        (volume : Measure (Space d)).real (ball 0 1) *
          ((1 / 2 : ℝ) ^ (-2 * s) / (2 * s))) *
        ENNReal.ofReal (R ^ (2 * s)) *
          ENNReal.ofReal (eLpNormEssSup (fun y : Space d => u (t, y)) volume).toReal := by
  have hbound : ∀ᵐ y ∂(volume : Measure (Space d)),
      |u (t, y)| ≤ (eLpNormEssSup (fun y : Space d => u (t, y)) volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun y : Space d => u (t, y))] with y hy
    have he : ENNReal.ofReal |u (t, y)| ≤
        eLpNormEssSup (fun y : Space d => u (t, y)) volume := by
      simpa only [Real.eNorm_eq_ofReal_abs] using hy
    exact (ENNReal.ofReal_le_iff_le_toReal hLinf.ne).mp he
  exact tail_unit_le_modifiedTail_add_sup hd s hs σ hσ hσs R hR x₀ hbuffer u t
    _ ENNReal.toReal_nonneg hbound

/-- Weighted tails of a.e. measurable space-time data are a.e. measurable in time. -/
theorem aemeasurable_weightedTailNorm_time (s : ℝ) {u : SpaceTime d → ℝ}
    (hu : AEMeasurable u volume) :
    AEMeasurable (fun t => weightedTailNorm s (fun y => u (t, y))) volume := by
  exact ((measurable_weightedTailNorm_time s hu.measurable_mk).aemeasurable).congr
    (weightedTailNorm_congr_ae_time s hu.ae_eq_mk).symm

/-- Ordinary tails of a.e. measurable space-time data are a.e. measurable in time. -/
theorem aemeasurable_tail_time (s R : ℝ) (x₀ : Space d)
    {u : SpaceTime d → ℝ} (hu : AEMeasurable u volume) :
    AEMeasurable (fun t => tail s R x₀ u t) volume := by
  exact ((measurable_tail_time s R x₀ hu.measurable_mk).aemeasurable).congr
    (tail_congr_ae_time s R x₀ hu.ae_eq_mk).symm

/-- Modified tails of a.e. measurable space-time data are a.e. measurable in time. -/
theorem aemeasurable_modifiedTail_time (s σ : ℝ) (B : Set (Space d)) (R : ℝ)
    (x₀ : Space d) {u : SpaceTime d → ℝ} (hu : AEMeasurable u volume) :
    AEMeasurable (fun t => modifiedTail s σ B R x₀ u t) volume := by
  exact ((measurable_modifiedTail_time s σ B R x₀ hu.measurable_mk).aemeasurable).congr
    (modifiedTail_congr_ae_time s σ B R x₀ hu.ae_eq_mk).symm

/-- Finite weighted data have finite modified tails in every bounded cutoff region. -/
theorem modifiedTail_lt_top_of_weightedTailNorm_lt_top
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (σ : ℝ) (hσ : 0 ≤ σ)
    (B : Set (Space d)) (hB : MeasurableSet B)
    (R : ℝ) (hR : 0 < R) (x₀ : Space d)
    (M : ℝ) (hM : 0 < M) (houter : B ⊆ ball x₀ M)
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hfin : weightedTailNorm s (fun y => u (t, y)) < ∞) :
    modifiedTail s σ B R x₀ u t < ∞ := by
  have htail : tail s R x₀ u t < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs hfin x₀ R hR
  exact lt_of_le_of_lt
    (modifiedTail_le_tail_of_subset_ball s σ hσ B hB R hR x₀ M hM houter u t)
    (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) htail)

end MathLeanDirichletHeatKernelBounds.Internal
