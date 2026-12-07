/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ReplacementEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalHardyWeightedIntegrability
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Hardy and interior estimates for the spatial sections of the freezing correction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- A spatial L² norm bound on every section controls the space-time L² norm
and the signed absolute mass on the physical backward cylinder. -/
private theorem backward_ball_l2_and_l1_of_section_l2
    {d : ℕ} (hd : 0 < d) {s : ℝ}
    (t₀ : ℝ) (x₀ : Space d) {R A : ℝ} (hR : 0 < R) (hA : 0 ≤ A)
    (w : SpaceTime d → ℝ) (hw : Measurable w)
    (hsection : ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ R),
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) :
    let Q := backwardInterval s t₀ R ×ˢ ball x₀ R
    MemLp w 2 (volume.restrict Q) ∧
      (∫ z in Q, |w z|) ≤
        ((volume : Measure (Space d)).real (ball 0 1)) ^ (1 / 2 : ℝ) *
          R ^ ((d : ℝ) / 2 + 2 * s) * A := by
  let I := backwardInterval s t₀ R
  let B := ball x₀ R
  let Q := I ×ˢ B
  let μ : Measure (SpaceTime d) := volume.restrict Q
  let ν : Measure ℝ := volume.restrict I
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hvolI : ν univ = ENNReal.ofReal (R ^ (2 * s)) := by
    dsimp only [ν, I]
    rw [Measure.restrict_apply_univ, backwardInterval, Real.volume_Ioo]
    congr 1
    ring
  have hunit := unit_ball_volume_real_pos (d := d) hd
  have hvolQ : μ univ = ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s) * V) := by
    have hQ : Q = centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R := by
      simp [Q, centeredCylinder, I, B]
    dsimp only [μ]
    rw [Measure.restrict_apply_univ, hQ, centeredCylinder_volume hd t₀ x₀ R s hR,
      ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := (volume : Measure (Space d)))
        (x := 0) (r := 1)).ne, ← ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
    rfl
  have hnorm₂ : eLpNorm w 2 μ ≤ ENNReal.ofReal (R ^ s * A) := by
    rw [← mixedLpNorm_two_two_eq_prod I B w hw]
    unfold mixedLpNorm
    have hF := (measurable_spatial_eLpNorm_two B w hw).aestronglyMeasurable
      (μ := ν)
    calc
      _ ≤ eLpNorm (fun _ : ℝ => ENNReal.ofReal A) 2 ν := by
        apply eLpNorm_mono_eNorm_ae hF
        simpa only [eNorm_eq_self] using hsection
      _ = _ := by
        rw [eLpNorm_const' _ (by norm_num) (by norm_num), hvolI]
        have hscale : ((R ^ (2 * s)) ^ (1 / 2 : ℝ)) = R ^ s := by
          rw [← Real.rpow_mul hR.le]
          congr 1
          ring
        rw [show 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num,
          eNorm_eq_self, ENNReal.ofReal_rpow_of_nonneg
            (x := R ^ (2 * s)) (p := 1 / 2) (Real.rpow_nonneg hR.le _)
            (by norm_num), hscale, ← ENNReal.ofReal_mul hA, mul_comm A]
  have hLp : MemLp w 2 μ := by
    exact (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2
      (hnorm₂.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hLp, ?_⟩
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num) hLp.aestronglyMeasurable
  have hscale : (R ^ ((d : ℝ) + 2 * s) * V) ^ (1 / 2 : ℝ) =
      R ^ ((d : ℝ) / 2 + s) * V ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hR.le _) hunit.le, ← Real.rpow_mul hR.le]
    congr 2
    ring
  have h1' : eLpNorm w 1 μ ≤ ENNReal.ofReal
      (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2 + 2 * s) * A) := by
    refine h1.trans ((mul_le_mul' hnorm₂ le_rfl).trans_eq ?_)
    have hexp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by
      norm_num
    rw [hvolQ, hexp, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hR.le _) hunit.le) (by norm_num),
      ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hR.le _) hA),
      hscale]
    congr 1
    have hmul : R ^ s * R ^ ((d : ℝ) / 2 + s) = R ^ ((d : ℝ) / 2 + 2 * s) := by
      rw [← Real.rpow_add hR]
      congr 1
      ring
    calc
      _ = V ^ (1 / 2 : ℝ) * (R ^ s * R ^ ((d : ℝ) / 2 + s)) * A := by ac_rfl
      _ = _ := by rw [hmul]
  have hnonneg : 0 ≤ V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2 + 2 * s) * A :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hunit.le _) (Real.rpow_nonneg hR.le _)) hA
  have hb := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne h1'
  rw [ENNReal.toReal_ofReal hnonneg] at hb
  change lpNorm w 1 μ ≤ _ at hb
  simpa only [lpNorm_one_eq_integral_norm hLp.aestronglyMeasurable, Real.norm_eq_abs] using hb

/-- The two weighted correction terms have the same physical depth factor
on a fixed compact boundary patch. The energy and all time sections belong
to the same zero-exterior function. The constants precede its cylinder. -/
theorem frozen_correction_depth_bound_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    {Ω P : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩne : Ωᶜ.Nonempty)
    (hP : IsCompact P) (hPfront : P ⊆ frontier Ω) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R A : ℝ), 0 < R → R ≤ R₀ → 0 ≤ A →
        frontier Ω ∩ closedBall x₀ R ⊆ P →
      ∀ w : SpaceTime d → ℝ, Measurable w →
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
      w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 →
      E < ∞ →
      (∀ᵐ t ∂volume.restrict I,
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
        ENNReal.ofReal A) →
        (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) +
          (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * A ≤
        C * ((max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2)) *
          (A + E.toReal ^ (1 / 2 : ℝ)) := by
  obtain ⟨c, R₀, hc, hR₀, hHardy⟩ :=
    uniform_compact_patch_weighted_estimate hd hs hΩ hα hΩne hP hPfront
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let H := c ^ d * (2 : ℝ) ^ (-(d : ℝ) - 2 * s) * V
  let Cnear := (16 : ℝ) ^ s * (V ^ (1 / 2 : ℝ) / H ^ (1 / 2 : ℝ))
  let Cin := (15 / 16 : ℝ) ^ (-s) * V ^ (1 / 2 : ℝ)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hH : 0 < H := mul_pos (mul_pos (pow_pos hc _) (Real.rpow_pos_of_pos (by norm_num) _)) hV
  have hCn : 0 ≤ Cnear := by dsimp [Cnear]; positivity
  have hCi : 0 ≤ Cin := by dsimp [Cin]; positivity
  refine ⟨1 + Cnear + Cin, R₀, by linarith, hR₀, ?_⟩
  intro t₀ x₀ R A hR hr hA hcover w hw I D E hzero hE hsections
  let Dmax := max R (boundaryDistance Ω x₀)
  let frame := Dmax ^ (-s) * R ^ (2 * s + (d : ℝ) / 2)
  have hDmax : 0 < Dmax := hR.trans_le (le_max_left ..)
  have hframe : 0 ≤ frame :=
    mul_nonneg (Real.rpow_nonneg hDmax.le _) (Real.rpow_nonneg hR.le _)
  have hEsqrt : 0 ≤ E.toReal ^ (1 / 2 : ℝ) := Real.rpow_nonneg ENNReal.toReal_nonneg _
  obtain ⟨hLocalLp, hLocalMass⟩ :=
    backward_ball_l2_and_l1_of_section_l2 hd (s := s) t₀ x₀ hR hA w hw hsections
  have hFin : (volume : Measure (SpaceTime d)) (I ×ˢ ball x₀ R) ≠ ∞ := by
    dsimp only [I]
    rw [spacetime_volume_eq_prod, Measure.prod_prod, backwardInterval, Real.volume_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne measure_ball_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (I ×ˢ ball x₀ R)) :=
    isFiniteMeasure_restrict.mpr hFin
  have hLocalInt := (hLocalLp.integrable (by norm_num)).norm
  have hLocalMass' : (∫ z in I ×ˢ D, |w z|) ≤
      V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2 + 2 * s) * A := by
    refine (setIntegral_mono_set hLocalInt
      (Eventually.of_forall fun _ => norm_nonneg _) ?_).trans ?_
    · exact Eventually.of_forall (fun z hz => ⟨hz.1, hz.2.2⟩)
    · simpa only [Real.norm_eq_abs] using hLocalMass
  have hL2 : eLpNorm w 2 (volume.restrict (I ×ˢ (univ : Set (Space d)))) < ∞ := by
    rw [← mixedLpNorm_two_two_eq_prod I univ w hw,
      mixedLpNorm_univ_eq_of_zero_exterior 2 2 I D
        (hΩ.1.measurableSet.inter measurableSet_ball) w hzero,
      mixedLpNorm_two_two_eq_prod I D w hw]
    have hSub : I ×ˢ D ⊆ I ×ˢ ball x₀ R := fun _ hz => ⟨hz.1, hz.2.2⟩
    exact lt_of_le_of_lt (eLpNorm_mono_measure w (Measure.restrict_mono_set _ hSub))
      hLocalLp.eLpNorm_lt_top
  have hbound : (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) ≤
      (Cnear + Cin) * frame * (A + E.toReal ^ (1 / 2 : ℝ)) := by
    rcases boundaryDistance_freezing_cases (x₀ := x₀) hR hΩne with hNear | hInside
    · obtain ⟨_, _, hdepth, _⟩ := hNear
      have hmax : Dmax ≤ 16 * R := max_le (by linarith) hdepth.le
      obtain ⟨_, hhardy⟩ := hHardy t₀ x₀ R hR hr hcover
      have hW := hhardy w hw hL2 hE hzero
      have hscale : R ^ ((d : ℝ) / 2 + s) ≤ (16 : ℝ) ^ s * frame := by
        have hpow : Dmax ^ s ≤ (16 : ℝ) ^ s * R ^ s := by
          rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) hR.le]
          exact Real.rpow_le_rpow hDmax.le hmax hs.le
        have h := mul_le_mul_of_nonneg_right hpow hframe
        have hcancel : Dmax ^ s * frame = R ^ (2 * s + (d : ℝ) / 2) := by
          dsimp only [frame]
          rw [← mul_assoc, ← Real.rpow_add hDmax]
          simp
        rw [hcancel] at h
        have h := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hR.le (-s))
        rw [← Real.rpow_add hR] at h
        calc
          _ = R ^ (2 * s + (d : ℝ) / 2 + -s) := by congr 1; ring
          _ ≤ _ := h.trans_eq (by
            calc
              _ = ((16 : ℝ) ^ s * frame) * (R ^ s * R ^ (-s)) := by ring
              _ = _ := by rw [← Real.rpow_add hR]; simp)
      calc
        _ ≤ (V ^ (1 / 2 : ℝ) / H ^ (1 / 2 : ℝ)) * R ^ ((d : ℝ) / 2 + s) *
            E.toReal ^ (1 / 2 : ℝ) := hW
        _ ≤ Cnear * frame * E.toReal ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hEsqrt
          dsimp only [Cnear]
          rw [mul_comm ((16 : ℝ) ^ s), mul_assoc]
          exact mul_le_mul_of_nonneg_left hscale
            (div_nonneg (Real.rpow_nonneg hV.le _) (Real.rpow_nonneg hH.le _))
        _ ≤ _ := by gcongr <;> linarith
    · obtain ⟨hball, hmin⟩ := hInside
      have hdepth : 16 * R ≤ boundaryDistance Ω x₀ := by
        apply (le_infDist hΩne).2
        intro y hy
        simpa only [mem_ball, not_lt, dist_comm] using
          (show y ∉ ball x₀ (16 * R) from fun hb => hy (hball hb))
      have hmax : Dmax = boundaryDistance Ω x₀ := max_eq_right (by linarith)
      let Q := I ×ˢ D
      have hInt : IntegrableOn (fun z => |w z|) Q volume := by
        exact IntegrableOn.mono_set hLocalInt (fun _ hz => ⟨hz.1, hz.2.2⟩)
      have hcmp : (∫ z in Q, |w z| / boundaryDistance Ω z.2 ^ s) ≤
          ((15 / 16 : ℝ) * Dmax) ^ (-s) * ∫ z in Q, |w z| := by
        rw [← integral_const_mul]
        apply integral_mono_of_nonneg
          (Eventually.of_forall fun z => div_nonneg (abs_nonneg (w z))
            (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) s)) (hInt.const_mul _)
        filter_upwards [ae_restrict_mem
          (measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball)
            : MeasurableSet Q)] with z hz
        have hzmin : (15 / 16 : ℝ) * Dmax ≤ boundaryDistance Ω z.2 := by
          rw [hmax]
          exact (hmin z.2 hz.2.2).le
        rw [div_eq_mul_inv, ← Real.rpow_neg (boundaryDistance_nonneg Ω z.2), mul_comm]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) hDmax) hzmin (by linarith))
          (abs_nonneg _)
      calc
        _ ≤ ((15 / 16 : ℝ) * Dmax) ^ (-s) * (∫ z in I ×ˢ D, |w z|) := hcmp
        _ ≤ ((15 / 16 : ℝ) * Dmax) ^ (-s) *
            (V ^ (1 / 2 : ℝ) * R ^ ((d : ℝ) / 2 + 2 * s) * A) :=
          mul_le_mul_of_nonneg_left hLocalMass' (Real.rpow_nonneg (by positivity) _)
        _ = Cin * frame * A := by
          dsimp only [Cin, frame]
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 15 / 16) hDmax.le,
            add_comm ((d : ℝ) / 2)]
          ring
        _ ≤ _ := by gcongr <;> linarith
  change (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) + frame * A ≤
    (1 + Cnear + Cin) * frame * (A + E.toReal ^ (1 / 2 : ℝ))
  calc
    _ ≤ (Cnear + Cin) * frame * (A + E.toReal ^ (1 / 2 : ℝ)) + frame * A :=
      add_le_add hbound le_rfl
    _ ≤ (1 + Cnear + Cin) * frame * (A + E.toReal ^ (1 / 2 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hEsqrt : A ≤ _) hframe
      linarith only [this]

/-- The Hardy conversion applies to the original frozen correction with its
actual section bounds. A measurable representative is used only inside the
integrals, where space-time a.e. equality preserves the energy and mass. -/
theorem frozen_correction_actual_depth_bound_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    {Ω P : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩne : Ωᶜ.Nonempty)
    (hP : IsCompact P) (hPfront : P ⊆ frontier Ω) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R A : ℝ), 0 < R → R ≤ R₀ → 0 ≤ A →
        frontier Ω ∩ closedBall x₀ R ⊆ P →
      ∀ w : SpaceTime d → ℝ,
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 →
      E < ∞ →
      (∀ t ∈ I, eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
        ENNReal.ofReal A) →
        (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) +
          (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * A ≤
        C * ((max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2)) *
          (A + E.toReal ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, R₀, hC, hR₀, hdepth⟩ :=
    frozen_correction_depth_bound_on_compact_patch_exists hd hs hα hΩ hΩne hP hPfront
  refine ⟨C, R₀, hC, hR₀, ?_⟩
  intro t₀ x₀ R A hR hr hA hcover w I D E hw hzero hE hsections
  let v := hw.mk w
  have hv : Measurable v := hw.measurable_mk
  have hEq : w =ᵐ[volume.restrict (I ×ˢ univ)] v := hw.ae_eq_mk
  have hEqD : w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] v :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ Dᶜ)) hEq
  have hZeroV : v =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := hEqD.symm.trans hzero
  have hSlices : ∀ᵐ t ∂volume.restrict I, (fun x => w (t, x)) =ᵐ[volume]
      (fun x => v (t, x)) := by
    change ∀ᵐ t ∂volume.restrict I, ∀ᵐ x ∂(volume : Measure (Space d)), w (t, x) = v (t, x)
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hEq
  have hEnergy : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) = E := by
    apply lintegral_congr_ae
    exact hSlices.mono fun _ h => fractionalEnergy_congr_ae s univ univ h.symm
  have hvSection : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x => v (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A := by
    filter_upwards [hSlices, ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)] with t h ht
    rw [← eLpNorm_congr_ae (ae_restrict_of_ae h)]
    exact hsections t ht
  have hMass : (∫ z in I ×ˢ D, |v z| / boundaryDistance Ω z.2 ^ s) =
      ∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ D)) hEq]
      with z hz
    rw [hz]
  have hh := hdepth t₀ x₀ R A hR hr hA hcover v hv hZeroV (hEnergy.symm ▸ hE) hvSection
  change (∫ z in I ×ˢ D, |v z| / boundaryDistance Ω z.2 ^ s) +
      (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * A ≤
    C * ((max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2)) *
      (A + (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))).toReal ^
        (1 / 2 : ℝ)) at hh
  rw [hMass, hEnergy] at hh
  exact hh

/-- The actual correction has integrable mass divided by the ambient depth
power. Its full energy, zero exterior values, and actual section norms
supply this integrability at the same small physical scales. -/
theorem frozen_correction_weighted_integrable_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    {Ω P : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩne : Ωᶜ.Nonempty)
    (hP : IsCompact P) (hPfront : P ⊆ frontier Ω) :
    ∃ R₀ : ℝ, 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R A : ℝ), 0 < R → R ≤ R₀ → 0 ≤ A →
        frontier Ω ∩ closedBall x₀ R ⊆ P →
      ∀ w : SpaceTime d → ℝ,
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 →
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
      (∀ t ∈ I, eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
        ENNReal.ofReal A) →
      IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ D) volume := by
  obtain ⟨_, R₀, _, hR₀, hHardy⟩ :=
    uniform_compact_patch_weighted_estimate hd hs hΩ hα hΩne hP hPfront
  refine ⟨R₀, hR₀, ?_⟩
  intro t₀ x₀ R A hR hr hA hcover w I D hw hZero hE hSec
  let v := hw.mk w
  have hv : Measurable v := hw.measurable_mk
  have hEq : w =ᵐ[volume.restrict (I ×ˢ univ)] v := hw.ae_eq_mk
  have hEqD : w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] v :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ Dᶜ)) hEq
  have hZeroV : v =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := hEqD.symm.trans hZero
  have hSlices : ∀ᵐ t ∂volume.restrict I, (fun x => w (t, x)) =ᵐ[volume] (fun x => v (t, x)) := by
    change ∀ᵐ t ∂volume.restrict I, ∀ᵐ x ∂(volume : Measure (Space d)), w (t, x) = v (t, x)
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hEq
  have hEnergy : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => v (t, x))) < ∞ := by
    refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hE
    exact hSlices.mono fun _ h => fractionalEnergy_congr_ae s univ univ h.symm
  have hvSec : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x => v (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A := by
    filter_upwards [hSlices, ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)] with t h ht
    rw [← eLpNorm_congr_ae (ae_restrict_of_ae h)]
    exact hSec t ht
  obtain ⟨hLocalLp, _⟩ :=
    backward_ball_l2_and_l1_of_section_l2 hd (s := s) t₀ x₀ hR hA v hv hvSec
  have hD : IsOpen D := hΩ.1.inter isOpen_ball
  have hL2 : eLpNorm v 2 (volume.restrict (I ×ˢ (univ : Set (Space d)))) < ∞ := by
    rw [← mixedLpNorm_two_two_eq_prod I univ v hv,
      mixedLpNorm_univ_eq_of_zero_exterior 2 2 I D hD.measurableSet v hZeroV,
      mixedLpNorm_two_two_eq_prod I D v hv]
    exact (eLpNorm_mono_measure v (Measure.restrict_mono_set _
      (prod_mono_right (inter_subset_right : D ⊆ ball x₀ R)))).trans_lt hLocalLp.eLpNorm_lt_top
  have hDne : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd
    (isBounded_ball.subset inter_subset_right)
  have hDen := (hHardy t₀ x₀ R hR hr hcover).1
  have hLp := hardy_zeroExterior_time_weighted_memLp_two hd hs hD hDne hΩne
    (show D ⊆ Ω from inter_subset_left) hDen I v hv hL2 hEnergy hZeroV
  have hFin : (volume : Measure (SpaceTime d)) (I ×ˢ D) < ∞ := by
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top (lt_of_le_of_lt
      (measure_mono (show D ⊆ ball x₀ R from inter_subset_right)) measure_ball_lt_top)
  let : IsFiniteMeasure (volume.restrict (I ×ˢ D)) := isFiniteMeasure_restrict.mpr hFin.ne
  apply (hLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).congr
  exact (ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ D)) hEq).mono
    fun z hz => congrArg (fun a : ℝ => |a| / boundaryDistance Ω z.2 ^ s) hz.symm

end MathLeanDirichletHeatKernelBounds.Internal.ReplacementEstimates
