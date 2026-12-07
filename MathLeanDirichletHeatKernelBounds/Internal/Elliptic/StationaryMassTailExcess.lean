/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The ordinary ball mass and tail used for the stationary boundary
iteration. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The unnormalized local L¹ mass plus the volume-scaled ordinary tail. -/
def stationaryMassTail {d : ℕ} (s : ℝ) (v : Space d → ℝ) (x₀ : Space d) (R : ℝ) : ℝ :=
  (∫ x in ball x₀ R, |v x|) + R ^ d *
    (tail s R x₀ (fun z : SpaceTime d => v z.2) 0).toReal

theorem stationaryMassTail_nonneg {d : ℕ} (s : ℝ) (v : Space d → ℝ)
    (x₀ : Space d) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ stationaryMassTail s v x₀ r :=
  add_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)
    (mul_nonneg (pow_nonneg hr _) ENNReal.toReal_nonneg)

theorem stationaryMassTail_neg {d : ℕ} (s : ℝ) (v : Space d → ℝ)
    (x₀ : Space d) (r : ℝ) : stationaryMassTail s (-v) x₀ r = stationaryMassTail s v x₀ r := by
  simp only [stationaryMassTail, Pi.neg_apply, abs_neg, tail]

/-- Subadditivity uses the actual stationary functions and their original
full-space tails. -/
theorem stationaryMassTail_add_le_of_weighted {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u v : Space d → ℝ) (hu : AEMeasurable u volume) (hv : AEMeasurable v volume)
    (huW : weightedTailNorm s u < ∞) (hvW : weightedTailNorm s v < ∞)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) :
    stationaryMassTail s (u + v) x₀ r ≤ stationaryMassTail s u x₀ r + stationaryMassTail s v x₀
      r := by
  have huvW : weightedTailNorm s (u + v) < ∞ :=
    (weightedTailNorm_add_le_ae s hu hv).trans_lt (ENNReal.add_lt_top.mpr ⟨huW, hvW⟩)
  have hTailFinite (w : Space d → ℝ) (hw : weightedTailNorm s w < ∞) :
      tail s r x₀ (fun z : SpaceTime d => w z.2) 0 < ∞ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs hw x₀ r hr
  have hE := tail_add_le_ae s r x₀
    (u := fun z : SpaceTime d => u z.2) (v := fun z => v z.2) 0 hu hv
  have hF := ENNReal.add_ne_top.mpr ⟨(hTailFinite u huW).ne, (hTailFinite v hvW).ne⟩
  have hT := (ENNReal.toReal_le_toReal (hTailFinite (u + v) huvW).ne hF).mpr hE
  rw [ENNReal.toReal_add (hTailFinite u huW).ne (hTailFinite v hvW).ne] at hT
  let B := ball x₀ r
  have hInt (w : Space d → ℝ) (hw : AEMeasurable w volume) (hwW : weightedTailNorm s w < ∞) :
    IntegrableOn (fun x => |w x|) B volume :=
    (weightedTailNorm_integrableOn_ball hd s hs hw hwW x₀ r hr).abs
  have hM : (∫ x in B, |(u + v) x|) ≤ (∫ x in B, |u x|) + ∫ x in B, |v x| := by
    have hLe := integral_mono (hInt (u + v) (hu.add hv) huvW) ((hInt u hu huW).add (hInt v hv hvW))
      (fun x => abs_add_le (u x) (v x))
    exact hLe.trans_eq (integral_add (hInt u hu huW) (hInt v hv hvW))
  dsimp only [stationaryMassTail]
  calc
    _ ≤ ((∫ x in B, |u x|) + ∫ x in B, |v x|) +
        r ^ d * ((tail s r x₀ (fun z : SpaceTime d => u z.2) 0).toReal +
          (tail s r x₀ (fun z : SpaceTime d => v z.2) 0).toReal) :=
      add_le_add hM (mul_le_mul_of_nonneg_left hT (pow_nonneg hr.le _))
    _ = _ := by dsimp only [B]; ring

/-- The global-energy specialization of the signed mass-tail triangle inequality. -/
theorem stationaryMassTail_add_le {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u v : Space d → ℝ) (hu : MemHs s u) (hv : MemHs s v)
    (x₀ : Space d) {r : ℝ} (hr : 0 < r) :
    stationaryMassTail s (u + v) x₀ r ≤ stationaryMassTail s u x₀ r + stationaryMassTail s v x₀
      r := by
  obtain ⟨_, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hFinite (w : Space d → ℝ) (hw : MemHs s w) : weightedTailNorm s w < ∞ :=
    (hWeight w hw.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.1.eLpNorm_lt_top)
  exact stationaryMassTail_add_le_of_weighted hd hs u v hu.1.aemeasurable hv.1.aemeasurable
    (hFinite u hu) (hFinite v hv) x₀ hr

/-- At a smaller radius, the actual volume-scaled tail uses at most the
larger volume-scaled tail and the larger ball mass. -/
theorem stationary_volume_tail_le_larger_mass_tail
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : AEMeasurable v volume) (hW : weightedTailNorm s v < ∞)
    (x₀ : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    r ^ d * (tail s r x₀ (fun z : SpaceTime d => v z.2) 0).toReal ≤ stationaryMassTail s v x₀ R :=
      by
  have hR : 0 < R := hr.trans_le hrR
  let U := fun z : SpaceTime d => v z.2
  let A := (r / R) ^ (2 * s)
  let T := (tail s R x₀ U 0).toReal
  let M := ∫ x in ball x₀ R, |v x|
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hM : 0 ≤ M := setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _
  have hRfin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hW x₀ R hR
  have hrFin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hW x₀ r hr
  have hI := (weightedTailNorm_integrableOn_ball hd s hs hv hW x₀ R hR).abs
  have hSplit := tail_le_radius_split_add_ball_mass s r R hs hr hR hrR x₀ U 0
  change tail s r x₀ U 0 ≤ ENNReal.ofReal A * tail s R x₀ U 0 +
    ENNReal.ofReal (r ^ (-(d : ℝ))) * ∫⁻ x in ball x₀ R, ENNReal.ofReal |v x| at hSplit
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => abs_nonneg _),
    show tail s R x₀ U 0 = ENNReal.ofReal T from (ENNReal.ofReal_toReal hRfin.ne).symm] at hSplit
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
    ← ENNReal.ofReal_add (mul_nonneg hA hT) (mul_nonneg (Real.rpow_nonneg hr.le _) hM)] at hSplit
  have hReal := (ENNReal.toReal_le_toReal hrFin.ne ENNReal.ofReal_ne_top).mpr hSplit
  rw [ENNReal.toReal_ofReal (by positivity)] at hReal
  have hScale : r ^ d * r ^ (-(d : ℝ)) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero]
  have hRpow : r ^ d * A ≤ R ^ d := by
    have ha : A ≤ 1 := Real.rpow_le_one (div_nonneg hr.le hR.le)
      ((div_le_one hR).mpr hrR) (by positivity)
    exact (mul_le_of_le_one_right (pow_nonneg hr.le _) ha).trans
      (pow_le_pow_left₀ hr.le hrR _)
  calc
    _ ≤ r ^ d * (A * T + r ^ (-(d : ℝ)) * M) :=
      mul_le_mul_of_nonneg_left hReal (pow_nonneg hr.le _)
    _ = M + (r ^ d * A) * T := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, hScale, one_mul, add_comm]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right hRpow hT)

/-- The actual excess at any smaller radius is bounded by twice the larger
excess, even when the radius ratio tends to zero. -/
theorem stationaryMassTail_le_twice_of_le
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (v : Space d → ℝ) (hv : AEMeasurable v volume) (hW : weightedTailNorm s v < ∞)
    (x₀ : Space d) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    stationaryMassTail s v x₀ r ≤ 2 * stationaryMassTail s v x₀ R := by
  have hMass := setIntegral_mono_set
    (weightedTailNorm_integrableOn_ball hd s hs hv hW x₀ R (hr.trans_le hrR)).abs
    (Eventually.of_forall fun _ => abs_nonneg _)
    (Eventually.of_forall fun _ hx => ball_subset_ball hrR hx)
  have hTail := stationary_volume_tail_le_larger_mass_tail hd hs v hv hW x₀ hr hrR
  have hMassTail : (∫ x in ball x₀ R, |v x|) ≤ stationaryMassTail s v x₀ R :=
    le_add_of_nonneg_right (mul_nonneg (pow_nonneg (hr.trans_le hrR).le _) ENNReal.toReal_nonneg)
  exact (add_le_add (hMass.trans hMassTail) hTail).trans_eq (by ring)

/-- A correction supported in the larger ball has no tail at that radius. -/
theorem stationaryMassTail_of_zero_exterior
    {d : ℕ} {s : ℝ} (v : Space d → ℝ) (x₀ : Space d) (R : ℝ)
    (hv : v =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0) :
    stationaryMassTail s v x₀ R = ∫ x in ball x₀ R, |v x| := by
  have h0 : (∫⁻ x in (ball x₀ R)ᶜ,
      ENNReal.ofReal (|v x| / ‖x - x₀‖ ^ ((d : ℝ) + 2 * s))) = 0 := by
    rw [← lintegral_zero]
    apply lintegral_congr_ae
    filter_upwards [hv] with x hx
    rw [show v x = 0 from hx, abs_zero, zero_div, ENNReal.ofReal_zero]
  simp only [stationaryMassTail, tail, h0, mul_zero, ENNReal.toReal_zero, add_zero]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
