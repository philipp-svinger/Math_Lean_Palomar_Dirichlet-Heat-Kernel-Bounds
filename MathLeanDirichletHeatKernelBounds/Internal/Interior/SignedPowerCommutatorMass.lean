/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The signed-power cutoff commutator has a quantitative mass bound. For weak solutions, the
regional energy estimate supplies integrability. See Step 2 in `Byun2023-main.tex`, lines
1312–1340. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

private theorem signed_power_commutator_majorant_integral
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {v : Space d → ℝ} (hv : MemLp v 2 volume) :
    Integrable (fun z : Space d × Space d =>
      ((v z.1) ^ 2 + (v z.2) ^ 2) *
        cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) volume ∧
    (∫ z : Space d × Space d,
      ((v z.1) ^ 2 + (v z.2) ^ 2) *
        cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) =
      2 * (∫ x : Space d, (v x) ^ 2) *
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * (1 / 4 : ℝ) ^ (-2 * s)) := by
  have hfst := integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1
    (by norm_num : (0 : ℝ) < 1 / 4) hv
  have hsnd := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1
    (by norm_num : (0 : ℝ) < 1 / 4) hv
  have hsum : Integrable (fun z : Space d × Space d =>
      (v z.1) ^ 2 * cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2) +
        (v z.2) ^ 2 * cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) volume :=
    hfst.add hsnd
  have hswap :
      (∫ z : Space d × Space d,
        (v z.1) ^ 2 * cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) =
      ∫ z : Space d × Space d,
        (v z.2) ^ 2 * cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2) := by
    rw [space_pair_volume_eq_prod]
    rw [← integral_prod_swap (fun z : Space d × Space d =>
      (v z.1) ^ 2 * cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2))]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [Prod.swap]
      rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
        cutoffEnergyRadialMajorant_neg]
  have hI : Integrable (fun z : Space d × Space d =>
      ((v z.1) ^ 2 + (v z.2) ^ 2) *
        cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) volume := by
    convert hsum using 1
    funext z
    ring
  refine ⟨hI, ?_⟩
  simp_rw [add_mul]
  rw [integral_add hfst hsnd, hswap,
    integral_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1
      (by norm_num : (0 : ℝ) < 1 / 4) hv,
    integral_cutoffEnergyRadialMajorant hd hs0 hs1
      (by norm_num : (0 : ℝ) < 1 / 4)]
  ring

private theorem commutator_power_memLp
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {w : α → ℝ} (p : ℝ) (hp : 2 ≤ p)
    (hwm : AEMeasurable w μ) (hwbound : ∀ᵐ x ∂μ, |w x| ≤ 2) :
    MemLp (fun x => |w x| ^ (p / 2)) 2 μ := by
  have hp2 : 0 ≤ p / 2 := by linarith
  have hpowMeas : AEStronglyMeasurable (fun x => |w x| ^ (p / 2)) μ :=
    ((continuous_abs.rpow_const (fun _ => Or.inr hp2)).measurable.comp_aemeasurable
      hwm).aestronglyMeasurable
  apply MemLp.of_le_mul (c := 1) (memLp_const ((2 : ℝ) ^ (p / 2))) hpowMeas
  filter_upwards [hwbound] with x hx
  have hpow := Real.rpow_le_rpow (abs_nonneg (w x)) hx hp2
  simpa only [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w x)) _),
    abs_of_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _), one_mul]
    using hpow

private theorem commutator_power_half_sq (u p : ℝ) :
    (|u| ^ (p / 2)) ^ 2 = |u| ^ p := by
  have h : p / 2 * (2 : ℝ) = p := by ring
  simpa only [Nat.cast_ofNat, h] using
    (Real.rpow_mul_natCast (abs_nonneg u) (p / 2) 2).symm

private theorem signed_power_commutator_mass_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (p : ℝ) (hp : 2 ≤ p)
    (Ceta : ℝ≥0)
    (hCeta : ∀ (x y : Space d),
      ((ballCutoff (0 : Space d) (1 / 4) (by norm_num) x -
        ballCutoff (0 : Space d) (1 / 4) (by norm_num) y) ^ 2 /
          ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
        ((Ceta : ℝ) ^ 2 + 1) *
          cutoffEnergyRadialMajorant s (1 / 4) (x - y))
    (t : ℝ) (w : Space d → ℝ)
    (hwm : AEMeasurable w volume)
    (hwbound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict
      (ball (0 : Space d) (1 / 2)), |w x| ≤ 2)
    (Q : Set (Space d × Space d))
    (hQ : Q = ball (0 : Space d) (1 / 2) ×ˢ ball (0 : Space d) (1 / 2))
    (hR : Integrable (fun z : Space d × Space d =>
      (ballCutoff (0 : Space d) (1 / 4) (by norm_num) z.1 -
        ballCutoff (0 : Space d) (1 / 4) (by norm_num) z.2) ^ 2 *
      (|w z.1| ^ (p + 1) + |w z.2| ^ (p + 1)) *
        (K t z.1 z.2).toReal) (volume.restrict Q)) :
    (∫ z in Q,
      (ballCutoff (0 : Space d) (1 / 4) (by norm_num) z.1 -
        ballCutoff (0 : Space d) (1 / 4) (by norm_num) z.2) ^ 2 *
      (|w z.1| ^ (p + 1) + |w z.2| ^ (p + 1)) *
        (K t z.1 z.2).toReal) ≤
      (4 * Lambda * ((Ceta : ℝ) ^ 2 + 1) *
        ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) * (1 / 4 : ℝ) ^ (-2 * s))) *
        (∫ x in ball (0 : Space d) (1 / 2), |w x| ^ p) := by
  let N : Set (Space d) := ball 0 (1 / 2)
  let μ : Measure (Space d) := volume.restrict N
  let ν : Measure (Space d × Space d) := volume.restrict Q
  let η : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
  let R : Space d × Space d → ℝ := fun z =>
    (η z.1 - η z.2) ^ 2 *
      (|w z.1| ^ (p + 1) + |w z.2| ^ (p + 1)) *
        (K t z.1 z.2).toReal
  let F : Space d × Space d → ℝ := fun z =>
    (((N.indicator (fun x => |w x| ^ (p / 2))) z.1) ^ 2 +
      ((N.indicator (fun x => |w x| ^ (p / 2))) z.2) ^ 2) *
        cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hQset : MeasurableSet Q := by rw [hQ]; exact hN.prod hN
  have hν : ν = μ.prod μ := by
    dsimp [ν, μ, N]
    rw [hQ, space_pair_volume_eq_prod, Measure.prod_restrict]
  have hbound : ∀ᵐ z ∂ν, |w z.1| ≤ 2 ∧ |w z.2| ≤ 2 := by
    rw [hν]
    filter_upwards
      [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hwbound,
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hwbound]
      with z hx hy
    exact ⟨hx, hy⟩
  have hhalf : 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
  let : IsFiniteMeasure μ := by
    dsimp only [μ, N]
    simpa only [hhalf] using
      scalarTestBall_finiteMeasure (0 : Space d) (1 / 4) (by norm_num)
  have hpowLp := commutator_power_memLp p hp
    (hwm.mono_measure Measure.restrict_le_self) hwbound
  have hpowSq (x : Space d) : (|w x| ^ (p / 2)) ^ 2 = |w x| ^ p :=
    commutator_power_half_sq (w x) p
  have hpowSqInt : Integrable (fun x => (|w x| ^ (p / 2)) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hpowLp.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hmassInt : Integrable (fun x => |w x| ^ p) μ :=
    hpowSqInt.congr (Eventually.of_forall fun x => hpowSq x)
  have hv : MemLp (N.indicator (fun x => |w x| ^ (p / 2))) 2 volume :=
    (memLp_indicator_iff_restrict hN.nullMeasurableSet).2 hpowLp
  have hmassEq :
      (∫ x : Space d, (N.indicator (fun x => |w x| ^ (p / 2)) x) ^ 2) =
        ∫ x in N, |w x| ^ p := by
    rw [← integral_indicator hN]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ N
      · simp [Set.indicator_of_mem hx, hpowSq]
      · simp [Set.indicator_of_notMem hx]
  have hmajor := signed_power_commutator_majorant_integral hd hs0 hs1 hv
  have hFint : Integrable F volume := hmajor.1
  have hFformula : (∫ z : Space d × Space d, F z) =
      2 * (∫ x in N, |w x| ^ p) *
        ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) * (1 / 4 : ℝ) ^ (-2 * s)) := by
    simpa only [F, hmassEq] using hmajor.2
  have hFnonneg (z : Space d × Space d) : 0 ≤ F z := by
    dsimp [F]
    exact mul_nonneg
      (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (cutoffEnergyRadialMajorant_nonneg s (1 / 4) _)
  have hFQ : (∫ z in Q, F z) ≤ ∫ z : Space d × Space d, F z :=
    integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall hFnonneg) hFint
  have hCcut : 0 ≤ ((Ceta : ℝ) ^ 2 + 1) := by positivity
  have hCpair : 0 ≤ 2 * Lambda * ((Ceta : ℝ) ^ 2 + 1) := by
    exact mul_nonneg (mul_nonneg (by norm_num) (le_trans hlambda.le hLambda)) hCcut
  have hpoint : ∀ᵐ z ∂ν, R z ≤
      (2 * Lambda * ((Ceta : ℝ) ^ 2 + 1)) * F z := by
    filter_upwards [hbound, ae_restrict_mem hQset] with z hz hzQ
    rw [hQ] at hzQ
    have hpowBound (x : Space d) (hx : |w x| ≤ 2) :
        |w x| ^ (p + 1) ≤ 2 * (|w x| ^ (p / 2)) ^ 2 := by
      have hfactor : |w x| ^ (p + 1) = |w x| ^ p * |w x| := by
        calc
          |w x| ^ (p + 1) = |w x| ^ p * |w x| ^ (1 : ℝ) :=
            Real.rpow_add' (abs_nonneg (w x)) (by linarith : p + 1 ≠ 0)
          _ = |w x| ^ p * |w x| := by rw [Real.rpow_one]
      calc
        |w x| ^ (p + 1) = |w x| ^ p * |w x| := hfactor
        _ ≤ |w x| ^ p * 2 :=
          mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg (abs_nonneg (w x)) _)
        _ = 2 * (|w x| ^ (p / 2)) ^ 2 := by rw [hpowSq x]; ring
    have hpowerSum :
        |w z.1| ^ (p + 1) + |w z.2| ^ (p + 1) ≤
          2 * (((N.indicator (fun x => |w x| ^ (p / 2))) z.1) ^ 2 +
            ((N.indicator (fun x => |w x| ^ (p / 2))) z.2) ^ 2) := by
      have hx : |w z.1| ^ (p + 1) ≤
          2 * ((N.indicator (fun x => |w x| ^ (p / 2))) z.1) ^ 2 := by
        rw [Set.indicator_of_mem hzQ.1]
        exact hpowBound z.1 hz.1
      have hy : |w z.2| ^ (p + 1) ≤
          2 * ((N.indicator (fun x => |w x| ^ (p / 2))) z.2) ^ 2 := by
        rw [Set.indicator_of_mem hzQ.2]
        exact hpowBound z.2 hz.2
      linarith only [hx, hy]
    by_cases hxy : z.1 = z.2
    · rcases z with ⟨x, y⟩
      change x = y at hxy
      subst y
      have hRzero : R (x, x) = 0 := by simp [R, η]
      rw [hRzero]
      exact mul_nonneg hCpair (hFnonneg (x, x))
    · have hden : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
      have hcut := hCeta z.1 z.2
      have hkernel := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
      have hcore :
          (η z.1 - η z.2) ^ 2 * (K t z.1 z.2).toReal ≤
            Lambda * ((Ceta : ℝ) ^ 2 + 1) *
              cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2) := by
        calc
          _ ≤ (η z.1 - η z.2) ^ 2 *
              (Lambda / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_left hkernel (sq_nonneg _)
          _ = Lambda * ((η z.1 - η z.2) ^ 2 /
              ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
          _ ≤ Lambda * (((Ceta : ℝ) ^ 2 + 1) *
              cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) :=
            mul_le_mul_of_nonneg_left hcut (le_trans hlambda.le hLambda)
          _ = _ := by ring
      have hcore0 : 0 ≤ (η z.1 - η z.2) ^ 2 *
          (K t z.1 z.2).toReal :=
        mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
      have hstep :=
        (mul_le_mul_of_nonneg_right hpowerSum hcore0).trans
          (mul_le_mul_of_nonneg_left hcore
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
              (add_nonneg (sq_nonneg _) (sq_nonneg _))))
      have hstep' :
          (|w z.1| ^ (p + 1) + |w z.2| ^ (p + 1)) *
              ((η z.1 - η z.2) ^ 2 * (K t z.1 z.2).toReal) ≤
            (2 * Lambda * ((Ceta : ℝ) ^ 2 + 1)) *
              ((((N.indicator (fun x => |w x| ^ (p / 2))) z.1) ^ 2 +
                ((N.indicator (fun x => |w x| ^ (p / 2))) z.2) ^ 2) *
                  cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) := by
        calc
          _ ≤ 2 * (((N.indicator (fun x => |w x| ^ (p / 2))) z.1) ^ 2 +
                ((N.indicator (fun x => |w x| ^ (p / 2))) z.2) ^ 2) *
              (Lambda * ((Ceta : ℝ) ^ 2 + 1) *
                cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) := hstep
          _ = _ := by ring
      simpa only [R, F, η] using (by
        change (η z.1 - η z.2) ^ 2 *
            (|w z.1| ^ (p + 1) + |w z.2| ^ (p + 1)) *
              (K t z.1 z.2).toReal ≤
          (2 * Lambda * ((Ceta : ℝ) ^ 2 + 1)) *
            ((((N.indicator (fun x => |w x| ^ (p / 2))) z.1) ^ 2 +
              ((N.indicator (fun x => |w x| ^ (p / 2))) z.2) ^ 2) *
                cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2))
        calc
          _ = (|w z.1| ^ (p + 1) + |w z.2| ^ (p + 1)) *
                ((η z.1 - η z.2) ^ 2 * (K t z.1 z.2).toReal) := by ring
          _ ≤ _ := hstep')
  have hmajorQ : Integrable (fun z : Space d × Space d =>
      (2 * Lambda * ((Ceta : ℝ) ^ 2 + 1)) * F z) ν :=
    (hFint.const_mul _).restrict
  have hlocal := integral_mono_ae hR hmajorQ hpoint
  calc
    _ ≤ (2 * Lambda * ((Ceta : ℝ) ^ 2 + 1)) * (∫ z in Q, F z) := by
      simpa only [integral_const_mul] using hlocal
    _ ≤ (2 * Lambda * ((Ceta : ℝ) ^ 2 + 1)) *
        (∫ z : Space d × Space d, F z) :=
      mul_le_mul_of_nonneg_left hFQ hCpair
    _ = _ := by rw [hFformula]; ring

/-- The original PDE supplies the actual regional commutator and its
quantitative local mass bound.  The constant is chosen before the solution,
time, shift, and exponent; in fact it is independent of `p`. -/
theorem publicWeak_translation_signed_power_commutator_mass
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (p : ℝ) (hp : 2 ≤ p)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0)
    (htrans : ∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (h : Space d) (hh : ‖h‖ ≤ (1 : ℝ) / 8),
    let I : Set ℝ := Ioo (-1 : ℝ) 0
    let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
    let η : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
    let N : Set (Space d) := ball 0 (1 / 2)
    let Q : Set (Space d × Space d) := N ×ˢ N
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        Integrable (fun z : Space d × Space d =>
          (η z.1 - η z.2) ^ 2 *
            (|w (t, z.1)| ^ (p + 1) + |w (t, z.2)| ^ (p + 1)) *
              (K t z.1 z.2).toReal) (volume.restrict Q) ∧
        (∫ z in Q,
          (η z.1 - η z.2) ^ 2 *
            (|w (t, z.1)| ^ (p + 1) + |w (t, z.2)| ^ (p + 1)) *
              (K t z.1 z.2).toReal) ≤
          C * (∫ x in N, |w (t, x)| ^ p) := by
  obtain ⟨Ceta, hCeta⟩ :=
    ballCutoff_increment_sq_div_le_majorant (d := d)
  have hCetaFixed : ∀ (x y : Space d),
      ((ballCutoff (0 : Space d) (1 / 4) (by norm_num) x -
        ballCutoff (0 : Space d) (1 / 4) (by norm_num) y) ^ 2 /
          ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
        ((Ceta : ℝ) ^ 2 + 1) * cutoffEnergyRadialMajorant s (1 / 4) (x - y) := by
    intro x y
    exact hCeta s 0 (1 / 4) (by norm_num) x y
  let C : ℝ := 4 * Lambda * ((Ceta : ℝ) ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
      ((2 - 2 * s)⁻¹ + (2 * s)⁻¹) * (1 / 4 : ℝ) ^ (-2 * s))
  have hC : 0 ≤ C := by
    dsimp [C]
    have hLambda0 : 0 ≤ Lambda := le_trans hlambda.le hLambda
    have hball : 0 < (volume : Measure (Space d)).real (ball 0 1) :=
      unit_ball_volume_real_pos hd
    have hden : 0 < 2 - 2 * s := by linarith only [hs1]
    have hspos : 0 < 2 * s := mul_pos (by norm_num) hs0
    positivity
  refine ⟨C, hC, ?_⟩
  intro p hp K hK u hu htrans htail hlocal h hh I w η N Q
  obtain ⟨hw, _, hwbound⟩ := publicWeak_translation_difference_tail
    hd hs0 hs1 hu htrans htail hlocal h hh
  obtain ⟨_, _, hregional⟩ := publicWeak_translation_signed_power_regional_energy
    hd hs0 hs1 hlambda hLambda p hp hK hu htrans htail hlocal h hh
  have hwm := hw.2.2.2.1.aemeasurable
  let W : SpaceTime d → ℝ := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hsections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := univ) hwm.ae_eq_mk)
  filter_upwards [hregional, hsections, hwbound] with t hreg hsection hb
  rcases hreg with ⟨_, hR, _, _, _, _⟩
  have hwt : AEMeasurable (fun x => w (t, x)) volume :=
    ((hW.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr
      hsection.symm
  have hbN : ∀ᵐ x ∂(volume : Measure (Space d)).restrict N, |w (t, x)| ≤ 2 :=
    ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
  refine ⟨hR, ?_⟩
  simpa only [C] using
    signed_power_commutator_mass_bound hd hs0 hs1 hlambda hLambda hK p hp
      Ceta hCetaFixed t (fun x => w (t, x)) hwt hbN Q rfl hR

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
