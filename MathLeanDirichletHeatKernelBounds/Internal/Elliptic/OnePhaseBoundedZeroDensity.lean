/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedFreeBoundaryNondegeneracy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedOptimalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPhysicalFullHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseContinuousOrderedReplacement
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The zero phase of a bounded one-phase minimum has positive lower density at a free-boundary
point, including in dimension one when `2*s ≥ 1`. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational
open scoped ENNReal

private theorem onePhase_gap_sq_ball_mass {d : ℕ} {R : ℝ}
    (u v : Space d → ℝ) {gap : ℝ} (hR : 0 < R) (hgap : 0 ≤ gap)
    (hInt : Integrable (fun y => |u y - v y| ^ 2) volume)
    (hLower : ∀ y ∈ ball (0 : Space d) R, gap ≤ |u y - v y|) :
    gap ^ 2 * (volume : Measure (Space d)).real (ball (0 : Space d) R) ≤
      ∫ y, |u y - v y| ^ 2 := by
  let B := ball (0 : Space d) R
  let μ : Measure (Space d) := volume.restrict B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ball_volume_pos_finite (0 : Space d) hR).2.ne
  have hsq : ∀ᵐ y ∂μ, gap ^ 2 ≤ |u y - v y| ^ 2 := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
    exact (sq_le_sq₀ hgap (abs_nonneg _)).2 (hLower y hy)
  calc
    _ = ∫ _y in B, gap ^ 2 := by
      simp only [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, B, mul_comm]
    _ ≤ ∫ y in B, |u y - v y| ^ 2 :=
      integral_mono_ae (integrable_const _) (hInt.mono_measure Measure.restrict_le_self) hsq
    _ ≤ _ := integral_mono_measure (μ := μ) Measure.restrict_le_self
      (Filter.Eventually.of_forall fun y => sq_nonneg (|u y - v y|)) hInt

private theorem onePhase_zero_density_of_gap_mass {d : ℕ} (hd : 0 < d)
    {s r eta b CL2 M zeroVol : ℝ} (hr : 0 < r) (heta : 0 < eta)
    (hCL2 : 0 < CL2) (hM : 0 < M)
    (hMass : ((b / 2) * r ^ s) ^ 2 *
      (volume : Measure (Space d)).real (ball (0 : Space d) (eta * r)) ≤
        CL2 * r ^ (2 * s) * (M * zeroVol)) :
    ((b / 2) ^ 2 * eta ^ d) / (CL2 * M) ≤
      zeroVol / (volume : Measure (Space d)).real (ball (0 : Space d) r) := by
  let VolR := (volume : Measure (Space d)).real (ball (0 : Space d) r)
  have hVolRpos : 0 < VolR :=
    ENNReal.toReal_pos (ball_volume_pos_finite (0 : Space d) hr).1.ne'
      (ball_volume_pos_finite (0 : Space d) hr).2.ne
  have hvolumeEta :
      (volume : Measure (Space d)).real (ball (0 : Space d) (eta * r)) = eta ^ d * VolR := by
    dsimp only [VolR]
    rw [ball_volume_real_eq_radius_pow hd (0 : Space d) (mul_pos heta hr),
      ball_volume_real_eq_radius_pow hd (0 : Space d) hr, mul_pow]
    ring
  have hrpowSquare : (r ^ s) ^ 2 = r ^ (2 * s) := by
    rw [← Real.rpow_mul_natCast hr.le]
    congr 1
    push_cast
    ring
  rw [hvolumeEta, mul_pow, hrpowSquare] at hMass
  apply (le_div_iff₀ hVolRpos).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hCL2 hM)).2
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr (2 * s))).mp
  convert hMass using 1 <;> ring

private theorem onePhase_harmonic_gap {s r eta b H u v distance : ℝ} (hs : 0 < s)
    (hr : 0 < r) (heta : 0 ≤ eta) (hH : 0 ≤ H) (hd : 0 ≤ distance)
    (hdist : distance ≤ eta * r) (hEta : H * eta ^ s ≤ b / 2)
    (hu : |u| ≤ H * distance ^ s) (hv : b * r ^ s ≤ v) :
    (b / 2) * r ^ s ≤ |u - v| := by
  have huBound : u ≤ (b / 2) * r ^ s := by
    calc
      u ≤ |u| := le_abs_self u
      _ ≤ H * distance ^ s := hu
      _ ≤ H * (eta * r) ^ s := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hd hdist hs.le) hH
      _ = (H * eta ^ s) * r ^ s := by rw [Real.mul_rpow heta hr.le, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hEta (Real.rpow_nonneg hr.le _)
  exact (show (b / 2) * r ^ s ≤ -(u - v) by linarith only [huBound, hv]).trans (neg_le_abs _)

private theorem onePhase_zero_density_radius {s b H : ℝ} (hs : 0 < s)
    (hb : 0 < b) (hH : 0 < H) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 7 / 256 ∧ H * eta ^ s ≤ b / 2 := by
  have hbase : 0 < b / (2 * H) :=
    div_pos hb (mul_pos (by norm_num) hH)
  let eta : ℝ := min (7 / 256 : ℝ) ((b / (2 * H)) ^ (s⁻¹))
  have heta : 0 < eta := by
    dsimp [eta]
    exact lt_min (by norm_num) (Real.rpow_pos_of_pos hbase _)
  have heta_le : eta ≤ 7 / 256 := by
    dsimp [eta]
    exact min_le_left _ _
  have heta_pow_arg : eta ≤ (b / (2 * H)) ^ (s⁻¹) := by
    dsimp [eta]
    exact min_le_right _ _
  have heta_pow : eta ^ s ≤ b / (2 * H) := by
    calc
      eta ^ s ≤ ((b / (2 * H)) ^ (s⁻¹)) ^ s :=
        Real.rpow_le_rpow (le_of_lt heta) heta_pow_arg hs.le
      _ = b / (2 * H) := by
        rw [Real.rpow_inv_rpow (le_of_lt hbase) (ne_of_gt hs)]
  have hEtaCoeff : H * eta ^ s ≤ b / 2 := by
    calc
      H * eta ^ s ≤ H * (b / (2 * H)) :=
        mul_le_mul_of_nonneg_left heta_pow hH.le
      _ = b / 2 := by
        field_simp [ne_of_gt hH]
  exact ⟨eta, heta, heta_le, hEtaCoeff⟩

/-- The zero phase occupies a fixed fraction of each sufficiently small ball
centered at the original free-boundary point of an actual bounded minimum.
The constant is fixed before the kernel, domain, minimum, and scale. -/
theorem onePhase_bounded_zero_phase_lower_density_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x z b, K0 (x + b) (z + b) = K0 x z) →
        ∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
          closedBall (0 : Space d) 1 ⊆ D →
          ∀ u : InteractionLift d s D,
            (∀ v : InteractionLift d s D,
              (v : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
                (u : Space d → ℝ) →
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (u : Space d → ℝ) (u : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
              (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K0) 0
                  (v : Space d → ℝ) (v : Space d → ℝ) q) +
                  M * (volume (D ∩ {x | 0 < (v : Space d → ℝ) x})).toReal) →
            (∀ q, 0 ≤ u q ∧ u q ≤ 1) →
            ContinuousOn (u : Space d → ℝ) D →
            (u : Space d → ℝ) 0 = 0 →
            (0 : Space d) ∈ closure {q | 0 < (u : Space d → ℝ) q} →
            ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
              c ≤ (volume : Measure (Space d)).real
                (ball (0 : Space d) r ∩
                  {q | (u : Space d → ℝ) q = 0}) /
                (volume : Measure (Space d)).real (ball (0 : Space d) r) := by
  obtain ⟨Cnd, hCnd, hnondeg⟩ :=
    onePhase_bounded_freeBoundary_nondegeneracy_exists
      hd hs hs1 hlower hupper M hM
  obtain ⟨H, hH, hrawCs⟩ :=
    onePhase_bounded_minimizer_raw_cs_exists
      hd hs hs1 hlower hupper M hM.le
  obtain ⟨CL2, hCL2, hreplacement⟩ :=
    onePhase_continuous_ordered_harmonic_replacement_l2_exists
      hd hs hs1 hlower
  obtain ⟨CH, hCH, hharnack⟩ :=
    Elliptic.elliptic_stationary_physical_full_harnack_exists
      hd hs hs1 hlower hupper
  let qheight : ℝ := Cnd * (7 / 256 : ℝ) ^ s
  let b : ℝ := qheight / CH
  have hqheight : 0 < qheight := by
    dsimp [qheight]
    exact mul_pos hCnd (Real.rpow_pos_of_pos (by norm_num) s)
  have hb : 0 < b := div_pos hqheight hCH
  obtain ⟨eta, heta, heta_le, hEtaCoeff⟩ := onePhase_zero_density_radius hs hb hH
  have heta_le_quarter : eta ≤ 1 / 4 := by
    calc
      eta ≤ 7 / 256 := heta_le
      _ ≤ 1 / 4 := by norm_num
  let c : ℝ := ((b / 2) ^ 2 * eta ^ d) / (CL2 * M)
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos
      (mul_pos (pow_pos (by positivity : 0 < b / 2) 2) (pow_pos heta d))
      (mul_pos hCL2 hM)
  refine ⟨c, hc, ?_⟩
  intro K0 hK htrans D hDopen hDbounded hDunit u hminimum hRange hCont hZero hClosure
    r hr hrquarter
  have hrle1 : r ≤ 1 := by linarith only [hrquarter]
  have hballD : ball (0 : Space d) r ⊆ D := by
    intro x hx
    apply hDunit
    exact Metric.mem_closedBall.mpr
      ((Metric.mem_ball.mp hx).le.trans hrle1)
  have huRangeAE : ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (u : Space d → ℝ) x ∧ (u : Space d → ℝ) x ≤ 1 :=
    Filter.Eventually.of_forall hRange
  obtain ⟨v, _hvOrderAE, hvRangeAE, hvCont, hvPointwise, _hvExterior,
      hvHarmonic, herrorIntegrable, herrorBound⟩ :=
    hreplacement upper K0 hupper hK htrans D hDopen hDbounded
      (0 : Space d) r hr hballD M hM.le u huRangeAE hCont hminimum
  let physicalR : ℝ := 7 * r / 16
  have hphysicalR : 0 < physicalR := by
    dsimp [physicalR]
    positivity
  have hparent : 16 * physicalR / 7 = r := by
    dsimp [physicalR]
    ring
  have hphysicalRle : physicalR ≤ r := by
    dsimp [physicalR]
    linarith only [hr]
  have hphysicalInner : physicalR / 8 = 7 * r / 128 := by
    dsimp [physicalR]
    ring
  let vParent : InteractionLift d s
      (ball (0 : Space d) (16 * physicalR / 7)) :=
    ⟨(v : Space d → ℝ), by simpa only [hparent] using v.localEnergy, v.tail⟩
  have hvParentHarmonic :
      ∀ p : HsZero d s (ball (0 : Space d) (16 * physicalR / 7)),
        energyForm (fun _ : ℝ => K0) 0 vParent
          (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    have hsubset : ball (0 : Space d) (16 * physicalR / 7) ⊆ ball (0 : Space d) r := by
      rw [hparent]
    have hcoe : (HsZero.mono s hsubset p : Hs d s) = (p : Hs d s) := by
      unfold HsZero.mono
      exact Submodule.coe_inclusion _ p
    have hz := hvHarmonic (HsZero.mono s hsubset p)
    rw [hcoe] at hz
    exact hz
  have hvNonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ vParent x := by
    filter_upwards [hvRangeAE] with x hx
    exact hx.1
  have hvParentCont :
      ContinuousOn (vParent : Space d → ℝ) (ball (0 : Space d) physicalR) := by
    change ContinuousOn (v : Space d → ℝ) (ball (0 : Space d) physicalR)
    exact hvCont.mono (ball_subset_ball hphysicalRle)
  have hcompare := hharnack (0 : Space d) physicalR hphysicalR K0 hK
    vParent hvParentHarmonic hvNonneg hvParentCont
  have hcompareSmall :
      ∀ x ∈ ball (0 : Space d) (7 * r / 128),
        ∀ y ∈ ball (0 : Space d) (7 * r / 128),
          v x ≤ CH * v y := by
    simpa only [hphysicalInner, vParent] using hcompare
  have hrnd : 0 < 7 * r / 256 := by positivity
  have hrndle : 7 * r / 256 ≤ 1 := by linarith only [hrquarter]
  obtain ⟨x, hxsmall, hxheight⟩ := hnondeg K0 hK htrans D hDopen
    hDbounded hDunit u hminimum hRange hCont hZero hClosure
    (7 * r / 256) hrnd hrndle
  have hxcompare : x ∈ ball (0 : Space d) (7 * r / 128) :=
    ball_subset_ball (by linarith only [hr]) hxsmall
  have hxReplacement : x ∈ ball (0 : Space d) r :=
    ball_subset_ball (by linarith only [hr]) hxcompare
  have hxheightScaled : qheight * r ^ s ≤ (u : Space d → ℝ) x := by
    have hscale : Cnd * (7 * r / 256) ^ s = qheight * r ^ s := by
      have hradius : (7 * r / 256 : ℝ) = (7 / 256) * r := by ring
      rw [hradius, Real.mul_rpow (by norm_num) hr.le]
      dsimp only [qheight]
      ring
    rw [← hscale]
    exact hxheight
  have hsmallRadius : eta * r ≤ 1 / 2 := by
    calc
      eta * r ≤ (1 / 4) * r := mul_le_mul_of_nonneg_right heta_le_quarter hr.le
      _ ≤ (1 / 4) * (1 / 4) :=
        mul_le_mul_of_nonneg_left hrquarter (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  have hzeroHalf : (0 : Space d) ∈ ball (0 : Space d) (1 / 2 : ℝ) :=
    mem_ball_self (by norm_num)
  have hsmallHarnackRadius : eta * r ≤ 7 * r / 128 := by
    calc
      eta * r ≤ (7 / 256) * r := mul_le_mul_of_nonneg_right heta_le hr.le
      _ ≤ 7 * r / 128 := by linarith only [hr]
  let Bη : Set (Space d) := ball (0 : Space d) (eta * r)
  have hetaR : 0 < eta * r := mul_pos heta hr
  have hgap (y : Space d) (hy : y ∈ Bη) :
      (b / 2) * r ^ s ≤ |(u : Space d → ℝ) y - (v : Space d → ℝ) y| := by
    have hycompare : y ∈ ball (0 : Space d) (7 * r / 128) :=
      ball_subset_ball hsmallHarnackRadius hy
    have hyReplacement : y ∈ ball (0 : Space d) r :=
      ball_subset_ball (by linarith only [hr]) hycompare
    have hvFloor : b * r ^ s ≤ (v : Space d → ℝ) y := by
      have hxpointOrder := (hvPointwise x hxReplacement).1
      have hcompareXY := hcompareSmall x hxcompare y hycompare
      have hmul : qheight * r ^ s ≤ CH * (v : Space d → ℝ) y :=
        hxheightScaled.trans (hxpointOrder.trans hcompareXY)
      have hdiv : (qheight * r ^ s) / CH ≤ (v : Space d → ℝ) y :=
        (div_le_iff₀ hCH).2 (by simpa only [mul_comm] using hmul)
      calc
        b * r ^ s = (qheight * r ^ s) / CH := by
          dsimp only [b]
          field_simp [ne_of_gt hCH]
        _ ≤ (v : Space d → ℝ) y := hdiv
    have hyhalf : y ∈ ball (0 : Space d) (1 / 2 : ℝ) :=
      ball_subset_ball hsmallRadius hy
    have hholder := hrawCs K0 hK htrans D hDopen hDbounded hDunit
      u hminimum hRange hCont y hyhalf 0 hzeroHalf
    have hnorm : ‖y‖ < eta * r := by
      simpa only [Bη, Metric.mem_ball, dist_zero_right] using hy
    have huAbs : |(u : Space d → ℝ) y| ≤ H * ‖y‖ ^ s := by
      simpa only [hZero, sub_zero] using hholder
    exact onePhase_harmonic_gap hs hr heta.le hH.le (norm_nonneg _) hnorm.le hEtaCoeff huAbs hvFloor
  have hMass := (onePhase_gap_sq_ball_mass (u : Space d → ℝ) (v : Space d → ℝ)
    hetaR (by positivity) herrorIntegrable hgap).trans herrorBound
  exact onePhase_zero_density_of_gap_mass hd hr heta hCL2 hM hMass

end MathLeanDirichletHeatKernelBounds.Internal
