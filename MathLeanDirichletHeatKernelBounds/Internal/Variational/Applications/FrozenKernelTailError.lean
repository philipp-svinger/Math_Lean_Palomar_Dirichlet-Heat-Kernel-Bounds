/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelDifference
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelExteriorEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelNearEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift

/-! The actual spatial modified-tail estimate for the separated frozen-kernel error. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

private theorem frozenKernel_modified_tail_envelope
    (hd : 0 < d) {s alpha t R : ℝ} {x₀ : Space d}
    (hs : 0 < s) (halpha : 0 ≤ alpha) (hR : 0 < R)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2)) (u : SpaceTime d → ℝ)
    (hu : AEMeasurable (fun y => u (t, y)) (volume : Measure (Space d)))
    (htailU : weightedTailNorm s (fun y => u (t, y)) < ∞) :
    let B := ball x₀ R
    let Y := ball (0 : Space d) 1 \ ball x₀ (2 * R)
    let μy := (volume : Measure (Space d)).restrict Y
    let m := ⨍ y in B, u (t, y) ∂volume
    let centered : SpaceTime d → ℝ := fun z => u z - m
    let T := modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centered t
    let beta := -(d : ℝ) - 2 * s + alpha
    let H (y : Space d) := |u (t, y) - m| * ‖y - x₀‖ ^ beta
    Integrable H μy ∧ 0 ≤ (∫ y, H y ∂μy) ∧
      (∫ y, H y ∂μy) ≤ R ^ (alpha - 2 * s) * T.toReal := by
  intro B Y μy m centered T beta H
  let S : Set (Space d) := ball (0 : Space d) 1 \ ball x₀ R
  let L : ℝ≥0∞ := ∫⁻ y in S, ENNReal.ofReal (|u (t, y) - m| * ‖y - x₀‖ ^ beta)
  have _hOriginalSliceIntegrableOnMeanBall : IntegrableOn
      (fun y : Space d => u (t, y)) B (volume : Measure (Space d)) :=
    weightedTailNorm_integrableOn_ball hd s hs hu htailU x₀ R hR
  have hConstTail : weightedTailNorm s (fun _ : Space d => -m) < ∞ := by
    calc
      weightedTailNorm s (fun _ : Space d => -m) =
          ENNReal.ofReal |-m| *
            weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
        simpa only [mul_one] using
          (weightedTailNorm_smul s (-m) (fun _ : Space d => (1 : ℝ)))
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (weightedTailNorm_one_lt_top hd hs)
  have hCenteredTailLe :
      weightedTailNorm s (fun y : Space d => u (t, y) - m) ≤
        weightedTailNorm s (fun y : Space d => u (t, y)) +
          weightedTailNorm s (fun _ : Space d => -m) := by
    simpa only [sub_eq_add_neg] using
      (weightedTailNorm_add_le_ae s hu
        (aemeasurable_const : AEMeasurable
          (fun _ : Space d => -m) (volume : Measure (Space d))))
  have hCenteredTail :
      weightedTailNorm s (fun y : Space d => u (t, y) - m) < ∞ :=
    lt_of_le_of_lt hCenteredTailLe
      (ENNReal.add_lt_top.mpr ⟨htailU, hConstTail⟩)
  have hOuter : ball (0 : Space d) 1 ⊆ ball x₀ 2 := by
    intro y hy
    have hyNorm : ‖y‖ < 1 := by
      simpa only [mem_ball, dist_zero_right] using hy
    have hxNorm : ‖x₀‖ < 1 / 2 := by
      simpa only [mem_ball, dist_zero_right] using hx₀
    rw [mem_ball, dist_eq_norm]
    calc
      ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := norm_sub_le _ _
      _ < 2 := by nlinarith
  have hTfinite : T < ∞ := by
    exact modifiedTail_lt_top_of_weightedTailNorm_lt_top
      hd s hs alpha halpha (ball (0 : Space d) 1)
      isOpen_ball.measurableSet R hR x₀ 2 (by norm_num) hOuter
      centered t hCenteredTail
  have hYsubset : Y ⊆ S := by
    intro y hy
    rcases hy with ⟨hyUnit, hyFar⟩
    refine ⟨hyUnit, ?_⟩
    intro hyNear
    have hnear : dist y x₀ < R := Metric.mem_ball.mp hyNear
    have hfar : ¬ dist y x₀ < 2 * R := by
      intro hdist
      exact hyFar (Metric.mem_ball.mpr hdist)
    apply hfar
    exact lt_trans hnear (by nlinarith [hR])
  have hTform : T = ENNReal.ofReal (R ^ (2 * s - alpha)) * L := by
    simp only [T, modifiedTail, L, S, centered, beta]
  have hcoefPos : 0 < R ^ (2 * s - alpha) :=
    Real.rpow_pos_of_pos hR _
  have hcoefNe : ENNReal.ofReal (R ^ (2 * s - alpha)) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr hcoefPos
  have hTprod : ENNReal.ofReal (R ^ (2 * s - alpha)) * L < ∞ := by
    rw [← hTform]
    exact hTfinite
  have hLtop : L < ∞ :=
    ENNReal.lt_top_of_mul_ne_top_right hTprod.ne hcoefNe
  have hcenterAE : AEMeasurable
      (fun y : Space d => u (t, y) - m) (volume : Measure (Space d)) :=
    hu.sub aemeasurable_const
  have hnormMeas : Measurable (fun y : Space d => ‖y - x₀‖) := by
    fun_prop
  have hpowMeas : Measurable (fun y : Space d => ‖y - x₀‖ ^ beta) := by
    have heq : (fun y : Space d => ‖y - x₀‖ ^ beta) = fun y =>
        if ‖y - x₀‖ = 0 then (0 : ℝ) ^ beta
        else Real.exp (Real.log ‖y - x₀‖ * beta) := by
      funext y
      by_cases hy : ‖y - x₀‖ = 0
      · simp [hy]
      · have hpos : 0 < ‖y - x₀‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy)
        simp only [hy, ↓reduceIte, Real.rpow_def_of_pos hpos]
    rw [heq]
    exact Measurable.ite (hnormMeas (measurableSet_singleton 0)) measurable_const
      (Real.continuous_exp.measurable.comp (hnormMeas.log.mul measurable_const))
  have hHmeas : AEMeasurable H ((volume : Measure (Space d)).restrict S) := by
    dsimp [H]
    exact ((continuous_abs.measurable.comp_aemeasurable hcenterAE).mul
      hpowMeas.aemeasurable).mono_measure Measure.restrict_le_self
  have hHnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict S] H :=
    Filter.Eventually.of_forall fun y =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hRadialInt : IntegrableOn H S (volume : Measure (Space d)) := by
    exact (lintegral_ofReal_ne_top_iff_integrable
      hHmeas.aestronglyMeasurable hHnonneg).1 hLtop.ne
  have hLreal : ENNReal.ofReal (∫ y in S, H y ∂volume) = L :=
    ofReal_integral_eq_lintegral_ofReal hRadialInt hHnonneg
  have hHIntegralNonneg : 0 ≤ ∫ y in S, H y ∂volume :=
    integral_nonneg_of_ae hHnonneg
  have hTtoReal : T.toReal = R ^ (2 * s - alpha) *
      (∫ y in S, H y ∂volume) := by
    calc
      T.toReal = (ENNReal.ofReal (R ^ (2 * s - alpha)) * L).toReal := by
        rw [hTform]
      _ = R ^ (2 * s - alpha) * (∫ y in S, H y ∂volume) := by
        simp only [ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hcoefPos.le, ← hLreal,
          ENNReal.toReal_ofReal hHIntegralNonneg]
  have hcancel : R ^ (alpha - 2 * s) * R ^ (2 * s - alpha) = 1 := by
    rw [← Real.rpow_add hR]
    have hexp : alpha - 2 * s + (2 * s - alpha) = 0 := by ring
    rw [hexp, Real.rpow_zero]
  have hRadialNorm : (∫ y in S, H y ∂volume) =
      R ^ (alpha - 2 * s) * T.toReal := by
    calc
      _ = (R ^ (alpha - 2 * s) * R ^ (2 * s - alpha)) *
          (∫ y in S, H y ∂volume) := by rw [hcancel]; ring
      _ = R ^ (alpha - 2 * s) *
          (R ^ (2 * s - alpha) * (∫ y in S, H y ∂volume)) := by ring
      _ = R ^ (alpha - 2 * s) * T.toReal := by rw [← hTtoReal]
  have hHintY : Integrable H μy := by
    exact hRadialInt.mono_set hYsubset
  have hYIntegralNonneg : 0 ≤ ∫ y, H y ∂μy :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun y =>
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
  have hYbound : (∫ y, H y ∂μy) ≤
      R ^ (alpha - 2 * s) * T.toReal := by
    calc
      _ ≤ ∫ y in S, H y ∂volume := by
        apply integral_mono_measure (Measure.restrict_mono hYsubset le_rfl)
        · exact Filter.Eventually.of_forall fun y =>
            mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
        · exact hRadialInt
      _ = R ^ (alpha - 2 * s) * T.toReal := hRadialNorm
  exact ⟨hHintY, hYIntegralNonneg, hYbound⟩

private theorem frozenKernel_modified_tail_young_budget
    {s alpha R epsilon Csep Cw T Ew Lambda I G H : ℝ}
    (hR : 0 < R) (hepsilon : 0 < epsilon) (hCw : 0 < Cw) (hCsep : 0 < Csep)
    (hLambda : 0 ≤ Lambda) (hEwNonneg : 0 ≤ Ew)
    (hWbound : G ≤ Cw * R ^ ((d : ℝ) / 2 + s) * Real.sqrt Ew)
    (hYIntegralNonneg : 0 ≤ H) (hYbound : H ≤ R ^ (alpha - 2 * s) * T)
    (hIntegralBound : I ≤ Csep * Lambda * (G * H)) :
    2 * I ≤ epsilon * Ew + ((Csep * Cw) ^ 2 * Lambda ^ 2 / epsilon) *
      R ^ (2 * alpha) * R ^ ((d : ℝ) - 2 * s) * T ^ 2 := by
  let D := Csep * Cw
  let C := D ^ 2
  change _ ≤ epsilon * Ew + (C * Lambda ^ 2 / epsilon) *
    R ^ (2 * alpha) * R ^ ((d : ℝ) - 2 * s) * T ^ 2
  let pW : ℝ := (d : ℝ) / 2 + s
  let pTail : ℝ := alpha - 2 * s
  let pTotal : ℝ := (d : ℝ) / 2 + alpha - s
  have hRadPow : R ^ pW * R ^ pTail = R ^ pTotal := by
    rw [← Real.rpow_add hR]
    congr 1
    dsimp [pW, pTail, pTotal]
    ring
  have hIntegralProduct :
      G * H ≤
        (Cw * R ^ pW * Real.sqrt Ew) *
          (R ^ pTail * T) :=
    mul_le_mul hWbound hYbound hYIntegralNonneg (by positivity)
  let A : ℝ := R ^ pTotal * T
  have hMeanBound : I ≤ (D * Lambda) * A * Real.sqrt Ew := by
    calc
      _ ≤ Csep * Lambda *
          (G * H : ℝ) := hIntegralBound
      _ ≤ Csep * Lambda *
          ((Cw * R ^ pW * Real.sqrt Ew) * (R ^ pTail * T)) :=
        mul_le_mul_of_nonneg_left hIntegralProduct
          (mul_nonneg hCsep.le hLambda)
      _ = (D * Lambda) * A * Real.sqrt Ew := by
        dsimp [D, A]
        rw [← hRadPow]
        ring
  have hRadiusSq : (R ^ pTotal) ^ 2 =
      R ^ (2 * alpha) * R ^ ((d : ℝ) - 2 * s) := by
    calc
      (R ^ pTotal) ^ 2 = R ^ (2 * pTotal) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
        congr 1
        ring
      _ = R ^ (2 * alpha) * R ^ ((d : ℝ) - 2 * s) := by
        rw [← Real.rpow_add hR]
        congr 1
        dsimp [pTotal]
        ring
  have hAsq : A ^ 2 =
      R ^ (2 * alpha) * R ^ ((d : ℝ) - 2 * s) * T ^ 2 := by
    dsimp [A]
    rw [mul_pow, hRadiusSq]
  have hYoung := nearYoung_product_le (epsilon / 2) (D * Lambda) A
    (Real.sqrt Ew) (by linarith)
  calc
    _ ≤ 2 * ((D * Lambda) * A * Real.sqrt Ew) :=
      mul_le_mul_of_nonneg_left hMeanBound (by norm_num)
    _ ≤ 2 * ((epsilon / 2) * (Real.sqrt Ew) ^ 2 +
        ((D * Lambda) ^ 2 * A ^ 2) / (4 * (epsilon / 2))) :=
      mul_le_mul_of_nonneg_left hYoung (by norm_num)
    _ = epsilon * Ew +
        (C * Lambda ^ 2 / epsilon) * R ^ (2 * alpha) *
          R ^ ((d : ℝ) - 2 * s) * T ^ 2 := by
      rw [Real.sq_sqrt hEwNonneg, hAsq]
      field_simp [ne_of_gt hepsilon]
      dsimp [C]
      ring

/-- The separated spatial modified-tail term, using the literal mean of the original
slice and the actual modified tail of its centered slice. The coefficient is
chosen before the kernel, geometry, radius, epsilon, and data. -/
theorem frozenKernel_tailError_young_integral
    (hd : 0 < d) {s alpha : ℝ}
    (hs : 0 < s) (halpha : 0 ≤ alpha) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lambda Lambda : ℝ) (K : Kernel d),
        0 < lambda → lambda ≤ Lambda →
        IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (t₀ t : ℝ) (x₀ : Space d) (R epsilon : ℝ),
          t₀ ∈ Ioo (-1 : ℝ) 0 →
          x₀ ∈ ball (0 : Space d) (1 / 2) →
          0 < R → R ≤ 1 / 8 →
          t ∈ Ioo (t₀ - R ^ (2 * s)) t₀ →
          0 < epsilon →
          ∀ (u : SpaceTime d → ℝ) (w : Space d → ℝ),
            AEMeasurable (fun y => u (t, y)) (volume : Measure (Space d)) →
            weightedTailNorm s (fun y => u (t, y)) < ∞ →
            MemHs s w →
            w =ᵐ[(volume : Measure (Space d)).restrict
              (ball x₀ R)ᶜ] (fun _ => 0) →
            Integrable
              (fun z : Space d × Space d =>
                |u (t, z.2) - (⨍ y in ball x₀ R, u (t, y) ∂volume)| *
                  |w z.1| *
                  |(frozenKernel K t₀ x₀ t z.1 z.2).toReal -
                    (K t z.1 z.2).toReal|)
              ((volume : Measure (Space d × Space d)).restrict
                (ball x₀ R ×ˢ
                  (ball (0 : Space d) 1 \ ball x₀ (2 * R)))) ∧
            2 * (∫ z in ball x₀ R ×ˢ
                (ball (0 : Space d) 1 \ ball x₀ (2 * R)),
              |u (t, z.2) - (⨍ y in ball x₀ R, u (t, y) ∂volume)| *
                |w z.1| *
                |(frozenKernel K t₀ x₀ t z.1 z.2).toReal -
                  (K t z.1 z.2).toReal|) ≤
              epsilon * (fractionalEnergy s Set.univ Set.univ w).toReal +
                (C * Lambda ^ 2 / epsilon) * R ^ (2 * alpha) *
                  R ^ ((d : ℝ) - 2 * s) *
                  (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                    (fun z =>
                      u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2 := by
  let q : ℝ := (d : ℝ) + 2 * s
  let beta : ℝ := -(d : ℝ) - 2 * s + alpha
  let unitVol : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let shellVol : ℝ := (3 : ℝ) ^ d - (2 : ℝ) ^ d
  let Cw : ℝ :=
    (((4 : ℝ) ^ q / (shellVol * unitVol)) * unitVol) ^ (1 / 2 : ℝ)
  let Csep : ℝ := 4 * 4 ^ alpha * 2 ^ q
  let D : ℝ := Csep * Cw
  let C : ℝ := D ^ 2
  have hUnitVol : 0 < unitVol := by
    dsimp [unitVol]
    exact unit_ball_volume_real_pos hd
  have hShellVol : 0 < shellVol := by
    dsimp [shellVol]
    apply sub_pos.mpr
    gcongr
    norm_num
  have h4q : 0 < (4 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
  have hCw : 0 < Cw := by
    dsimp [Cw]
    exact Real.rpow_pos_of_pos
      (mul_pos (div_pos h4q (mul_pos hShellVol hUnitVol)) hUnitVol) _
  have hCsep : 0 < Csep := by
    dsimp [Csep]
    positivity
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos hCsep hCw
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    exact sq_pos_of_pos hD
  · intro lambda Lambda K hlambda hlambdaLambda hK hHolder t₀ t x₀ R epsilon ht₀ hx₀ hR hRsmall ht
      hepsilon u w hu htailU hw hzero
    have hLambdaPos : 0 < Lambda := lt_of_lt_of_le hlambda hlambdaLambda
    have hLambda : 0 ≤ Lambda := hLambdaPos.le
    let B : Set (Space d) := ball x₀ R
    let Y : Set (Space d) := ball (0 : Space d) 1 \ ball x₀ (2 * R)
    let P : Set (Space d × Space d) := B ×ˢ Y
    let μx : Measure (Space d) := (volume : Measure (Space d)).restrict B
    let μy : Measure (Space d) := (volume : Measure (Space d)).restrict Y
    let μ : Measure (Space d × Space d) :=
      (volume : Measure (Space d × Space d)).restrict P
    let m : ℝ := ⨍ y in B, u (t, y) ∂volume
    let centered : SpaceTime d → ℝ := fun z => u z - m
    let T : ℝ≥0∞ := modifiedTail s alpha (ball (0 : Space d) 1) R x₀ centered t
    let H : Space d → ℝ := fun y => |u (t, y) - m| * ‖y - x₀‖ ^ beta
    let G : Space d → ℝ := fun x => |w x|
    let delta : Space d × Space d → ℝ := fun z =>
      (frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal
    let F : Space d × Space d → ℝ := fun z =>
      |u (t, z.2) - m| * |w z.1| * |delta z|
    let M : Space d × Space d → ℝ := fun z =>
      Csep * Lambda * (G z.1 * H z.2)
    have hBfinite : (volume : Measure (Space d)) B < ∞ := by
      exact (ball_volume_pos_finite x₀ hR).2
    let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hBfinite.ne
    obtain ⟨hHintY, hYIntegralNonneg, hYbound⟩ :=
      frozenKernel_modified_tail_envelope hd hs halpha hR hx₀ u hu htailU
    have hEwFinite : fractionalEnergy s Set.univ Set.univ w < ∞ := hw.2
    have hwHs : MemHs s w := ⟨hw.1, hEwFinite⟩
    let Ew : ℝ := (fractionalEnergy s Set.univ Set.univ w).toReal
    have hEwNonneg : 0 ≤ Ew := ENNReal.toReal_nonneg
    have hUmeas : MeasurableSet Y :=
      isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hPmeas : MeasurableSet P := isOpen_ball.measurableSet.prod hUmeas
    have hμ : μ = μx.prod μy := by
      simp only [μ, P, μx, μy]
      exact space_pair_restrict_eq_prod B Y
    have hwB : MemLp w 2 μx := hw.1.mono_measure Measure.restrict_le_self
    have hGint : Integrable G μx := by
      dsimp [G]
      exact hwB.abs.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hGnonneg : 0 ≤ ∫ x, G x ∂μx :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => abs_nonneg (w x))
    have hWbound : (∫ x, G x ∂μx) ≤
        Cw * R ^ ((d : ℝ) / 2 + s) * Real.sqrt Ew := by
      simpa only [G, μx, B, Cw, q, shellVol, unitVol, Ew,
        Real.sqrt_eq_rpow] using
        (poincare_zeroExterior_ball_l1 hd hs x₀ hR w hwHs hzero)
    have huYmeas : AEMeasurable (fun y : Space d => u (t, y)) μy :=
      hu.mono_measure Measure.restrict_le_self
    have hwBmeas : AEMeasurable w μx :=
      hw.1.aestronglyMeasurable.aemeasurable.mono_measure Measure.restrict_le_self
    have hdeltaMeas : Measurable delta := by
      exact (kernel_toReal_measurable_fixedTime
        (frozenKernel_isElliptic hK t₀ x₀) t).sub
        (kernel_toReal_measurable_fixedTime hK t)
    have hFmeas : AEStronglyMeasurable F μ := by
      rw [hμ]
      have huPair := huYmeas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_snd (μ := μx))
      have hwPair := hwBmeas.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (ν := μy))
      have huAbs := continuous_abs.measurable.comp_aemeasurable (huPair.sub
        (aemeasurable_const (b := m)))
      have hwAbs := continuous_abs.measurable.comp_aemeasurable hwPair
      have hdeltaAbs := continuous_abs.measurable.comp hdeltaMeas
      exact ((huAbs.mul hwAbs).mul hdeltaAbs.aemeasurable).aestronglyMeasurable
    have hbeta : alpha - ((d : ℝ) + 2 * s) = beta := by
      dsimp [beta]
      ring
    have hPointwise : ∀ z ∈ P, F z ≤ M z := by
      intro z hz
      rcases hz with ⟨hx, hy⟩
      change z.1 ∈ ball x₀ R at hx
      change z.2 ∈ ball (0 : Space d) 1 \ ball x₀ (2 * R) at hy
      have hKernel := frozenKernel_difference_le_on_separatedPair
        hs halpha hLambda hK hHolder t₀ t x₀ z.1 z.2 R hR hRsmall
        ht₀ hx₀ ht hx hy.2
      rw [hbeta] at hKernel
      have hDelta : |delta z| ≤ Csep * Lambda * ‖z.2 - x₀‖ ^ beta := by
        simpa only [delta, Csep, q] using hKernel
      change |u (t, z.2) - m| * |w z.1| * |delta z| ≤ M z
      calc
        _ ≤ (|u (t, z.2) - m| * |w z.1|) *
            (Csep * Lambda * ‖z.2 - x₀‖ ^ beta) :=
          mul_le_mul_of_nonneg_left hDelta
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = M z := by
          dsimp [M, G, H]
          ring
    have hIntegral : Integrable F μ ∧ (∫ z, F z ∂μ) ≤
        Csep * Lambda * ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := by
      have hFnonneg (z : Space d × Space d) : 0 ≤ F z := by
        dsimp [F]
        positivity
      have hPointwiseAE : ∀ᵐ z ∂μ, F z ≤ M z := by
        filter_upwards [ae_restrict_mem hPmeas] with z hz
        exact hPointwise z hz
      rw [hμ] at hFmeas hPointwiseAE ⊢
      exact frozenKernel_prod_integrable_bound hGint hHintY hFmeas hFnonneg hPointwiseAE
    obtain ⟨hFint, hIntegralBound⟩ := hIntegral
    let I : ℝ := ∫ z in P, F z ∂volume
    have hFinal := frozenKernel_modified_tail_young_budget (d := d) hR hepsilon hCw hCsep
      hLambda hEwNonneg hWbound hYIntegralNonneg hYbound hIntegralBound
    refine ⟨?_, ?_⟩
    · simpa only [F, delta, μ, P, B, Y, m] using hFint
    · simpa only [I, F, delta, P, B, Y, m, Ew, T, centered] using hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
