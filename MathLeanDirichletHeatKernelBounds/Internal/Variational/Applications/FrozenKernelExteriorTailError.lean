/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelDifference
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelExteriorEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelNearEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare

/-! The actual spatial exterior error in the frozen-kernel comparison,
with the original slice's finite natural tail in place of a global bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

private theorem frozenKernel_exterior_tail_envelope {s t U Crad : ℝ}
    (u : SpaceTime d → ℝ)
    (hu : AEMeasurable (fun y => u (t, y)) (volume : Measure (Space d)))
    (htail : tail s 1 (0 : Space d) u t < ∞) (hU : 0 ≤ U) :
    let q : ℝ := (d : ℝ) + 2 * s
    let Y := (ball (0 : Space d) 1)ᶜ
    let μy := (volume : Measure (Space d)).restrict Y
    let Hrad (y : Space d) := ‖y‖ ^ (-q)
    let u' := hu.mk (fun y => u (t, y))
    let T (y : Space d) := |u' y| * Hrad y
    let H (y : Space d) := U * Hrad y + T y
    Integrable Hrad μy → (∫ y, Hrad y ∂μy) = Crad →
    Integrable H μy ∧ (∀ᵐ y ∂μy, 0 ≤ H y) ∧
      (∫ y, H y ∂μy) = Crad * U + (tail s 1 (0 : Space d) u t).toReal := by
  intro q Y μy Hrad u' T H hRadialInt hRadialIntegral
  have hYmeas : MeasurableSet Y := isOpen_ball.measurableSet.compl
  have hTtailEq : tail s 1 (0 : Space d) u t =
      ∫⁻ y, ENNReal.ofReal (T y) ∂μy := by
    unfold tail
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul]
    simp only [μy, Y, T, Hrad, q, sub_zero]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hu.ae_eq_mk,
      ae_restrict_mem hYmeas] with y hyu hyY
    have hyNorm : 0 < ‖y‖ := by
      have hyNormOne : 1 ≤ ‖y‖ := by
        simpa only [Y, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hyY
      linarith
    rw [hyu, Real.rpow_neg hyNorm.le q]
    simp only [div_eq_mul_inv]
    rfl
  have hTailFin : (∫⁻ y, ENNReal.ofReal (T y) ∂μy) < ∞ := by
    rw [← hTtailEq]
    exact htail
  have hTmeas : Measurable T := by
    dsimp [T, Hrad]
    exact (continuous_abs.measurable.comp hu.measurable_mk).mul (by fun_prop)
  have hTnonneg : ∀ᵐ y ∂μy, 0 ≤ T y := by
    filter_upwards [] with y
    dsimp [T, Hrad]
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
  have hTInt : Integrable T μy :=
    (lintegral_ofReal_ne_top_iff_integrable hTmeas.aestronglyMeasurable
      hTnonneg).mp hTailFin.ne
  have hOfRealT : ENNReal.ofReal (∫ y, T y ∂μy) =
      tail s 1 (0 : Space d) u t := by
    rw [ofReal_integral_eq_lintegral_ofReal hTInt hTnonneg, ← hTtailEq]
  have hTIntegral : (∫ y, T y ∂μy) =
      (tail s 1 (0 : Space d) u t).toReal := by
    have h := congrArg ENNReal.toReal hOfRealT
    have hIntNonneg : 0 ≤ ∫ y, T y ∂μy := integral_nonneg_of_ae hTnonneg
    simpa only [ENNReal.toReal_ofReal hIntNonneg] using h
  have hHintY : Integrable H μy := by
    dsimp [H]
    exact (hRadialInt.const_mul U).add hTInt
  have hHnonneg : ∀ᵐ y ∂μy, 0 ≤ H y := by
    filter_upwards [hTnonneg] with y hyT
    dsimp [H]
    exact add_nonneg (mul_nonneg hU (Real.rpow_nonneg (norm_nonneg _) _)) hyT
  have hHIntegral : (∫ y, H y ∂μy) =
      Crad * U + (tail s 1 (0 : Space d) u t).toReal := by
    calc
      (∫ y, H y ∂μy) = U * (∫ y, Hrad y ∂μy) +
          ∫ y, T y ∂μy := by
        dsimp [H]
        rw [integral_add (hRadialInt.const_mul U) hTInt, integral_const_mul]
      _ = _ := by rw [hRadialIntegral, hTIntegral]; ring
  exact ⟨hHintY, hHnonneg, hHIntegral⟩

private theorem frozenKernel_exterior_tail_product_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μx : Measure X} {μy : Measure Y} {G : X → ℝ} {H : Y → ℝ}
    {I q Cw Crad R T Ew Lambda U S : ℝ}
    (hCw : 0 < Cw) (hCrad : 0 < Crad) (hR : 0 < R) (hLambda : 0 ≤ Lambda)
    (hU : 0 ≤ U) (hSnonneg : 0 ≤ S) (hHnonneg : ∀ᵐ y ∂μy, 0 ≤ H y)
    (hHIntegralS : (∫ y, H y ∂μy) = Crad * U + S)
    (hWbound : (∫ x, G x ∂μx) ≤ Cw * R ^ T * Real.sqrt Ew)
    (hIbound : I ≤ (Lambda * 4 ^ q) * ((∫ x, G x ∂μx) * (∫ y, H y ∂μy))) :
    I ≤ (4 ^ q * Cw * (Crad + 1)) * (Lambda * (U + S) * R ^ T) * Real.sqrt Ew := by
  have hHbound : (∫ y, H y ∂μy) ≤ (Crad + 1) * (U + S) := by
    rw [hHIntegralS]
    nlinarith [hCrad, hU, hSnonneg,
      mul_nonneg (le_of_lt hCrad) hSnonneg]
  have hHintNonneg : 0 ≤ ∫ y, H y ∂μy := integral_nonneg_of_ae hHnonneg
  have hproduct : (∫ x, G x ∂μx) * (∫ y, H y ∂μy) ≤
      (Cw * R ^ T * Real.sqrt Ew) *
        ((Crad + 1) * (U + S)) := by
    calc
      _ ≤ (Cw * R ^ T * Real.sqrt Ew) *
            (∫ y, H y ∂μy) :=
        mul_le_mul_of_nonneg_right hWbound hHintNonneg
      _ ≤ (Cw * R ^ T * Real.sqrt Ew) *
            ((Crad + 1) * (U + S)) :=
        mul_le_mul_of_nonneg_left hHbound (by positivity)
  calc
    I ≤ (Lambda * 4 ^ q) *
          ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := hIbound
    _ ≤ (Lambda * 4 ^ q) *
          ((Cw * R ^ T * Real.sqrt Ew) *
            ((Crad + 1) * (U + S))) :=
      mul_le_mul_of_nonneg_left hproduct (by positivity)
    _ = (4 ^ q * Cw * (Crad + 1)) *
          (Lambda * (U + S) * R ^ T) * Real.sqrt Ew := by
      ring

/-- The separated spatial frozen-kernel error is integrable and satisfies the
free-ε estimate from a local essential bound and the original slice's actual
extended tail. This is the spatial `I₄` estimate only. -/
theorem frozenKernel_exteriorError_young_integral_of_tail
    (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lambda Lambda : ℝ) (K : Kernel d),
        0 < lambda → lambda ≤ Lambda →
        IsEllipticKernel s lambda Lambda K →
        ∀ (t₀ t : ℝ) (x₀ : Space d) (R U epsilon : ℝ),
          x₀ ∈ ball (0 : Space d) (1 / 2) →
          0 < R → R ≤ 1 / 8 → 0 ≤ U → 0 < epsilon →
          ∀ (u : SpaceTime d → ℝ) (w : Space d → ℝ),
            AEMeasurable (fun y => u (t, y)) (volume : Measure (Space d)) →
            (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball x₀ R)),
              |u (t, x)| ≤ U) →
            tail s 1 (0 : Space d) u t < ⊤ →
            MemHs s w →
            w =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
              (fun _ => 0) →
            Integrable
              (fun z : Space d × Space d =>
                |u (t, z.1) - u (t, z.2)| * |w z.1| *
                  |(frozenKernel K t₀ x₀ t z.1 z.2).toReal -
                    (K t z.1 z.2).toReal|)
              ((volume : Measure (Space d × Space d)).restrict
                (ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ)) ∧
            2 * (∫ z in ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ,
              |u (t, z.1) - u (t, z.2)| * |w z.1| *
                |(frozenKernel K t₀ x₀ t z.1 z.2).toReal -
                  (K t z.1 z.2).toReal|) ≤
              epsilon * (fractionalEnergy s Set.univ Set.univ w).toReal +
                (C * Lambda ^ 2 / epsilon) *
                  R ^ ((d : ℝ) + 2 * s) *
                    (U + (tail s 1 (0 : Space d) u t).toReal) ^ 2 := by
  let q : ℝ := (d : ℝ) + 2 * s
  let unitVol : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let shellVol : ℝ := (3 : ℝ) ^ d - (2 : ℝ) ^ d
  let Cw : ℝ :=
    (((4 : ℝ) ^ q / (shellVol * unitVol)) * unitVol) ^ (1 / 2 : ℝ)
  let Crad : ℝ := (d : ℝ) * unitVol / (2 * s)
  let A : ℝ := 2 * 4 ^ q * Cw * (Crad + 1)
  let C : ℝ := A ^ 2 / 4
  have hq : 0 < q := by
    dsimp [q]
    positivity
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
  have hCrad : 0 < Crad := by
    dsimp [Crad]
    positivity
  have hA : 0 < A := by
    dsimp [A]
    positivity
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro lambda Lambda K hlambda hlambdaLambda hK t₀ t x₀ R U epsilon hx₀ hR hRsmall hU hepsilon
      u w hu hUbound htail hw hzero
    have hLambdaPos : 0 < Lambda := lt_of_lt_of_le hlambda hlambdaLambda
    have hLambda : 0 ≤ Lambda := hLambdaPos.le
    let B : Set (Space d) := ball x₀ R
    let Y : Set (Space d) := (ball (0 : Space d) 1)ᶜ
    let P : Set (Space d × Space d) := B ×ˢ Y
    let μx : Measure (Space d) := (volume : Measure (Space d)).restrict B
    let μy : Measure (Space d) := (volume : Measure (Space d)).restrict Y
    let μ : Measure (Space d × Space d) :=
      (volume : Measure (Space d × Space d)).restrict P
    let G : Space d → ℝ := fun x => |w x|
    let Hrad : Space d → ℝ := fun y => ‖y‖ ^ (-q)
    let delta : Space d × Space d → ℝ := fun z =>
      (frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal
    let F : Space d × Space d → ℝ := fun z =>
      |u (t, z.1) - u (t, z.2)| * |w z.1| * |delta z|
    have hBfinite : (volume : Measure (Space d)) B < ∞ := by
      exact (ball_volume_pos_finite x₀ hR).2
    let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hBfinite.ne
    have hYmeas : MeasurableSet Y := isOpen_ball.measurableSet.compl
    have hPmeas : MeasurableSet P := isOpen_ball.measurableSet.prod hYmeas
    have hμ : μ = μx.prod μy := by
      dsimp [μ, P, μx, μy]
      exact space_pair_restrict_eq_prod B Y
    have hmu_prod : μ = μx.prod μy := hμ
    obtain ⟨hRadialInt, hRadialIntegral⟩ :=
      frozenKernel_exterior_radial_integrals hd hs
    have huBoundFst : ∀ᵐ z ∂μ, |u (t, z.1)| ≤ U := by
      rw [hmu_prod]
      exact Measure.quasiMeasurePreserving_fst.ae hUbound
    have hdeltaMeas : Measurable delta := by
      exact (kernel_toReal_measurable_fixedTime
        (frozenKernel_isElliptic hK t₀ x₀) t).sub
        (kernel_toReal_measurable_fixedTime hK t)
    let u' : Space d → ℝ := hu.mk (fun y => u (t, y))
    have huPair : ∀ᵐ z ∂μ,
        u (t, z.1) = u' z.1 ∧ u (t, z.2) = u' z.2 := by
      have h := ae_pair_of_ae hu.ae_eq_mk hu.ae_eq_mk
      rw [← space_pair_volume_eq_prod] at h
      exact ae_restrict_of_ae h
    let T : Space d → ℝ := fun y => |u' y| * Hrad y
    let H : Space d → ℝ := fun y => U * Hrad y + T y
    let M : Space d × Space d → ℝ := fun z =>
      (Lambda * 4 ^ q) * (G z.1 * H z.2)
    obtain ⟨hHintY, hHnonneg, hHIntegral⟩ :=
      frozenKernel_exterior_tail_envelope u hu htail hU hRadialInt hRadialIntegral
    let S : ℝ := (tail s 1 (0 : Space d) u t).toReal
    have hSnonneg : 0 ≤ S := ENNReal.toReal_nonneg
    have hHIntegralS : (∫ y, H y ∂μy) = Crad * U + S := by
      simpa only [S] using hHIntegral
    have hFmeas : AEStronglyMeasurable F μ :=
      frozenKernel_exterior_aestronglyMeasurable _ w delta hu
        hw.1.aestronglyMeasurable.aemeasurable hdeltaMeas
    have hwB : MemLp w 2 μx := hw.1.mono_measure Measure.restrict_le_self
    have hGint : Integrable G μx := by
      dsimp [G]
      exact hwB.abs.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    let Ew : ℝ := (fractionalEnergy s Set.univ Set.univ w).toReal
    have hEwNonneg : 0 ≤ Ew := ENNReal.toReal_nonneg
    have hWbound : (∫ x, G x ∂μx) ≤
        Cw * R ^ ((d : ℝ) / 2 + s) * Real.sqrt Ew := by
      simpa only [G, μx, B, Cw, q, shellVol, unitVol, Ew,
        Real.sqrt_eq_rpow] using
        (poincare_zeroExterior_ball_l1 hd hs x₀ hR w hw hzero)
    have hPointwise : ∀ᵐ z ∂μ, F z ≤ M z := by
      filter_upwards [huBoundFst, huPair,
        ae_restrict_mem hPmeas] with z hUb hUEq hzP
      rcases hzP with ⟨hx, hy⟩
      change z.1 ∈ B at hx
      change z.2 ∈ Y at hy
      have hdelta : |delta z| ≤ Lambda * 4 ^ q * Hrad z.2 :=
        frozenKernel_exterior_difference_bound (t₀ := t₀) (t := t) hK hLambda hq.le
          hx₀ hRsmall hx hy
      have hdu : |u (t, z.1) - u (t, z.2)| ≤ U + |u (t, z.2)| := by
        calc
          _ ≤ |u (t, z.1)| + |u (t, z.2)| :=
            by simpa only [sub_zero, zero_sub, abs_neg] using
              abs_sub_le (u (t, z.1)) 0 (u (t, z.2))
          _ ≤ U + |u (t, z.2)| := add_le_add hUb (le_refl _)
      change |u (t, z.1) - u (t, z.2)| * |w z.1| * |delta z| ≤
        (Lambda * 4 ^ q) * (G z.1 * H z.2)
      calc
        _ ≤ (U + |u (t, z.2)|) * |w z.1| * |delta z| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdu (abs_nonneg _)) (abs_nonneg _)
        _ ≤ (U + |u (t, z.2)|) * |w z.1| *
              (Lambda * 4 ^ q * Hrad z.2) := by
          exact mul_le_mul_of_nonneg_left hdelta
            (mul_nonneg (add_nonneg hU (abs_nonneg _)) (abs_nonneg _))
        _ = (Lambda * 4 ^ q) * (G z.1 * H z.2) := by
          rw [hUEq.2]
          dsimp [G, H, T]
          ring
    have hFnonneg (z : Space d × Space d) : 0 ≤ F z := by
      dsimp [F]
      positivity
    let I : ℝ := ∫ z in P, F z ∂(volume : Measure (Space d × Space d))
    have hIntegral : Integrable F μ ∧ I ≤
        (Lambda * 4 ^ q) * ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := by
      change Integrable F μ ∧ (∫ z, F z ∂μ) ≤ _
      rw [hμ]
      rw [hμ] at hFmeas hPointwise
      exact frozenKernel_prod_integrable_bound hGint hHintY hFmeas hFnonneg hPointwise
    obtain ⟨hFint, hIbound⟩ := hIntegral
    have hbase := frozenKernel_exterior_tail_product_bound hCw hCrad hR hLambda hU hSnonneg
      hHnonneg hHIntegralS hWbound hIbound
    have hAhalf : A / 2 = 4 ^ q * Cw * (Crad + 1) := by
      dsimp [A]
      ring
    have hFinal := frozenKernel_exterior_young_budget d hR hepsilon hEwNonneg
      (show I ≤ (A / 2) * (Lambda * (U + S) * R ^ ((d : ℝ) / 2 + s)) * Real.sqrt Ew by
        rw [hAhalf]
        exact hbase)
    refine ⟨?_, ?_⟩
    · simpa only [F, delta, μ, P, B, Y] using hFint
    · simpa only [I, F, delta, P, B, Y, Ew, S] using hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
