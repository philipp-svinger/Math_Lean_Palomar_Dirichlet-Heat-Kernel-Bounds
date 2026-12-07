/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelDifference
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelExteriorEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelNearEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare

/-! The actual spatial exterior error in the frozen-kernel comparison. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- The separated spatial frozen-kernel error is integrable and satisfies the
free-ε estimate from the original slice's global essential bound and the
actual zero-exterior `Hˢ` function. This is the spatial `I₄` estimate only. -/
theorem frozenKernel_exteriorError_young_integral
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
            (∀ᵐ x ∂(volume : Measure (Space d)), |u (t, x)| ≤ U) →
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
                  R ^ ((d : ℝ) + 2 * s) * U ^ 2 := by
  let q : ℝ := (d : ℝ) + 2 * s
  let unitVol : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let shellVol : ℝ := (3 : ℝ) ^ d - (2 : ℝ) ^ d
  let Cw : ℝ :=
    (((4 : ℝ) ^ q / (shellVol * unitVol)) * unitVol) ^ (1 / 2 : ℝ)
  let Crad : ℝ := (d : ℝ) * unitVol / (2 * s)
  let A : ℝ := 4 * 4 ^ q * Cw * Crad
  let C : ℝ := A ^ 2 / 4
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have hq : 0 ≤ q := by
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
      u w hu hUbound hw hzero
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
    let H : Space d → ℝ := fun y => ‖y‖ ^ (-q)
    let delta : Space d × Space d → ℝ := fun z =>
      (frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal
    let F : Space d × Space d → ℝ := fun z =>
      |u (t, z.1) - u (t, z.2)| * |w z.1| * |delta z|
    let M : Space d × Space d → ℝ := fun z =>
      (2 * U * Lambda * 4 ^ q) * (G z.1 * H z.2)
    have hBfinite : (volume : Measure (Space d)) B < ∞ := by
      exact (ball_volume_pos_finite x₀ hR).2
    let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hBfinite.ne
    have hYmeas : MeasurableSet Y := isOpen_ball.measurableSet.compl
    have hPmeas : MeasurableSet P := isOpen_ball.measurableSet.prod hYmeas
    have hμ : μ = μx.prod μy := by
      dsimp [μ, P, μx, μy]
      exact space_pair_restrict_eq_prod B Y
    obtain ⟨hRadialInt, hRadialIntegral⟩ :=
      frozenKernel_exterior_radial_integrals hd hs
    have huBoundFst : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
        |u (t, z.1)| ≤ U := by
      rw [space_pair_volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae hUbound
    have huBoundSnd : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
        |u (t, z.2)| ≤ U := by
      rw [space_pair_volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae hUbound
    have huBoundPair : ∀ᵐ z ∂μ,
        |u (t, z.1)| ≤ U ∧ |u (t, z.2)| ≤ U := by
      filter_upwards [ae_restrict_of_ae huBoundFst,
        ae_restrict_of_ae huBoundSnd] with z hz₁ hz₂
      exact ⟨hz₁, hz₂⟩
    have hdeltaMeas : Measurable delta := by
      exact (kernel_toReal_measurable_fixedTime
        (frozenKernel_isElliptic hK t₀ x₀) t).sub
        (kernel_toReal_measurable_fixedTime hK t)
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
      filter_upwards [huBoundPair,
        ae_restrict_mem hPmeas] with z hUb hzP
      rcases hzP with ⟨hx, hy⟩
      change z.1 ∈ B at hx
      change z.2 ∈ Y at hy
      have hdelta : |delta z| ≤ Lambda * 4 ^ q * H z.2 :=
        frozenKernel_exterior_difference_bound (t₀ := t₀) (t := t) hK hLambda hq
          hx₀ hRsmall hx hy
      have hdu : |u (t, z.1) - u (t, z.2)| ≤ 2 * U := by
        calc
          _ ≤ |u (t, z.1)| + |u (t, z.2)| :=
            by simpa only [sub_zero, zero_sub, abs_neg] using
              abs_sub_le (u (t, z.1)) 0 (u (t, z.2))
          _ ≤ U + U := add_le_add hUb.1 hUb.2
          _ = 2 * U := by ring
      change |u (t, z.1) - u (t, z.2)| * |w z.1| * |delta z| ≤
        (2 * U * Lambda * 4 ^ q) * (G z.1 * H z.2)
      calc
        _ ≤ (2 * U) * |w z.1| * |delta z| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdu (abs_nonneg _)) (abs_nonneg _)
        _ ≤ (2 * U) * |w z.1| * (Lambda * 4 ^ q * H z.2) := by
          exact mul_le_mul_of_nonneg_left hdelta
            (mul_nonneg (by positivity) (abs_nonneg _))
        _ = (2 * U * Lambda * 4 ^ q) * (G z.1 * H z.2) := by
          dsimp [G]
          ring
    have hFnonneg (z : Space d × Space d) : 0 ≤ F z := by
      dsimp [F]
      positivity
    let I : ℝ := ∫ z in P, F z ∂(volume : Measure (Space d × Space d))
    have hIntegral : Integrable F μ ∧ I ≤
        (2 * U * Lambda * 4 ^ q) * ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := by
      change Integrable F μ ∧ (∫ z, F z ∂μ) ≤ _
      rw [hμ]
      rw [hμ] at hFmeas hPointwise
      exact frozenKernel_prod_integrable_bound hGint hRadialInt hFmeas hFnonneg hPointwise
    obtain ⟨hFint, hIbound⟩ := hIntegral
    have hproduct : (∫ x, G x ∂μx) * (∫ y, H y ∂μy) ≤
        (Cw * R ^ ((d : ℝ) / 2 + s) * Real.sqrt Ew) * Crad := by
      rw [hRadialIntegral]
      exact mul_le_mul_of_nonneg_right hWbound (le_of_lt hCrad)
    have hbase : I ≤
        (2 * 4 ^ q * Cw * Crad) * (Lambda * U * R ^ ((d : ℝ) / 2 + s)) *
          Real.sqrt Ew := by
      calc
        I ≤ (2 * U * Lambda * 4 ^ q) *
              ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := hIbound
        _ ≤ (2 * U * Lambda * 4 ^ q) *
              ((Cw * R ^ ((d : ℝ) / 2 + s) * Real.sqrt Ew) * Crad) :=
          mul_le_mul_of_nonneg_left hproduct (by positivity)
        _ = (2 * 4 ^ q * Cw * Crad) * (Lambda * U * R ^ ((d : ℝ) / 2 + s)) *
              Real.sqrt Ew := by
          ring
    have hAhalf : A / 2 = 2 * 4 ^ q * Cw * Crad := by
      dsimp [A]
      ring
    have hFinal := frozenKernel_exterior_young_budget d hR hepsilon hEwNonneg
      (show I ≤ (A / 2) * (Lambda * U * R ^ ((d : ℝ) / 2 + s)) * Real.sqrt Ew by
        rw [hAhalf]
        exact hbase)
    refine ⟨?_, ?_⟩
    · simpa only [F, delta, μ, P, B, Y] using hFint
    · simpa only [I, F, delta, P, B, Y, Ew] using hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
