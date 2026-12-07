/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelDifference
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelExteriorEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelNearEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! The actual spatial mean-fluctuation estimate for the separated frozen-kernel error. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

private theorem frozenKernel_mean_radial_integrals
    (hd : 0 < d) {s alpha R : ℝ} (halpha2s : alpha < 2 * s)
    {x₀ : Space d} (hR : 0 < R) :
    let Y := ball (0 : Space d) 1 \ ball x₀ (2 * R)
    let H (y : Space d) := ‖y - x₀‖ ^ (alpha - ((d : ℝ) + 2 * s))
    let unitVol := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
    IntegrableOn H Y volume ∧ (∫ y in Y, H y ∂volume) ≤
      ((d : ℝ) * unitVol * (2 ^ (alpha - 2 * s) / (2 * s - alpha))) *
        R ^ (alpha - 2 * s) := by
  intro Y H unitVol
  let q : ℝ := (d : ℝ) + 2 * s
  let beta : ℝ := alpha - q
  let μy := (volume : Measure (Space d)).restrict Y
  let RadBase := (d : ℝ) * unitVol * (2 ^ (alpha - 2 * s) / (2 * s - alpha))
  have hBeta : beta < -(d : ℝ) := by
    dsimp [beta, q]
    linarith
  have h2R : 0 < 2 * R := by positivity
  have hYsubset : Y ⊆ (ball x₀ (2 * R))ᶜ := by
    intro y hy
    exact hy.2
  have hRad : IntegrableOn H (ball x₀ (2 * R))ᶜ volume := by
    dsimp [H]
    exact integrableOn_norm_rpow_compl_ball hd hBeta x₀ h2R
  have hHint : Integrable H μy := by
    change Integrable H ((volume : Measure (Space d)).restrict Y)
    exact hRad.mono_set hYsubset
  have hOuter : (∫ y in Y, H y ∂volume) ≤
      RadBase * R ^ (alpha - 2 * s) := by
    have hRadFormula :
        (∫ y in (ball x₀ (2 * R))ᶜ, H y ∂volume) =
          (d : ℝ) * unitVol *
            ((2 * R) ^ (alpha - 2 * s) / (2 * s - alpha)) := by
      dsimp [H]
      rw [integral_norm_rpow_compl_ball hd hBeta x₀ h2R]
      have hexp : (d : ℝ) + beta = alpha - 2 * s := by
        dsimp [beta, q]
        ring
      have hden : -(d : ℝ) - beta = 2 * s - alpha := by
        dsimp [beta, q]
        ring
      rw [hexp, hden]
    have hRadScaled :
        (∫ y in (ball x₀ (2 * R))ᶜ, H y ∂volume) =
          RadBase * R ^ (alpha - 2 * s) := by
      rw [hRadFormula, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      dsimp [RadBase]
      ring
    have hYle : (∫ y in Y, H y ∂volume) ≤
        (∫ y in (ball x₀ (2 * R))ᶜ, H y ∂volume) := by
      apply integral_mono_measure (Measure.restrict_mono hYsubset le_rfl)
      · exact Filter.Eventually.of_forall fun y =>
          Real.rpow_nonneg (norm_nonneg _) _
      · exact hRad
    calc
      _ ≤ (∫ y in (ball x₀ (2 * R))ᶜ, H y ∂volume) := hYle
      _ = RadBase * R ^ (alpha - 2 * s) := hRadScaled
  exact ⟨hHint, hOuter⟩

private theorem frozenKernel_mean_young_budget
    {s alpha R epsilon Csep RadBase Cmean Czero Eu Ew Lambda I g h Uvar Wvar : ℝ}
    (hR : 0 < R) (hepsilon : 0 < epsilon) (hCsep : 0 < Csep) (hRadBase : 0 < RadBase)
    (hCmean : 0 ≤ Cmean) (hCzero : 0 ≤ Czero) (hLambda : 0 ≤ Lambda)
    (hEuNonneg : 0 ≤ Eu) (hEwNonneg : 0 ≤ Ew) (hGnonneg : 0 ≤ g)
    (hOuter : h ≤ RadBase * R ^ (alpha - 2 * s))
    (hCauchy : g ≤ Real.sqrt Uvar * Real.sqrt Wvar)
    (hUvariance : Uvar ≤ Cmean * R ^ (2 * s) * Eu)
    (hWvariance : Wvar ≤ Czero * R ^ (2 * s) * Ew)
    (hIntegralBound : I ≤ (Csep * Lambda) * (g * h)) :
    let Crad := Csep * RadBase
    let D := Crad * Real.sqrt Cmean * Real.sqrt Czero
    2 * I ≤ epsilon * Ew + (D ^ 2 * Lambda ^ 2 / epsilon) * R ^ (2 * alpha) * Eu := by
  intro Crad D
  have hRootRadius : Real.sqrt (R ^ (2 * s)) = R ^ s := by
    calc
      Real.sqrt (R ^ (2 * s)) = (R ^ (2 * s)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
      _ = R ^ ((2 * s) * (1 / 2 : ℝ)) := by
        rw [← Real.rpow_mul hR.le]
      _ = R ^ s := by congr 1; ring
  have hRootProduct :
      Real.sqrt ((Cmean * R ^ (2 * s)) * Eu) *
          Real.sqrt ((Czero * R ^ (2 * s)) * Ew) =
        (Real.sqrt Cmean * Real.sqrt Czero) * R ^ (2 * s) *
          (Real.sqrt Eu * Real.sqrt Ew) := by
    have hRpow : R ^ s * R ^ s = R ^ (2 * s) := by
      calc
        R ^ s * R ^ s = R ^ (s + s) := by rw [Real.rpow_add hR]
        _ = R ^ (2 * s) := by congr 1; ring
    rw [Real.sqrt_mul (by positivity : 0 ≤ Cmean * R ^ (2 * s)) Eu,
      Real.sqrt_mul (by positivity : 0 ≤ Czero * R ^ (2 * s)) Ew,
      Real.sqrt_mul hCmean (R ^ (2 * s)),
      Real.sqrt_mul hCzero (R ^ (2 * s)), hRootRadius]
    calc
      _ = (Real.sqrt Cmean * Real.sqrt Czero) * (R ^ s * R ^ s) *
          (Real.sqrt Eu * Real.sqrt Ew) := by ring
      _ = _ := by rw [hRpow]
  have hRootVariance :
      Real.sqrt Uvar *
          Real.sqrt Wvar ≤
        Real.sqrt ((Cmean * R ^ (2 * s)) * Eu) *
          Real.sqrt ((Czero * R ^ (2 * s)) * Ew) := by
    exact mul_le_mul (Real.sqrt_le_sqrt hUvariance)
      (Real.sqrt_le_sqrt hWvariance) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hRadiusCancel : R ^ (alpha - 2 * s) * R ^ (2 * s) = R ^ alpha := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hRadialBound : I ≤
      Crad * Lambda * R ^ (alpha - 2 * s) * g := by
    calc
      _ ≤ Csep * Lambda * g * h := by simpa only [mul_assoc] using hIntegralBound
      _ ≤ Csep * Lambda * g *
          (RadBase * R ^ (alpha - 2 * s)) := by
        exact mul_le_mul_of_nonneg_left hOuter
          (mul_nonneg (mul_nonneg hCsep.le hLambda) hGnonneg)
      _ = Crad * Lambda * R ^ (alpha - 2 * s) *
          g := by
        dsimp [Crad]
        ring
  have hCoefficientNonneg : 0 ≤ Crad * Lambda * R ^ (alpha - 2 * s) := by
    positivity
  have hRootBound : I ≤
      Crad * Lambda * R ^ (alpha - 2 * s) *
        (Real.sqrt Uvar *
          Real.sqrt Wvar) := by
    calc
      _ ≤ Crad * Lambda * R ^ (alpha - 2 * s) * g :=
        hRadialBound
      _ ≤ _ := mul_le_mul_of_nonneg_left hCauchy hCoefficientNonneg
  have hMeanError : I ≤
      (D * Lambda) * (R ^ alpha * Real.sqrt Eu) * Real.sqrt Ew := by
    calc
      _ ≤ Crad * Lambda * R ^ (alpha - 2 * s) *
          (Real.sqrt Uvar *
            Real.sqrt Wvar) := hRootBound
      _ ≤ Crad * Lambda * R ^ (alpha - 2 * s) *
          (Real.sqrt ((Cmean * R ^ (2 * s)) * Eu) *
            Real.sqrt ((Czero * R ^ (2 * s)) * Ew)) :=
        mul_le_mul_of_nonneg_left hRootVariance hCoefficientNonneg
      _ = _ := by
        rw [hRootProduct]
        calc
          _ = (Crad * Real.sqrt Cmean * Real.sqrt Czero * Lambda) *
              (R ^ (alpha - 2 * s) * R ^ (2 * s)) *
                (Real.sqrt Eu * Real.sqrt Ew) := by ring
          _ = (D * Lambda) * (R ^ alpha * Real.sqrt Eu) * Real.sqrt Ew := by
            rw [hRadiusCancel]
            dsimp [D]
            ring
  have hYoung := nearYoung_product_le (epsilon / 2)
    (D * Lambda) (R ^ alpha * Real.sqrt Eu) (Real.sqrt Ew)
    (by linarith)
  have hRadiusSq : (R ^ alpha) ^ 2 = R ^ (2 * alpha) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    congr 1
    ring
  calc
    _ ≤ 2 * ((D * Lambda) * (R ^ alpha * Real.sqrt Eu) * Real.sqrt Ew) :=
      mul_le_mul_of_nonneg_left hMeanError (by norm_num)
    _ ≤ 2 * ((epsilon / 2) * (Real.sqrt Ew) ^ 2 +
        ((D * Lambda) ^ 2 * (R ^ alpha * Real.sqrt Eu) ^ 2) /
          (4 * (epsilon / 2))) :=
      mul_le_mul_of_nonneg_left hYoung (by norm_num)
    _ = epsilon * Ew + (D ^ 2 * Lambda ^ 2 / epsilon) *
        R ^ (2 * alpha) * Eu := by
      simp only [mul_pow, Real.sq_sqrt hEwNonneg, Real.sq_sqrt hEuNonneg,
        hRadiusSq]
      field_simp [ne_of_gt hepsilon]
      ring

private theorem frozenKernel_mean_variance_bounds
    (hd : 0 < d) {s R : ℝ} (hs : 0 < s) {x₀ : Space d} (hR : 0 < R)
    (u w : Space d → ℝ)
    (hu : MemLocalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) u)
    (hw : MemHs s w) (hzero : w =ᵐ[volume.restrict (ball x₀ R)ᶜ] 0) :
    let B := ball x₀ R
    let m := ⨍ y in B, u y ∂volume
    let q : ℝ := (d : ℝ) + 2 * s
    let unitVol := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
    let Cmean := (2 : ℝ) ^ q / unitVol
    let Czero := (4 : ℝ) ^ q / (((3 : ℝ) ^ d - (2 : ℝ) ^ d) * unitVol)
    let Eu := (fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) u).toReal
    let Ew := (fractionalEnergy s univ univ w).toReal
    0 ≤ Cmean → B ⊆ ball x₀ (2 * R) → MemLocalEnergy s B B u →
    (∫ x in B, (u x - m) ^ 2 ∂volume) ≤ Cmean * R ^ (2 * s) * Eu ∧
      (∫ x in B, (w x) ^ 2 ∂volume) ≤ Czero * R ^ (2 * s) * Ew := by
  intro B m q unitVol Cmean Czero Eu Ew hCmean hBsubset huB
  have hPoincare :
      (∫ x in B, (u x - m) ^ 2 ∂volume) ≤
        Cmean * R ^ (2 * s) *
          (fractionalEnergy s B B u).toReal := by
    simpa only [B, m, Cmean, q, unitVol] using
      (poincare_mean_ball hd hs x₀ hR u huB)
  have hEnergyMono : fractionalEnergy s B B u ≤
      fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) u :=
    fractionalEnergy_mono s u hBsubset hBsubset
  have hEnergyToReal :
      (fractionalEnergy s B B u).toReal ≤ Eu := by
    exact ENNReal.toReal_mono hu.2.2.ne hEnergyMono
  have hUvariance :
      (∫ x in B, (u x - m) ^ 2 ∂volume) ≤ Cmean * R ^ (2 * s) * Eu := by
    calc
      _ ≤ Cmean * R ^ (2 * s) * (fractionalEnergy s B B u).toReal := hPoincare
      _ ≤ Cmean * R ^ (2 * s) * Eu :=
        mul_le_mul_of_nonneg_left hEnergyToReal
          (mul_nonneg hCmean (Real.rpow_nonneg hR.le _))
  have hwSq : Integrable (fun x : Space d => (w x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using hw.1.integrable_sq
  have hIwMono : (∫ x in B, (w x) ^ 2 ∂volume) ≤
      ∫ x : Space d, (w x) ^ 2 := by
    exact integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun x => sq_nonneg (w x)) hwSq
  have hZeroPoincare :
      (∫ x : Space d, (w x) ^ 2) ≤ Czero * R ^ (2 * s) * Ew := by
    simpa only [Czero, q, unitVol, Ew] using
      (poincare_zeroExterior_ball hd hs x₀ hR w hw hzero)
  have hWvariance :
      (∫ x in B, (w x) ^ 2 ∂volume) ≤ Czero * R ^ (2 * s) * Ew :=
    hIwMono.trans hZeroPoincare
  exact ⟨hUvariance, hWvariance⟩

private theorem frozenKernel_mean_constant_pos (hd : 0 < d) {s alpha : ℝ}
    (halpha2s : alpha < 2 * s) :
    let q : ℝ := (d : ℝ) + 2 * s
    let unitVol := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
    let Cmean := (2 : ℝ) ^ q / unitVol
    let Czero := (4 : ℝ) ^ q / (((3 : ℝ) ^ d - (2 : ℝ) ^ d) * unitVol)
    let Csep := 4 * 4 ^ alpha * 2 ^ q
    let RadBase := (d : ℝ) * unitVol * (2 ^ (alpha - 2 * s) / (2 * s - alpha))
    let Crad := Csep * RadBase
    let D := Crad * Real.sqrt Cmean * Real.sqrt Czero
    0 < Cmean ∧ 0 < Czero ∧ 0 < Csep ∧ 0 < RadBase ∧ 0 < D := by
  intro q unitVol Cmean Czero Csep RadBase Crad D
  have hunitVol : 0 < unitVol := by
    dsimp [unitVol]
    exact unit_ball_volume_real_pos hd
  have h2q : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have h4q : 0 < (4 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) q
  have hCmean : 0 < Cmean := by
    dsimp [Cmean]
    exact div_pos h2q hunitVol
  have hpow32 : (2 : ℝ) ^ d < (3 : ℝ) ^ d := by
    gcongr
    norm_num
  have hdenzero : 0 < (3 : ℝ) ^ d - (2 : ℝ) ^ d := sub_pos.mpr hpow32
  have hCzero : 0 < Czero := by
    dsimp [Czero]
    exact div_pos h4q (mul_pos hdenzero hunitVol)
  have hgap : 0 < 2 * s - alpha := by linarith
  have hRadBase : 0 < RadBase := by
    dsimp [RadBase]
    apply mul_pos
    · exact mul_pos (Nat.cast_pos.mpr hd) hunitVol
    · exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hgap
  have hCsep : 0 < Csep := by
    dsimp [Csep]
    positivity
  have hCrad : 0 < Crad := by
    dsimp [Crad]
    exact mul_pos hCsep hRadBase
  have hD : 0 < D := by
    dsimp [D]
    exact mul_pos
      (mul_pos hCrad (Real.sqrt_pos.2 hCmean))
      (Real.sqrt_pos.2 hCzero)
  exact ⟨hCmean, hCzero, hCsep, hRadBase, hD⟩

/-- The separated spatial mean-fluctuation term, with the literal mean of the original
function. The constant is chosen before the kernel, freezing geometry, radius, and data. -/
theorem frozenKernel_meanError_young_integral
    (hd : 0 < d) {s alpha : ℝ}
    (hs : 0 < s) (_hsone : s < 1)
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s) :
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
          ∀ (u w : Space d → ℝ),
            MemLocalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R)) u →
            MemHs s w →
            w =ᵐ[(volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
              (fun _ => 0) →
            Integrable
              (fun z : Space d × Space d =>
                |u z.1 - (⨍ y in ball x₀ R, u y ∂volume)| *
                  |w z.1| *
                  |(frozenKernel K t₀ x₀ t z.1 z.2).toReal -
                    (K t z.1 z.2).toReal|)
              ((volume : Measure (Space d × Space d)).restrict
                (ball x₀ R ×ˢ (ball (0 : Space d) 1 \ ball x₀ (2 * R)))) ∧
            2 * (∫ z in ball x₀ R ×ˢ
                (ball (0 : Space d) 1 \ ball x₀ (2 * R)),
              |u z.1 - (⨍ y in ball x₀ R, u y ∂volume)| *
                |w z.1| *
                |(frozenKernel K t₀ x₀ t z.1 z.2).toReal -
                  (K t z.1 z.2).toReal|) ≤
              epsilon * (fractionalEnergy s Set.univ Set.univ w).toReal +
                (C * Lambda ^ 2 / epsilon) * R ^ (2 * alpha) *
                  (fractionalEnergy s (ball x₀ (2 * R))
                    (ball x₀ (2 * R)) u).toReal := by
  let q : ℝ := (d : ℝ) + 2 * s
  let unitVol : ℝ := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  let Cmean : ℝ := (2 : ℝ) ^ q / unitVol
  let Czero : ℝ := (4 : ℝ) ^ q /
    (((3 : ℝ) ^ d - (2 : ℝ) ^ d) * unitVol)
  let Csep : ℝ := 4 * 4 ^ alpha * 2 ^ q
  let RadBase : ℝ :=
    (d : ℝ) * unitVol * (2 ^ (alpha - 2 * s) / (2 * s - alpha))
  let Crad : ℝ := Csep * RadBase
  let D : ℝ := Crad * Real.sqrt Cmean * Real.sqrt Czero
  obtain ⟨hCmean, hCzero, hCsep, hRadBase, hD⟩ :=
    frozenKernel_mean_constant_pos hd halpha2s
  refine ⟨D ^ 2, sq_pos_of_pos hD, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK hHolder
    t₀ t x₀ R epsilon ht₀ hx₀ hR hRsmall ht hepsilon u w hu hw hzero
  have hLambda : 0 ≤ Lambda := le_of_lt (lt_of_lt_of_le hlambda hlambdaLambda)
  let B : Set (Space d) := ball x₀ R
  let Y : Set (Space d) := ball (0 : Space d) 1 \ ball x₀ (2 * R)
  let P : Set (Space d × Space d) := B ×ˢ Y
  let μx : Measure (Space d) := (volume : Measure (Space d)).restrict B
  let μy : Measure (Space d) := (volume : Measure (Space d)).restrict Y
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict P
  let m : ℝ := ⨍ y in B, u y ∂volume
  let Eu : ℝ := (fractionalEnergy s (ball x₀ (2 * R))
    (ball x₀ (2 * R)) u).toReal
  let Ew : ℝ := (fractionalEnergy s Set.univ Set.univ w).toReal
  let beta : ℝ := alpha - q
  let G : Space d → ℝ := fun x => |u x - m| * |w x|
  let H : Space d → ℝ := fun y => ‖y - x₀‖ ^ beta
  let delta : Space d × Space d → ℝ := fun z =>
    (frozenKernel K t₀ x₀ t z.1 z.2).toReal - (K t z.1 z.2).toReal
  let F : Space d × Space d → ℝ := fun z =>
    |u z.1 - m| * |w z.1| * |delta z|
  let M : Space d × Space d → ℝ := fun z => Csep * Lambda * (G z.1 * H z.2)
  have hEuNonneg : 0 ≤ Eu := ENNReal.toReal_nonneg
  have hEwNonneg : 0 ≤ Ew := ENNReal.toReal_nonneg
  have hBsubset : B ⊆ ball x₀ (2 * R) := by
    intro x hx
    rw [mem_ball] at hx ⊢
    exact lt_of_lt_of_le hx (by nlinarith [hR])
  have huB : MemLocalEnergy s B B u := by
    refine ⟨hu.1.mono_measure (Measure.restrict_mono hBsubset le_rfl),
      hu.2.1.mono_measure (Measure.restrict_mono hBsubset le_rfl), ?_⟩
    exact lt_of_le_of_lt (fractionalEnergy_mono s u hBsubset hBsubset) hu.2.2
  have hYmeas : MeasurableSet Y := by
    dsimp [Y]
    exact Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
  have hPmeas : MeasurableSet P := by
    exact Metric.isOpen_ball.measurableSet.prod hYmeas
  have hμ : μ = μx.prod μy := by
    simp only [μ, P, μx, μy]
    exact space_pair_restrict_eq_prod B Y
  obtain ⟨hHint, hOuter⟩ := frozenKernel_mean_radial_integrals hd halpha2s (x₀ := x₀) hR
  obtain ⟨hUvariance, hWvariance⟩ :=
    frozenKernel_mean_variance_bounds hd hs hR u w hu hw hzero hCmean.le hBsubset huB
  have huBmeas : AEMeasurable u μx :=
    hu.1.mono_measure (Measure.restrict_mono hBsubset le_rfl)
  have hwBmeas : AEMeasurable w μx :=
    hw.1.aemeasurable.mono_measure Measure.restrict_le_self
  have hBfinite : (volume : Measure (Space d)) B < ∞ := by
    dsimp [B]
    exact (ball_volume_pos_finite x₀ hR).2
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hBfinite.ne
  have huLocal : MemLp u 2 μx := huB.2.1
  have huLp : MemLp (fun x : Space d => |u x - m|) 2 μx :=
    (huLocal.sub (memLp_const (μ := μx) m)).abs
  have hwLocal : MemLp w 2 μx := hw.1.mono_measure Measure.restrict_le_self
  have hwLp : MemLp (fun x : Space d => |w x|) 2 μx := hwLocal.abs
  have hGint : Integrable G μx := by
    change Integrable ((fun x : Space d => |u x - m|) *
      (fun x : Space d => |w x|)) μx
    exact huLp.integrable_mul hwLp
  have hGnonneg : 0 ≤ ∫ x, G x ∂μx :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hdeltaMeas : Measurable delta := by
    exact (kernel_toReal_measurable_fixedTime
      (frozenKernel_isElliptic hK t₀ x₀) t).sub
        (kernel_toReal_measurable_fixedTime hK t)
  have hFmeas : AEStronglyMeasurable F μ := by
    rw [hμ]
    have huPair := huBmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := μy))
    have hwPair := hwBmeas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν := μy))
    have huAbs := continuous_abs.measurable.comp_aemeasurable (huPair.sub
      (aemeasurable_const (b := m)))
    have hwAbs := continuous_abs.measurable.comp_aemeasurable hwPair
    have hdeltaAbs := continuous_abs.measurable.comp hdeltaMeas
    exact ((huAbs.mul hwAbs).mul hdeltaAbs.aemeasurable).aestronglyMeasurable
  have hPointwise : ∀ z ∈ P, F z ≤ M z := by
    intro z hz
    rcases hz with ⟨hx, hy⟩
    change z.1 ∈ ball x₀ R at hx
    change z.2 ∈ ball (0 : Space d) 1 \ ball x₀ (2 * R) at hy
    have hKernel := frozenKernel_difference_le_on_separatedPair
      hs halpha hLambda hK hHolder t₀ t x₀ z.1 z.2 R hR hRsmall
      ht₀ hx₀ ht hx hy.2
    change |u z.1 - m| * |w z.1| * |delta z| ≤ M z
    calc
      _ ≤ (|u z.1 - m| * |w z.1|) *
          (Csep * Lambda * ‖z.2 - x₀‖ ^ beta) :=
        mul_le_mul_of_nonneg_left hKernel
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = M z := by
        dsimp [M, G, H]
        ring
  have hIntegral : Integrable F μ ∧ (∫ z, F z ∂μ) ≤
      (Csep * Lambda) * ((∫ x, G x ∂μx) * (∫ y, H y ∂μy)) := by
    have hFnonneg (z : Space d × Space d) : 0 ≤ F z := by
      dsimp [F]
      positivity
    have hPointwiseAE : ∀ᵐ z ∂μ, F z ≤ M z := by
      filter_upwards [ae_restrict_mem hPmeas] with z hz
      exact hPointwise z hz
    rw [hμ] at hFmeas hPointwiseAE ⊢
    exact frozenKernel_prod_integrable_bound hGint hHint hFmeas hFnonneg hPointwiseAE
  obtain ⟨hFint, hIntegralBound⟩ := hIntegral
  have hCauchy : (∫ x, G x ∂μx) ≤ Real.sqrt
      (∫ x in B, (u x - m) ^ 2 ∂volume) * Real.sqrt
      (∫ x in B, (w x) ^ 2 ∂volume) := by
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg
      (μ := μx) (f := fun x : Space d => |u x - m|)
      (g := fun x : Space d => |w x|)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun x => abs_nonneg (u x - m))
      (Filter.Eventually.of_forall fun x => abs_nonneg (w x))
      (by simpa using huLp) (by simpa using hwLp)
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    simpa only [G, μx, B, Real.rpow_two, sq_abs] using h
  have hFinal := frozenKernel_mean_young_budget hR hepsilon hCsep hRadBase hCmean.le
    hCzero.le hLambda hEuNonneg hEwNonneg hGnonneg hOuter hCauchy hUvariance hWvariance
    hIntegralBound
  refine ⟨?_, ?_⟩
  · simpa only [F, delta, μ, P, B, Y, m] using hFint
  · simpa only [F, delta, P, B, Y, m, Eu, Ew, D] using hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
