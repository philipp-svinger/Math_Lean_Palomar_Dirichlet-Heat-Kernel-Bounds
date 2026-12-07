/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnforcedTruncatedMixedBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.NegativeLevelDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual integrated positive/negative truncation product for an
unforced weak solution, retaining the sharp regional coefficient from the
same cutoff balance that constructs its continuous shifted trace. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem negativeMixed_interval_integral_upper {a b c e : ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    (g : ℝ → ℝ) (hg : Integrable g (volume.restrict (Ioo a b)))
    (B : ℝ) (hB : ∀ᵐ t ∂volume.restrict (Ioo a b), g t ≤ B) :
    (∫ t in c..e, g t) ≤ (e - c) * B := by
  have hsub : Ioo c e ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hgOn : IntegrableOn g (Ioo a b) volume := hg
  let : IsFiniteMeasure (volume.restrict (Ioo c e)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hi := integral_mono_ae (hgOn.mono_set hsub) (integrable_const B)
    (hB.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  have hi' : (∫ t in c..e, g t) ≤ ∫ _ in c..e, B := by
    simpa only [intervalIntegral.integral_of_le hce,
      integral_Ioc_eq_integral_Ioo] using hi
  exact hi'.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])

private theorem negativeMixed_shifted_tail {d : ℕ} {s R M Ctail : ℝ} {I : Set ℝ}
    (x₀ : Space d) (u : SpaceTime d → ℝ) (hM : 0 ≤ M) (hCtail : 0 < Ctail)
    (hTailMinus : ∀ᵐ t ∂volume.restrict I,
      tail s R x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M)
    (hTailCompare : ∀ t,
      tail s R x₀ (fun z => positivePart (M - u z)) t ≤
        tail s R x₀ (fun z => negativePart (u z)) t + ENNReal.ofReal (Ctail * M)) :
    ∀ᵐ t ∂volume.restrict I, tail s R x₀ (fun z => positivePart (M - u z)) t ≤
      ENNReal.ofReal ((1 + Ctail) * M) := by
  filter_upwards [hTailMinus] with t ht
  calc
    _ ≤ tail s R x₀ (fun z => negativePart (u z)) t +
        ENNReal.ofReal (Ctail * M) := hTailCompare t
    _ ≤ ENNReal.ofReal M + ENNReal.ofReal (Ctail * M) :=
      add_le_add ht le_rfl
    _ = ENNReal.ofReal ((1 + Ctail) * M) := by
      rw [← ENNReal.ofReal_add hM (mul_nonneg hCtail.le hM)]
      congr 1
      ring

private theorem negativeMixed_signed_density {d : ℕ} {R M coefficient : ℝ}
    (x₀ : Space d) (u : SpaceTime d → ℝ) :
    let rho := R
    let w := fun z => -u z
    let lower := fun t => ∫ x in Metric.ball x₀ R, positivePart (M - u (t, x))
    let upper := fun t => ∫ x in Metric.ball x₀ R, positivePart (u (t, x) - M)
    let density := fun t => coefficient * (lower t * upper t)
    let mixed := fun t => coefficient *
      (∫ x in Metric.ball x₀ rho, levelPositivePart (-M) (w (t, x))) *
      (∫ y in Metric.ball x₀ rho, negativePart (w (t, y) - (-M)))
    (∀ z, w z - (-M) = M - u z) →
    (∀ z, levelPositivePart (-M) (w z) = positivePart (M - u z)) →
    ∀ t, mixed t = density t := by
  intro rho w lower upper density mixed hShift hPart
  have hOtherPart (z : SpaceTime d) :
      negativePart (w z - (-M)) = positivePart (u z - M) := by
    change max (-(w z - (-M))) 0 = max (u z - M) 0
    rw [hShift]
    congr 1
    ring
  have hfirst (t : ℝ) :
      (∫ x in Metric.ball x₀ rho, levelPositivePart (-M) (w (t, x))) =
        lower t := by
    dsimp only [lower]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => hPart (t, x))
  have hsecond (t : ℝ) :
      (∫ y in Metric.ball x₀ rho, negativePart (w (t, y) - (-M))) =
        upper t := by
    dsimp only [upper]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun y => hOtherPart (t, y))
  intro t
  dsimp only [mixed, density]
  rw [hfirst, hsecond]
  ring

private theorem negativeMixed_initial_potential {d : ℕ} {a M : ℝ} {E N : Set (Space d)}
    (hM : 0 ≤ M) (hVolEFinite : volume E < ∞) (hVolNFinite : volume N < ∞) (hESubset : E ⊆ N)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
    (hTrace : ∀ᵐ x ∂volume.restrict E, (hlevel a : Space d → ℝ) x ≤ M) :
    positivePartPotential (hlevel a) ≤ (M ^ 2 / 2) * (volume : Measure (Space d)).real N := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hVolEFinite.ne
  let p0 : Space d → ℝ := fun x => max ((hlevel a : Space d → ℝ) x) 0
  have hPotentialInitial :
      positivePartPotential (hlevel a) ≤ (M ^ 2 / 2) *
        (volume : Measure (Space d)).real E := by
    have hPBound : ∀ᵐ x ∂volume.restrict E, p0 x ≤ M := by
      filter_upwards [hTrace] with x hx
      exact max_le hx hM
    have hpEq : (fun x => p0 x) =ᵐ[volume.restrict E]
        fun x => positivePartL2 (hlevel a) x := by
      filter_upwards [positivePartL2_ae (hlevel a)] with x hx
      exact hx.symm
    have hPInt : Integrable (fun x => (1 / 2 : ℝ) * (p0 x) ^ 2)
        (volume.restrict E) := by
      have hQInt :=
        (Lp.memLp (positivePartL2 (hlevel a))).integrable_sq.const_mul (1 / 2 : ℝ)
      exact hQInt.congr (hpEq.symm.mono fun x hx =>
        congrArg (fun y : ℝ => (1 / 2 : ℝ) * y ^ 2) hx)
    have hPBoundSq : ∀ᵐ x ∂volume.restrict E,
        (1 / 2 : ℝ) * (p0 x) ^ 2 ≤ (1 / 2 : ℝ) * M ^ 2 := by
      filter_upwards [hPBound] with x hx
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_max_right _ _) hx 2) (by norm_num)
    have hi := integral_mono_ae hPInt (integrable_const ((1 / 2 : ℝ) * M ^ 2))
      hPBoundSq
    have hConst : (∫ x in E, (1 / 2 : ℝ) * M ^ 2) =
        (M ^ 2 / 2) * (volume : Measure (Space d)).real E := by
      rw [setIntegral_const, smul_eq_mul]
      ring
    have hPotentialExact : positivePartPotential (hlevel a) =
        ∫ x in E, (1 / 2 : ℝ) * (p0 x) ^ 2 := by
      rw [positivePartPotential_eq_integral]
    rw [hPotentialExact]
    exact hi.trans_eq hConst
  have hVolELe : (volume : Measure (Space d)).real E ≤
      (volume : Measure (Space d)).real N := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono hVolNFinite.ne (measure_mono hESubset)
  exact hPotentialInitial.trans
      (mul_le_mul_of_nonneg_left hVolELe (by positivity))

private theorem negativeMixed_regional_budget
    {d : ℕ} (hd : 0 < d) {s a b R M Cnear Ctail Lambda initial : ℝ}
    (x₀ : Space d) (hab : a < b) (hR : 0 < R)
    (hCnear : 0 < Cnear) (hCtail : 0 < Ctail) (hLambda0 : 0 ≤ Lambda)
    (mass far mixed : ℝ → ℝ) :
    let rho := R
    let sigma := 3 * R / 2
    let I := Ioo a b
    let N := Metric.ball x₀ sigma
    let A := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
    let B := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
    let parentFactor := ((2 * R) / 2) ^ (-2 * s)
    let nearUnit := Cnear * Lambda * (1 / 2 : ℝ) ^ (-2 * s)
    let farUnit := Lambda * (6 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 + Ctail)
    let C := (3 / 2 : ℝ) ^ d * (1 + nearUnit + farUnit)
    Integrable mass (volume.restrict I) → Integrable far (volume.restrict I) →
    (∀ᵐ t ∂volume.restrict I,
      mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N ∧
      far t ≤ M * (volume : Measure (Space d)).real N *
        (parentFactor * ((1 + Ctail) * M))) →
    initial ≤ (M ^ 2 / 2) * (volume : Measure (Space d)).real N →
    (∫ t in a..b, mixed t) ≤
      A * (∫ t in a..b, mass t) + B * (∫ t in a..b, far t) + initial →
    (∫ t in a..b, mixed t) ≤
      C * M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) *
        (1 + (b - a) * R ^ (-2 * s)) := by
  intro rho sigma I N A B parentFactor nearUnit farUnit C
    hMassInt hFarInt hDensityBounds hPotentialN hDrop
  have hParentHalf : (2 * R) / 2 = R := by ring
  have hRhoSigma : rho < sigma := by dsimp [rho, sigma]; linarith
  have hSigmaPos : 0 < sigma := hR.trans hRhoSigma
  have hA0 : 0 ≤ A :=
    mul_nonneg (mul_nonneg hCnear.le hLambda0)
      (Real.rpow_nonneg (sub_nonneg.mpr hRhoSigma.le) _)
  have hB0 : 0 ≤ B :=
    mul_nonneg hLambda0
      (Real.rpow_nonneg
        (div_nonneg (by positivity : 0 ≤ 2 * sigma)
          (sub_nonneg.mpr hRhoSigma.le)) _)
  have hMassAE : ∀ᵐ t ∂volume.restrict I,
      mass t ≤ M ^ 2 * (volume : Measure (Space d)).real N :=
    hDensityBounds.mono (fun _ h => h.1)
  have hFarAE : ∀ᵐ t ∂volume.restrict I,
      far t ≤ M * (volume : Measure (Space d)).real N *
        (parentFactor * ((1 + Ctail) * M)) :=
    hDensityBounds.mono (fun _ h => h.2)
  have hMassTime := negativeMixed_interval_integral_upper
    (c := a) (e := b) (by exact ⟨le_rfl, hab.le⟩)
    (by exact ⟨hab.le, le_rfl⟩) hab.le mass hMassInt
    (M ^ 2 * (volume : Measure (Space d)).real N) hMassAE
  have hFarTime := negativeMixed_interval_integral_upper
    (c := a) (e := b) (by exact ⟨le_rfl, hab.le⟩)
    (by exact ⟨hab.le, le_rfl⟩) hab.le far hFarInt
    (M * (volume : Measure (Space d)).real N *
      (parentFactor * ((1 + Ctail) * M))) hFarAE
  have hErrorTime :
      A * (∫ t in a..b, mass t) + B * (∫ t in a..b, far t) ≤
        A * ((b - a) * (M ^ 2 * (volume : Measure (Space d)).real N)) +
        B * ((b - a) * (M * (volume : Measure (Space d)).real N *
          (parentFactor * ((1 + Ctail) * M)))) := by
    exact add_le_add
      (mul_le_mul_of_nonneg_left hMassTime hA0)
      (mul_le_mul_of_nonneg_left hFarTime hB0)
  have hGap : sigma - rho = R / 2 := by
    dsimp only [sigma, rho]
    ring
  have hRatio : 2 * sigma / (sigma - rho) = 6 := by
    rw [hGap]
    dsimp only [sigma]
    field_simp [ne_of_gt hR]
    ring
  have hNearGeom : A = nearUnit * R ^ (-2 * s) := by
    dsimp only [A]
    rw [hGap, show R / 2 = (1 / 2 : ℝ) * R by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hR.le]
    dsimp only [nearUnit]
    ring
  have hFarGeom :
      B * (parentFactor * (1 + Ctail)) = farUnit * R ^ (-2 * s) := by
    dsimp only [B, parentFactor]
    rw [hParentHalf, hRatio]
    dsimp only [farUnit]
    ring
  have hnearErrorScalar :
      A * ((b - a) * (M ^ 2 * (volume : Measure (Space d)).real N)) =
        M ^ 2 * (volume : Measure (Space d)).real N *
          ((b - a) * nearUnit * R ^ (-2 * s)) := by
    rw [hNearGeom]
    ring
  have hfarErrorScalar :
      B * ((b - a) * (M * (volume : Measure (Space d)).real N *
        (parentFactor * ((1 + Ctail) * M)))) =
        M ^ 2 * (volume : Measure (Space d)).real N *
          ((b - a) * farUnit * R ^ (-2 * s)) := by
    calc
      _ = M ^ 2 * (volume : Measure (Space d)).real N *
          ((b - a) * (B * (parentFactor * (1 + Ctail)))) := by ring
      _ = M ^ 2 * (volume : Measure (Space d)).real N *
          ((b - a) * farUnit * R ^ (-2 * s)) := by rw [hFarGeom]; ring
  have hRawMixedBound :
      (∫ t in a..b, mixed t) ≤
        M ^ 2 * (volume : Measure (Space d)).real N *
          (1 / 2 + (b - a) * R ^ (-2 * s) * (nearUnit + farUnit)) := by
    calc
      _ ≤ A * (∫ t in a..b, mass t) + B * (∫ t in a..b, far t) +
          initial := hDrop
      _ ≤ A * ((b - a) * (M ^ 2 * (volume : Measure (Space d)).real N)) +
          B * ((b - a) * (M * (volume : Measure (Space d)).real N *
            (parentFactor * ((1 + Ctail) * M)))) +
          (M ^ 2 / 2) * (volume : Measure (Space d)).real N := by
            exact add_le_add hErrorTime hPotentialN
      _ = _ := by
        rw [hnearErrorScalar, hfarErrorScalar]
        ring
  have hVolRPos : 0 < R := hR
  have hVolNScale : (volume : Measure (Space d)).real N =
      sigma ^ d *
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    ball_volume_real_eq_radius_pow hd x₀ hSigmaPos
  have hVolRScale :
      (volume : Measure (Space d)).real (Metric.ball x₀ R) =
        R ^ d * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) :=
    ball_volume_real_eq_radius_pow hd x₀ hVolRPos
  have hSigmaScale : sigma = (3 / 2 : ℝ) * R := by
    dsimp only [sigma]
    ring
  have hVolScale : (volume : Measure (Space d)).real N =
      (3 / 2 : ℝ) ^ d * (volume : Measure (Space d)).real (Metric.ball x₀ R) := by
    calc
      _ = sigma ^ d *
          (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) := hVolNScale
      _ = ((3 / 2 : ℝ) * R) ^ d *
          (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) := by rw [hSigmaScale]
      _ = (3 / 2 : ℝ) ^ d *
          (R ^ d * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1)) := by
            rw [mul_pow]
            ring
      _ = (3 / 2 : ℝ) ^ d *
          (volume : Measure (Space d)).real (Metric.ball x₀ R) := by rw [hVolRScale]
  let X : ℝ := (b - a) * R ^ (-2 * s)
  let S : ℝ := nearUnit + farUnit
  have hX : 0 ≤ X := by
    dsimp [X]
    exact mul_nonneg (sub_nonneg.mpr hab.le) (Real.rpow_nonneg hR.le _)
  have hS : 0 ≤ S := by
    dsimp [S, nearUnit, farUnit]
    positivity
  have hFactor : 1 / 2 + X * S ≤ (1 + S) * (1 + X) := by
    calc
      1 / 2 + X * S ≤ 1 + X * S := by linarith
      _ ≤ 1 + S + X * S + X := by linarith
      _ = (1 + S) * (1 + X) := by ring
  have hVolR0 : 0 ≤ (volume : Measure (Space d)).real (Metric.ball x₀ R) :=
    ENNReal.toReal_nonneg
  have hScaleMixed :
      M ^ 2 * (volume : Measure (Space d)).real N *
          (1 / 2 + (b - a) * R ^ (-2 * s) * (nearUnit + farUnit)) ≤
        C * M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) * (1 + X) := by
    rw [hVolScale]
    calc
      _ = (M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) *
          ((3 / 2 : ℝ) ^ d)) * (1 / 2 + X * S) := by
            dsimp only [X, S]
            ring
      _ ≤ (M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) *
          ((3 / 2 : ℝ) ^ d)) * ((1 + S) * (1 + X)) :=
            mul_le_mul_of_nonneg_left hFactor
              (mul_nonneg (mul_nonneg (sq_nonneg M) hVolR0)
                (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) d))
      _ = C * M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) * (1 + X) := by
            dsimp [C, S, nearUnit, farUnit]
            ring
  have hFinalInterval : (∫ t in a..b, mixed t) ≤
      C * M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) *
        (1 + (b - a) * R ^ (-2 * s)) := by
    exact hRawMixedBound.trans (by simpa only [X, S] using hScaleMixed)
  exact hFinalInterval

private theorem negativeMixed_weighted_drop {d : ℕ} {a b lambda A B : ℝ}
    {E : Set (Space d)} (hab : a < b) (hlambda : 0 < lambda)
    (hlevel : ℝ → Lp ℝ 2 (volume.restrict E)) (energy mass far mixed : ℝ → ℝ)
    (hEnergy0 : ∀ t, 0 ≤ energy t) (hMixedPointNonneg : ∀ t, 0 ≤ mixed t)
    (hweightedBound :
      positivePartPotential (hlevel b) - positivePartPotential (hlevel a) +
        (lambda / 2) * (∫ t in a..b, energy t) + (∫ t in a..b, mixed t) ≤
        A * (∫ t in a..b, mass t) + B * (∫ t in a..b, far t)) :
    (∫ t in a..b, mixed t) ≤
      A * (∫ t in a..b, mass t) + B * (∫ t in a..b, far t) +
        positivePartPotential (hlevel a) := by
  have hEnergyNonneg : 0 ≤ (lambda / 2) * (∫ t in a..b, energy t) := by
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg_of_forall hab.le
      hEnergy0
  have hMixedIntegralNonneg : 0 ≤ ∫ t in a..b, mixed t :=
    intervalIntegral.integral_nonneg_of_forall hab.le hMixedPointNonneg
  have hPotentialBNonneg : 0 ≤ positivePartPotential (hlevel b) := by
    unfold positivePartPotential
    positivity
  linarith only [hweightedBound, hEnergyNonneg, hMixedIntegralNonneg, hPotentialBNonneg]

/-- Actual integrated negative-level mixed mass for an unforced public weak
solution. The constant and the same sharp cutoff precede the solution and
height. The coefficient `lambda / (2R)^(d+2s)` is the one in the PDE balance;
no pointwise value of the original representative at the initial time is used.
This is the mixed-mass estimate only, not the subsequent measure-shrinking step. -/
theorem publicWeak_negative_mixed_mass_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R : ℝ) (x₀ : Space d), 0 < R →
      ∀ (a b : ℝ), a < b →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (2 * R)) u (fun _ => 0) →
        MemLp (fun t => (tail s R x₀ u t).toReal) 2
          (volume.restrict (Ioo a b)) →
        (∀ᵐ z ∂volume.restrict
          (Ioo a b ×ˢ Metric.ball x₀ (2 * R)), 0 ≤ u z) →
        ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s R x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
        Integrable
          (fun t => (lambda / (2 * R) ^ ((d : ℝ) + 2 * s)) *
            ((∫ x in Metric.ball x₀ R, positivePart (M - u (t, x))) *
              (∫ y in Metric.ball x₀ R, positivePart (u (t, y) - M))))
          (volume.restrict (Ioo a b)) ∧
        (lambda / (2 * R) ^ ((d : ℝ) + 2 * s)) *
          (∫ t in Ioo a b,
            (∫ x in Metric.ball x₀ R, positivePart (M - u (t, x))) *
              (∫ y in Metric.ball x₀ R, positivePart (u (t, y) - M)) ∂volume) ≤
          C * M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) *
            (1 + (b - a) * R ^ (-2 * s)) := by
  have hbalanceBase :=
    publicWeak_unforced_interiorCutoff_arbitraryLevel_truncated_mixed_weighted_balance_exists
      hd hs0 hs1
  rcases hbalanceBase with ⟨_, _, Cnear, hCnear, _, hCutoffs⟩
  have htailBase := ordinaryTail_positivePart_sub_le_negativePart_add_constant hd hs0
  rcases htailBase with ⟨Ctail, hCtail, hTailCompare⟩
  let nearUnit : ℝ := Cnear * Lambda * (1 / 2 : ℝ) ^ (-2 * s)
  let farUnit : ℝ := Lambda * (6 : ℝ) ^ ((d : ℝ) + 2 * s) * (1 + Ctail)
  let C : ℝ := (3 / 2 : ℝ) ^ d * (1 + nearUnit + farUnit)
  have hLambda0 : 0 ≤ Lambda := hlambda.le.trans hLambda
  have hC : 0 < C := by
    dsimp [C, nearUnit, farUnit]
    positivity
  refine ⟨C, hC, ?_⟩
  intro R x₀ hR a b hab K hK u hu hTail2 hNonneg M hM hTailMinus
  let rho : ℝ := R
  let sigma : ℝ := 3 * R / 2
  let I : Set ℝ := Ioo a b
  let theta : ℝ := (rho + 3 * sigma) / 4
  let E : Set (Space d) := Metric.ball x₀ theta
  let N : Set (Space d) := Metric.ball x₀ sigma
  have hParentHalf : (2 * R) / 2 = R := by ring
  have hParentPos : 0 < 2 * R := by positivity
  have hRhoPos : 0 < rho := by simpa only [rho] using hR
  have hRhoSigma : rho < sigma := by
    dsimp only [rho, sigma]
    linarith
  have hSigmaParent : sigma ≤ 2 * R := by
    dsimp only [sigma]
    linarith
  have hgeometry := hCutoffs x₀ (2 * R) rho sigma hParentPos
    (by change (2 * R) / 2 ≤ R; rw [hParentHalf]) hRhoSigma hSigmaParent
  rcases hgeometry with
    ⟨eta, _, hEtaRange, _, _, _, _, _, hpaths⟩
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let w : SpaceTime d → ℝ := fun z => -u z
  have hw : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (2 * R)) w (fun _ => 0) := by
    simpa only [neg_zero] using
      publicWeak_neg s K (Ioo a b) (Metric.ball x₀ (2 * R)) u (fun _ => 0) hu
  have hTailNeg (t : ℝ) : tail s R x₀ (fun z => w z) t =
      tail s R x₀ u t := by
    unfold tail
    simp only [w, abs_neg]
  have hTail2Neg : MemLp (fun t => (tail s ((2 * R) / 2) x₀ w t).toReal) 2
      (volume.restrict I) := by
    simpa only [I, hParentHalf, hTailNeg] using hTail2
  have paths := hpaths a b hab lambda Lambda K hK hlambda hLambda w hw hTail2Neg
  rcases paths with ⟨hbase, _, _, hlevels⟩
  rcases hlevels (-M) with ⟨cE, hlevel, P, hTailMem, hTailFinite, _, _, hcont, hshift,
    _, _, _, _, _, _, _, hMassData, hFarData, hMixedNonnegData,
    hMixedData, _, _, _, hweighted⟩
  let v : SpaceTime d → ℝ := fun z => levelPositivePart (-M) (w z)
  let mass : ℝ → ℝ := fun t => ∫ x in N, v (t, x) ^ 2
  let far : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) *
    (((2 * R) / 2) ^ (-2 * s) * (tail s ((2 * R) / 2) x₀ v t).toReal)
  let coefficient : ℝ := lambda / (2 * R) ^ ((d : ℝ) + 2 * s)
  let lower : ℝ → ℝ := fun t =>
    ∫ x in Metric.ball x₀ R, positivePart (M - u (t, x))
  let upper : ℝ → ℝ := fun t =>
    ∫ y in Metric.ball x₀ R, positivePart (u (t, y) - M)
  let density : ℝ → ℝ := fun t => coefficient * (lower t * upper t)
  let mixed : ℝ → ℝ := fun t => coefficient *
    (∫ x in Metric.ball x₀ rho, v (t, x)) *
    (∫ y in Metric.ball x₀ rho, negativePart (w (t, y) - (-M)))
  let A : ℝ := Cnear * Lambda * (sigma - rho) ^ (-2 * s)
  let B : ℝ := Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s)
  let parentFactor : ℝ := ((2 * R) / 2) ^ (-2 * s)
  have hShift (z : SpaceTime d) : w z - (-M) = M - u z := by
    dsimp only [w]
    ring
  have hPart (z : SpaceTime d) :
      levelPositivePart (-M) (w z) = positivePart (M - u z) := by
    change max (w z - (-M)) 0 = max (M - u z) 0
    rw [hShift]
  have hT : 0 ≤ (1 + Ctail) * M :=
    mul_nonneg (add_nonneg zero_le_one hCtail.le) hM
  have hPartTail := negativeMixed_shifted_tail x₀ u hM hCtail hTailMinus
    (hTailCompare R hR x₀ M hM u)
  have hTailHeight : ∀ᵐ t ∂volume.restrict I,
      tail s ((2 * R) / 2) x₀ v t ≤ ENNReal.ofReal ((1 + Ctail) * M) := by
    filter_upwards [hPartTail] with t ht
    simpa only [hParentHalf, v, hPart] using ht
  have hMixedEq : ∀ t, mixed t = density t :=
    negativeMixed_signed_density (R := R) (coefficient := coefficient) x₀ u hShift hPart
  have hMassInt : Integrable mass (volume.restrict I) := by
    simpa only [mass, N, v, I] using hMassData
  have hFarInt : Integrable far (volume.restrict I) := by
    simpa only [far, N, v, I] using hFarData
  have hMixedInt : Integrable mixed (volume.restrict I) := by
    simpa only [mixed, rho, v, w, coefficient, I] using hMixedData
  have hMixedPointNonneg : ∀ t : ℝ, 0 ≤ mixed t := by
    simpa only [mixed, rho, v, w, coefficient] using hMixedNonnegData
  have hdensityInt : Integrable density (volume.restrict I) := by
    exact hMixedInt.congr (Filter.Eventually.of_forall hMixedEq)
  have hParentSubset : N ⊆ Metric.ball x₀ (2 * R) :=
    Metric.ball_subset_ball hSigmaParent
  have hNonnegN : ∀ᵐ z ∂volume.restrict (I ×ˢ N), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) hParentSubset) hNonneg
  have hBound : ∀ᵐ z ∂volume.restrict (I ×ˢ N), v z ≤ M := by
    filter_upwards [hNonnegN] with z hz
    change levelPositivePart (-M) (w z) ≤ M
    rw [hPart]
    change max (M - u z) 0 ≤ M
    exact max_le (sub_le_self M hz) hM
  have hThetaLe : theta ≤ sigma := by
    dsimp only [theta]
    linarith only [hRhoSigma]
  have hESubset : E ⊆ N := Metric.ball_subset_ball hThetaLe
  have hNonnegE : ∀ᵐ z ∂volume.restrict (I ×ˢ E), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) hESubset) hNonnegN
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) := hu.2.2.2.1
  have hwMeas : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := by
    change AEStronglyMeasurable (fun z => -u z) (volume.restrict (I ×ˢ univ))
    exact hum.neg
  have hVolNFinite : (volume : Measure (Space d)) N < ∞ := measure_ball_lt_top
  have hVolEFinite : (volume : Measure (Space d)) E < ∞ := measure_ball_lt_top
  have hshiftActual : ∀ᵐ t ∂volume.restrict I,
      (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
        fun x => eta x * (M - u (t, x)) := by
    filter_upwards [hshift] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun y : ℝ => eta x * y) (hShift (t, x)))
  have hUpperClosed :=
    negative_level_trace_upper hab hM hVolEFinite eta hEtaRange u hlevel hcont hNonnegE hshiftActual
  have hDensityBounds := negative_level_density_bounds x₀ N hVolNFinite
    (by positivity : 0 ≤ (2 * R) / 2) hM hT w hwMeas hBound hTailHeight
  have hPotentialN := negativeMixed_initial_potential hM hVolEFinite hVolNFinite hESubset
    hlevel (hUpperClosed a ⟨le_rfl, hab.le⟩)
  have hweightedData := hweighted a b
    (by exact ⟨le_rfl, hab.le⟩) (by exact ⟨hab.le, le_rfl⟩) hab.le
    (fun _ => (1 : ℝ)) contDiff_const (by intro t ht; norm_num)
  simp only [one_mul, deriv_const, zero_mul,
    intervalIntegral.integral_zero, zero_add] at hweightedData
  have hweightedBound :
      positivePartPotential (hlevel b) - positivePartPotential (hlevel a) +
        (lambda / 2) *
          (∫ t in a..b,
            (fractionalEnergy s univ univ
              (fun x => eta x * levelPositivePart (-M) (w (t, x)))).toReal) +
        (∫ t in a..b, mixed t) ≤
        A * (∫ t in a..b, mass t) + B * (∫ t in a..b, far t) := by
    simpa only [A, B, mass, far, mixed, v, w, coefficient, rho, N]
      using hweightedData.2.2.2.2
  have hDrop := negativeMixed_weighted_drop hab hlambda hlevel
    (fun t => (fractionalEnergy s univ univ
      (fun x => eta x * levelPositivePart (-M) (w (t, x)))).toReal)
    mass far mixed (fun _ => ENNReal.toReal_nonneg) hMixedPointNonneg hweightedBound
  have hFinalInterval := negativeMixed_regional_budget hd (s := s) x₀ hab hR
    hCnear hCtail hLambda0 mass far mixed hMassInt hFarInt hDensityBounds hPotentialN hDrop
  have hIntervalSet : (∫ t in a..b, mixed t) =
      ∫ t in Ioo a b, mixed t ∂volume := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  have hTargetIdentity : coefficient *
      (∫ t in Ioo a b, lower t * upper t ∂volume) =
        ∫ t in a..b, mixed t := by
    calc
      _ = ∫ t in Ioo a b, coefficient * (lower t * upper t) ∂volume := by
        rw [← integral_const_mul]
      _ = ∫ t in Ioo a b, mixed t ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => (hMixedEq t).symm
      _ = _ := hIntervalSet.symm
  refine ⟨?_, ?_⟩
  · simpa only [density, coefficient, lower, upper, I] using hdensityInt
  · calc
      coefficient * (∫ t in Ioo a b, lower t * upper t ∂volume) =
          ∫ t in a..b, mixed t := hTargetIdentity
      _ ≤ C * M ^ 2 * (volume : Measure (Space d)).real (Metric.ball x₀ R) *
          (1 + (b - a) * R ^ (-2 * s)) := hFinalInterval

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
