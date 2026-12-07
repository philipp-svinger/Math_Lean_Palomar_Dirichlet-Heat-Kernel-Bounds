/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.NestedBallCutoffCoerciveBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliSupport

/-! Finite original mixed-source weighted estimates for arbitrary nested balls.
The cutoff is fixed before time, domain, kernel and data. The explicit gap
coefficient in the tail term is retained, rather than replaced by a coarser
single power. No trace-zero condition is imposed on the original solution. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

private theorem eLpNorm_two_toReal_sq_eq_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg (fun x => sq_nonneg ‖g x‖)

private theorem cutoffTrace_sq_le_localMass
    {I : Set ℝ} {E B : Set (Space d)}
    (hEB : E ⊆ B) (ξ : Space d → ℝ) (hξ : ∀ x, ‖ξ x‖ ≤ 1)
    (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (hsections : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ξ x * u (t, x)))
    (hlocal : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => u (t, x)) 2 (volume.restrict B)) :
    ∀ᵐ t ∂volume.restrict I,
      ‖h t‖ ^ 2 ≤ ∫ x in B, (u (t, x)) ^ 2 := by
  filter_upwards [hsections, hlocal] with t hsection hlocalT
  have hLpCut := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) hsection
  have hcutLe : eLpNorm (fun x => (h t : Space d → ℝ) x) 2
        (volume.restrict E) ≤
      eLpNorm (fun x => u (t, x)) 2 (volume.restrict B) := by
    calc
      eLpNorm (fun x => (h t : Space d → ℝ) x) 2
          (volume.restrict E) =
        eLpNorm (fun x => ξ x * u (t, x)) 2 (volume.restrict E) := hLpCut
      _ ≤ eLpNorm (fun x => u (t, x)) 2 (volume.restrict E) := by
        apply eLpNorm_mono_ae ((Lp.aestronglyMeasurable (h t)).congr hsection)
        filter_upwards [] with x
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hξ x)
      _ ≤ eLpNorm (fun x => u (t, x)) 2 (volume.restrict B) :=
        eLpNorm_mono_measure _
          (Measure.restrict_mono_set volume hEB)
  have hnorm : ‖h t‖ =
      (eLpNorm (fun x => (h t : Space d → ℝ) x) 2
        (volume.restrict E)).toReal := by
    exact Lp.norm_def (h t)
  have hrealNorm := ENNReal.toReal_mono
    (MemLp.eLpNorm_lt_top hlocalT).ne hcutLe
  have hsq : ‖h t‖ ^ 2 ≤
      (eLpNorm (fun x => u (t, x)) 2 (volume.restrict B)).toReal ^ 2 := by
    rw [hnorm]
    exact (sq_le_sq₀ (by positivity) (by positivity)).2 hrealNorm
  have hmass := eLpNorm_two_toReal_sq_eq_integral_sq
    (fun x => u (t, x)) hlocalT
  simpa only [hmass] using hsq

private theorem nestedWeighted_caccioppoli_absorb
    {lambda ε X Y D : ℝ} (hlambda : 0 < lambda)
    (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y) (_hD0 : 0 ≤ D)
    (hεX : ε ≤ 1 / 16) (hεY : ε ≤ lambda / 16)
    (hX : X ≤ D + ε * (2 * X + Y))
    (hY : (lambda / 2) * Y ≤ D + ε * (2 * X + Y)) :
    2 * X + Y ≤ (8 + 8 / lambda) * D := by
  have hsum0 := add_le_add hX hY
  have hsmallX : 4 * ε * X ≤ X / 4 := by
    have hm := mul_le_mul_of_nonneg_right hεX hX0
    nlinarith only [hm]
  have hsmallY : 2 * ε * Y ≤ (lambda / 8) * Y :=
    mul_le_mul_of_nonneg_right (by linarith only [hεY]) hY0
  have hlambdaY0 : 0 ≤ lambda * Y := mul_nonneg hlambda.le hY0
  have hsum : X + (lambda / 2) * Y ≤ 4 * D := by
    nlinarith only [hsum0, hsmallX, hsmallY, hlambdaY0, hX0]
  have hYbound : Y ≤ (8 / lambda) * D := by
    have hlambdaY : lambda * Y ≤ 8 * D := by
      nlinarith only [hsum, hX0]
    have hdiv : Y ≤ (8 * D) / lambda :=
      (le_div_iff₀ hlambda).2 (by simpa only [mul_comm] using hlambdaY)
    calc
      Y ≤ (8 * D) / lambda := hdiv
      _ = (8 / lambda) * D := by ring
  have hXbound : X ≤ 4 * D := by
    have hterm : 0 ≤ (lambda / 2) * Y :=
      mul_nonneg (by positivity) hY0
    linarith only [hsum, hterm]
  nlinarith only [hXbound, hYbound]

private theorem nestedWeighted_squared_deriv_bound
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ)
    (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1)
    (L : ℝ) (hL : 0 ≤ L) (hderiv : ∀ t, |deriv χ t| ≤ L) :
    ∀ t, |deriv (fun t => χ t ^ 2) t| ≤ 2 * L := by
  intro t
  have hd := (hχ.differentiable (by norm_num) t).hasDerivAt.pow 2
  have hfun : (χ ^ 2 : ℝ → ℝ) = (fun r => χ r ^ 2) := rfl
  rw [hfun] at hd
  have hd' : deriv (fun t => χ t ^ 2) t = 2 * χ t * deriv χ t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hd.deriv
  rw [hd', abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (hχ0 t))]
  calc
    (2 * χ t) * |deriv χ t| ≤ (2 * χ t) * L :=
      mul_le_mul_of_nonneg_left (hderiv t)
        (mul_nonneg (by norm_num) (hχ0 t))
    _ ≤ 2 * L := mul_le_mul_of_nonneg_right (by linarith only [hχ1 t]) hL

/-- Spatial Young inequality for the literal far-interaction coefficient.
This is applied to actual regional L² sections; no tail finiteness is inferred
from its real value here. -/
private theorem nestedWeighted_far_young
    (x₀ : Space d) (sigma A B T : ℝ) (hA : 0 < A)
    (g : Space d → ℝ)
    (hg : MemLp g 2 (volume.restrict (Metric.ball x₀ sigma))) :
    B * (∫ x in Metric.ball x₀ sigma, |g x|) * T ≤
      A * (∫ x in Metric.ball x₀ sigma, (g x) ^ 2) +
        (B ^ 2 / (4 * A)) *
          (volume : Measure (Space d)).real (Metric.ball x₀ sigma) * T ^ 2 := by
  let N := Metric.ball x₀ sigma
  let μ : Measure (Space d) := volume.restrict N
  let : IsFiniteMeasure μ := (isFiniteMeasure_restrict).2
    (Metric.isBounded_ball.measure_lt_top.ne)
  have hg1 : Integrable g μ :=
    memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num))
  have hg2 : Integrable (fun x => (g x) ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  have hpoint (x : Space d) :
      B * |g x| * T ≤ A * (g x) ^ 2 + (B ^ 2 / (4 * A)) * T ^ 2 := by
    have hdif : 0 ≤ (2 * A * |g x| - B * T) ^ 2 / (4 * A) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have heq : (2 * A * |g x| - B * T) ^ 2 / (4 * A) =
        A * (g x) ^ 2 + (B ^ 2 / (4 * A)) * T ^ 2 - B * |g x| * T := by
      rw [← sq_abs (g x)]
      field_simp [hA.ne']
      ring
    rw [heq] at hdif
    linarith only [hdif]
  have hl : Integrable (fun x => B * |g x| * T) μ :=
    (hg1.norm.const_mul B).mul_const T
  have hr : Integrable (fun x => A * (g x) ^ 2 +
      (B ^ 2 / (4 * A)) * T ^ 2) μ :=
    (hg2.const_mul A).add (integrable_const _)
  have hmono := integral_mono_ae hl hr (Eventually.of_forall hpoint)
  simpa only [integral_add (hg2.const_mul A) (integrable_const _),
    integral_const_mul, integral_mul_const, integral_const,
    measureReal_restrict_apply_univ, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc, μ, N] using hmono

-- Transport equality of path vectors through a named evaluation map. The
-- generic congruence is checked without expanding any energy-space inclusion,
-- and the consumer supplies its actual canonical domain-L² inclusion.
private theorem nestedWeighted_trace_of_path_eq
    {α P V H : Type*} [MeasurableSpace α] {μ : Measure α}
    (eval : P → α → V) (F : V → H) {p p' : P} (hpp : p = p')
    {h : α → H} (htrace : h =ᵐ[μ] (fun t => F (eval p' t))) :
    (fun t => F (eval p t)) =ᵐ[μ] h := by
  have heq (t : α) : F (eval p t) = F (eval p' t) :=
    congrArg (fun q : P => F (eval q t)) hpp
  have hevent : (fun t => F (eval p t)) =ᵐ[μ]
      (fun t => F (eval p' t)) := Eventually.of_forall heq
  exact hevent.trans htrace.symm

private theorem nestedWeighted_replace_far {a b c d e : ℝ}
    (h : a - b - c ≤ d) (he : c = e) : a - b - e ≤ d := by
  rw [← he]
  exact h

private theorem nestedWeighted_endpoint_interval
    {a e be ba source : ℝ} (hae : a ≤ e) (F G : ℝ → ℝ)
    (h : be - ba + (∫ t in a..e, F t) = (∫ t in a..e, G t) + source)
    (hzero : ba = 0) :
    be + (∫ t in Ioo a e, F t) = (∫ t in Ioo a e, G t) + source := by
  simp only [hzero, sub_zero, intervalIntegral.integral_of_le hae,
    integral_Ioc_eq_integral_Ioo] at h
  exact h

private theorem nestedWeighted_replace_boundary {a b f g source : ℝ}
    (h : a + f = g + source) (he : a = b) : b + f = g + source := by
  rw [← he]
  exact h

private theorem nestedWeighted_parent_error {s lambda Lambda Cnear R rho sigma : ℝ}
    (x₀ : Space d) {I : Set ℝ} {K : Kernel d} (u : SpaceTime d → ℝ) (eta : Space d → ℝ)
    (hA : 0 < (sigma - rho) ^ (-2 * s)) (hCnear : 0 < Cnear) (hΛ : 0 < Lambda)
    (hNB : Metric.ball x₀ sigma ⊆ Metric.ball x₀ R) :
    let B := Metric.ball x₀ R
    let N := Metric.ball x₀ sigma
    let A := (sigma - rho) ^ (-2 * s)
    let G := (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) * (R / 2) ^ (-2 * s)
    let V := (volume : Measure (Space d)).real N
    let v (z : SpaceTime d) := eta z.2 * u z
    let T (t : ℝ) := (tail s (R / 2) x₀ u t).toReal
    let massDensity (t : ℝ) := ∫ x in B, (u (t, x)) ^ 2
    let tailCoefficient := G ^ 2 / A * V
    let errorDensity (t : ℝ) := (Cnear * Lambda + 1) * A * massDensity t +
      (Lambda ^ 2 / 4) * tailCoefficient * T t ^ 2
    MemLp u 2 (volume.restrict (I ×ˢ B)) →
    (∀ᵐ t ∂volume.restrict I, MemLp (fun x => u (t, x)) 2 (volume.restrict B)) →
    MemLp T 2 (volume.restrict I) →
    (∀ᵐ t ∂volume.restrict I,
      (lambda / 2) * (fractionalEnergy s univ univ (fun x => v (t, x))).toReal -
        Cnear * Lambda * A * (∫ x in N, (u (t, x)) ^ 2) -
        Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
          (∫ x in N, |u (t, x)|) * ((R / 2) ^ (-2 * s) * T t) ≤
      energyForm K t (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) →
    Integrable massDensity (volume.restrict I) ∧
    (∫ t in I, massDensity t) = (∫ z in I ×ˢ B, (u z) ^ 2) ∧
    Integrable errorDensity (volume.restrict I) ∧ (∀ t, 0 ≤ errorDensity t) ∧
    (∫ t in I, errorDensity t) =
        (Cnear * Lambda + 1) * A * (∫ z in I ×ˢ B, (u z) ^ 2) +
        (Lambda ^ 2 / 4) * tailCoefficient * (∫ t in I, T t ^ 2) ∧
    (∀ᵐ t ∂volume.restrict I,
      (lambda / 2) * (fractionalEnergy s univ univ (fun x => v (t, x))).toReal -
        errorDensity t ≤ energyForm K t (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x))) := by
  intro B N A G V v T massDensity tailCoefficient errorDensity hmassLp hlocal htail hraw
  have hV : 0 ≤ V := measureReal_nonneg
  have hmassSq : Integrable (fun z : SpaceTime d => (u z) ^ 2)
      (volume.restrict (I ×ˢ B)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmassLp.integrable_sq
  have hmassProd : Integrable (fun z : ℝ × Space d => (u z) ^ 2)
      ((volume.restrict I).prod (volume.restrict B)) := by
    simpa only [spacetime_restrict_eq_prod I B] using hmassSq
  have hmassTime : Integrable massDensity (volume.restrict I) :=
    hmassProd.integral_prod_left
  let massReal : ℝ := ∫ z in I ×ˢ B, (u z) ^ 2
  have hmassEq : (∫ t in I, massDensity t) = massReal := by
    calc
      _ = ∫ z : SpaceTime d, (u z) ^ 2
          ∂((volume.restrict I).prod (volume.restrict B)) :=
        (integral_prod _ hmassProd).symm
      _ = massReal := by
        dsimp only [massReal]
        rw [spacetime_restrict_eq_prod I B]
  have htailSq : Integrable (fun t => T t ^ 2) (volume.restrict I) := by
    simpa only [Real.norm_eq_abs, sq_abs] using htail.integrable_sq
  let tailReal : ℝ := ∫ t in I, T t ^ 2
  have herrorInt : Integrable errorDensity (volume.restrict I) :=
    (hmassTime.const_mul ((Cnear * Lambda + 1) * A)).add
      (htailSq.const_mul ((Lambda ^ 2 / 4) * tailCoefficient))
  have herror0 (t : ℝ) : 0 ≤ errorDensity t := by
    dsimp [errorDensity, massDensity, tailCoefficient]
    positivity
  have herrorEq : (∫ t in I, errorDensity t) =
      (Cnear * Lambda + 1) * A * massReal +
        (Lambda ^ 2 / 4) * tailCoefficient * tailReal := by
    rw [integral_add (hmassTime.const_mul _) (htailSq.const_mul _),
      integral_const_mul, integral_const_mul, hmassEq]
  have hlower : ∀ᵐ t ∂volume.restrict I,
      (lambda / 2) * (fractionalEnergy s univ univ
          (fun x => v (t, x))).toReal - errorDensity t ≤
        energyForm K t (fun x => u (t, x))
          (fun x => eta x ^ 2 * u (t, x)) := by
    filter_upwards [hraw, hlocal] with t hlow hlocalT
    have hlocalN := hlocalT.mono_measure (Measure.restrict_mono hNB le_rfl)
    have hmassN : (∫ x in N, (u (t, x)) ^ 2) ≤ massDensity t := by
      exact integral_mono_measure (Measure.restrict_mono hNB le_rfl)
        (Eventually.of_forall fun x => sq_nonneg _)
        (by simpa only [Real.norm_eq_abs, sq_abs] using hlocalT.integrable_sq)
    have hfar := nestedWeighted_far_young x₀ sigma A (Lambda * G) (T t)
      hA (fun x => u (t, x)) hlocalN
    have hfarEq :
        Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
          (∫ x in N, |u (t, x)|) * ((R / 2) ^ (-2 * s) * T t) =
        (Lambda * G) * (∫ x in N, |u (t, x)|) * T t := by
      dsimp [G]
      ring
    have hcoefEq : ((Lambda * G) ^ 2 / (4 * A)) * V * T t ^ 2 =
        (Lambda ^ 2 / 4) * tailCoefficient * T t ^ 2 := by
      dsimp [tailCoefficient]
      field_simp [hA.ne']
    change (Lambda * G) * (∫ x in N, |u (t, x)|) * T t ≤
      A * (∫ x in N, (u (t, x)) ^ 2) +
        ((Lambda * G) ^ 2 / (4 * A)) * V * T t ^ 2 at hfar
    rw [hcoefEq] at hfar
    have hlow := nestedWeighted_replace_far hlow hfarEq
    have hmassScaled := mul_le_mul_of_nonneg_left hmassN
      (show 0 ≤ Cnear * Lambda * A by positivity)
    have hmassScaled' := mul_le_mul_of_nonneg_left hmassN hA.le
    change (lambda / 2) * (fractionalEnergy s univ univ
        (fun x => eta x * u (t, x))).toReal - errorDensity t ≤ _
    dsimp only [errorDensity]
    change (lambda / 2) * (fractionalEnergy s univ univ
        (fun x => eta x * u (t, x))).toReal -
        Cnear * Lambda * A * (∫ x in N, (u (t, x)) ^ 2) -
        (Lambda * G) * (∫ x in N, |u (t, x)|) * T t ≤ _ at hlow
    nlinarith only [hlow, hfar, hmassScaled, hmassScaled']
  exact ⟨hmassTime, hmassEq, herrorInt, herror0, herrorEq, hlower⟩

private theorem nestedWeighted_absorbed_budget {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a t₀ lambda Lambda Cnear Cforce L A R β massReal tailCoefficient tailReal forceReal Y : ℝ}
    (hab : a ≤ t₀) (hlambda : 0 < lambda) (hΛ : 0 ≤ Lambda) (hCnear : 0 ≤ Cnear)
    (hCforce : 0 < Cforce) (hL : 0 ≤ L) (hA : 0 ≤ A) (hR : 0 < R)
    (hmass0 : 0 ≤ massReal) (htailCoefficient0 : 0 ≤ tailCoefficient) (htail0 : 0 ≤ tailReal)
    (hforce0 : 0 ≤ forceReal) (hY0 : 0 ≤ Y)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 1 χ) (hχ0 : ∀ t, 0 ≤ χ t) (hχ1 : ∀ t, χ t ≤ 1)
    (hχa : χ a = 0) (hχderiv : ∀ t, |deriv χ t| ≤ L)
    (h : ℝ → H) (hcont : ContinuousOn h (Icc a t₀))
    (massDensity energy form errorDensity source : ℝ → ℝ) :
    let I := Ioo a t₀
    let θ := fun t => χ t ^ 2
    let ε := min 1 lambda / 16
    let X := traceWeightedSup a t₀ χ h
    let C₀ := 2 + Cnear * Lambda + Lambda ^ 2 / 4 + Cforce
    let C := (8 + 8 / lambda) * C₀
    Integrable massDensity (volume.restrict I) →
    (∀ t, 0 ≤ massDensity t) →
    (∀ᵐ t ∂volume.restrict I, ‖h t‖ ^ 2 ≤ massDensity t) →
    (∫ t in I, massDensity t) = massReal →
    (∀ t, 0 ≤ energy t) →
    (Y = ∫ t in I, θ t * energy t) →
    Integrable (fun t => θ t * energy t) (volume.restrict I) →
    Integrable (fun t => θ t * form t) (volume.restrict I) →
    Integrable errorDensity (volume.restrict I) →
    (∀ t, 0 ≤ errorDensity t) →
    ((∫ t in I, errorDensity t) = (Cnear * Lambda + 1) * A * massReal +
      (Lambda ^ 2 / 4) * tailCoefficient * tailReal) →
    (∀ᵐ t ∂volume.restrict I, (lambda / 2) * energy t - errorDensity t ≤ form t) →
    (∀ e ∈ Icc a t₀, source e ≤ ε * (2 * X + Y) + Cforce * R ^ β * forceReal) →
    (∀ e ∈ Icc a t₀,
      θ e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) - θ a * ((1 / 2 : ℝ) * ‖h a‖ ^ 2) +
        (∫ t in a..e, θ t * form t) =
        (∫ t in a..e, deriv θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) + source e) →
    2 * X + Y ≤ C * ((L + A) * massReal + tailCoefficient * tailReal + R ^ β * forceReal) := by
  intro I θ ε X C₀ C hmassTime hmassNonneg htraceMass hmassEq henergy0 hYeq'
    hweightedEnergyInt hweightedFormInt herrorInt herror0 herrorEq hlower hsourceBound hbalance
  have hθsmooth : ContDiff ℝ 1 θ := hχ.pow 2
  have hθcont : Continuous θ := hχ.continuous.pow 2
  have hθ0 (t : ℝ) : 0 ≤ θ t := sq_nonneg _
  have hθ1 (t : ℝ) : θ t ≤ 1 := by
    exact (sq_le_sq₀ (hχ0 t) zero_le_one).mpr (hχ1 t) |>.trans_eq (one_pow 2)
  have hθa : θ a = 0 := by dsimp only [θ]; rw [hχa]; norm_num
  have hθderiv := nestedWeighted_squared_deriv_bound χ hχ hχ0 hχ1 L hL hχderiv
  have hXspec := traceWeightedSup_spec hab χ hχ.continuous h hcont
  have hX0 : 0 ≤ X := hXspec.1
  have hweightedErrorInt : IntegrableOn (fun t => θ t * errorDensity t) I volume :=
    IntegrableOn.continuousOn_mul_of_subset hθcont.continuousOn herrorInt
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have herrorBound (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ t in Ioo a e, θ t * errorDensity t) ≤ ∫ t in I, errorDensity t := by
    have hb := caccioppoli_weighted_error_le he hθcont hθ1 herrorInt herror0
    simpa only [intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo] using hb
  have hderivativeBound (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ t in a..e, deriv θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) ≤ L * massReal :=
    caccioppoli_trace_derivative_le he hθsmooth hcont hL hθderiv
      hmassTime hmassNonneg htraceMass hmassEq
  have hIntegrated (e : ℝ) (he : e ∈ Icc a t₀) :
      (lambda / 2) * (∫ t in Ioo a e, θ t *
          energy t) ≤
        (∫ t in Ioo a e, θ t * form t) +
        ∫ t in Ioo a e, θ t * errorDensity t := by
    have hsub : Ioo a e ⊆ I := fun t ht => ⟨ht.1, ht.2.trans_le he.2⟩
    have hμ := Measure.restrict_mono hsub (le_rfl : volume ≤ volume)
    have hF := Integrable.mono_measure hweightedFormInt hμ
    have herr := Integrable.mono_measure hweightedErrorInt hμ
    have hE := Integrable.mono_measure hweightedEnergyInt hμ
    have hpoint : ∀ᵐ t ∂volume.restrict (Ioo a e),
        (lambda / 2) * (θ t *
          energy t) ≤
        θ t * form t + θ t * errorDensity t := by
      filter_upwards [hlower.filter_mono (ae_mono hμ)] with t ht
      have hm := mul_le_mul_of_nonneg_left ht (hθ0 t)
      nlinarith only [hm]
    have hi := integral_mono_ae (hE.const_mul (lambda / 2)) (hF.add herr) hpoint
    simpa only [integral_const_mul, integral_add' hF herr] using hi
  let baseline : ℝ := L * massReal +
    (Cnear * Lambda + 1) * A * massReal +
    (Lambda ^ 2 / 4) * tailCoefficient * tailReal + Cforce * R ^ β * forceReal
  have hbaseline0 : 0 ≤ baseline := by dsimp [baseline]; positivity
  have hendpoint (e : ℝ) (he : e ∈ Icc a t₀) :
      (χ e) ^ 2 * ‖h e‖ ^ 2 / 2 +
        (lambda / 2) * (∫ t in Ioo a e, θ t *
          energy t) ≤
        baseline + ε * (2 * X + Y) := by
    have hbal := hbalance e he
    have hinitial : θ a * ((1 / 2 : ℝ) * ‖h a‖ ^ 2) = 0 := by
      rw [hθa, zero_mul]
    have hbal := nestedWeighted_endpoint_interval he.1
      (fun t => θ t * form t)
      (fun t => deriv θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) hbal hinitial
    have hl := hIntegrated e he
    have herr := herrorBound e he
    have hder := hderivativeBound e he
    simp only [intervalIntegral.integral_of_le he.1,
      integral_Ioc_eq_integral_Ioo] at hder
    have hsrc := hsourceBound e he
    have hboundary : θ e * ((1 / 2 : ℝ) * ‖h e‖ ^ 2) =
        (χ e) ^ 2 * ‖h e‖ ^ 2 / 2 := by
      dsimp only [θ]
      ring
    have hbal := nestedWeighted_replace_boundary hbal hboundary
    dsimp only [baseline]
    have herr := herr.trans_eq herrorEq
    nlinarith only [hbal, hl, herr, hder, hsrc]
  have hXineq : X ≤ baseline + ε * (2 * X + Y) := by
    obtain ⟨tmax, htmax, hmax⟩ := hXspec.2.2
    have he := hendpoint tmax htmax
    have hE0 : 0 ≤ (lambda / 2) * (∫ t in Ioo a tmax, θ t * energy t) :=
      mul_nonneg (by positivity) (integral_nonneg fun t => mul_nonneg (hθ0 t) (henergy0 t))
    change X = (χ tmax) ^ 2 * ‖h tmax‖ ^ 2 / 2 at hmax
    linarith only [he, hE0, hmax]
  have hYineq : (lambda / 2) * Y ≤
      baseline + ε * (2 * X + Y) := by
    have he := hendpoint t₀ (right_mem_Icc.mpr hab)
    have hm0 : 0 ≤ (χ t₀) ^ 2 * ‖h t₀‖ ^ 2 / 2 := by positivity
    have hfullEnergy : (∫ t in Ioo a t₀, θ t *
        energy t) = Y :=
      hYeq'.symm
    rw [hfullEnergy] at he
    linarith only [he, hm0]
  have hεX : ε ≤ 1 / 16 := by
    have hm := min_le_left (1 : ℝ) lambda
    dsimp only [ε]
    linarith only [hm]
  have hεY : ε ≤ lambda / 16 := by
    have hm := min_le_right (1 : ℝ) lambda
    dsimp only [ε]
    linarith only [hm]
  have hXY : 2 * X + Y ≤ (8 + 8 / lambda) * baseline :=
    nestedWeighted_caccioppoli_absorb hlambda hX0 hY0 hbaseline0
      hεX hεY hXineq hYineq
  let coarse : ℝ := (L + A) * massReal +
    tailCoefficient * tailReal + R ^ β * forceReal
  have hbaselineLe : baseline ≤ C₀ * coarse := by
    have h1 : 1 ≤ C₀ := by
      have hc : 0 ≤ Cnear * Lambda := mul_nonneg hCnear hΛ
      dsimp only [C₀]
      linarith only [hc, sq_nonneg Lambda, hCforce]
    have hnear : Cnear * Lambda + 1 ≤ C₀ := by
      dsimp only [C₀]
      linarith only [sq_nonneg Lambda, hCforce]
    have htailC : Lambda ^ 2 / 4 ≤ C₀ := by
      have hc : 0 ≤ Cnear * Lambda := mul_nonneg hCnear hΛ
      dsimp only [C₀]
      linarith only [hc, hCforce]
    have hforceC : Cforce ≤ C₀ := by
      have hc : 0 ≤ Cnear * Lambda := mul_nonneg hCnear hΛ
      dsimp only [C₀]
      linarith only [hc, sq_nonneg Lambda]
    have hLpart := mul_le_mul_of_nonneg_right h1 (mul_nonneg hL hmass0)
    have hApart := mul_le_mul_of_nonneg_right hnear (mul_nonneg hA hmass0)
    have hTpart := mul_le_mul_of_nonneg_right htailC
      (mul_nonneg htailCoefficient0 htail0)
    have hFpart := mul_le_mul_of_nonneg_right hforceC
      (show 0 ≤ R ^ β * forceReal by positivity)
    dsimp only [baseline, coarse]
    nlinarith only [hLpart, hApart, hTpart, hFpart]
  have hXYcoarse : 2 * X + Y ≤ C * coarse := by
    calc
      _ ≤ (8 + 8 / lambda) * baseline := hXY
      _ ≤ (8 + 8 / lambda) * (C₀ * coarse) :=
        mul_le_mul_of_nonneg_left hbaselineLe (by positivity)
      _ = C * coarse := by dsimp only [C]; ring
  exact hXYcoarse

private theorem nestedWeighted_regional_mass {s a t₀ R : ℝ} (hd : 0 < d) (hs0 : 0 < s)
    (x₀ : Space d) (Ω : Set (Space d)) (K : Kernel d) (u f : SpaceTime d → ℝ) :
    let I := Ioo a t₀
    let B := Metric.ball x₀ R
    let D := Ω ∩ B
    IsWeakSolution s K I D u f →
    (u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0) →
    MemLp u 2 (volume.restrict (I ×ˢ B)) ∧
      (∀ᵐ t ∂volume.restrict I, MemLp (fun x => u (t, x)) 2 (volume.restrict B)) := by
  intro I B D hu hzero
  have hzeroRegional : u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    have hsets : B \ D = B \ Ω := by
      ext x
      constructor
      · intro hx
        exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
      · intro hx
        exact ⟨hx.1, fun hxD => hx.2 hxD.1⟩
    simpa only [hsets] using hzero
  have hmassData := publicWeak_localZero_regionalData hd hs0 a t₀ K D B
    u f hu Metric.isOpen_ball.measurableSet hzeroRegional
  have hmassLp : MemLp u 2 (volume.restrict (I ×ˢ B)) := hmassData.1
  have hlocal : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => u (t, x)) 2 (volume.restrict B) := by
    filter_upwards [hmassData.2.2] with t ht
    exact ht.2.1
  exact ⟨hmassLp, hlocal⟩

private theorem nestedWeighted_trace_local_mass {s : ℝ} {I : Set ℝ}
    {E B : Set (Space d)} (hEB : E ⊆ B) (eta : Space d → ℝ)
    (hηbound : ∀ x, ‖eta x‖ ≤ 1) (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict E)) (U : ParabolicEnergy d s E I)
    (hUrep : ParabolicEnergy.Represents U (fun z => eta z.2 * u z))
    (htrace : ∀ᵐ t ∂volume.restrict I, HsZero.toL2Domain s E (U.val.1 t) = h t)
    (hlocal : ∀ᵐ t ∂volume.restrict I, MemLp (fun x => u (t, x)) 2 (volume.restrict B)) :
    ∀ᵐ t ∂volume.restrict I, ‖h t‖ ^ 2 ≤ ∫ x in B, (u (t, x)) ^ 2 := by
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * u (t, x)) := by
    filter_upwards [htrace, hUrep.2] with t htr hrep
    rw [← htr]
    exact (LpToLpRestrictCLM_coeFn ℝ E
      (Hs.toL2 s (U.val.1 t : Hs d s))).trans (ae_restrict_of_ae hrep)
  have htraceMass := cutoffTrace_sq_le_localMass hEB eta hηbound u h
    hsections hlocal
  exact htraceMass

private theorem nestedWeighted_source_le {a e ε X Y Cforce R β forceCut forceReal : ℝ}
    (hcoef : 0 ≤ Cforce * R ^ β) (hfcutRealSq : forceCut ≤ forceReal)
    (E : Set (Space d)) (χ : ℝ → ℝ) (eta : Space d → ℝ) (u f : SpaceTime d → ℝ) :
    let θ := fun t => (χ t) ^ 2
    let fcut (z : SpaceTime d) := eta z.2 * f z
    let v (z : SpaceTime d) := eta z.2 * u z
    ((∫ z in Ioo a e ×ˢ E, fcut z * (θ z.1 * v z)) ≤
        ε * (2 * X + Y) + Cforce * R ^ β * forceCut) →
    (∫ z in Ioo a e ×ˢ E, θ z.1 * f z * eta z.2 ^ 2 * u z) ≤
        ε * (2 * X + Y) + Cforce * R ^ β * forceReal := by
  intro θ fcut v hsource
  have hphysical : (∫ z in Ioo a e ×ˢ E,
      θ z.1 * f z * eta z.2 ^ 2 * u z) =
      ∫ z in Ioo a e ×ˢ E, fcut z * ((χ z.1) ^ 2 * v z) := by
    apply integral_congr_ae
    filter_upwards [] with z
    dsimp only [θ, fcut, v]
    ring
  rw [hphysical]
  exact hsource.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hfcutRealSq hcoef))

private theorem nestedWeighted_real_budget {n Y : ℝ≥0∞} {X bound : ℝ}
    (hYfinite : Y < ∞) (hX0 : 0 ≤ X)
    (hnormSq : n ^ 2 ≤ ENNReal.ofReal (2 * X)) (hXYbound : 2 * X + Y.toReal ≤ bound) :
    n < ∞ ∧ Y < ∞ ∧ n.toReal ^ 2 + Y.toReal ≤ bound := by
  have hn : n < ∞ := by
    apply lt_top_iff_ne_top.mpr
    intro ht
    have hbad : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (2 * X) := by
      simpa [ht] using hnormSq
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hbad
  have hnSq : n.toReal ^ 2 ≤ 2 * X := by
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnormSq
    have h2X : 0 ≤ 2 * X := mul_nonneg (by norm_num) hX0
    simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal h2X] using hreal
  have hresult : n.toReal ^ 2 + Y.toReal ≤ bound := by
    linarith only [hnSq, hXYbound]
  exact ⟨hn, hYfinite, hresult⟩

private theorem nestedWeighted_spatial_geometry {rho sigma R : ℝ} (x₀ : Space d)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hrs : rho < sigma) (hsR : sigma ≤ R) :
    let B := Metric.ball x₀ R
    let N := Metric.ball x₀ sigma
    let D := Ω ∩ B
    let E := Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)
    IsOpen E ∧ E ⊆ B ∧ E ⊆ D ∧ N ⊆ B := by
  intro B N D E
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEB : E ⊆ B := by
    intro x hx
    have hx' : dist x x₀ < (rho + 3 * sigma) / 4 := hx.2
    change dist x x₀ < R
    linarith only [hx', hrs, hsR]
  have hED : E ⊆ D := fun x hx => ⟨hx.1, hEB hx⟩
  have hNB : N ⊆ B := fun x hx => lt_of_lt_of_le hx hsR
  exact ⟨hEopen, hEB, hED, hNB⟩

/-- The weighted energy estimate for nested balls retains the explicit radius-gap factor in the
ordinary L² time-tail term. -/
theorem publicWeak_nestedBallCutoff_weighted_energy_bound_exists
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ (t₀ : ℝ) (Ω : Set (Space d)), IsOpen Ω →
          ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
          ∀ (u f : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
              (Ω ∩ Metric.ball x₀ R) u f →
            u =ᵐ[volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
              (Metric.ball x₀ R \ Ω))] 0 →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)) →
            mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
              (Ω ∩ Metric.ball x₀ R) f < ∞ →
          ∀ (χ : ℝ → ℝ), ContDiff ℝ 1 χ →
            (∀ t, 0 ≤ χ t) → (∀ t, χ t ≤ 1) →
            χ (t₀ - R ^ (2 * s)) = 0 →
          ∀ L : ℝ, 0 ≤ L → (∀ t, |deriv χ t| ≤ L) →
            mixedLpNorm ∞ 2 (Ioo (t₀ - R ^ (2 * s)) t₀) univ
              (fun z => (χ z.1) ^ 2 * eta z.2 * u z) < ∞ ∧
            traceWeightedEnergy s (t₀ - R ^ (2 * s)) t₀ χ
              (fun z => eta z.2 * u z) < ∞ ∧
            (mixedLpNorm ∞ 2 (Ioo (t₀ - R ^ (2 * s)) t₀) univ
              (fun z => (χ z.1) ^ 2 * eta z.2 * u z)).toReal ^ 2 +
                (traceWeightedEnergy s (t₀ - R ^ (2 * s)) t₀ χ
                  (fun z => eta z.2 * u z)).toReal ≤
              C * (((L + (sigma - rho) ^ (-2 * s)) *
                    (∫ z in Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
                      Metric.ball x₀ R, (u z) ^ 2) +
                  (((2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                      (R / 2) ^ (-2 * s)) ^ 2 /
                    (sigma - rho) ^ (-2 * s) *
                    (volume : Measure (Space d)).real (Metric.ball x₀ sigma)) *
                    (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                      (tail s (R / 2) x₀ u t).toReal ^ 2)) +
                R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q) *
                  (mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
                    (Ω ∩ Metric.ball x₀ R) f).toReal ^ 2) := by
  obtain ⟨Cchi, hCchi, Cnear, hCnear, hCnearEq, hcut⟩ :=
    publicWeak_nestedBallCutoff_coercive_balance_exists
      hd hs0 hs1 hds q r hq hr hgap
  let q' := q.conjExponent
  let r' := r.conjExponent
  let : ENNReal.HolderConjugate q q' := ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r' := ENNReal.HolderConjugate.conjExponent hr
  let ε : ℝ := min 1 lambda / 16
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    mixedForcing_traceWeightedTestRepresentative_scaled_bound
      ⟨hs0, hs1⟩ hds q q' r r' hgap ε hε
  have hΛ : 0 < Lambda := hlambda.trans_le hLambda
  let C₀ : ℝ := 2 + Cnear * Lambda + Lambda ^ 2 / 4 + Cforce
  let C : ℝ := (8 + 8 / lambda) * C₀
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hC : 0 < C := mul_pos (by positivity) hC₀
  refine ⟨Cchi, hCchi, C, hC, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsR
  obtain ⟨eta, heta⟩ := hcut x₀ R rho sigma hR hhalf hrs hsR
  obtain ⟨hηsmooth, heta⟩ := heta
  obtain ⟨hηrange, heta⟩ := heta
  obtain ⟨hηone, heta⟩ := heta
  obtain ⟨hηcompact, heta⟩ := heta
  obtain ⟨hηsupportTheta, heta⟩ := heta
  obtain ⟨hηsupport, heta⟩ := heta
  obtain ⟨hηlip, M, hM, hnatural⟩ := heta
  refine ⟨eta, hηsmooth, hηrange, hηone, hηcompact, hηsupport, hηlip, ?_⟩
  intro t₀ Ω hΩ K hK u f hu hzero htail hfnorm χ hχ hχ0 hχ1 hχa L hL hχderiv
  let a : ℝ := t₀ - R ^ (2 * s)
  let I : Set ℝ := Ioo a t₀
  let B : Set (Space d) := Metric.ball x₀ R
  let N : Set (Space d) := Metric.ball x₀ sigma
  let D : Set (Space d) := Ω ∩ B
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ ((rho + 3 * sigma) / 4)
  let A : ℝ := (sigma - rho) ^ (-2 * s)
  let G : ℝ := (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
    (R / 2) ^ (-2 * s)
  let V : ℝ := (volume : Measure (Space d)).real N
  let β : ℝ := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
    4 * s * invExponent q
  have hA : 0 < A := Real.rpow_pos_of_pos (sub_pos.mpr hrs) _
  have hV : 0 ≤ V := measureReal_nonneg
  have hab : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  obtain ⟨hEopen, hEB, hED, hNB⟩ := nestedWeighted_spatial_geometry x₀ Ω hΩ hrs hsR
  have hEmeas := hEopen.measurableSet
  obtain ⟨M_E, hnatural⟩ := hnatural a t₀ hab Ω hΩ lambda Lambda K hK
    hlambda hLambda u f hu hzero htail hfnorm
  obtain ⟨W, hnatural⟩ := hnatural
  obtain ⟨U, hnatural⟩ := hnatural
  obtain ⟨h, hp⟩ := hnatural
  obtain ⟨hMEcompat, hp⟩ := hp
  obtain ⟨hMErep, hp⟩ := hp
  obtain ⟨hWrep, hp⟩ := hp
  obtain ⟨hUW, hp⟩ := hp
  obtain ⟨hUrep, hp⟩ := hp
  obtain ⟨hcont, hp⟩ := hp
  obtain ⟨htraceW, hp⟩ := hp
  obtain ⟨hsourceInt, hp⟩ := hp
  obtain ⟨hAC, hp⟩ := hp
  obtain ⟨hpairInt, hp⟩ := hp
  obtain ⟨hformInt, hp⟩ := hp
  obtain ⟨hspatial, hbalance⟩ := hp
  let v : SpaceTime d → ℝ := fun z => eta z.2 * u z
  have htrace : ∀ᵐ t ∂volume.restrict I,
      HsZero.toL2Domain s E (U.val.1 t) = h t := by
    exact nestedWeighted_trace_of_path_eq
      (fun p : Lp (HsZero d s E) 2 (volume.restrict I) =>
        (p : ℝ → HsZero d s E))
      (HsZero.toL2Domain s E) hUW htraceW
  obtain ⟨hmassLp, hlocal⟩ := nestedWeighted_regional_mass hd hs0 x₀ Ω K u f hu hzero
  let massDensity : ℝ → ℝ := fun t => ∫ x in B, (u (t, x)) ^ 2
  let massReal : ℝ := ∫ z in I ×ˢ B, (u z) ^ 2
  let T : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let tailReal : ℝ := ∫ t in I, T t ^ 2
  let forceReal : ℝ := (mixedLpNorm q r I D f).toReal ^ 2
  let tailCoefficient : ℝ := G ^ 2 / A * V
  let errorDensity : ℝ → ℝ := fun t =>
    (Cnear * Lambda + 1) * A * massDensity t + (Lambda ^ 2 / 4) * tailCoefficient * T t ^ 2
  obtain ⟨hmassTime, hmassEq, herrorInt, herror0, herrorEq, hlower⟩ :=
    nestedWeighted_parent_error x₀ u eta hA hCnear hΛ hNB hmassLp hlocal htail
      (hspatial.mono fun _ ht => ht.2.2.2.2.2.2.2.2.2)
  have hηbound : ∀ x, ‖eta x‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (hηrange x).1]
    exact (hηrange x).2
  have htraceMass := nestedWeighted_trace_local_mass hEB eta hηbound u h U hUrep htrace hlocal
  let θ : ℝ → ℝ := fun t => (χ t) ^ 2
  have hθsmooth : ContDiff ℝ 1 θ := hχ.pow 2
  have hθcont : Continuous θ := hχ.continuous.pow 2
  have hθ0 (t : ℝ) : 0 ≤ θ t := sq_nonneg _
  have hθ1 (t : ℝ) : θ t ≤ 1 :=
    (sq_le_sq₀ (hχ0 t) zero_le_one).mpr (hχ1 t) |>.trans_eq (one_pow 2)
  have hXspec := traceWeightedSup_spec hab.le χ hχ.continuous h hcont
  let X : ℝ := traceWeightedSup a t₀ χ h
  let Y : ℝ≥0∞ := traceWeightedEnergy s a t₀ χ v
  have hX0 : 0 ≤ X := hXspec.1
  have hYfinite : Y < ∞ := traceWeightedEnergy_lt_top_of_represents
    U v hUrep χ hχ0 hχ1
  have henergyData := parabolicEnergy_weighted_energy_data hd hs0 hs1
    hEopen (Metric.isBounded_ball.subset fun x hx => hx.2)
    hK hlambda hLambda U v hUrep θ hθcont.measurable hθ0 hθ1
  obtain ⟨_, _, _, henergyInt, _, hweightedEnergyInt, _, hYeq, _⟩ := henergyData
  have hsourceData := mixedLpNorm_spatial_mul_restrict_le q r I hEmeas hED
    eta hηsmooth.continuous.measurable (fun x _ => hηbound x) f hu.2.2.2.2.1
  let fcut : SpaceTime d → ℝ := fun z => eta z.2 * f z
  have hfcutFinite : mixedLpNorm q r I E fcut < ∞ :=
    hsourceData.2.trans_lt hfnorm
  have hfcutRealSq : (mixedLpNorm q r I E fcut).toReal ^ 2 ≤ forceReal :=
    (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2
      (ENNReal.toReal_mono hfnorm.ne hsourceData.2)
  have hforceAt (e : ℝ) (he : e ∈ Icc a t₀) :=
    hforce R hR t₀ x₀ E hEmeas hEB fcut hsourceData.1 hfcutFinite
      U v hUrep h hcont htrace χ hχ.continuous hχ0 hχ1 e he
  have hsourceBound (e : ℝ) (he : e ∈ Icc a t₀) :=
    nestedWeighted_source_le (by positivity : 0 ≤ Cforce * R ^ β) hfcutRealSq E χ eta u f
      (by
        rw [← (hforceAt e he).2.2.1]
        exact (le_abs_self _).trans (hforceAt e he).2.2.2)
  have hweightedFormInt : IntegrableOn (fun t => θ t *
      energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * u (t, x))) I volume :=
    IntegrableOn.continuousOn_mul_of_subset hθcont.continuousOn hformInt
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  let coarse : ℝ := (L + A) * massReal + tailCoefficient * tailReal + R ^ β * forceReal
  have hXYcoarse : 2 * X + Y.toReal ≤ C * coarse :=
    nestedWeighted_absorbed_budget hab.le hlambda hΛ.le hCnear.le hCforce hL hA.le hR
      (integral_nonneg fun _ => sq_nonneg _) (by dsimp [tailCoefficient]; positivity)
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _) ENNReal.toReal_nonneg
      χ hχ hχ0 hχ1 hχa hχderiv h hcont massDensity
      (fun t => (fractionalEnergy s univ univ (fun x => v (t, x))).toReal)
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => eta x ^ 2 * u (t, x)))
      errorDensity (fun e => ∫ z in Ioo a e ×ˢ E, θ z.1 * f z * eta z.2 ^ 2 * u z)
      hmassTime (fun _ => integral_nonneg fun _ => sq_nonneg _) htraceMass hmassEq
      (fun _ => ENNReal.toReal_nonneg) hYeq hweightedEnergyInt hweightedFormInt
      herrorInt herror0 herrorEq hlower hsourceBound
      (fun e he => (hbalance a e (left_mem_Icc.mpr hab.le) he he.1 θ hθsmooth).2.2.2)
  have hnormSq := parabolicEnergy_traceWeighted_mixedLpNorm_sq_le
    hEmeas hab.le U v hUrep h hcont htrace χ hχ.continuous hχ0 hχ1
  let n : ℝ≥0∞ := mixedLpNorm ∞ 2 I univ (fun z => (χ z.1) ^ 2 * v z)
  change n ^ 2 ≤ ENNReal.ofReal (2 * X) at hnormSq
  have hfun : (fun z : SpaceTime d => (χ z.1) ^ 2 * v z) =
      (fun z : SpaceTime d => (χ z.1) ^ 2 * eta z.2 * u z) :=
    funext fun z => (mul_assoc ((χ z.1) ^ 2) (eta z.2) (u z)).symm
  rw [← hfun]
  exact nestedWeighted_real_budget hYfinite hX0 hnormSq hXYcoarse

end MathLeanDirichletHeatKernelBounds.Internal.Variational
end
