/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalLevelEnergyInequality
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.RisingCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedMixedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliSupport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData

/-! The squared positive-level finite-tail Caccioppoli estimate on the exact
outer cylinder. The equation, exterior, forcing norm, and ordinary tail remain
the original public data on that cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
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
    (hEB : E ⊆ B) {x₀ : Space d} {R : ℝ} (hR : 0 < R)
    (u : SpaceTime d → ℝ)
    (h : ℝ → Lp ℝ 2 (volume.restrict E))
    (hsections : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => ballCutoff x₀ R hR x * u (t, x)))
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
        eLpNorm (fun x => ballCutoff x₀ R hR x * u (t, x)) 2 (volume.restrict E) := hLpCut
      _ ≤ eLpNorm (fun x => u (t, x)) 2 (volume.restrict E) := by
        apply eLpNorm_mono_ae ((Lp.aestronglyMeasurable (h t)).congr hsection)
        filter_upwards [] with x
        rw [norm_mul]
        have hx := ballCutoff_mem_Icc x₀ R hR x
        exact mul_le_of_le_one_left (norm_nonneg _)
          (by simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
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

/-- Scalar bookkeeping for a signed weighted balance; every analytic input is
supplied by the actual equation and its constructed test in the consumer. -/
private theorem caccioppoli_balance_rhs
    {m E m₀ derivative source error A B F G D : ℝ}
    (hraw : m + E ≤ m₀ + derivative + source + error)
    (hinitial : m₀ = 0) (hderivative : derivative ≤ A)
    (hsource : source ≤ G + F) (herror : error ≤ B)
    (hbaseline : A + B + F ≤ D) :
    m + E ≤ D + G := by
  linarith only [hraw, hinitial, hderivative, hsource, herror, hbaseline]

/-- The squared positive-level Caccioppoli estimate with an ordinary
finite-time L²-tail. The constant is selected from the analytic parameters
before the domain, cylinder, solution, source, or level. -/
theorem publicWeak_mixed_ballCutoff_positiveLevel_caccioppoli_sq_finiteTail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u f : SpaceTime d → ℝ),
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Ih : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          mixedLpNorm q r I D f < ∞ →
          MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict I) →
          (κ : ℝ) →
          0 ≤ κ →
          let v : SpaceTime d → ℝ := fun z => levelPositivePart κ (u z)
          (mixedLpNorm ∞ 2 Ih Bh v) ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => v (t, x))) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm v 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let q' := q.conjExponent
  let r' := r.conjExponent
  let : ENNReal.HolderConjugate q q' := ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r' := ENNReal.HolderConjugate.conjExponent hr
  let ε : ℝ := min 1 lambda / 16
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Craw, hCraw, hraw⟩ :=
    publicWeak_mixed_ballCutoff_positiveLevel_energy_inequality_exactRadius hd hs0 hs1
  obtain ⟨Ctime, hCtime, htime⟩ := exists_parabolic_risingTimeCutoff s hs0
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    mixedForcing_traceWeightedTestRepresentative_scaled_bound ⟨hs0, hs1⟩ hds q q' r r' hgap ε hε
  have hLambdaPos : 0 < Lambda := hlambda.trans_le hLambda
  let C : ℝ := (8 + 8 / lambda) * (Ctime + Craw * Lambda + Cforce)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero hfnorm htail κ hκ v
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let vcut : SpaceTime d → ℝ := fun z => ξ z.2 * v z
  obtain ⟨hab, hIhI, hEB, hED, hsets⟩ :=
    caccioppoli_ball_geometry hs0 hR x₀ Ω
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEmeas := hEopen.measurableSet
  have hzeroRegional : u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    change B \ D = B \ Ω at hsets
    simpa only [hsets] using hzero
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hmassData := publicWeak_localZero_regionalData hd hs0 a t₀ K D B
    u f hu Metric.isOpen_ball.measurableSet hzeroRegional
  have hmassLp : MemLp v 2 (volume.restrict (I ×ˢ B)) :=
    caccioppoli_level_memLp hκ hmassData.1
  have hlocal : ∀ᵐ t ∂volume.restrict I, MemLp (fun x => v (t, x)) 2 (volume.restrict B) :=
    hmassData.2.2.mono fun _ ht => caccioppoli_level_memLp hκ ht.2.1
  let Tfun : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let massDensity : ℝ → ℝ := fun t => ∫ x in B, v (t, x) ^ 2
  let errorDensity : ℝ → ℝ := fun t => massDensity t + R ^ (d : ℝ) * Tfun t ^ 2
  obtain ⟨hmassTimeIntegrable, hmassIdentity, herrorIdentity⟩ :=
    caccioppoli_mass_error_data hmassLp htail (R ^ (d : ℝ))
  let fcut : SpaceTime d → ℝ := fun z => ξ z.2 * f z
  obtain ⟨hfcutMeas, hfcutNorm⟩ :=
    mixedLpNorm_ballCutoff_restrict_le q r I hEmeas hED x₀ R hR f hu.2.2.2.2.1
  have hfcutNormFinite := hfcutNorm.trans_lt hfnorm
  have hfcutRealSq := (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2
    (ENNReal.toReal_mono hfnorm.ne hfcutNorm)
  obtain ⟨h, U, hUrep, hcont, hsections, hcanonical, _hrawInt, _hcutInt,
    herrorIntegrable, _hsource, hBalance⟩ :=
    hraw hds lambda Lambda (q := q) (r := r) hq hr hgap a t₀ hab Ω hΩ
      x₀ R hR K hK hlambda hLambda u f hu hzero hfnorm htail κ hκ
  obtain ⟨χ, hχsmooth, hχvalue, hχzero, hχone, hχderiv⟩ := htime R hR t₀
  have hχcont := hχsmooth.continuous
  have hχ0 (t : ℝ) : 0 ≤ χ t := (hχvalue t).1
  have hχ1 (t : ℝ) : χ t ≤ 1 := (hχvalue t).2
  let θ : ℝ → ℝ := fun t => χ t ^ 2
  obtain ⟨hθsmooth, hθ0, hθ1, hθa, hθderiv⟩ :=
    caccioppoli_squared_cutoff hχsmooth hχ0 hχ1 (hχzero a le_rfl)
      (mul_nonneg hCtime.le (Real.rpow_nonneg hR.le _)) hχderiv
  have htraceMass := cutoffTrace_sq_le_localMass hEB hR v h hsections hlocal
  let X : ℝ := traceWeightedSup a t₀ χ h
  obtain ⟨hX0, hAtt⟩ := caccioppoli_trace_sup hab.le hχcont hcont
  let Y : ℝ≥0∞ := traceWeightedEnergy s a t₀ χ vcut
  have hYfinite : Y < ∞ := by
    simpa only [Y] using traceWeightedEnergy_lt_top_of_represents
      (d := d) (s := s) (a := a) (b := t₀) U vcut hUrep χ hχ0 hχ1
  have hcoercive := parabolicEnergy_chi_squared_weighted_energy_coercivity hd hs0 hs1
    hEopen (Metric.isBounded_ball.subset fun x hx => hx.2)
    hK hlambda hLambda χ hχcont.measurable hχ0 hχ1 U vcut hUrep
  have hweightedFormNonneg :=
    caccioppoli_weighted_form_nonneg hd hK hlambda hLambda hUrep hθ0
  let β : ℝ := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
    4 * s * invExponent q
  let massReal : ℝ := (eLpNorm v 2 (volume.restrict (I ×ˢ B))).toReal ^ 2
  let tailReal : ℝ := (eLpNorm Tfun 2 (volume.restrict I)).toReal ^ 2
  let forceReal : ℝ := (mixedLpNorm q r I D f).toReal ^ 2
  let baseline : ℝ :=
    (Ctime + Craw * Lambda) * R ^ (-2 * s) * massReal +
      Craw * Lambda * R ^ ((d : ℝ) - 2 * s) * tailReal +
      Cforce * R ^ β * forceReal
  have hsourceBound (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ z in Ioo a e ×ˢ D, θ z.1 * (f z * (ξ z.2 ^ 2 * v z))) ≤
        ε * (2 * X + Y.toReal) + Cforce * R ^ β * forceReal := by
    have hForce := hforce R hR t₀ x₀ E hEmeas hEB fcut hfcutMeas hfcutNormFinite
      U vcut hUrep h hcont hcanonical χ hχcont hχ0 hχ1 e he
    exact caccioppoli_cutoff_source_bound hR hΩ.measurableSet f v hForce.2.2.1
      hForce.2.2.2 hfcutRealSq (by positivity)
  have herrorBound (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ t in a..e, θ t * errorDensity t) ≤ massReal + R ^ (d : ℝ) * tailReal :=
    (caccioppoli_weighted_error_le he hθsmooth.continuous hθ1 herrorIntegrable
      (fun t => by dsimp [errorDensity, massDensity]; positivity)).trans_eq herrorIdentity
  have hderivativeBound (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ t in a..e, deriv θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) ≤
        Ctime * R ^ (-2 * s) * massReal := by
    exact caccioppoli_trace_derivative_le he hθsmooth hcont
      (mul_nonneg hCtime.le (Real.rpow_nonneg hR.le _)) (by simpa only [mul_assoc] using hθderiv)
      hmassTimeIntegrable (fun t => integral_nonneg (fun _ => sq_nonneg _))
      htraceMass hmassIdentity
  let errorCoefficient : ℝ := Craw * Lambda * R ^ (-2 * s)
  let sourceCoefficient : ℝ := Cforce * R ^ β
  have herrorCoefficientNonneg : 0 ≤ errorCoefficient := by
    dsimp [errorCoefficient]
    positivity
  have hbaselineControlsErrors :
      Ctime * R ^ (-2 * s) * massReal +
          errorCoefficient * (massReal + R ^ (d : ℝ) * tailReal) +
          sourceCoefficient * forceReal ≤ baseline := by
    have h := caccioppoli_radius_error_factor (d := d) (s := s) (A := Ctime)
      (B := Craw * Lambda) (M := massReal) (T := tailReal) hR
    simpa only [baseline, errorCoefficient, sourceCoefficient, mul_assoc] using
      (congrArg (fun m => m + Cforce * R ^ β * forceReal) h).le
  let trace : ℝ → ℝ := fun t => θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)
  let form : ℝ → ℝ := fun t => θ t * energyForm K t
    (fun x => vcut (t, x)) (fun x => vcut (t, x))
  have hCombined (e : ℝ) (he : e ∈ Icc a t₀) :
      trace e + (∫ t in a..e, form t) ≤ baseline + ε * (2 * X + Y.toReal) := by
    have hRaw := hBalance a e (left_mem_Icc.mpr hab.le) he he.1
      θ hθsmooth (fun t _ => hθ0 t)
    have hInit : θ a * ((1 / 2 : ℝ) * ‖h a‖ ^ 2) = 0 :=
      (congrArg (fun z : ℝ => z * ((1 / 2 : ℝ) * ‖h a‖ ^ 2)) hθa).trans (zero_mul _)
    exact caccioppoli_balance_rhs hRaw.2 hInit
      (hderivativeBound e he) (hsourceBound e he)
      (mul_le_mul_of_nonneg_left (herrorBound e he) herrorCoefficientNonneg) hbaselineControlsErrors
  have hTrace : ∀ t ∈ Icc a t₀, 0 ≤ trace t := fun t _ =>
    mul_nonneg (hθ0 t) (by positivity)
  have hFormEnergy : (lambda / 2) * Y.toReal ≤ ∫ t in I, form t := hcoercive
  obtain ⟨hXineq, hYineq⟩ :=
    caccioppoli_endpoint_trace_energy hab.le hTrace hweightedFormNonneg hCombined hAtt hFormEnergy
  have hεabsorb : ε ≤ 1 / 16 ∧ ε ≤ lambda / 16 :=
    ⟨div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num),
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)⟩
  have hXY : 2 * X + Y.toReal ≤ (8 + 8 / lambda) * baseline :=
    caccioppoli_absorb hlambda hX0 ENNReal.toReal_nonneg
      hεabsorb.1 hεabsorb.2 hXineq hYineq
  have hVMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz κ).continuous.comp_aestronglyMeasurable hu.2.2.2.1
  obtain ⟨hinnerNormSq, hinnerEnergy⟩ := caccioppoli_ball_inner_bounds hR hab.le hEmeas
    hχcont hχ0 hχ1 measurableSet_Ioo hIhI (fun t (ht : t ∈ Ih) => hχone t ht.1.le)
    hVMeas U hUrep hcont hcanonical
  let M := R ^ (-2 * s) * massReal
  let T := R ^ ((d : ℝ) - 2 * s) * tailReal
  let F := R ^ β * forceReal
  have hErr : 0 ≤ Craw * Lambda := mul_nonneg hCraw.le (hlambda.le.trans hLambda)
  have hBase : baseline ≤ (Ctime + Craw * Lambda + Cforce) * (M + T + F) := by
    simpa only [baseline, M, T, F, mul_assoc] using caccioppoli_coefficient_three
      (M := M) (T := T) (F := F) (A := Ctime + Craw * Lambda)
      (B := Craw * Lambda) (C := Cforce) (D := Ctime + Craw * Lambda + Cforce)
      (le_add_of_nonneg_right hCforce.le) (by linarith only [hCtime.le, hCforce.le])
      (le_add_of_nonneg_left (add_nonneg hCtime.le hErr))
      (by dsimp [M, massReal]; positivity) (by dsimp [T, tailReal]; positivity)
      (by dsimp [F, forceReal]; positivity)
  have hFinal : 2 * X + Y.toReal ≤ C * (M + T + F) := by
    exact hXY.trans (by
      simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hBase (by positivity))
  exact caccioppoli_ofReal_three_cost hC.le (by positivity) (by positivity) (by positivity)
    hmassLp.eLpNorm_lt_top htail.eLpNorm_lt_top hfnorm (mul_nonneg (by norm_num) hX0)
    hYfinite hinnerNormSq hinnerEnergy hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
