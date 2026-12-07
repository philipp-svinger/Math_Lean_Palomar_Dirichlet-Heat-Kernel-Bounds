/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalLevelHomogeneousEnergyInequality
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliSupport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.RisingCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedEnergy

/-! The broad-dimension homogeneous positive-level squared Caccioppoli estimate
with the original finite ordinary tail. -/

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

private theorem homogeneous_cutoff_zero_initial
    {A B I D F : ℝ} (hraw : A + B ≤ I + D + F) (hinitial : I = 0) :
    A + B ≤ D + F := by
  linarith only [hraw, hinitial]

private theorem homogeneous_level_energy_scalar_combine
    {lambda X Y D : ℝ} (hlambda : 0 < lambda)
    (hX : X ≤ D) (hY : (lambda / 2) * Y ≤ D) :
    2 * X + Y ≤ (2 + 2 / lambda) * D := by
  have hYdiv : Y ≤ (2 * D) / lambda :=
    (le_div_iff₀ hlambda).2 (by nlinarith only [hY])
  have hYbound : Y ≤ (2 / lambda) * D := by
    calc
      Y ≤ (2 * D) / lambda := hYdiv
      _ = (2 / lambda) * D := by ring
  calc
    2 * X + Y ≤ 2 * D + (2 / lambda) * D :=
      add_le_add (mul_le_mul_of_nonneg_left hX (by norm_num)) hYbound
    _ = (2 + 2 / lambda) * D := by ring

/-- The homogeneous squared positive-level Caccioppoli estimate with the
original ordinary finite-time L²-tail. Its constant depends only on
`d,s,lambda,Lambda` and is independent of the level. -/
theorem publicWeak_zero_ballCutoff_positiveLevel_caccioppoli_sq_finiteTail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (lambda Lambda : ℝ) (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda),
      ∃ C : ℝ, 0 < C ∧
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u : SpaceTime d → ℝ),
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Ih : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u 0 →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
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
                  (eLpNorm
                    (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2)) := by
  intro lambda Lambda hlambda hLambda
  have hLambdaPos : 0 < Lambda := hlambda.trans_le hLambda
  obtain ⟨Craw, hCraw, hraw⟩ :=
    publicWeak_zero_ballCutoff_positiveLevel_energy_inequality_exactRadius hd hs0 hs1
  obtain ⟨Ctime, hCtime, htime⟩ := exists_parabolic_risingTimeCutoff s hs0
  let C : ℝ := (4 + 4 / lambda) * (Ctime + Craw * Lambda)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u a I B D Ih Bh hu hzero htail κ hκ v
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let vcut : SpaceTime d → ℝ := fun z => ξ z.2 * v z
  let Tfun : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let massDensity : ℝ → ℝ := fun t => ∫ x in B, (v (t, x)) ^ 2
  let errorDensity : ℝ → ℝ := fun t =>
    massDensity t + R ^ (d : ℝ) * Tfun t ^ 2
  obtain ⟨hab, hIhI, hEB, _hED, hsets⟩ :=
    caccioppoli_ball_geometry hs0 hR x₀ Ω
  have hBmeas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEmeas := hEopen.measurableSet
  have hzeroRegional : u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    change B \ D = B \ Ω at hsets
    simpa only [hsets] using hzero
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hmassData := publicWeak_localZero_regionalData hd hs0 a t₀ K D B
    u 0 hu hBmeas hzeroRegional
  have hmassLp : MemLp v 2 (volume.restrict (I ×ˢ B)) :=
    caccioppoli_level_memLp hκ hmassData.1
  have hlocal : ∀ᵐ t ∂volume.restrict I, MemLp (fun x => v (t, x)) 2 (volume.restrict B) :=
    hmassData.2.2.mono fun _ ht => caccioppoli_level_memLp hκ ht.2.1
  let massReal : ℝ := (eLpNorm v 2 (volume.restrict (I ×ˢ B))).toReal ^ 2
  let tailReal : ℝ := (eLpNorm Tfun 2 (volume.restrict I)).toReal ^ 2
  obtain ⟨hmassTimeIntegrable, hmassIdentity, herrorIdentity⟩ :=
    caccioppoli_mass_error_data hmassLp htail (R ^ (d : ℝ))
  have hξbound : ∀ x, ‖ξ x‖ ≤ 1 := by
    intro x
    have hξx := ballCutoff_mem_Icc x₀ R hR x
    simpa only [ξ, Real.norm_eq_abs, abs_of_nonneg hξx.1] using hξx.2
  obtain ⟨h, U, hUrep, hcont, hsections, hcanonical, _hrawInt, _hcutInt,
    herrorIntegrable, hBalance⟩ :=
    hraw lambda Lambda a t₀ hab Ω hΩ x₀ R hR K hK
      hlambda hLambda u hu hzero htail κ hκ
  obtain ⟨χ, hχsmooth, hχvalue, hχzero, hχone, hχderiv⟩ := htime R hR t₀
  have hχcont := hχsmooth.continuous
  have hχ0 (t : ℝ) : 0 ≤ χ t := (hχvalue t).1
  have hχ1 (t : ℝ) : χ t ≤ 1 := (hχvalue t).2
  let θ : ℝ → ℝ := fun t => χ t ^ 2
  obtain ⟨hθsmooth, hθ0, hθ1, hθa, hθderiv⟩ :=
    caccioppoli_squared_cutoff hχsmooth hχ0 hχ1 (hχzero a le_rfl)
      (mul_nonneg hCtime.le (Real.rpow_nonneg hR.le _)) hχderiv
  have hθcont := hθsmooth.continuous
  have htrace := hcanonical
  have htraceMass := cutoffTrace_sq_le_localMass hEB ξ hξbound v h
    hsections hlocal
  have hXspec := traceWeightedSup_spec hab.le χ hχcont h hcont
  let X : ℝ := traceWeightedSup a t₀ χ h
  have hX0 : 0 ≤ X := hXspec.1
  have hXatt : ∃ t₀' ∈ Icc a t₀,
      X = (χ t₀') ^ 2 * ‖h t₀'‖ ^ 2 / 2 := by
    simpa only [X] using hXspec.2.2
  let Y : ℝ≥0∞ := traceWeightedEnergy s a t₀ χ vcut
  have hYfinite : Y < ∞ := by
    simpa only [Y] using traceWeightedEnergy_lt_top_of_represents
      (d := d) (s := s) (a := a) (b := t₀) U vcut hUrep χ hχ0 hχ1
  have hcoercive := parabolicEnergy_chi_squared_weighted_energy_coercivity
    hd hs0 hs1 hEopen
    (Metric.isBounded_ball.subset fun x hx => hx.2)
    hK hlambda hLambda χ hχcont.measurable hχ0 hχ1 U vcut hUrep
  have hweightedFormNonneg :=
    caccioppoli_weighted_form_nonneg hd hK hlambda hLambda hUrep hθ0
  let baseline : ℝ :=
    (Ctime + Craw * Lambda) * R ^ (-2 * s) * massReal +
      Craw * Lambda * R ^ ((d : ℝ) - 2 * s) * tailReal
  have hbaselineNonneg : 0 ≤ baseline := by
    dsimp [baseline, massReal, tailReal]
    positivity
  have hbaselineIdentity : Ctime * R ^ (-2 * s) * massReal + Craw * Lambda * R ^ (-2 * s) *
      (massReal + R ^ (d : ℝ) * tailReal) = baseline := by
    simpa only [baseline, mul_assoc] using
      caccioppoli_radius_error_factor (d := d) (s := s) (A := Ctime)
        (B := Craw * Lambda) (M := massReal) (T := tailReal) hR
  have herrorBound (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ t in a..e, θ t * errorDensity t) ≤ massReal + R ^ (d : ℝ) * tailReal :=
    (caccioppoli_weighted_error_le he hθcont hθ1 herrorIntegrable
      (fun t => by dsimp [errorDensity, massDensity]; positivity)).trans_eq herrorIdentity
  have hderivativeBound (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ t in a..e, deriv θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)) ≤
        Ctime * R ^ (-2 * s) * massReal := by
    have hTraceMass : ∀ᵐ t ∂volume.restrict I, (1 / 2 : ℝ) * ‖h t‖ ^ 2 ≤ massDensity t / 2 := by
      filter_upwards [htraceMass] with t ht
      dsimp [massDensity]
      linarith only [ht]
    have hb := caccioppoli_cutoff_derivative_le he hθsmooth
      (trace := fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2)
      (continuousOn_const.mul (hcont.norm.pow 2)) (fun _ => by positivity)
      (mul_nonneg hCtime.le (Real.rpow_nonneg hR.le _))
      (fun t => by simpa only [mul_assoc] using hθderiv t)
      hmassTimeIntegrable (fun t => integral_nonneg (fun _ => sq_nonneg _)) hTraceMass
    exact hb.trans_eq (congrArg (fun m : ℝ => Ctime * R ^ (-2 * s) * m) hmassIdentity)
  have herrorCoefficient : 0 ≤ Craw * Lambda * R ^ (-2 * s) := by
    positivity
  let trace : ℝ → ℝ := fun t => θ t * ((1 / 2 : ℝ) * ‖h t‖ ^ 2)
  let form : ℝ → ℝ := fun t => θ t * energyForm K t
    (fun x => vcut (t, x)) (fun x => vcut (t, x))
  have hCombined (e : ℝ) (he : e ∈ Icc a t₀) :
      trace e + (∫ t in a..e, form t) ≤ baseline := by
    have hRaw := hBalance a e (left_mem_Icc.mpr hab.le) he he.1
      θ hθsmooth (fun t _ => hθ0 t)
    have hInit : θ a * ((1 / 2 : ℝ) * ‖h a‖ ^ 2) = 0 :=
      (congrArg (fun z : ℝ => z * ((1 / 2 : ℝ) * ‖h a‖ ^ 2)) hθa).trans (zero_mul _)
    have hWeighted := homogeneous_cutoff_zero_initial hRaw.2.2 hInit
    exact hWeighted.trans ((add_le_add (hderivativeBound e he)
      (mul_le_mul_of_nonneg_left (herrorBound e he) herrorCoefficient)).trans_eq hbaselineIdentity)
  have hTrace : ∀ t ∈ Icc a t₀, 0 ≤ trace t := fun t _ =>
    mul_nonneg (hθ0 t) (by positivity)
  have hAtt : ∃ t ∈ Icc a t₀, X = trace t := by
    obtain ⟨t, ht, hx⟩ := hXatt
    refine ⟨t, ht, hx.trans ?_⟩
    dsimp [trace, θ]
    ring
  have hFormEnergy : (lambda / 2) * Y.toReal ≤ ∫ t in I, form t := hcoercive
  obtain ⟨hXineq, hYineq⟩ :=
    caccioppoli_endpoint_trace_energy hab.le hTrace hweightedFormNonneg hCombined hAtt hFormEnergy
  have hXY : 2 * X + Y.toReal ≤ (2 + 2 / lambda) * baseline :=
    homogeneous_level_energy_scalar_combine hlambda hXineq hYineq
  have hVMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz κ).continuous.comp_aestronglyMeasurable hu.2.2.2.1
  obtain ⟨hNormInner, hinnerEnergy⟩ := caccioppoli_cutoff_inner_data (s := s) hR hχcont
    measurableSet_Ioo hIhI (fun t (ht : t ∈ Ih) => hχone t ht.1.le) hVMeas
  have htraceNorm := parabolicEnergy_traceWeighted_mixedLpNorm_sq_le
    (d := d) (s := s) (a := a) (b := t₀) (D := E) hEmeas hab.le
    U vcut hUrep h hcont htrace χ hχcont hχ0 hχ1
  have hinnerNormSq : (mixedLpNorm ∞ 2 Ih Bh v) ^ 2 ≤ ENNReal.ofReal (2 * X) :=
    (pow_le_pow_left' hNormInner 2).trans htraceNorm
  let M := R ^ (-2 * s) * massReal
  let T := R ^ ((d : ℝ) - 2 * s) * tailReal
  have hBase : baseline ≤ (Ctime + Craw * Lambda) * (M + T) := by
    simpa only [baseline, M, T, mul_assoc] using caccioppoli_coefficient_two
      (M := M) (B := Craw * Lambda) (A := Ctime + Craw * Lambda)
      (le_add_of_nonneg_left hCtime.le) (show 0 ≤ T by dsimp [T, tailReal]; positivity)
  have hFinal : 2 * X + Y.toReal ≤ C * (M + T) := by
    calc
      _ ≤ (2 + 2 / lambda) * baseline := hXY
      _ ≤ (4 + 4 / lambda) * baseline := by
        apply mul_le_mul_of_nonneg_right _ hbaselineNonneg
        exact add_le_add (by norm_num) (div_le_div_of_nonneg_right (by norm_num) hlambda.le)
      _ ≤ _ := by
        simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left hBase (by positivity)
  have hNorm := caccioppoli_ofReal_sum_bound (mul_nonneg (by norm_num) hX0)
    hYfinite hinnerNormSq hinnerEnergy hFinal
  have hM : 0 ≤ M := by dsimp [M, massReal]; positivity
  have hT : 0 ≤ T := by dsimp [T, tailReal]; positivity
  rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add hM hT,
    caccioppoli_ofReal_mul_norm_sq (Real.rpow_nonneg hR.le _) hmassLp.eLpNorm_lt_top,
    caccioppoli_ofReal_mul_norm_sq (Real.rpow_nonneg hR.le _) htail.eLpNorm_lt_top] at hNorm
  exact hNorm

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
