/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalEnergyInequality
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedMixedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WeightedEnergyCoercivity

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliSupport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicUniqueness

/-! The full-original-interval squared finite-tail Caccioppoli estimate with
a genuine compact-set initial trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace Topology

variable {d : ℕ}

/-- Compact-set convergence at the public initial time passes through a
bounded spatial multiplier and restriction to a smaller open region. -/
private theorem ballCutoff_initialTrace
    {d : ℕ} {D E : Set (Space d)} (hED : E ⊆ D)
    (ξ : Space d → ℝ) (hξmeas : Measurable ξ)
    (hξbound : ∀ x, ‖ξ x‖ ≤ 1)
    (u : SpaceTime d → ℝ) (g : Space d → ℝ)
    (hi : HasInitialTrace D u g) :
    HasInitialTrace E (fun z => ξ z.2 * u z) (fun x => ξ x * g x) := by
  intro A hA hAE
  have hAD : A ⊆ D := hAE.trans hED
  have hsource := hi A hA hAD
  let sourceNorm : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict A)
  let cutNorm : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun x => ξ x * u (t, x) - ξ x * g x) 2
      (volume.restrict A)
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), sourceNorm t < 1 := by
    exact hsource.eventually (eventually_lt_nhds (by norm_num))
  have hcutLe : ∀ᶠ t in 𝓝[>] (0 : ℝ), cutNorm t ≤ sourceNorm t := by
    filter_upwards [hsmall] with t ht
    have hfinite : eLpNorm (fun x => u (t, x) - g x) 2
        (volume.restrict A) < ∞ := ht.trans ENNReal.one_lt_top
    have hdiffMeas : AEStronglyMeasurable
        (fun x => u (t, x) - g x) (volume.restrict A) :=
      aestronglyMeasurable_of_eLpNorm_ne_top hfinite.ne
    have hmulMeas : AEStronglyMeasurable
        (fun x => ξ x * (u (t, x) - g x)) (volume.restrict A) :=
      hξmeas.aestronglyMeasurable.mul hdiffMeas
    have hmulLe : eLpNorm (fun x => ξ x * (u (t, x) - g x)) 2
        (volume.restrict A) ≤ sourceNorm t := by
      dsimp [sourceNorm]
      apply eLpNorm_mono_ae hmulMeas
      filter_upwards [] with x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hξbound x)
    have hcutEq : (fun x => ξ x * u (t, x) - ξ x * g x) =
        (fun x => ξ x * (u (t, x) - g x)) := by
      funext x
      ring
    rw [show cutNorm t =
      eLpNorm (fun x => ξ x * (u (t, x) - g x)) 2
        (volume.restrict A) by
          dsimp [cutNorm]
          exact eLpNorm_congr_ae (Eventually.of_forall fun x => congrFun hcutEq x)]
    exact hmulLe
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsource
    (Eventually.of_forall fun _ => zero_le)
    hcutLe

private theorem caccioppoli_balance_rhs_initial
    {m E m₀ derivative source error initial A B F G D : ℝ}
    (hraw : m + E ≤ m₀ + derivative + source + error)
    (hinitial : m₀ ≤ initial) (hderivative : derivative ≤ A)
    (hsource : source ≤ G + F) (herror : error ≤ B)
    (hbaseline : initial + A + B + F ≤ D) :
    m + E ≤ D + G := by
  linarith only [hraw, hinitial, hderivative, hsource, herror, hbaseline]

private theorem ballCutoff_initial_trace_le
    {d : ℕ} {D E : Set (Space d)} {ξ g : Space d → ℝ} {u : SpaceTime d → ℝ}
    {b : ℝ} (hb : 0 < b) (hE : IsOpen E) (hED : E ⊆ D)
    (hξmeas : Measurable ξ) (hξbound : ∀ x, ‖ξ x‖ ≤ 1)
    (hg : MemLp g 2 (volume.restrict D)) (hi : HasInitialTrace D u g)
    (h : ℝ → Lp ℝ 2 (volume.restrict E)) (hcont : ContinuousOn h (Icc 0 b))
    (hsections : ∀ᵐ t ∂volume.restrict (Ioo 0 b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => ξ x * u (t, x))) :
    (1 / 2 : ℝ) * ‖h 0‖ ^ 2 ≤ (eLpNorm g 2 (volume.restrict D)).toReal ^ 2 / 2 := by
  let gcut : Space d → ℝ := fun x => ξ x * g x
  have hgE := hg.mono_measure (Measure.restrict_mono hED le_rfl)
  have hgcutMeas : AEStronglyMeasurable gcut (volume.restrict E) :=
    hξmeas.aestronglyMeasurable.mul hgE.aestronglyMeasurable
  have hDom : ∀ᵐ x ∂volume.restrict E, ‖gcut x‖ ≤ ‖g x‖ := .of_forall fun x => by
    change ‖ξ x * g x‖ ≤ ‖g x‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hξbound x)
  have hgcut := hgE.mono hgcutMeas hDom
  have hiCut := ballCutoff_initialTrace hED ξ hξmeas hξbound u g hi
  have h0 := publicInitialTrace_eq_energyTrace hb hE hgcut hiCut h hcont hsections
  have hNorm := (eLpNorm_mono_ae (p := 2) hgcutMeas hDom).trans
    (eLpNorm_mono_measure _ (Measure.restrict_mono hED le_rfl))
  have hLe : ‖h 0‖ ≤ (eLpNorm g 2 (volume.restrict D)).toReal := by
    rw [h0, Lp.norm_toLp]
    exact ENNReal.toReal_mono hg.eLpNorm_ne_top hNorm
  have hSq := (sq_le_sq₀ (norm_nonneg (h 0)) ENNReal.toReal_nonneg).2 hLe
  linarith only [hSq]

private theorem caccioppoli_initial_cost {A B F G E N Y : ℝ≥0∞} {a b c X C : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : A < ∞) (hB : B < ∞) (hF : F < ∞) (hG : G < ∞)
    (hX : 0 ≤ X) (hE : E < ∞) (hN : N ≤ ENNReal.ofReal X) (hY : Y ≤ E)
    (h : X + E.toReal ≤
      C * (a * A.toReal ^ 2 + b * B.toReal ^ 2 + c * F.toReal ^ 2 + G.toReal ^ 2)) :
    N + Y ≤ ENNReal.ofReal C *
      (ENNReal.ofReal a * A ^ 2 + ENNReal.ofReal b * B ^ 2 + ENNReal.ofReal c * F ^ 2 + G ^ 2) := by
  have hm : 0 ≤ a * A.toReal ^ 2 := by positivity
  have ht : 0 ≤ b * B.toReal ^ 2 := by positivity
  have hf : 0 ≤ c * F.toReal ^ 2 := by positivity
  have hbound := caccioppoli_ofReal_sum_bound hX hE hN hY h
  have hg := caccioppoli_ofReal_mul_norm_sq (show 0 ≤ (1 : ℝ) by norm_num) hG
  simp only [one_mul, ENNReal.ofReal_one] at hg
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (add_nonneg (add_nonneg hm ht) hf) (sq_nonneg _),
    ENNReal.ofReal_add (add_nonneg hm ht) hf, ENNReal.ofReal_add hm ht,
    caccioppoli_ofReal_mul_norm_sq ha hA, caccioppoli_ofReal_mul_norm_sq hb hB,
    caccioppoli_ofReal_mul_norm_sq hc hF, hg] at hbound
  exact hbound

/-- The full-original-interval squared Caccioppoli estimate with an ordinary
finite-time L²-tail and the genuine public initial datum. The constant is
selected from the analytic parameters before the data and geometry. -/
theorem publicWeak_mixed_ballCutoff_initial_caccioppoli_sq_finiteTail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u f : SpaceTime d → ℝ) (g : Space d → ℝ),
          let t₀ : ℝ := R ^ (2 * s)
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          mixedLpNorm q r I D f < ∞ →
          MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict I) →
          HasInitialTrace D u g →
          MemLp g 2 (volume.restrict D) →
          (mixedLpNorm ∞ 2 I Bh u) ^ 2 +
              (∫⁻ t in I, fractionalEnergy s Bh Bh
                (fun x => u (t, x))) ≤
            ENNReal.ofReal C *
              (((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) +
                (eLpNorm g 2 (volume.restrict D)) ^ 2) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let q' := q.conjExponent
  let r' := r.conjExponent
  let : ENNReal.HolderConjugate q q' := ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r' := ENNReal.HolderConjugate.conjExponent hr
  let ε : ℝ := min 1 lambda / 16
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Craw, hCraw, hraw⟩ :=
    publicWeak_mixed_ballCutoff_signed_energy_inequality_exactRadius hd hs0 hs1
  obtain ⟨Cforce, hCforce, hforce⟩ :=
    mixedForcing_traceWeightedTestRepresentative_scaled_bound ⟨hs0, hs1⟩ hds q q' r r' hgap ε hε
  have hLambdaPos := hlambda.trans_le hLambda
  let C : ℝ := (8 + 8 / lambda) * (1 + Craw * Lambda + Cforce)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR Ω hΩ K hK u f g t₀ a I B D Bh hu hzero hfnorm htail hi hg
  let E := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ := ballCutoff x₀ R hR
  let v : SpaceTime d → ℝ := fun z => ξ z.2 * u z
  have ha0 : a = 0 := sub_self _
  obtain ⟨hab, _, hEB, hED, hsets⟩ := caccioppoli_ball_geometry hs0 hR x₀ Ω
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hEmeas := hEopen.measurableSet
  have hzeroRegional : u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    change B \ D = B \ Ω at hsets
    simpa only [hsets] using hzero
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hmassLp := (publicWeak_localZero_regionalData hd hs0 a t₀ K D B
    u f hu Metric.isOpen_ball.measurableSet hzeroRegional).1
  let Tfun : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let massDensity : ℝ → ℝ := fun t => ∫ x in B, u (t, x) ^ 2
  let errorDensity : ℝ → ℝ := fun t => massDensity t + R ^ (d : ℝ) * Tfun t ^ 2
  obtain ⟨_, _, herrorIdentity⟩ := caccioppoli_mass_error_data hmassLp htail (R ^ (d : ℝ))
  let fcut : SpaceTime d → ℝ := fun z => ξ z.2 * f z
  obtain ⟨hfcutMeas, hfcutNorm⟩ :=
    mixedLpNorm_ballCutoff_restrict_le q r I hEmeas hED x₀ R hR f hu.2.2.2.2.1
  have hfcutFinite := hfcutNorm.trans_lt hfnorm
  have hfcutSq := (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2
    (ENNReal.toReal_mono hfnorm.ne hfcutNorm)
  obtain ⟨h, U, hUrep, hcont, hsections, _, _, herrorIntegrable, _, hBalance⟩ :=
    hraw hds lambda Lambda (q := q) (r := r) hq hr hgap a t₀ hab Ω hΩ x₀ R hR K hK
      hlambda hLambda u f hu hzero hfnorm htail
  have hξbound (x : Space d) : ‖ξ x‖ ≤ 1 := by
    have hx := ballCutoff_mem_Icc x₀ R hR x
    simpa only [ξ, Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have hinitial : (1 / 2 : ℝ) * ‖h a‖ ^ 2 ≤ (eLpNorm g 2 (volume.restrict D)).toReal ^ 2 / 2 := by
    rw [ha0]
    exact ballCutoff_initial_trace_le (Real.rpow_pos_of_pos hR _) hEopen hED
      (ballCutoff_contDiff x₀ R hR).continuous.measurable hξbound hg hi h
      (by simpa only [ha0] using hcont) (by simpa only [I, ha0] using hsections)
  have htrace : ∀ᵐ t ∂volume.restrict I, HsZero.toL2Domain s E (U.val.1 t) = h t := by
    filter_upwards [hUrep.2, hsections] with t hrep hsect
    apply Lp.ext
    exact ((LpToLpRestrictCLM_coeFn ℝ E (Hs.toL2 s (U.val.1 t : Hs d s))).trans
      (ae_restrict_of_ae hrep)).trans hsect.symm
  let χ : ℝ → ℝ := fun _ => 1
  have hχcont : Continuous χ := continuous_const
  have hχ0 : ∀ t, 0 ≤ χ t := fun _ => zero_le_one
  have hχ1 : ∀ t, χ t ≤ 1 := fun _ => le_rfl
  let X := traceWeightedSup a t₀ χ h
  let Y := traceWeightedEnergy s a t₀ χ v
  obtain ⟨hX0, hAtt⟩ := caccioppoli_trace_sup hab.le hχcont hcont
  have hYfinite : Y < ∞ := traceWeightedEnergy_lt_top_of_represents U v hUrep χ hχ0 hχ1
  let trace : ℝ → ℝ := fun t => (1 / 2 : ℝ) * ‖h t‖ ^ 2
  let form : ℝ → ℝ := fun t => energyForm K t (fun x => v (t, x)) (fun x => v (t, x))
  have hFormEnergy : (lambda / 2) * Y.toReal ≤ ∫ t in I, form t := by
    have hC := parabolicEnergy_chi_squared_weighted_energy_coercivity hd hs0 hs1 hEopen
      (Metric.isBounded_ball.subset fun x hx => hx.2)
      hK hlambda hLambda χ hχcont.measurable hχ0 hχ1 U v hUrep
    simpa only [Y, traceWeightedEnergy, χ, one_pow, ENNReal.ofReal_one, one_mul] using hC
  have hFnonneg : ∀ᵐ t ∂volume.restrict I, 0 ≤ form t := by
    simpa only [one_mul] using
      caccioppoli_weighted_form_nonneg hd hK hlambda hLambda hUrep
        (θ := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
  let β := (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r - 4 * s * invExponent q
  let massReal := (eLpNorm u 2 (volume.restrict (I ×ˢ B))).toReal ^ 2
  let tailReal := (eLpNorm Tfun 2 (volume.restrict I)).toReal ^ 2
  let forceReal := (mixedLpNorm q r I D f).toReal ^ 2
  let initialReal := (eLpNorm g 2 (volume.restrict D)).toReal ^ 2
  let M := R ^ (-2 * s) * massReal
  let T := R ^ ((d : ℝ) - 2 * s) * tailReal
  let F := R ^ β * forceReal
  let A := Craw * Lambda
  have hA : 0 ≤ A := mul_nonneg hCraw.le hLambdaPos.le
  let baseline := A * M + A * T + Cforce * F + initialReal / 2
  have hSource (e : ℝ) (he : e ∈ Icc a t₀) :
      (∫ z in Ioo a e ×ˢ D, f z * (ξ z.2 ^ 2 * u z)) ≤ ε * (2 * X + Y.toReal) + Cforce * F := by
    have hForce := hforce R hR t₀ x₀ E hEmeas hEB fcut hfcutMeas hfcutFinite
      U v hUrep h hcont htrace χ hχcont hχ0 hχ1 e he
    have h := caccioppoli_cutoff_source_bound hR hΩ.measurableSet f u
      hForce.2.2.1 hForce.2.2.2 hfcutSq
      (show 0 ≤ Cforce * R ^ β by positivity)
    simpa only [χ, one_pow, one_mul, F, β, mul_assoc] using h
  have hError (e : ℝ) (he : e ∈ Icc a t₀) :
      A * R ^ (-2 * s) * (∫ t in a..e, errorDensity t) ≤ A * M + A * T := by
    have hWeighted := caccioppoli_weighted_error_le (g := errorDensity) he hχcont hχ1
      herrorIntegrable
      (fun t => by dsimp [errorDensity, massDensity]; positivity)
    have hBound : A * R ^ (-2 * s) * (∫ t in a..e, χ t * errorDensity t) ≤
        A * R ^ (-2 * s) * (massReal + R ^ (d : ℝ) * tailReal) :=
      mul_le_mul_of_nonneg_left (hWeighted.trans_eq herrorIdentity)
        (mul_nonneg hA (Real.rpow_nonneg hR.le _))
    have hEq := caccioppoli_radius_error_factor (d := d) (s := s) (A := 0)
      (B := A) (M := massReal) (T := tailReal) hR
    simp only [zero_mul, zero_add] at hEq
    simpa only [χ, one_mul, hEq, M, T] using hBound
  have hCombined (e : ℝ) (he : e ∈ Icc a t₀) :
      trace e + (∫ t in a..e, form t) ≤ baseline + ε * (2 * X + Y.toReal) := by
    have hRaw := (hBalance a e (left_mem_Icc.mpr hab.le) he he.1 χ contDiff_const
      (fun t _ => hχ0 t)).2
    simp only [χ, one_mul, deriv_const, zero_mul, intervalIntegral.integral_zero, add_zero] at hRaw
    change trace e + (∫ t in a..e, form t) ≤
      trace a + (∫ z in Ioo a e ×ˢ D, f z * (ξ z.2 ^ 2 * u z)) +
        A * R ^ (-2 * s) * (∫ t in a..e, errorDensity t) at hRaw
    dsimp only [baseline]
    linarith only [hRaw, hSource e he, hError e he, (show trace a ≤ initialReal / 2 from hinitial)]
  obtain ⟨hXineq, hYineq⟩ := caccioppoli_endpoint_trace_energy hab.le
    (fun t _ => by dsimp [trace]; positivity) hFnonneg hCombined
    (by simpa only [χ, trace, one_pow, one_mul] using hAtt) hFormEnergy
  have hXY := caccioppoli_absorb hlambda hX0 ENNReal.toReal_nonneg
    (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)) hXineq hYineq
  obtain ⟨hinnerNormSq, hinnerEnergy⟩ := caccioppoli_ball_inner_bounds hR hab.le hEmeas
    hχcont hχ0 hχ1 measurableSet_Ioo Subset.rfl (fun _ _ => rfl) hu.2.2.2.1 U hUrep hcont htrace
  have hM : 0 ≤ M := by dsimp [M, massReal]; positivity
  have hT : 0 ≤ T := by dsimp [T, tailReal]; positivity
  have hF : 0 ≤ F := by dsimp [F, forceReal]; positivity
  have hG : 0 ≤ initialReal := sq_nonneg _
  let Dcoef : ℝ := 1 + A + Cforce
  have hBase : baseline ≤ Dcoef * (M + T + F + initialReal) := by
    have hAcoef : A ≤ Dcoef := by dsimp [Dcoef]; linarith only [hCforce.le]
    have hFcoef : Cforce ≤ Dcoef := by dsimp [Dcoef]; linarith only [hA]
    have hGcoef : (1 / 2 : ℝ) ≤ Dcoef := by dsimp [Dcoef]; linarith only [hA, hCforce.le]
    have hCosts := caccioppoli_coefficient_three hAcoef hAcoef hFcoef hM hT hF
    rw [mul_add]
    dsimp only [baseline]
    have hgCost := mul_le_mul_of_nonneg_right hGcoef hG
    linarith only [hCosts, hgCost]
  have hFinal : 2 * X + Y.toReal ≤ C * (M + T + F + initialReal) :=
    hXY.trans (by simpa only [C, Dcoef, A, mul_assoc] using
      mul_le_mul_of_nonneg_left hBase (by positivity))
  exact caccioppoli_initial_cost hC.le (by positivity) (by positivity) (by positivity)
    hmassLp.eLpNorm_lt_top htail.eLpNorm_lt_top hfnorm hg.eLpNorm_lt_top
    (mul_nonneg (by norm_num) hX0) hYfinite hinnerNormSq hinnerEnergy hFinal

/-- The zero-initial-data specialization on the same original time interval. -/
theorem publicWeak_mixed_ballCutoff_zeroInitial_caccioppoli_sq_finiteTail
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
        ∀ (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u f : SpaceTime d → ℝ),
          let t₀ : ℝ := R ^ (2 * s)
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          mixedLpNorm q r I D f < ∞ →
          MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict I) →
          HasInitialTrace D u (0 : Space d → ℝ) →
          (mixedLpNorm ∞ 2 I Bh u) ^ 2 +
              (∫⁻ t in I, fractionalEnergy s Bh Bh
                (fun x => u (t, x))) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let initialData := publicWeak_mixed_ballCutoff_initial_caccioppoli_sq_finiteTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let C : ℝ := Classical.choose initialData
  have hC : 0 < C := (Classical.choose_spec initialData).1
  have hmain := (Classical.choose_spec initialData).2
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR Ω hΩ K hK u f t₀ a I B D Bh hu hzero hfnorm htail hi
  have hestimate := hmain x₀ R hR Ω hΩ K hK u f (0 : Space d → ℝ)
    hu hzero hfnorm htail hi MemLp.zero
  have hzeroSquare : (0 : ℝ≥0∞) ^ 2 = 0 := by norm_num
  simp only [eLpNorm_zero, hzeroSquare, add_zero] at hestimate
  exact hestimate

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
