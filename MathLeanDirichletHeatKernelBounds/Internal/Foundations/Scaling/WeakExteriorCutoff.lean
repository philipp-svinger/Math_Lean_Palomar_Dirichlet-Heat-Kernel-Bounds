/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff

/-! Exterior source estimates for spatial localization of a weak solution. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

variable {d : ℕ}

/-- A point in the quarter ball sees the exterior of the half ball with a
uniform comparison to the radial tail weight. -/
theorem quarter_ball_exterior_weight_le (s : ℝ) (hs : 0 < s)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (x y : Space d) (hx : x ∈ ball x₀ (R / 4))
    (hy : y ∈ (ball x₀ (R / 2))ᶜ) :
    1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
      (2 : ℝ) ^ ((d : ℝ) + 2 * s) /
        ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) := by
  have hx' : ‖x - x₀‖ < R / 4 := by simpa [dist_eq_norm] using hx
  have hy' : R / 2 ≤ ‖y - x₀‖ := by
    have h : R / 2 ≤ dist y x₀ := le_of_not_gt hy
    simpa [dist_eq_norm] using h
  have htri : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    have h := dist_triangle y x x₀
    simpa only [dist_eq_norm, norm_sub_rev y x] using h
  have hdist : 0 < ‖x - y‖ := by
    have h : R / 4 ≤ ‖x - y‖ := by linarith
    linarith
  have hcomp : ‖y - x₀‖ ≤ 2 * ‖x - y‖ := by linarith
  have hm : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hpow := Real.rpow_le_rpow (norm_nonneg _) hcomp hm
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)] at hpow
  have hA : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hdist _
  have hB : 0 < ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (by linarith) _
  apply (div_le_div_iff₀ hA hB).2
  nlinarith

/-- The separated exterior weight is controlled by the actual ordinary-tail
integrand, uniformly across the quarter ball. -/
theorem quarter_ball_exterior_lintegral_le (s : ℝ) (hs : 0 < s)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Space d → ℝ) (x : Space d) (hx : x ∈ ball x₀ (R / 4)) :
    (∫⁻ y in (ball x₀ (R / 2))ᶜ,
      ENNReal.ofReal (|v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s)) *
        (∫⁻ y in (ball x₀ (R / 2))ᶜ,
          ENNReal.ofReal (|v y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
  have hA : 0 ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hB : 0 ≤ ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hw := quarter_ball_exterior_weight_le s hs x₀ R hR x y hx hy
  have hreal : |v y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s) ≤
      (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (|v y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) := by
    calc
      _ = |v y| * (1 / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
      _ ≤ |v y| * ((2 : ℝ) ^ ((d : ℝ) + 2 * s) /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (|v y| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) :=
      ENNReal.ofReal_le_ofReal hreal
    _ = _ := ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)

/-- The absolute exterior source integrand is bounded by the ordinary radial
tail integral, with a constant uniform in the quarter ball. -/
theorem exteriorCutoffSource_lintegral_le_tail_integral
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hs : 0 < s) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (η : Space d → ℝ) (hη : ∀ y, η y ∈ Set.Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d)
    (hx : x ∈ ball x₀ (R / 4)) :
    (∫⁻ y in (ball x₀ (R / 2))ᶜ,
      ENNReal.ofReal (|(1 - η y) * u (t, y) * (K t x y).toReal|)) ≤
      ENNReal.ofReal (Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s)) *
        (∫⁻ y in (ball x₀ (R / 2))ᶜ,
          ENNReal.ofReal (|u (t, y)| /
            ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hpow : 0 ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (by norm_num) _
  rw [ENNReal.ofReal_mul hΛ, mul_assoc]
  calc
    (∫⁻ y in (ball x₀ (R / 2))ᶜ,
      ENNReal.ofReal (|(1 - η y) * u (t, y) * (K t x y).toReal|)) ≤
        ENNReal.ofReal Λ *
          (∫⁻ y in (ball x₀ (R / 2))ᶜ,
            ENNReal.ofReal (|u (t, y)| /
              ‖x - y‖ ^ ((d : ℝ) + 2 * s))) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet.compl] with y hy
      have hxy : x ≠ y := by
        intro h
        have hw := quarter_ball_exterior_weight_le s hs x₀ R hR x y hx hy
        have hy' : R / 2 ≤ ‖y - x₀‖ := by
          simpa [dist_eq_norm] using (le_of_not_gt hy : R / 2 ≤ dist y x₀)
        have hx' : ‖x - x₀‖ < R / 4 := by simpa [dist_eq_norm] using hx
        rw [h] at hx'
        linarith
      have hk := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
      have hk0 : 0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg
      have hη0 : 0 ≤ 1 - η y := by have := (hη y).2; linarith
      have hη1 : 1 - η y ≤ 1 := by have := (hη y).1; linarith
      have hden : 0 ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_nonneg (norm_nonneg _) _
      have hfrac : 0 ≤ |u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
        div_nonneg (abs_nonneg _) hden
      rw [← ENNReal.ofReal_mul hΛ]
      apply ENNReal.ofReal_le_ofReal
      calc
        |(1 - η y) * u (t, y) * (K t x y).toReal| =
            (1 - η y) * |u (t, y)| * (K t x y).toReal := by
              simp only [abs_mul, abs_of_nonneg hη0, abs_of_nonneg hk0]
        _ ≤ |u (t, y)| * (K t x y).toReal := by
          have h := mul_le_mul_of_nonneg_right hη1 (abs_nonneg (u (t, y)))
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h hk0
        _ ≤ |u (t, y)| * (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
          mul_le_mul_of_nonneg_left hk (abs_nonneg _)
        _ = Λ * (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (quarter_ball_exterior_lintegral_le
        s hs x₀ R hR (fun y => u (t, y)) x hx) bot_le

/-- The real-valued source generated by deleting data outside `U`. -/
def exteriorCutoffSource (K : Kernel d) (U : Set (Space d))
    (η : Space d → ℝ) (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d) : ℝ :=
  ∫ y in Uᶜ, (1 - η y) * u (t, y) * (K t x y).toReal

/-- When the cutoff is one on `U`, the exterior integral is exactly the
full-space scalar source in the localization formula. -/
theorem exteriorCutoffSource_eq_integral (K : Kernel d) (U : Set (Space d))
    (η : Space d → ℝ) (hηU : ∀ y ∈ U, η y = 1)
    (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d) :
    exteriorCutoffSource K U η u t x =
      ∫ y, (1 - η y) * u (t, y) * (K t x y).toReal := by
  unfold exteriorCutoffSource
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  have hyU : y ∈ U := by simpa using hy
  simp [hηU y hyU]

/-- Exterior convergence gives full-space absolute convergence because the
source integrand vanishes wherever the cutoff equals one. -/
theorem exteriorCutoffSource_integrable_full (K : Kernel d)
    (U : Set (Space d)) (η : Space d → ℝ)
    (hU : MeasurableSet U)
    (hηU : ∀ y ∈ U, η y = 1)
    (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d)
    (hext : IntegrableOn
      (fun y => (1 - η y) * u (t, y) * (K t x y).toReal) Uᶜ volume) :
    Integrable (fun y => (1 - η y) * u (t, y) * (K t x y).toReal)
      volume := by
  have hzero : (fun y => (1 - η y) * u (t, y) * (K t x y).toReal) =ᵐ[
      (volume : Measure (Space d)).restrict U] 0 := by
    filter_upwards [ae_restrict_mem hU] with y hy
    simp [hηU y hy]
  have hinside : IntegrableOn
      (fun y => (1 - η y) * u (t, y) * (K t x y).toReal) U volume :=
    (integrable_zero _ _ _).congr hzero.symm
  have htotal := IntegrableOn.union hinside hext
  have htotal' : IntegrableOn
      (fun y => (1 - η y) * u (t, y) * (K t x y).toReal)
      Set.univ volume := by
    simpa only [Set.union_compl_self] using htotal
  simpa only [IntegrableOn, Measure.restrict_univ] using htotal'

/-- The exterior source is jointly a.e. measurable on the public time-space
region, using only the public a.e. measurable representative of the data. -/
theorem exteriorCutoffSource_aemeasurable {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (I : Set ℝ) (D U : Set (Space d))
    (η : Space d → ℝ) (hη : Measurable η)
    (u : SpaceTime d → ℝ)
    (hu : AEMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    AEMeasurable (fun z : SpaceTime d =>
      exteriorCutoffSource K U η u z.1 z.2)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
  let w := hu.mk u
  have hw : Measurable w := hu.measurable_mk
  have hKmeas : Measurable (fun z : SpaceTime d × Space d =>
      (K z.1.1 z.1.2 z.2).toReal) := by
    exact ENNReal.measurable_toReal.comp
      (hK.1.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  have hwmeas : Measurable (fun z : SpaceTime d × Space d =>
      w (z.1.1, z.2)) :=
    hw.comp (measurable_fst.fst.prodMk measurable_snd)
  have hF : Measurable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * w (z.1.1, z.2) * (K z.1.1 z.1.2 z.2).toReal) :=
    ((measurable_const.sub (hη.comp measurable_snd)).mul hwmeas).mul hKmeas
  have hFw : Measurable (fun z : SpaceTime d =>
      exteriorCutoffSource K U η w z.1 z.2) := by
    unfold exteriorCutoffSource
    exact (hF.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Space d)).restrict Uᶜ)).measurable
  have hsl := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) hu.ae_eq_mk
  have hEq : (fun z : SpaceTime d => exteriorCutoffSource K U η u z.1 z.2)
      =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
      (fun z => exteriorCutoffSource K U η w z.1 z.2) := by
    rw [spacetime_restrict_eq_prod]
    have hslPair : ∀ᵐ z ∂((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict D),
        ∀ᵐ y ∂(volume : Measure (Space d)), u (z.1, y) = w (z.1, y) := by
      exact (Measure.quasiMeasurePreserving_fst
        (μ := (volume : Measure ℝ).restrict I)
        (ν := (volume : Measure (Space d)).restrict D)).ae (by
        filter_upwards [hsl] with t ht
        simpa only [Measure.restrict_univ] using ht)
    filter_upwards [hslPair] with z hz
    unfold exteriorCutoffSource
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hz] with y hy
    simp only [hy]
  exact hFw.aemeasurable.restrict.congr hEq.symm

/-- At a time with a finite weighted tail, the separated exterior cutoff source
is an absolutely convergent Lebesgue integral at every point of the smaller domain. -/
theorem exteriorCutoffSource_integrable {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d)) (hD : Bornology.IsBounded D)
    (hU : MeasurableSet U) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (η : Space d → ℝ) (hηmeas : Measurable η)
    (hη : ∀ y, η y ∈ Set.Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) (t : ℝ)
    (hu : AEMeasurable (fun y => u (t, y))
      ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s (fun y => u (t, y)) < ∞) :
    ∀ x ∈ D, IntegrableOn
      (fun y => (1 - η y) * u (t, y) * (K t x y).toReal) Uᶜ volume := by
  intro x hx
  have hbase := separated_exterior_tail_integrable hd s hs D U hD hU δ hδ
    hsep (fun y => u (t, y)) hu hutail x hx
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hmeas : AEStronglyMeasurable
      (fun y => (1 - η y) * u (t, y) * (K t x y).toReal)
      ((volume : Measure (Space d)).restrict Uᶜ) := by
    apply AEMeasurable.aestronglyMeasurable
    exact ((measurable_const.sub hηmeas).aemeasurable.mul hu).mul
      ((kernel_toReal_measurable_fixedTime hK t).comp
        (measurable_const.prodMk measurable_id)).aemeasurable.restrict
  apply Integrable.mono (hbase.const_mul Λ) hmeas
  filter_upwards [ae_restrict_mem hU.compl] with y hy
  have hxy : x ≠ y := by
    intro h
    have hdist := hsep x hx y hy
    simp [h] at hdist
    linarith
  have hk := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
  have hk0 : 0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg
  have hη0 : 0 ≤ 1 - η y := by have := (hη y).2; linarith
  have hη1 : 1 - η y ≤ 1 := by have := (hη y).1; linarith
  have hden : 0 ≤ ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hfrac : 0 ≤ |u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    div_nonneg (abs_nonneg _) hden
  calc
    ‖(1 - η y) * u (t, y) * (K t x y).toReal‖ =
        (1 - η y) * |u (t, y)| * (K t x y).toReal := by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη0,
            abs_of_nonneg hk0]
    _ ≤ |u (t, y)| * (K t x y).toReal := by
      have h := mul_le_mul_of_nonneg_right hη1 (abs_nonneg (u (t, y)))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h hk0
    _ ≤ |u (t, y)| * (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
      mul_le_mul_of_nonneg_left hk (abs_nonneg _)
    _ = Λ * (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
    _ = ‖Λ * (|u (t, y)| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))‖ := by
      simp only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hΛ hfrac)]

/-- Real-valued exterior source bound at a time with a finite ordinary radial
tail integral. The cutoff may vary outside the half ball. -/
theorem exteriorCutoffSource_abs_le_tail_integral
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hs : 0 < s) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (η : Space d → ℝ) (hη : ∀ y, η y ∈ Set.Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d)
    (hx : x ∈ ball x₀ (R / 4))
    (hsource : IntegrableOn
      (fun y => (1 - η y) * u (t, y) * (K t x y).toReal)
      (ball x₀ (R / 2))ᶜ volume)
    (hrad : (∫⁻ y in (ball x₀ (R / 2))ᶜ,
        ENNReal.ofReal (|u (t, y)| /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) < ∞) :
    |exteriorCutoffSource K (ball x₀ (R / 2)) η u t x| ≤
      Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (∫⁻ y in (ball x₀ (R / 2))ᶜ,
          ENNReal.ofReal (|u (t, y)| /
            ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))).toReal := by
  let g : Space d → ℝ := fun y =>
    (1 - η y) * u (t, y) * (K t x y).toReal
  have habs : IntegrableOn (fun y => |g y|) (ball x₀ (R / 2))ᶜ volume :=
    hsource.abs
  have hnonneg : 0 ≤ᵐ[(volume : Measure (Space d)).restrict
      (ball x₀ (R / 2))ᶜ] (fun y => |g y|) :=
    Filter.Eventually.of_forall (fun y => abs_nonneg (g y))
  have heq := ofReal_integral_eq_lintegral_ofReal habs hnonneg
  have hbound := exteriorCutoffSource_lintegral_le_tail_integral
    hs hK hlambda hLambda x₀ R hR η hη u t x hx
  have hC : 0 ≤ Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) :=
    mul_nonneg (le_trans hlambda.le hLambda)
      (Real.rpow_nonneg (by norm_num) _)
  have htop : ENNReal.ofReal (Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s)) *
      (∫⁻ y in (ball x₀ (R / 2))ᶜ,
        ENNReal.ofReal (|u (t, y)| /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hrad).ne
  have hreal := ENNReal.toReal_mono htop hbound
  rw [← heq] at hreal
  simp only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnonneg),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hreal
  exact (abs_integral_le_integral_abs (f := g)
    (μ := (volume : Measure (Space d)).restrict (ball x₀ (R / 2))ᶜ)).trans
    (by simpa only [exteriorCutoffSource] using hreal)

/-- At a time with finite public weighted tail, the source is bounded by the
ordinary tail at the half-ball radius, with the expected inverse radius factor. -/
theorem exteriorCutoffSource_abs_le_tail
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (η : Space d → ℝ) (hη : ∀ y, η y ∈ Set.Icc (0 : ℝ) 1)
    (u : SpaceTime d → ℝ) (t : ℝ) (x : Space d)
    (hx : x ∈ ball x₀ (R / 4))
    (hsource : IntegrableOn
      (fun y => (1 - η y) * u (t, y) * (K t x y).toReal)
      (ball x₀ (R / 2))ᶜ volume)
    (hfin : weightedTailNorm s (fun y => u (t, y)) < ∞) :
    |exteriorCutoffSource K (ball x₀ (R / 2)) η u t x| ≤
      Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        ((R / 2) ^ (2 * s))⁻¹ * (tail s (R / 2) x₀ u t).toReal := by
  have hr : 0 < R / 2 := by linarith
  have hsep : ∀ z ∈ ({x₀} : Set (Space d)),
      ∀ y ∈ (ball x₀ (R / 2))ᶜ, R / 2 ≤ ‖z - y‖ := by
    intro z hz y hy
    have hz' : z = x₀ := Set.mem_singleton_iff.mp hz
    subst z
    have h : R / 2 ≤ dist y x₀ := le_of_not_gt hy
    simpa only [dist_eq_norm, norm_sub_rev] using h
  have hrad := separated_exterior_tail_finite hd s hs
    {x₀} (ball x₀ (R / 2)) Bornology.isBounded_singleton
    isOpen_ball.measurableSet (R / 2) hr hsep
    (fun y => u (t, y)) hfin x₀ (Set.mem_singleton x₀)
  have hreal := exteriorCutoffSource_abs_le_tail_integral hs hK hlambda
    hLambda x₀ R hR η hη u t x hx hsource
    (by simpa only [norm_sub_rev x₀] using hrad)
  have hp : 0 < (R / 2) ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have heq : (tail s (R / 2) x₀ u t).toReal =
      (R / 2) ^ (2 * s) *
        (∫⁻ y in (ball x₀ (R / 2))ᶜ,
          ENNReal.ofReal (|u (t, y)| /
            ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))).toReal := by
    unfold tail
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le]
  have hradEq :
      (∫⁻ y in (ball x₀ (R / 2))ᶜ,
        ENNReal.ofReal (|u (t, y)| /
          ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))).toReal =
      ((R / 2) ^ (2 * s))⁻¹ * (tail s (R / 2) x₀ u t).toReal := by
    rw [heq]
    field_simp
  calc
    _ ≤ Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (∫⁻ y in (ball x₀ (R / 2))ᶜ,
          ENNReal.ofReal (|u (t, y)| /
            ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))).toReal := hreal
    _ = _ := by rw [hradEq]; ring

/-- The half-radius inverse factor is exactly an `R⁻²ˢ` factor. -/
theorem half_radius_tail_scale (s R : ℝ) (hR : 0 < R) :
    ((R / 2) ^ (2 * s))⁻¹ =
      (2 : ℝ) ^ (2 * s) * R ^ (-(2 * s)) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  rw [Real.div_rpow hR.le htwo.le, inv_div, Real.rpow_neg hR.le]
  ring

/-- The public space-time measurability and weighted-tail clauses provide the
slice inputs for the separated exterior source at almost every time. -/
theorem IsWeakSolution.exteriorCutoffSource_integrable_ae
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (I : Set ℝ) (D₀ D U : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (hD : Bornology.IsBounded D) (hU : MeasurableSet U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (η : Space d → ℝ) (hηmeas : Measurable η)
    (hη : ∀ y, η y ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ x ∈ D,
      IntegrableOn (fun y => (1 - η y) * u (t, y) * (K t x y).toReal)
        Uᶜ volume := by
  rcases hsol with ⟨_, _, _, hmeasU, _, _, _, _, htail, _⟩
  let ha := hmeasU.aemeasurable
  let w := ha.mk u
  have hw : Measurable w := ha.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ)
    ha.ae_eq_mk
  have htailMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y)))
      ((volume : Measure ℝ).restrict I) := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hsl] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[volume] (fun y => w (t, y)) := by
      change ∀ᵐ y ∂volume, u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have htailAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' htailMeas htail.ne
  filter_upwards [hsl, htailAE] with t hslice ht
  have hut : AEMeasurable (fun y => u (t, y))
      ((volume : Measure (Space d)).restrict Uᶜ) := by
    have hwt : Measurable (fun y => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    apply hwt.aemeasurable.restrict.congr
    have hslice' : (fun y => w (t, y)) =ᵐ[volume]
        (fun y => u (t, y)) := by
      change ∀ᵐ y ∂volume, w (t, y) = u (t, y)
      simpa only [Measure.restrict_univ] using hslice.mono (fun y hy => hy.symm)
    exact ae_restrict_of_ae hslice'
  exact exteriorCutoffSource_integrable hd hs hK hlambda hLambda D U hD hU
    δ hδ hsep η hηmeas hη u t hut ht

/-- Public weak-solution data have the uniform ordinary-tail bound for a ball
cutoff at almost every time, including times when the tail is not uniformly
bounded across the interval. -/
theorem IsWeakSolution.exteriorCutoffSource_abs_le_tail_ae
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ ball x₀ (R / 4),
        |exteriorCutoffSource K (ball x₀ (R / 2))
          (ballCutoff x₀ R hR) u t x| ≤
          Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
            ((R / 2) ^ (2 * s))⁻¹ *
              (tail s (R / 2) x₀ u t).toReal := by
  have hsource := IsWeakSolution.exteriorCutoffSource_integrable_ae
    hd hs hK hlambda hLambda I D₀ (ball x₀ (R / 4))
    (ball x₀ (R / 2)) u f hsol isBounded_ball
    isOpen_ball.measurableSet (R / 4) (by positivity)
    (by
      intro x hx y hy
      have hx' : dist x x₀ < R / 4 := hx
      have hy' : R / 2 ≤ dist y x₀ := le_of_not_gt hy
      have htri := dist_triangle y x x₀
      simp only [dist_eq_norm, norm_sub_rev y x] at hx' hy' htri ⊢
      linarith)
    (ballCutoff x₀ R hR)
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
    (ballCutoff_mem_Icc x₀ R hR)
  rcases hsol with ⟨_, _, _, hmeasU, _, _, _, _, htail, _⟩
  let ha := hmeasU.aemeasurable
  let w := ha.mk u
  have hw : Measurable w := ha.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ)
    ha.ae_eq_mk
  have htailMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y)))
      ((volume : Measure ℝ).restrict I) := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hsl] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[volume] (fun y => w (t, y)) := by
      change ∀ᵐ y ∂volume, u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have htailAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' htailMeas htail.ne
  filter_upwards [hsource, htailAE] with t hsrc hfin
  intro x hx
  exact exteriorCutoffSource_abs_le_tail hd hs hK hlambda hLambda
    x₀ R hR (ballCutoff x₀ R hR) (ballCutoff_mem_Icc x₀ R hR)
    u t x hx (hsrc x hx) hfin

/-- Explicit uniform `R⁻²ˢ` form of the public ball-cutoff source estimate. -/
theorem IsWeakSolution.exteriorCutoffSource_abs_le_Rpow_tail_ae
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ ball x₀ (R / 4),
        |exteriorCutoffSource K (ball x₀ (R / 2))
          (ballCutoff x₀ R hR) u t x| ≤
          (Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
            (2 : ℝ) ^ (2 * s)) * R ^ (-(2 * s)) *
              (tail s (R / 2) x₀ u t).toReal := by
  filter_upwards [IsWeakSolution.exteriorCutoffSource_abs_le_tail_ae
    hd hs hK hlambda hLambda I D₀ u f hsol x₀ R hR] with t ht
  intro x hx
  calc
    _ ≤ Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        ((R / 2) ^ (2 * s))⁻¹ * (tail s (R / 2) x₀ u t).toReal := ht x hx
    _ = _ := by rw [half_radius_tail_scale s R hR]; ring

/-- The nonnegative exterior source formed from `|u|` has the same radial
tail bound. It controls the absolute cross integrand in localization. -/
theorem IsWeakSolution.exteriorCutoffAbsSource_abs_le_tail_ae
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ ball x₀ (R / 4),
        IntegrableOn (fun y =>
          (1 - ballCutoff x₀ R hR y) * |u (t, y)| * (K t x y).toReal)
          (ball x₀ (R / 2))ᶜ volume ∧
        |exteriorCutoffSource K (ball x₀ (R / 2))
          (ballCutoff x₀ R hR) (fun z => |u z|) t x| ≤
          Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
            ((R / 2) ^ (2 * s))⁻¹ *
              (tail s (R / 2) x₀ u t).toReal := by
  have hsource := IsWeakSolution.exteriorCutoffSource_integrable_ae
    hd hs hK hlambda hLambda I D₀ (ball x₀ (R / 4))
    (ball x₀ (R / 2)) u f hsol isBounded_ball
    isOpen_ball.measurableSet (R / 4) (by positivity)
    (by
      intro x hx y hy
      have hx' : dist x x₀ < R / 4 := hx
      have hy' : R / 2 ≤ dist y x₀ := le_of_not_gt hy
      have htri := dist_triangle y x x₀
      simp only [dist_eq_norm, norm_sub_rev y x] at hx' hy' htri ⊢
      linarith)
    (ballCutoff x₀ R hR)
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
    (ballCutoff_mem_Icc x₀ R hR)
  rcases hsol with ⟨_, _, _, hmeasU, _, _, _, _, htail, _⟩
  let ha := hmeasU.aemeasurable
  let w := ha.mk u
  have hw : Measurable w := ha.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ)
    ha.ae_eq_mk
  have htailMeas : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y)))
      ((volume : Measure ℝ).restrict I) := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hsl] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[volume] (fun y => w (t, y)) := by
      change ∀ᵐ y ∂volume, u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have htailAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' htailMeas htail.ne
  filter_upwards [hsource, htailAE] with t hsrc hfin
  intro x hx
  have hη : ∀ y, ballCutoff x₀ R hR y ∈ Set.Icc (0 : ℝ) 1 :=
    ballCutoff_mem_Icc x₀ R hR
  have hsrcAbs : IntegrableOn (fun y =>
      (1 - ballCutoff x₀ R hR y) * |u (t, y)| * (K t x y).toReal)
      (ball x₀ (R / 2))ᶜ volume := by
    apply (hsrc x hx).abs.congr
    filter_upwards [] with y
    simp only [abs_mul, abs_of_nonneg (by have := (hη y).2; linarith :
      0 ≤ 1 - ballCutoff x₀ R hR y),
      abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (K t x y).toReal)]
  refine ⟨hsrcAbs, ?_⟩
  simpa [tail, abs_abs] using exteriorCutoffSource_abs_le_tail
    hd hs hK hlambda hLambda x₀ R hR (ballCutoff x₀ R hR) hη
    (fun z => |u z|) t x hx hsrcAbs (by
      simpa only [weightedTailNorm, abs_abs] using hfin)

/-- A merely `Lᵖ` ordinary tail controls the spatial essential supremum of
the exterior source in `Lᵖ` time. This uses the public a.e. measurable data. -/
theorem IsWeakSolution.exteriorCutoffSource_mixedLpNorm_le
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    mixedLpNorm p ∞ I (ball x₀ (R / 4))
      (fun z => exteriorCutoffSource K (ball x₀ (R / 2))
        (ballCutoff x₀ R hR) u z.1 z.2) ≤
      ENNReal.ofReal ((Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (2 : ℝ) ^ (2 * s)) * R ^ (-(2 * s))) *
        eLpNorm (tail s (R / 2) x₀ u) p
          ((volume : Measure ℝ).restrict I) := by
  let D : Set (Space d) := ball x₀ (R / 4)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (ball x₀ (R / 2))
      (ballCutoff x₀ R hR) u z.1 z.2
  let C : ℝ := (Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
    (2 : ℝ) ^ (2 * s)) * R ^ (-(2 * s))
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb := IsWeakSolution.exteriorCutoffSource_abs_le_Rpow_tail_ae
    hd hs hK hlambda hLambda I D₀ u f hsol x₀ R hR
  rcases hsol with ⟨_, _, _, hmeasU, _, _, _, _, _, _⟩
  have ha : AEMeasurable F
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    exteriorCutoffSource_aemeasurable hK I D (ball x₀ (R / 2))
      (ballCutoff x₀ R hR)
      (ballCutoff_contDiff x₀ R hR).continuous.measurable u
      hmeasU.aemeasurable
  let G := ha.mk F
  have hG : Measurable G := ha.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict ha.ae_eq_mk
  have hmeasTime : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => G (t, x)) ∞
        ((volume : Measure (Space d)).restrict D))
      ((volume : Measure ℝ).restrict I) :=
    (measurable_spatial_eLpNorm ∞ D G hG).aestronglyMeasurable.restrict
  have htime : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      eLpNorm (fun x => G (t, x)) ∞
        ((volume : Measure (Space d)).restrict D) ≤
        ENNReal.ofReal C * tail s (R / 2) x₀ u t := by
    filter_upwards [hsl, hb] with t heq hbt
    have hslice : AEStronglyMeasurable (fun x => G (t, x))
        ((volume : Measure (Space d)).restrict D) := by
      have hm : Measurable (fun x : Space d => G (t, x)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      exact hm.aestronglyMeasurable.restrict
    have hsp : eLpNorm (fun x => G (t, x)) ∞
        ((volume : Measure (Space d)).restrict D) ≤
          ENNReal.ofReal (C * (tail s (R / 2) x₀ u t).toReal) := by
      rw [eLpNorm_exponent_top hslice, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [heq, ae_restrict_mem isOpen_ball.measurableSet] with x hxe hx
      change F (t, x) = G (t, x) at hxe
      rw [← hxe, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa only [C, F, D] using hbt x hx)
    calc
      _ ≤ ENNReal.ofReal (C * (tail s (R / 2) x₀ u t).toReal) := hsp
      _ = ENNReal.ofReal C * ENNReal.ofReal
          (tail s (R / 2) x₀ u t).toReal := ENNReal.ofReal_mul hC
      _ ≤ _ := mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le bot_le
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul''
    (g := tail s (R / 2) x₀ u) (c := ENNReal.ofReal C) p hmeasTime
    (by simpa only [eNorm_eq_self] using htime)
  have hcongr := mixedLpNorm_congr_ae p ∞ I D ha.ae_eq_mk
  rw [hcongr]
  exact hnorm

/-- In the finite-interval regime used by the localization adapter, an `Lᵖ`
ordinary tail with `p ≥ 2` gives an `Lᵖ_t L∞_x` exterior source. -/
theorem IsWeakSolution.exteriorCutoffSource_mixedLpNorm_lt_top
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (_hp : 2 ≤ p)
    (I : Set ℝ) (_hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
        ((volume : Measure ℝ).restrict I) < ∞) :
    mixedLpNorm p ∞ I (ball x₀ (R / 4))
      (fun z => exteriorCutoffSource K (ball x₀ (R / 2))
        (ballCutoff x₀ R hR) u z.1 z.2) < ∞ := by
  exact lt_of_le_of_lt
    (IsWeakSolution.exteriorCutoffSource_mixedLpNorm_le
      hd hs hK hlambda hLambda p I D₀ u f hsol x₀ R hR)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)

/-- The absolute-value exterior source is also in `Lᵖ_t L∞_x`. Its
nonnegative integrand is the majorant needed for the cross-pair proof. -/
theorem IsWeakSolution.exteriorCutoffAbsSource_mixedLpNorm_lt_top
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
        ((volume : Measure ℝ).restrict I) < ∞) :
    mixedLpNorm p ∞ I (ball x₀ (R / 4))
      (fun z => exteriorCutoffSource K (ball x₀ (R / 2))
        (ballCutoff x₀ R hR) (fun z => |u z|) z.1 z.2) < ∞ := by
  let D : Set (Space d) := ball x₀ (R / 4)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (ball x₀ (R / 2))
      (ballCutoff x₀ R hR) (fun z => |u z|) z.1 z.2
  let C : ℝ := (Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
    (2 : ℝ) ^ (2 * s)) * R ^ (-(2 * s))
  have hC : 0 ≤ C := by
    dsimp [C]
    have : 0 ≤ Λ := le_trans hlambda.le hLambda
    positivity
  have hb := IsWeakSolution.exteriorCutoffAbsSource_abs_le_tail_ae
    hd hs hK hlambda hLambda I D₀ u f hsol x₀ R hR
  have hb' : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ D, |F (t, x)| ≤ C * (tail s (R / 2) x₀ u t).toReal := by
    filter_upwards [hb] with t ht x hx
    have h := (ht x hx).2
    dsimp only [C, F, D]
    rw [half_radius_tail_scale s R hR] at h
    convert h using 1; ring
  have humeas := hsol.2.2.2.1
  have huabs : AEMeasurable (fun z : SpaceTime d => |u z|)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
    by simpa only [Real.norm_eq_abs] using humeas.norm.aemeasurable
  have ha : AEMeasurable F
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    exteriorCutoffSource_aemeasurable hK I D (ball x₀ (R / 2))
      (ballCutoff x₀ R hR)
      (ballCutoff_contDiff x₀ R hR).continuous.measurable
      (fun z => |u z|) huabs
  let G := ha.mk F
  have hG : Measurable G := ha.measurable_mk
  have hsl := ae_slices_of_ae_spacetime_restrict ha.ae_eq_mk
  have hmeasTime : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => G (t, x)) ∞
        ((volume : Measure (Space d)).restrict D))
      ((volume : Measure ℝ).restrict I) :=
    (measurable_spatial_eLpNorm ∞ D G hG).aestronglyMeasurable.restrict
  have htime : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      eLpNorm (fun x => G (t, x)) ∞
        ((volume : Measure (Space d)).restrict D) ≤
        ENNReal.ofReal C * tail s (R / 2) x₀ u t := by
    filter_upwards [hsl, hb'] with t heq hbt
    have hslice : AEStronglyMeasurable (fun x => G (t, x))
        ((volume : Measure (Space d)).restrict D) := by
      have hm : Measurable (fun x : Space d => G (t, x)) :=
        hG.comp (measurable_const.prodMk measurable_id)
      exact hm.aestronglyMeasurable.restrict
    have hsp : eLpNorm (fun x => G (t, x)) ∞
        ((volume : Measure (Space d)).restrict D) ≤
          ENNReal.ofReal (C * (tail s (R / 2) x₀ u t).toReal) := by
      rw [eLpNorm_exponent_top hslice, eLpNormEssSup_eq_essSup_eNorm]
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [heq, ae_restrict_mem isOpen_ball.measurableSet] with x hxe hx
      change F (t, x) = G (t, x) at hxe
      rw [← hxe, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hbt x hx)
    calc
      _ ≤ ENNReal.ofReal (C * (tail s (R / 2) x₀ u t).toReal) := hsp
      _ = ENNReal.ofReal C * ENNReal.ofReal
          (tail s (R / 2) x₀ u t).toReal := ENNReal.ofReal_mul hC
      _ ≤ _ := mul_le_mul_of_nonneg_left ENNReal.ofReal_toReal_le bot_le
  have hnorm := eLpNorm_le_mul_eLpNorm_of_ae_le_mul''
    (g := tail s (R / 2) x₀ u) (c := ENNReal.ofReal C) p hmeasTime
    (by simpa only [eNorm_eq_self] using htime)
  have hcongr := mixedLpNorm_congr_ae p ∞ I D ha.ae_eq_mk
  rw [hcongr]
  exact lt_of_le_of_lt hnorm
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)

/-- A space-time equality lifts to both endpoints of a separated cross pair. -/
private theorem ae_spacetime_cross_of_ae
    (I : Set ℝ) (D U : Set (Space d))
    {v w : SpaceTime d → ℝ}
    (h : v =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] w) :
    ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ),
      v (z.1.1, z.1.2) = w (z.1.1, z.1.2) ∧
        v (z.1.1, z.2) = w (z.1.1, z.2) := by
  let μ := (volume : Measure ℝ).restrict I
  let νD := (volume : Measure (Space d)).restrict D
  let νE := (volume : Measure (Space d)).restrict Uᶜ
  let ν := (volume : Measure (Space d))
  have hfull : ∀ᵐ z ∂μ.prod (ν.prod ν),
      v (z.1, z.2.1) = w (z.1, z.2.1) ∧
        v (z.1, z.2.2) = w (z.1, z.2.2) := by
    have h' := ae_spacetime_pair_of_ae_spacetime_restrict I h
    simpa only [μ, ν, spacetime_pair_volume_eq_prod,
      ← Measure.prod_restrict I Set.univ, Measure.restrict_univ] using h'
  have hcross : ∀ᵐ z ∂μ.prod (νD.prod νE),
      v (z.1, z.2.1) = w (z.1, z.2.1) ∧
        v (z.1, z.2.2) = w (z.1, z.2.2) := by
    exact (ae_mono (Measure.prod_mono le_rfl
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))) hfull
  have hassoc := MeasureTheory.measurePreserving_prodAssoc μ νD νE
  have hcross' : ∀ᵐ z ∂(μ.prod νD).prod νE,
      v (z.1.1, z.1.2) = w (z.1.1, z.1.2) ∧
        v (z.1.1, z.2) = w (z.1.1, z.2) := by
    simpa [MeasurableEquiv.prodAssoc] using
      hassoc.quasiMeasurePreserving.ae hcross
  simpa only [μ, νD, νE, ← spacetime_restrict_eq_prod] using hcross'

/-- Fubini turns an integrable absolute exterior source/test pairing into
integrability of the ordered cross-pair integrand. -/
private theorem exteriorCutoff_abs_cross_integrable_of_source
    (K : Kernel d) (I : Set ℝ) (D U : Set (Space d))
    (hI : MeasurableSet I) (hD : MeasurableSet D)
    (η : Space d → ℝ) (hη : ∀ y, η y ≤ 1)
    (u φ : SpaceTime d → ℝ)
    (hsrc : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ D, IntegrableOn (fun y =>
        (1 - η y) * |u (t, y)| * (K t x y).toReal) Uᶜ volume)
    (hmeas : AEStronglyMeasurable
      (fun z : SpaceTime d × Space d =>
        (1 - η z.2) * |u (z.1.1, z.2)| *
          (K z.1.1 z.1.2 z.2).toReal * |φ z.1|)
      (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ)))
    (hpair : Integrable (fun z : SpaceTime d =>
      exteriorCutoffSource K U η (fun z => |u z|) z.1 z.2 * |φ z|)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * |u (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |φ z.1|)
      (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ)) := by
  let μ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let ν : Measure (Space d) :=
    (volume : Measure (Space d)).restrict Uᶜ
  let H : (SpaceTime d × Space d) → ℝ := fun z =>
    (1 - η z.2) * |u (z.1.1, z.2)| *
      (K z.1.1 z.1.2 z.2).toReal * |φ z.1|
  have hsrcμ : ∀ᵐ z ∂μ, Integrable (fun y =>
      (1 - η y) * |u (z.1, y)| * (K z.1 z.2 y).toReal) ν := by
    have ht : ∀ᵐ z ∂μ, ∀ x ∈ D, IntegrableOn (fun y =>
        (1 - η y) * |u (z.1, y)| * (K z.1 x y).toReal) Uᶜ volume := by
      change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), _
      rw [spacetime_restrict_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae hsrc
    filter_upwards [ht, ae_restrict_mem (hI.prod hD)] with z hzt hz
    exact hzt z.2 hz.2
  have hsections : ∀ᵐ z ∂μ, Integrable (fun y => H (z, y)) ν := by
    filter_upwards [hsrcμ] with z hz
    exact hz.mul_const |φ z|
  have hnorm : (fun z => ∫ y, ‖H (z, y)‖ ∂ν) =ᵐ[μ]
      (fun z => exteriorCutoffSource K U η (fun z => |u z|) z.1 z.2 *
        |φ z|) := by
    filter_upwards [hsrcμ] with z _
    have hH : ∀ y, 0 ≤ H (z, y) := by
      intro y
      dsimp [H]
      have hηy : 0 ≤ 1 - η y := by linarith [hη y]
      positivity
    simp only [Real.norm_eq_abs, abs_of_nonneg (hH _)]
    change (∫ y, ((1 - η y) * |u (z.1, y)| *
      (K z.1 z.2 y).toReal) * |φ z| ∂ν) = _
    rw [integral_mul_const]
    rfl
  have houter : Integrable (fun z => ∫ y, ‖H (z, y)‖ ∂ν) μ :=
    hpair.congr hnorm.symm
  exact (integrable_prod_iff hmeas).2 ⟨hsections, houter⟩

/-- The absolute exterior correction is integrable as an ordered cross
pair whenever its positive source pairs integrably with the public test. -/
theorem IsWeakSolution.exteriorCutoff_abs_cross_integrable
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (I : Set ℝ) (D₀ D U : Set (Space d))
    (u f φ φt : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (hD : MeasurableSet D)
    (htest : IsWeakTestFunction s I D φ φt)
    (η : Space d → ℝ) (hη : Measurable η)
    (hηle : ∀ y, η y ≤ 1)
    (hsrc : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ D, IntegrableOn (fun y =>
        (1 - η y) * |u (t, y)| * (K t x y).toReal) Uᶜ volume)
    (hpair : Integrable (fun z : SpaceTime d =>
      exteriorCutoffSource K U η (fun z => |u z|) z.1 z.2 * |φ z|)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * |u (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |φ z.1|)
      (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ)) := by
  let m : Measure (SpaceTime d × Space d) :=
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
      ((volume : Measure (Space d)).restrict Uᶜ)
  let H : SpaceTime d × Space d → ℝ := fun z =>
    (1 - η z.2) * |u (z.1.1, z.2)| *
      (K z.1.1 z.1.2 z.2).toReal * |φ z.1|
  let v := hsol.2.2.2.1.aemeasurable.mk u
  let ψ := htest.1.1.aestronglyMeasurable.aemeasurable.mk φ
  have hv : Measurable v := hsol.2.2.2.1.aemeasurable.measurable_mk
  have hψ : Measurable ψ :=
    htest.1.1.aestronglyMeasurable.aemeasurable.measurable_mk
  have huEq := ae_spacetime_cross_of_ae I D U
    hsol.2.2.2.1.aemeasurable.ae_eq_mk
  have hφEq := ae_spacetime_cross_of_ae I D U
    htest.1.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hKm : Measurable (fun z : SpaceTime d × Space d =>
      (K z.1.1 z.1.2 z.2).toReal) :=
    ENNReal.measurable_toReal.comp
      (hK.1.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  have hHm : Measurable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * |v (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |ψ z.1|) := by
    have hvm : Measurable (fun z : SpaceTime d × Space d =>
        |v (z.1.1, z.2)|) := by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        (hv.comp (measurable_fst.fst.prodMk measurable_snd)).norm
    have hψm : Measurable (fun z : SpaceTime d × Space d =>
        |ψ z.1|) := by
      simpa only [Real.norm_eq_abs, Function.comp_apply] using
        (hψ.comp measurable_fst).norm
    exact (((measurable_const.sub (hη.comp measurable_snd)).mul
      hvm).mul hKm).mul hψm
  have hEq : H =ᵐ[m] (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * |v (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |ψ z.1|) := by
    filter_upwards [huEq, hφEq] with z hu hφz
    dsimp [H, v, ψ]
    rw [hu.2, hφz.1]
  have hmeas : AEStronglyMeasurable H m :=
    hHm.aestronglyMeasurable.congr hEq.symm
  exact exteriorCutoff_abs_cross_integrable_of_source K I D U hsol.1.measurableSet
    hD η hηle u φ hsrc hmeas hpair

/-- Reassociating the ordered cross region gives the time/spatial-pair
measure used by the public weak equation's triple clause. -/
theorem exteriorCutoff_abs_cross_integrable_triple
    (K : Kernel d) (I : Set ℝ) (D U : Set (Space d))
    (η : Space d → ℝ) (u φ : SpaceTime d → ℝ)
    (hcross : Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * |u (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |φ z.1|)
      (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ))) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (1 - η z.2.2) * |u (z.1, z.2.2)| *
        (K z.1 z.2.1 z.2.2).toReal * |φ (z.1, z.2.1)|)
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ (D ×ˢ Uᶜ))) := by
  let μ := (volume : Measure ℝ).restrict I
  let νD := (volume : Measure (Space d)).restrict D
  let νE := (volume : Measure (Space d)).restrict Uᶜ
  have hcross' : Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * |u (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |φ z.1|)
      ((μ.prod νD).prod νE) := by
    simpa only [μ, νD, νE, ← spacetime_restrict_eq_prod] using hcross
  have hassoc := MeasureTheory.measurePreserving_prodAssoc μ νD νE
  have htri := (hassoc.symm MeasurableEquiv.prodAssoc).integrable_comp_of_integrable
    hcross'
  have hm : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ (D ×ˢ Uᶜ)) = μ.prod (νD.prod νE) := by
    rw [spacetime_pair_volume_eq_prod, ← Measure.prod_restrict I (D ×ˢ Uᶜ),
      ← space_pair_volume_eq_prod, space_pair_restrict_eq_prod]
  rw [hm]
  convert htri using 1
  funext z
  rfl

/-- The signed exterior correction is integrable on the ordered cross region
when the absolute source estimate supplies its majorant. -/
theorem IsWeakSolution.exteriorCutoff_signed_cross_integrable
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (I : Set ℝ) (D₀ D U : Set (Space d))
    (u f φ φt : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (htest : IsWeakTestFunction s I D φ φt)
    (η : Space d → ℝ) (hη : Measurable η)
    (hηle : ∀ y, η y ≤ 1)
    (hcross : Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * |u (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |φ z.1|)
      (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ))) :
    Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * u (z.1.1, z.2) *
        (K z.1.1 z.1.2 z.2).toReal * φ z.1)
      (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ)) := by
  let m : Measure (SpaceTime d × Space d) :=
    ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
      ((volume : Measure (Space d)).restrict Uᶜ)
  let v := hsol.2.2.2.1.aemeasurable.mk u
  let ψ := htest.1.1.aestronglyMeasurable.aemeasurable.mk φ
  have hv : Measurable v := hsol.2.2.2.1.aemeasurable.measurable_mk
  have hψ : Measurable ψ :=
    htest.1.1.aestronglyMeasurable.aemeasurable.measurable_mk
  have huEq := ae_spacetime_cross_of_ae I D U
    hsol.2.2.2.1.aemeasurable.ae_eq_mk
  have hφEq := ae_spacetime_cross_of_ae I D U
    htest.1.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hKm : Measurable (fun z : SpaceTime d × Space d =>
      (K z.1.1 z.1.2 z.2).toReal) :=
    ENNReal.measurable_toReal.comp
      (hK.1.comp (measurable_fst.fst.prodMk
        (measurable_fst.snd.prodMk measurable_snd)))
  have hmeas : Measurable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * v (z.1.1, z.2) *
        (K z.1.1 z.1.2 z.2).toReal * ψ z.1) := by
    exact (((measurable_const.sub (hη.comp measurable_snd)).mul
      (hv.comp (measurable_fst.fst.prodMk measurable_snd))).mul hKm).mul
        (hψ.comp measurable_fst)
  have heq : (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * u (z.1.1, z.2) *
        (K z.1.1 z.1.2 z.2).toReal * φ z.1) =ᵐ[m]
      (fun z => (1 - η z.2) * v (z.1.1, z.2) *
        (K z.1.1 z.1.2 z.2).toReal * ψ z.1) := by
    filter_upwards [huEq, hφEq] with z hu hφz
    rw [hu.2, hφz.1]
  have hsigned : AEStronglyMeasurable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * u (z.1.1, z.2) *
        (K z.1.1 z.1.2 z.2).toReal * φ z.1) m :=
    hmeas.aestronglyMeasurable.congr heq.symm
  apply Integrable.mono' hcross hsigned
  filter_upwards [] with z
  have hnonneg : 0 ≤ 1 - η z.2 := by linarith [hηle z.2]
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg,
    abs_of_nonneg (ENNReal.toReal_nonneg)]
  exact le_rfl

/-- The signed correction has an absolute integral in the public triple
measure, with the original order of time and spatial variables. -/
theorem exteriorCutoff_signed_cross_integrable_triple
    (K : Kernel d) (I : Set ℝ) (D U : Set (Space d))
    (η : Space d → ℝ) (u φ : SpaceTime d → ℝ)
    (hcross : Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * u (z.1.1, z.2) *
        (K z.1.1 z.1.2 z.2).toReal * φ z.1)
      (((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)).prod
        ((volume : Measure (Space d)).restrict Uᶜ))) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (1 - η z.2.2) * u (z.1, z.2.2) *
        (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1))
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ (D ×ˢ Uᶜ))) := by
  let μ := (volume : Measure ℝ).restrict I
  let νD := (volume : Measure (Space d)).restrict D
  let νE := (volume : Measure (Space d)).restrict Uᶜ
  have hcross' : Integrable (fun z : SpaceTime d × Space d =>
      (1 - η z.2) * u (z.1.1, z.2) *
        (K z.1.1 z.1.2 z.2).toReal * φ z.1)
      ((μ.prod νD).prod νE) := by
    simpa only [μ, νD, νE, ← spacetime_restrict_eq_prod] using hcross
  have hassoc := MeasureTheory.measurePreserving_prodAssoc μ νD νE
  have htri := (hassoc.symm MeasurableEquiv.prodAssoc).integrable_comp_of_integrable
    hcross'
  have hm : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ (D ×ˢ Uᶜ)) = μ.prod (νD.prod νE) := by
    rw [spacetime_pair_volume_eq_prod, ← Measure.prod_restrict I (D ×ˢ Uᶜ),
      ← space_pair_volume_eq_prod, space_pair_restrict_eq_prod]
  rw [hm]
  convert htri using 1
  funext z
  rfl

/-- Kernel symmetry supplies the reverse ordered cross region from the
forward correction, still in the public time-first triple measure. -/
theorem exteriorCutoff_signed_reverse_cross_integrable_triple
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (I : Set ℝ) (D U : Set (Space d))
    (η : Space d → ℝ) (u φ : SpaceTime d → ℝ)
    (hcross : Integrable (fun z : ℝ × Space d × Space d =>
      (1 - η z.2.2) * u (z.1, z.2.2) *
        (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1))
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ (D ×ˢ Uᶜ)))) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (1 - η z.2.1) * u (z.1, z.2.1) *
        (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.2))
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ (Uᶜ ×ˢ D))) := by
  let μ := (volume : Measure ℝ).restrict I
  let νD := (volume : Measure (Space d)).restrict D
  let νE := (volume : Measure (Space d)).restrict Uᶜ
  have hm : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ (D ×ˢ Uᶜ)) = μ.prod (νD.prod νE) := by
    rw [spacetime_pair_volume_eq_prod, ← Measure.prod_restrict I (D ×ˢ Uᶜ),
      ← space_pair_volume_eq_prod, space_pair_restrict_eq_prod]
  have hm' : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ (Uᶜ ×ˢ D)) = μ.prod (νE.prod νD) := by
    rw [spacetime_pair_volume_eq_prod, ← Measure.prod_restrict I (Uᶜ ×ˢ D),
      ← space_pair_volume_eq_prod, space_pair_restrict_eq_prod]
  rw [hm] at hcross
  rw [hm']
  have hswap : MeasurePreserving (fun z : ℝ × Space d × Space d =>
      (z.1, z.2.swap)) (μ.prod (νE.prod νD)) (μ.prod (νD.prod νE)) := by
    convert (MeasurePreserving.id μ).prod
      (Measure.measurePreserving_swap (μ := νE) (ν := νD)) using 1
    funext z
    rfl
  have hs := hswap.integrable_comp_of_integrable hcross
  convert hs using 1
  funext z
  simp only [Function.comp_apply, Prod.swap]
  rw [kernel_toReal_symm hK z.1 z.2.2 z.2.1]

/-- The two exterior cross certificates upgrade the original public triple
certificate to the localized triple certificate. -/
theorem exteriorCutoff_triple_integrable_of_cross
    (K : Kernel d) (I : Set ℝ) (D U : Set (Space d))
    (hI : MeasurableSet I) (hD : MeasurableSet D) (hU : MeasurableSet U)
    (hDU : D ⊆ U) (η : Space d → ℝ) (hη : ∀ x ∈ U, η x = 1)
    (u φ : SpaceTime d → ℝ)
    (hφzero : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0)
    (hbase : Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (fun x => u (z.1, x))
        (fun x => φ (z.1, x)) z.2)
      (volume.restrict (I ×ˢ Set.univ)))
    (hcross : Integrable (fun z : ℝ × Space d × Space d =>
      (1 - η z.2.2) * u (z.1, z.2.2) *
        (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1))
      (volume.restrict (I ×ˢ (D ×ˢ Uᶜ))))
    (hreverse : Integrable (fun z : ℝ × Space d × Space d =>
      (1 - η z.2.1) * u (z.1, z.2.1) *
        (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.2))
      (volume.restrict (I ×ˢ (Uᶜ ×ˢ D)))) :
    Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (fun x => η x * u (z.1, x))
        (fun x => φ (z.1, x)) z.2)
      (volume.restrict (I ×ˢ Set.univ)) := by
  classical
  let μ : Measure (ℝ × Space d × Space d) :=
    (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ Set.univ)
  let A : ℝ × Space d × Space d → ℝ := fun z =>
    energyIntegrand K z.1 (fun x => η x * u (z.1, x))
      (fun x => φ (z.1, x)) z.2
  let B : ℝ × Space d × Space d → ℝ := fun z =>
    energyIntegrand K z.1 (fun x => u (z.1, x))
      (fun x => φ (z.1, x)) z.2
  let C := A - B
  have hφglobal : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)]
      (fun z => if z.2 ∈ D then φ z else 0) := by
    have hD : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ D)]
        (fun z => if z.2 ∈ D then φ z else 0) := by
      filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (I ×ˢ D))] with z hz
      simp [hz.2]
    have hDc : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)]
        (fun z => if z.2 ∈ D then φ z else 0) := by
      filter_upwards [hφzero, ae_restrict_mem (by measurability : MeasurableSet (I ×ˢ Dᶜ))]
        with z hz hmem
      simp [hz]
    have hset : (I ×ˢ D) ∪ (I ×ˢ Dᶜ) = I ×ˢ Set.univ := by
      ext z; by_cases hz : z.2 ∈ D <;> simp [hz, Set.mem_prod]
    change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ),
      φ z = if z.2 ∈ D then φ z else 0
    rw [← hset, ae_restrict_union_iff]
    exact ⟨hD, hDc⟩
  have hφpair := ae_spacetime_pair_of_ae_spacetime_restrict I hφglobal
  have hφpair' : ∀ᵐ z ∂μ,
      (z.2.1 ∉ D → φ (z.1, z.2.1) = 0) ∧
      (z.2.2 ∉ D → φ (z.1, z.2.2) = 0) := by
    filter_upwards [hφpair] with z hz
    exact ⟨fun hx => by simpa [hx] using hz.1,
      fun hy => by simpa [hy] using hz.2⟩
  have hzeroNear : IntegrableOn C (I ×ˢ (U ×ˢ U)) volume := by
    apply (integrable_zero _ _ _).congr
    filter_upwards [ae_restrict_mem (by measurability : MeasurableSet (I ×ˢ (U ×ˢ U)))] with z hz
    dsimp [C, A, B]
    simp [energyIntegrand, hη z.2.1 hz.2.1, hη z.2.2 hz.2.2]
  have hforward : IntegrableOn C (I ×ˢ (D ×ˢ Uᶜ)) volume := by
    apply hcross.congr
    have hφy := ae_restrict_of_ae_restrict_of_subset
      (show I ×ˢ (D ×ˢ Uᶜ) ⊆ I ×ˢ Set.univ from
        fun z hz => ⟨hz.1, trivial⟩) hφpair'
    filter_upwards [hφy, ae_restrict_mem (by measurability : MeasurableSet (I ×ˢ (D ×ˢ Uᶜ)))] with
      z hz hmem
    have hy : z.2.2 ∉ D := fun hy => hmem.2.2 (hDU hy)
    have hφ := hz.2 hy
    dsimp [C, A, B]
    simp only [energyIntegrand, hη z.2.1 (hDU hmem.2.1), hφ,
      one_mul, sub_zero]
    ring
  have hbackward : IntegrableOn C (I ×ˢ (Uᶜ ×ˢ D)) volume := by
    apply hreverse.congr
    have hφx := ae_restrict_of_ae_restrict_of_subset
      (show I ×ˢ (Uᶜ ×ˢ D) ⊆ I ×ˢ Set.univ from
        fun z hz => ⟨hz.1, trivial⟩) hφpair'
    filter_upwards [hφx, ae_restrict_mem (by measurability : MeasurableSet (I ×ˢ (Uᶜ ×ˢ D)))] with
      z hz hmem
    have hx : z.2.1 ∉ D := fun hx => hmem.2.1 (hDU hx)
    have hφ := hz.1 hx
    dsimp [C, A, B]
    simp only [energyIntegrand, hη z.2.2 (hDU hmem.2.2), hφ,
      one_mul, zero_sub]
    ring
  have hzeroOutside (S T : Set (Space d)) (hS : S ⊆ Dᶜ) (hT : T ⊆ Dᶜ)
      (hSm : MeasurableSet S) (hTm : MeasurableSet T) :
      IntegrableOn C (I ×ˢ (S ×ˢ T)) volume := by
    apply (integrable_zero _ _ _).congr
    have hpair := ae_restrict_of_ae_restrict_of_subset
      (show I ×ˢ (S ×ˢ T) ⊆ I ×ˢ Set.univ from
        fun z hz => ⟨hz.1, trivial⟩) hφpair'
    filter_upwards [hpair, ae_restrict_mem (by measurability : MeasurableSet (I ×ˢ (S ×ˢ T)))]
      with z hz hmem
    dsimp [C, A, B]
    simp [energyIntegrand, hz.1 (hS hmem.2.1), hz.2 (hT hmem.2.2)]
  have hcrossAll : IntegrableOn C (I ×ˢ (U ×ˢ Uᶜ)) volume := by
    have hrest := hzeroOutside (U \ D) Uᶜ (fun x hx => hx.2)
      (fun x hx hy => hx (hDU hy)) (by measurability) (by measurability)
    have hset : (I ×ˢ (D ×ˢ Uᶜ)) ∪ (I ×ˢ ((U \ D) ×ˢ Uᶜ)) =
        I ×ˢ (U ×ˢ Uᶜ) := by
      ext z; constructor
      · rintro (hz | hz)
        · exact ⟨hz.1, hDU hz.2.1, hz.2.2⟩
        · exact ⟨hz.1, hz.2.1.1, hz.2.2⟩
      · intro hz
        by_cases hx : z.2.1 ∈ D
        · exact Or.inl ⟨hz.1, hx, hz.2.2⟩
        · exact Or.inr ⟨hz.1, ⟨hz.2.1, hx⟩, hz.2.2⟩
    rw [← hset]
    exact hforward.union hrest
  have hreverseAll : IntegrableOn C (I ×ˢ (Uᶜ ×ˢ U)) volume := by
    have hrest := hzeroOutside Uᶜ (U \ D)
      (fun x hx hy => hx (hDU hy)) (fun x hx => hx.2)
      (by measurability) (by measurability)
    have hset : (I ×ˢ (Uᶜ ×ˢ D)) ∪ (I ×ˢ (Uᶜ ×ˢ (U \ D))) =
        I ×ˢ (Uᶜ ×ˢ U) := by
      ext z; constructor
      · rintro (hz | hz)
        · exact ⟨hz.1, hz.2.1, hDU hz.2.2⟩
        · exact ⟨hz.1, hz.2.1, hz.2.2.1⟩
      · intro hz
        by_cases hy : z.2.2 ∈ D
        · exact Or.inl ⟨hz.1, hz.2.1, hy⟩
        · exact Or.inr ⟨hz.1, hz.2.1, ⟨hz.2.2, hy⟩⟩
    rw [← hset]
    exact hbackward.union hrest
  have hfar := hzeroOutside Uᶜ Uᶜ
    (fun x hx hy => hx (hDU hy)) (fun x hx hy => hx (hDU hy))
    (by measurability) (by measurability)
  have hset : (I ×ˢ (U ×ˢ U)) ∪ ((I ×ˢ (U ×ˢ Uᶜ)) ∪
      ((I ×ˢ (Uᶜ ×ˢ U)) ∪ (I ×ˢ (Uᶜ ×ˢ Uᶜ)))) = I ×ˢ Set.univ := by
    ext z
    by_cases hx : z.2.1 ∈ U <;> by_cases hy : z.2.2 ∈ U <;>
      simp [hx, hy, Set.mem_prod]
  have hC : Integrable C μ := by
    have h := hzeroNear.union (hcrossAll.union (hreverseAll.union hfar))
    rw [hset] at h
    simpa only [μ, IntegrableOn] using h
  have hA : Integrable A μ := by
    have h := hbase.add hC
    apply h.congr
    filter_upwards [] with z
    dsimp [A, B, C]
    ring
  exact hA

/-- On a finite time interval, an `Lᵖ` ordinary tail with `p ≥ 2` is an
`L²` tail, as needed for pairing with public `L²` tests. -/
theorem tail_eLpNorm_two_lt_top_of_p
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (s R : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ)
    (htail : eLpNorm (tail s R x₀ u) p
        ((volume : Measure ℝ).restrict I) < ∞) :
    eLpNorm (tail s R x₀ u) 2
      ((volume : Measure ℝ).restrict I) < ∞ := by
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    (isFiniteMeasure_restrict).2 hIfin.ne
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have ht := (memLp_iff_eLpNorm_of_ne_zero hp0).2 htail
  exact (ht.mono_exponent hp).eLpNorm_lt_top

/-- Localization leaves the public mixed norms on a domain where the cutoff
is identically one unchanged. This supplies both local size clauses of the
smaller weak solution, without a time supremum assumption on the tail. -/
theorem exteriorCutoff_local_mixedLpNorm (q : ℝ≥0∞)
    (I : Set ℝ) (D : Set (Space d)) (η : Space d → ℝ)
    (hD : MeasurableSet D)
    (hη : ∀ x ∈ D, η x = 1) (u : SpaceTime d → ℝ) :
    mixedLpNorm q 2 I D (fun z => η z.2 * u z) =
      mixedLpNorm q 2 I D u := by
  apply mixedLpNorm_congr_ae_slices
  filter_upwards [] with t
  filter_upwards [ae_restrict_mem hD] with x hx
  simp [hη x hx]

/-- The cutoff field inherits the two public local size clauses on every
smaller domain contained in the original equation domain. -/
theorem IsWeakSolution.exteriorCutoff_local_mixedLpNorm_finite
    {s : ℝ} {K : Kernel d} {I : Set ℝ} {D₀ : Set (Space d)}
    {u f : SpaceTime d → ℝ} (hsol : IsWeakSolution s K I D₀ u f)
    (D : Set (Space d)) (hD : MeasurableSet D) (hDD₀ : D ⊆ D₀)
    (η : Space d → ℝ) (hη : ∀ x ∈ D, η x = 1) :
    mixedLpNorm ∞ 2 I D (fun z => η z.2 * u z) < ∞ ∧
      mixedLpNorm 2 2 I D (fun z => η z.2 * u z) < ∞ := by
  rcases hsol with ⟨_, _, _, huMeas, _, huInf, hu2, _, _, _⟩
  let v := huMeas.aemeasurable.mk u
  have hv : Measurable v := huMeas.aemeasurable.measurable_mk
  have hEq (E : Set (Space d)) :
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ E)] v := by
    apply ae_restrict_of_ae_restrict_of_subset
      (show I ×ˢ E ⊆ I ×ˢ (Set.univ : Set (Space d)) from
        Set.prod_mono (Set.Subset.rfl) (Set.subset_univ E))
    exact huMeas.aemeasurable.ae_eq_mk
  have hInf : mixedLpNorm ∞ 2 I D u ≤ mixedLpNorm ∞ 2 I D₀ u := by
    rw [mixedLpNorm_congr_ae ∞ 2 I D (hEq D),
      mixedLpNorm_congr_ae ∞ 2 I D₀ (hEq D₀)]
    exact mixedLpNorm_mono_space ∞ 2 I hDD₀ v hv
  have h2 : mixedLpNorm 2 2 I D u ≤ mixedLpNorm 2 2 I D₀ u := by
    rw [mixedLpNorm_congr_ae 2 2 I D (hEq D),
      mixedLpNorm_congr_ae 2 2 I D₀ (hEq D₀)]
    exact mixedLpNorm_mono_space 2 2 I hDD₀ v hv
  constructor
  · rw [exteriorCutoff_local_mixedLpNorm ∞ I D η hD hη u]
    exact lt_of_le_of_lt hInf huInf
  · rw [exteriorCutoff_local_mixedLpNorm 2 I D η hD hη u]
    exact lt_of_le_of_lt h2 hu2

/-- A measurable spatial cutoff preserves the global-in-space measurability
clause of the public weak-solution class. -/
theorem IsWeakSolution.exteriorCutoff_aestronglyMeasurable
    {s : ℝ} {K : Kernel d} {I : Set ℝ} {D₀ : Set (Space d)}
    {u f : SpaceTime d → ℝ} (hsol : IsWeakSolution s K I D₀ u f)
    (η : Space d → ℝ) (hη : Measurable η) :
    AEStronglyMeasurable (fun z : SpaceTime d => η z.2 * u z)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) := by
  have hηst : Measurable (fun z : SpaceTime d => η z.2) :=
    hη.comp measurable_snd
  exact (hηst.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul
    hsol.2.2.2.1

/-- A cutoff bounded by one cannot increase the weighted spatial tail. -/
theorem exteriorCutoff_weightedTailNorm_le (s : ℝ)
    (η v : Space d → ℝ) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    weightedTailNorm s (fun x => η x * v x) ≤ weightedTailNorm s v := by
  unfold weightedTailNorm
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  have hηx := hη x
  have habs : |η x * v x| ≤ |v x| := by
    rw [abs_mul, abs_of_nonneg hηx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hηx.2
  exact div_le_div_of_nonneg_right habs
    (Real.rpow_nonneg (by positivity) _)

/-- The cutoff field inherits the time-integrated weighted-tail clause of a
public weak solution. -/
theorem IsWeakSolution.exteriorCutoff_weightedTail_integrable
    {s : ℝ} {K : Kernel d} {I : Set ℝ} {D₀ : Set (Space d)}
    {u f : SpaceTime d → ℝ} (hsol : IsWeakSolution s K I D₀ u f)
    (η : Space d → ℝ) (hη : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1) :
    (∫⁻ t in I, weightedTailNorm s
      (fun x => η x * u (t, x))) < ∞ := by
  have hbound : (∫⁻ t in I, weightedTailNorm s
      (fun x => η x * u (t, x))) ≤
      ∫⁻ t in I, weightedTailNorm s (fun x => u (t, x)) := by
    apply lintegral_mono
    intro t
    exact exteriorCutoff_weightedTailNorm_le s η _ hη
  exact lt_of_le_of_lt hbound hsol.2.2.2.2.2.2.2.2.1

/-- Shrinking the original energy neighborhood inside the region where the
cutoff is one supplies the smaller domain's public local-energy witness.
No global energy assumption on the original solution is needed. -/
theorem IsWeakSolution.exteriorCutoff_local_energy
    {s : ℝ} {K : Kernel d} {I : Set ℝ} {D₀ : Set (Space d)}
    {u f : SpaceTime d → ℝ} (hsol : IsWeakSolution s K I D₀ u f)
    (D V : Set (Space d)) (hDD₀ : D ⊆ D₀)
    (hV : IsOpen V) (hDV : closure D ⊆ V)
    (η : Space d → ℝ) (hη : ∀ x ∈ V, η x = 1) :
    ∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
      (∫⁻ t in I, fractionalEnergy s D U
        (fun x => η x * u (t, x))) < ∞ := by
  obtain ⟨U₀, hU₀, hD₀U₀, henergy⟩ := hsol.2.2.2.2.2.2.2.1
  refine ⟨U₀ ∩ V, hU₀.inter hV,
    fun x hx => ⟨hD₀U₀ (closure_mono hDD₀ hx), hDV hx⟩, ?_⟩
  apply lt_of_le_of_lt _ henergy
  apply lintegral_mono
  intro t
  have heq : fractionalEnergy s D (U₀ ∩ V) (fun x => η x * u (t, x)) =
      fractionalEnergy s D (U₀ ∩ V) (fun x => u (t, x)) := by
    apply fractionalEnergy_congr_ae_restrict
    filter_upwards [ae_restrict_mem (hU₀.inter hV).measurableSet] with x hx
    simp [hη x hx.2]
  dsimp only
  rw [heq]
  exact fractionalEnergy_mono s _ hDD₀ inter_subset_left

/-- On an exterior pair, localization changes the energy integrand by the
positive source term in the public sign convention. The test is supported in
the smaller domain, where the cutoff is one. -/
theorem exteriorCutoff_energyIntegrand_sub
    (K : Kernel d) (t : ℝ) (D U : Set (Space d))
    (η u φ : Space d → ℝ) (hη : ∀ x ∈ D, η x = 1)
    (hφ : ∀ y ∈ Uᶜ, φ y = 0)
    (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∈ Uᶜ) :
    energyIntegrand K t (fun z => η z * u z) φ (x, y) -
      energyIntegrand K t u φ (x, y) =
        (1 - η y) * u y * (K t x y).toReal * φ x := by
  simp only [energyIntegrand, hη x hx, hφ y hy, one_mul, sub_zero]
  ring

/-- The spatial exterior cross term equals the source paired with a supported
test, whenever the public test vanishes pointwise on the exterior. -/
theorem exteriorCutoff_cross_integral_eq_source
    (K : Kernel d) (t : ℝ) (D U : Set (Space d))
    (η u φ : Space d → ℝ) (hU : MeasurableSet U)
    (hη : ∀ x ∈ D, η x = 1)
    (hφ : ∀ᵐ y ∂(volume : Measure (Space d)).restrict Uᶜ, φ y = 0)
    (x : Space d) (hx : x ∈ D) :
    (∫ y in Uᶜ,
      (energyIntegrand K t (fun z => η z * u z) φ (x, y) -
        energyIntegrand K t u φ (x, y))) =
      exteriorCutoffSource K U η (fun z => u z.2) t x * φ x := by
  have heq : (∫ y in Uᶜ,
      (energyIntegrand K t (fun z => η z * u z) φ (x, y) -
        energyIntegrand K t u φ (x, y))) =
      ∫ y in Uᶜ, (1 - η y) * u y * (K t x y).toReal * φ x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hU.compl, hφ] with y hy hφy
    simp only [energyIntegrand, hη x hx, hφy, one_mul, sub_zero]
    ring
  rw [heq]
  unfold exteriorCutoffSource
  rw [integral_mul_const]

/-- A source with finite `Lᵖ_t L∞_x` norm pairs integrably with an `L²`
public test on finite time and space regions when `p ≥ 2`. This version
retains the source's a.e.-measurable representative. -/
theorem integrable_exteriorSource_test_of_mixedLpNorm
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D : Set (Space d)) (hDfin : (volume : Measure (Space d)) D < ∞)
    (F φ : SpaceTime d → ℝ)
    (hFmeas : AEMeasurable F
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)))
    (hFN : mixedLpNorm p ∞ I D F < ∞)
    (hφ : MemLp φ 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D))) :
    Integrable (fun z => F z * φ z)
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
  let μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ D)
  let G := hFmeas.mk F
  have hGmeas : Measurable G := hFmeas.measurable_mk
  have hGp : mixedLpNorm p ∞ I D G < ∞ := by
    rw [← mixedLpNorm_congr_ae p ∞ I D hFmeas.ae_eq_mk]
    exact hFN
  have hGp2 : mixedLpNorm p 2 I D G < ∞ := by
    have hbound := mixedLpNorm_space_embedding p 2 ∞
      (by exact le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp)
      (by norm_num) (by simp) I D hDfin G hGmeas
    exact lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hDfin.ne) hGp)
  have hG22 : mixedLpNorm 2 2 I D G < ∞ := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      (isFiniteMeasure_restrict).2 hIfin.ne
    have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
    have hGpMem : MemLp (fun t => eLpNorm (fun x => G (t, x)) 2
      ((volume : Measure (Space d)).restrict D)) p
      ((volume : Measure ℝ).restrict I) := (memLp_iff_eLpNorm_of_ne_zero hp0).2 hGp2
    exact (hGpMem.mono_exponent hp).eLpNorm_lt_top
  have hG : MemLp G 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
    rwa [mixedLpNorm_two_two_eq_prod I D G hGmeas] at hG22
  have hprod : Integrable (fun z => G z * φ z) μ :=
    (memLp_one_iff_integrable).mp (hG.smul hφ)
  apply hprod.congr
  filter_upwards [hFmeas.ae_eq_mk] with z hz
  simp [G, hz]

/-- The full spatial form identity, including its positive sign and factor
of one. The integrability certificates make both uses of Fubini legitimate. -/
theorem exteriorCutoff_energyForm_eq_add_source
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (t : ℝ) (D U : Set (Space d))
    (hD : MeasurableSet D) (hU : MeasurableSet U) (hDU : D ⊆ U)
    (η u φ : Space d → ℝ) (hη : ∀ x ∈ U, η x = 1)
    (hφ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, φ x = 0)
    (hu : Integrable (energyIntegrand K t u φ) volume)
    (hw : Integrable (energyIntegrand K t (fun x => η x * u x) φ) volume) :
    energyForm K t (fun x => η x * u x) φ = energyForm K t u φ +
      ∫ x in D, exteriorCutoffSource K U η (fun z => u z.2) t x * φ x := by
  let A := energyIntegrand K t (fun x => η x * u x) φ
  let B := energyIntegrand K t u φ
  have hnear : (∫ z in U ×ˢ U, A z) = ∫ z in U ×ˢ U, B z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hU.prod hU)] with z hz
    simp [A, B, energyIntegrand, hη z.1 hz.1, hη z.2 hz.2]
  have hcross : (∫ z in D ×ˢ Uᶜ, A z) - (∫ z in D ×ˢ Uᶜ, B z) =
      ∫ x in D, exteriorCutoffSource K U η (fun z => u z.2) t x * φ x := by
    rw [← integral_sub hw.restrict hu.restrict]
    have hdiff : Integrable (fun z => A z - B z)
        (((volume : Measure (Space d)).restrict D).prod
          ((volume : Measure (Space d)).restrict Uᶜ)) := by
      rw [← space_pair_restrict_eq_prod]
      exact (hw.sub hu).restrict
    rw [space_pair_restrict_eq_prod, integral_prod _ hdiff]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with x hx
    exact exteriorCutoff_cross_integral_eq_source K t D U η u φ hU
      (fun y hy => hη y (hDU hy))
      (ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hDU) hφ) x hx
  have hA := localEnergy_full_integral_decomposition hK t D U hU hDU
    (fun x => η x * u x) φ hφ hw
  have hB := localEnergy_full_integral_decomposition hK t D U hU hDU u φ hφ hu
  change (∫ z, A z) = (∫ z in U ×ˢ U, A z) + 2 * (∫ z in D ×ˢ Uᶜ, A z) at hA
  change (∫ z, B z) = (∫ z in U ×ˢ U, B z) + 2 * (∫ z in D ×ˢ Uᶜ, B z) at hB
  have hformA : energyForm K t (fun x => η x * u x) φ =
      (1 / 2 : ℝ) * ∫ z, A z := by
    rw [integral_space_pair_eq_iterated A hw]
    rfl
  have hformB : energyForm K t u φ = (1 / 2 : ℝ) * ∫ z, B z := by
    rw [integral_space_pair_eq_iterated B hu]
    rfl
  rw [hformA, hformB]
  linarith

/-- Fubini and the full spatial identity give the time-integrated source
identity. The source pairing is integrable, rather than merely totalized. -/
theorem exteriorCutoff_energyForm_time_eq_add_source
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    (I : Set ℝ) (D U : Set (Space d))
    (hD : MeasurableSet D) (hU : MeasurableSet U) (hDU : D ⊆ U)
    (η : Space d → ℝ) (hη : ∀ x ∈ U, η x = 1)
    (u φ : SpaceTime d → ℝ)
    (hφ : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0)
    (hu : Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (fun x => u (z.1, x)) (fun x => φ (z.1, x)) z.2)
      (volume.restrict (I ×ˢ Set.univ)))
    (hw : Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (fun x => η x * u (z.1, x)) (fun x => φ (z.1, x)) z.2)
      (volume.restrict (I ×ˢ Set.univ)))
    (hF : Integrable (fun z : SpaceTime d => exteriorCutoffSource K U η u z.1 z.2 * φ z)
      (volume.restrict (I ×ˢ D))) :
    (∫ t in I, energyForm K t (fun x => η x * u (t, x)) (fun x => φ (t, x))) =
      (∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) +
        ∫ t in I, ∫ x in D, exteriorCutoffSource K U η u t x * φ (t, x) := by
  rw [spacetime_pair_volume_eq_prod, ← Measure.prod_restrict I Set.univ,
    Measure.restrict_univ, ← space_pair_volume_eq_prod] at hu hw
  rw [spacetime_restrict_eq_prod] at hF
  have hB : Integrable (fun t => energyForm K t (fun x => u (t, x))
      (fun x => φ (t, x))) ((volume : Measure ℝ).restrict I) := by
    apply (hu.integral_prod_left.const_mul (1 / 2 : ℝ)).congr
    filter_upwards [hu.prod_right_ae] with t ht
    rw [integral_space_pair_eq_iterated _ ht]
    rfl
  have heq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      energyForm K t (fun x => η x * u (t, x)) (fun x => φ (t, x)) =
        energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)) +
          ∫ x in D, exteriorCutoffSource K U η u t x * φ (t, x) := by
    filter_upwards [hu.prod_right_ae, hw.prod_right_ae,
      ae_slices_of_ae_spacetime_restrict hφ] with t hut hwt hφt
    exact exteriorCutoff_energyForm_eq_add_source hK t D U hD hU hDU η
      (fun x => u (t, x)) (fun x => φ (t, x)) hη hφt hut hwt
  rw [integral_congr_ae heq, integral_add hB hF.integral_prod_left]

/-- An intermediate public localization adapter. All membership and pairing
clauses are discharged from the original solution and an `Lᵖ_t L∞_x` source.
Only the new triple-integrand integrability is retained as an additional
certificate; the new weak equation itself is proved. -/
theorem IsWeakSolution.exteriorCutoff_of_integrable
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K)
    {I : Set ℝ} {D₀ : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hsol : IsWeakSolution s K I D₀ u f)
    (p : ℝ≥0∞) (hp : 2 ≤ p) (hIfin : (volume : Measure ℝ) I < ∞)
    (D U : Set (Space d)) (hD : IsOpen D) (hDD₀ : D ⊆ D₀)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (η : Space d → ℝ) (hηmeas : Measurable η)
    (hη : ∀ x ∈ U, η x = 1) (hηbound : ∀ x, η x ∈ Set.Icc (0 : ℝ) 1)
    (hFN : mixedLpNorm p ∞ I D
      (fun z => exteriorCutoffSource K U η u z.1 z.2) < ∞)
    (htriple : ∀ φ φt, IsWeakTestFunction s I D φ φt →
      Integrable (fun z : ℝ × Space d × Space d =>
        energyIntegrand K z.1 (fun x => η x * u (z.1, x))
          (fun x => φ (z.1, x)) z.2) (volume.restrict (I ×ˢ Set.univ))) :
    IsWeakSolution s K I D (fun z => η z.2 * u z)
      (fun z => f z + exteriorCutoffSource K U η u z.1 z.2) := by
  have hsmall := IsWeakSolution.restrict_space s K I D₀ D u f hsol hD hDD₀
  have hηD : ∀ x ∈ D, η x = 1 := fun x hx => hη x (hDU (subset_closure hx))
  have hFmeas := exteriorCutoffSource_aemeasurable hK I D U η hηmeas u
    hsol.2.2.2.1.aemeasurable
  obtain ⟨hInf, hTwo⟩ := IsWeakSolution.exteriorCutoff_local_mixedLpNorm_finite hsol
    D hD.measurableSet hDD₀ η hηD
  refine ⟨hsol.1, hD, hsmall.2.2.1,
    IsWeakSolution.exteriorCutoff_aestronglyMeasurable hsol η hηmeas,
    hsmall.2.2.2.2.1.add hFmeas.aestronglyMeasurable, hInf, hTwo,
    IsWeakSolution.exteriorCutoff_local_energy hsol D U hDD₀ hU hDU η hη,
    IsWeakSolution.exteriorCutoff_weightedTail_integrable hsol η hηbound, ?_⟩
  intro φ φt htest
  obtain ⟨hut, hf, huTriple, heq⟩ := hsmall.2.2.2.2.2.2.2.2.2 φ φt htest
  have hφ : MemLp φ 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    htest.1.1.mono_measure (Measure.restrict_mono_set _
      (Set.prod_mono Subset.rfl (subset_univ D)))
  have hF := integrable_exteriorSource_test_of_mixedLpNorm p hp I hIfin D
    hsmall.2.2.1.measure_lt_top _ φ hFmeas hFN hφ
  have hwt : Integrable (fun z : SpaceTime d => η z.2 * u z * φt z)
      (volume.restrict (I ×ˢ D)) := by
    apply hut.congr
    filter_upwards [ae_restrict_mem (hsol.1.measurableSet.prod hD.measurableSet)] with z hz
    simp [hηD z.2 hz.2]
  have hfF : Integrable (fun z : SpaceTime d =>
      (f z + exteriorCutoffSource K U η u z.1 z.2) * φ z)
      (volume.restrict (I ×ˢ D)) := by
    apply (hf.add hF).congr
    filter_upwards [] with z
    change f z * φ z + exteriorCutoffSource K U η u z.1 z.2 * φ z = _
    ring
  refine ⟨hwt, hfF, htriple φ φt htest, ?_⟩
  have htime : (∫ t in I, ∫ x in D, η x * u (t, x) * φt (t, x)) =
      ∫ t in I, ∫ x in D, u (t, x) * φt (t, x) := by
    apply integral_congr_ae
    filter_upwards [] with t
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    simp [hηD x hx]
  have hforcing : (∫ t in I, ∫ x in D,
      (f (t, x) + exteriorCutoffSource K U η u t x) * φ (t, x)) =
      (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) +
        ∫ t in I, ∫ x in D, exteriorCutoffSource K U η u t x * φ (t, x) := by
    rw [← integral_spacetime_restrict_eq_iterated_of_integrable I D _ hfF,
      ← integral_spacetime_restrict_eq_iterated_of_integrable I D _ hf,
      ← integral_spacetime_restrict_eq_iterated_of_integrable I D _ hF]
    simp only [add_mul]
    exact integral_add hf hF
  rw [htime, exteriorCutoff_energyForm_time_eq_add_source hK I D U
    hD.measurableSet hU.measurableSet (subset_closure.trans hDU)
    η hη u φ htest.2.1 huTriple (htriple φ φt htest) hF, hforcing]
  linarith

/-- Localization on an open subdomain of the quarter ball under a finite-interval
`Lᵖ` tail. This includes intersections with the original equation domain.
The localized triple certificate follows from the original equation and the
two separated exterior cross regions. -/
theorem IsWeakSolution.exteriorCutoff_subdomain
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (D : Set (Space d)) (hDopen : IsOpen D)
    (hDD₀ : D ⊆ D₀) (hDball : D ⊆ ball x₀ (R / 4))
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞) :
    IsWeakSolution s K I D
      (fun z => ballCutoff x₀ R hR z.2 * u z)
      (fun z => f z + exteriorCutoffSource K (ball x₀ (R / 2))
        (ballCutoff x₀ R hR) u z.1 z.2) := by
  let U := ball x₀ (R / 2)
  let η := ballCutoff x₀ R hR
  have hDU : D ⊆ U := by
    intro x hx
    change dist x x₀ < R / 2
    have hx' : dist x x₀ < R / 4 := hDball hx
    linarith
  have hη : ∀ x ∈ U, η x = 1 := by
    intro x hx
    exact ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hx)
  have hmono (F : SpaceTime d → ℝ)
      (hm : AEMeasurable F (volume.restrict (I ×ˢ ball x₀ (R / 4)))) :
      mixedLpNorm p ∞ I D F ≤ mixedLpNorm p ∞ I (ball x₀ (R / 4)) F := by
    have heq := hm.ae_eq_mk
    have heqD := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : I ⊆ I) hDball) heq
    rw [mixedLpNorm_congr_ae p ∞ I D heqD,
      mixedLpNorm_congr_ae p ∞ I (ball x₀ (R / 4)) heq]
    exact mixedLpNorm_mono_space p ∞ I hDball _ hm.measurable_mk
  have hFN : mixedLpNorm p ∞ I D
      (fun z => exteriorCutoffSource K U η u z.1 z.2) < ∞ := by
    apply lt_of_le_of_lt (hmono _ (exteriorCutoffSource_aemeasurable hK I _ U η
      (ballCutoff_contDiff x₀ R hR).continuous.measurable u
      hsol.2.2.2.1.aemeasurable))
    exact IsWeakSolution.exteriorCutoffSource_mixedLpNorm_lt_top
      hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol x₀ R hR htail
  apply IsWeakSolution.exteriorCutoff_of_integrable hK hsol p hp hIfin
    D U hDopen hDD₀ isOpen_ball
    (η := η)
  · intro x hx
    have hx' : dist x x₀ ≤ R / 4 :=
      Metric.closure_ball_subset_closedBall (closure_mono hDball hx)
    change dist x x₀ < R / 2
    linarith
  · exact (ballCutoff_contDiff x₀ R hR).continuous.measurable
  · exact hη
  · exact ballCutoff_mem_Icc x₀ R hR
  · exact hFN
  · intro φ φt htest
    have hsmall := IsWeakSolution.restrict_space s K I D₀ D u f hsol
      hDopen hDD₀
    have hbase := (hsmall.2.2.2.2.2.2.2.2.2 φ φt htest).2.2.1
    have hsrc0 := IsWeakSolution.exteriorCutoffAbsSource_abs_le_tail_ae
      hd hs hK hlambda hLambda I D₀ u f hsol x₀ R hR
    have hsrc : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        ∀ x ∈ D, IntegrableOn (fun y =>
          (1 - η y) * |u (t, y)| * (K t x y).toReal) Uᶜ volume := by
      filter_upwards [hsrc0] with t ht x hx
      exact (ht x (hDball hx)).1
    let F : SpaceTime d → ℝ := fun z =>
      exteriorCutoffSource K U η (fun z => |u z|) z.1 z.2
    have hFmeas : AEMeasurable F
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
      apply exteriorCutoffSource_aemeasurable hK I D U η
        (ballCutoff_contDiff x₀ R hR).continuous.measurable
      simpa only [Real.norm_eq_abs] using hsol.2.2.2.1.norm.aemeasurable
    have hFNorm : mixedLpNorm p ∞ I D F < ∞ := by
      have hm : AEMeasurable F (volume.restrict (I ×ˢ ball x₀ (R / 4))) := by
        apply exteriorCutoffSource_aemeasurable hK I _ U η
          (ballCutoff_contDiff x₀ R hR).continuous.measurable
        simpa only [Real.norm_eq_abs] using hsol.2.2.2.1.norm.aemeasurable
      exact (hmono F hm).trans_lt
        (IsWeakSolution.exteriorCutoffAbsSource_mixedLpNorm_lt_top
          hd hs hK hlambda hLambda p I D₀ u f hsol x₀ R hR htail)
    have hφ : MemLp (fun z => |φ z|) 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
      have hφ' : MemLp φ 2
          ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
        htest.1.1.mono_measure (Measure.restrict_mono_set volume (by
          intro z hz
          exact ⟨hz.1, Set.mem_univ _⟩))
      simpa only [Real.norm_eq_abs] using hφ'.norm
    have hpair : Integrable (fun z : SpaceTime d => F z * |φ z|)
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
      integrable_exteriorSource_test_of_mixedLpNorm p hp I hIfin D
        ((measure_mono hDball).trans_lt measure_ball_lt_top)
        F (fun z => |φ z|) hFmeas hFNorm hφ
    have hcrossAbs := IsWeakSolution.exteriorCutoff_abs_cross_integrable
      hK I D₀ D U u f φ φt hsol hDopen.measurableSet htest η
      (ballCutoff_contDiff x₀ R hR).continuous.measurable
      (fun y => (ballCutoff_mem_Icc x₀ R hR y).2) hsrc hpair
    have hcross := exteriorCutoff_signed_cross_integrable_triple K I D U η u φ
      (IsWeakSolution.exteriorCutoff_signed_cross_integrable hK I D₀ D U
        u f φ φt hsol htest η
        (ballCutoff_contDiff x₀ R hR).continuous.measurable
        (fun y => (ballCutoff_mem_Icc x₀ R hR y).2) hcrossAbs)
    have hreverse := exteriorCutoff_signed_reverse_cross_integrable_triple
      hK I D U η u φ hcross
    exact exteriorCutoff_triple_integrable_of_cross K I D U
      hsol.1.measurableSet hDopen.measurableSet
      isOpen_ball.measurableSet hDU η hη u φ htest.2.1
      hbase hcross hreverse

/-- Ball localization of a public weak solution under a finite-interval
`Lᵖ` tail. The localized triple certificate follows from the original
equation and the two separated exterior cross regions. -/
theorem IsWeakSolution.exteriorCutoff_ball
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (hD : ball x₀ (R / 4) ⊆ D₀)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞) :
    IsWeakSolution s K I (ball x₀ (R / 4))
      (fun z => ballCutoff x₀ R hR z.2 * u z)
      (fun z => f z + exteriorCutoffSource K (ball x₀ (R / 2))
        (ballCutoff x₀ R hR) u z.1 z.2) := by
  exact IsWeakSolution.exteriorCutoff_subdomain hd hs hK hlambda hLambda p hp
    I hIfin D₀ u f hsol x₀ R hR (ball x₀ (R / 4)) isOpen_ball hD
    Subset.rfl htail

end MathLeanDirichletHeatKernelBounds.Internal
