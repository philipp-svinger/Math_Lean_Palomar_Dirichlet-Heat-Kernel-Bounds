/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedKernel

/-! Local coefficient and mixed-norm bounds for the literal patched-kernel difference.

These results estimate the actual signed exterior integral on the inner ball. They do
not identify it with a global operator difference or assert a cutoff PDE identity.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory MeasureTheory.Measure Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem patchedExteriorDifference_separated
    (x y : Space d)
    (hx : x ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ))
    (hy : y ∈ (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ) :
    (1 / 9 : ℝ) ≤ ‖x - y‖ := by
  have hxnorm : ‖x‖ < (6 / 9 : ℝ) := by
    simpa [dist_eq_norm] using hx
  have hynorm : (7 / 9 : ℝ) ≤ ‖y‖ := by
    have hnot : ¬ ‖y‖ < (7 / 9 : ℝ) := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_eq_norm, norm_zero,
        sub_zero] using hy
    exact le_of_not_gt hnot
  have htriangle : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
    calc
      ‖y‖ = ‖(y - x) + x‖ := by congr 1; abel
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ = ‖x - y‖ + ‖x‖ := by rw [norm_sub_rev]
  linarith

private theorem patchedExteriorDifference_pointwise
    {s lambda Lambda : ℝ} {K K' : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hK' : IsEllipticKernel s lambda Lambda K')
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x y : Space d)
    (hx : x ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ))
    (hy : y ∈ (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ) :
    |(K' t x y).toReal - (K t x y).toReal| ≤
      2 * Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := by
  have hsep := patchedExteriorDifference_separated x y hx hy
  have hdist : 0 < ‖x - y‖ := by
    exact lt_of_lt_of_le (by norm_num) hsep
  have hxy : x ≠ y := by
    intro h
    rw [h, sub_self, norm_zero] at hdist
    exact (lt_irrefl 0) hdist
  have hKbound := (kernel_toReal_bounds hK hlambda hLambda t hxy).2
  have hK'bound := (kernel_toReal_bounds hK' hlambda hLambda t hxy).2
  have hK'pow : (K' t x y).toReal ≤
      Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := by
    calc
      (K' t x y).toReal ≤ Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := hK'bound
      _ = Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := by
        rw [norm_sub_rev x y, div_eq_mul_inv, Real.rpow_neg (norm_nonneg (y - x))]
  have hKpow : (K t x y).toReal ≤
      Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := by
    calc
      (K t x y).toReal ≤ Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s) := hKbound
      _ = Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := by
        rw [norm_sub_rev x y, div_eq_mul_inv, Real.rpow_neg (norm_nonneg (y - x))]
  calc
    |(K' t x y).toReal - (K t x y).toReal| ≤
        |(K' t x y).toReal| + |(K t x y).toReal| := abs_sub _ _
    _ = (K' t x y).toReal + (K t x y).toReal := by
      rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    _ ≤ Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) +
        Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := add_le_add hK'pow hKpow
    _ = 2 * Lambda * ‖y - x‖ ^ (-((d : ℝ) + 2 * s)) := by ring

/-- The literal signed exterior coefficient is absolutely integrable and has a
uniform bound on the inner ball. The constant depends only on `d`, `s`, and
the unchanged upper ellipticity constant `Lambda`. -/
private theorem kernelExteriorDifference_integrable_bound
    (hd : 0 < d) {s lambda Lambda : ℝ} {K Kpatch : Kernel d}
    (hs : 0 < s) (hK : IsEllipticKernel s lambda Lambda K)
    (hKpatch : IsEllipticKernel s lambda Lambda Kpatch)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) {x : Space d}
    (hx : x ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ)) :
    IntegrableOn
        (fun y =>
          (Kpatch t x y).toReal -
            (K t x y).toReal)
        (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ volume ∧
    IntegrableOn
        (fun y =>
          |(Kpatch t x y).toReal -
            (K t x y).toReal|)
        (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ volume ∧
    |∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ,
        (Kpatch t x y).toReal -
          (K t x y).toReal| ≤
      2 * Lambda *
        (((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) / (2 * s)) * (9 : ℝ) ^ (2 * s)) := by
  let q : ℝ := (d : ℝ) + 2 * s
  let radial : Space d → ℝ := fun y => ‖y - x‖ ^ (-q)
  let diff : Space d → ℝ := fun y => (Kpatch t x y).toReal - (K t x y).toReal
  have hq : 0 < q := by
    dsimp [q]
    positivity
  have ha : -q < -(d : ℝ) := by
    dsimp [q]
    linarith
  have hR : (0 : ℝ) < 1 / 9 := by norm_num
  have hradial : IntegrableOn radial (Metric.ball x (1 / 9 : ℝ))ᶜ volume := by
    dsimp [radial, q]
    exact integrableOn_norm_rpow_compl_ball hd ha x hR
  have houter : (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ ⊆
      (Metric.ball x (1 / 9 : ℝ))ᶜ := by
    intro y hy
    simp only [mem_compl_iff, Metric.mem_ball, dist_eq_norm]
    have hsep := patchedExteriorDifference_separated x y hx hy
    simpa only [norm_sub_rev] using not_lt.mpr hsep
  have hradialOuter : IntegrableOn radial
      (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ volume :=
    hradial.mono_set houter
  have hmajor : IntegrableOn (fun y => (2 * Lambda) * radial y)
      (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ volume :=
    hradialOuter.const_mul (2 * Lambda)
  have hpatchMeas : Measurable (fun y : Space d => (Kpatch t x y).toReal) := by
    exact (kernel_toReal_measurable_fixedTime (K := Kpatch) hKpatch t).comp
      (measurable_const.prodMk measurable_id)
  have hKMeas : Measurable (fun y : Space d => (K t x y).toReal) := by
    exact (kernel_toReal_measurable_fixedTime (K := K) hK t).comp
      (measurable_const.prodMk measurable_id)
  have hdiffMeas : Measurable diff := by
    dsimp [diff]
    exact hpatchMeas.sub hKMeas
  have hdiff : IntegrableOn diff
      (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ volume := by
    apply hmajor.mono' hdiffMeas.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy
    dsimp [diff, radial, q]
    exact patchedExteriorDifference_pointwise hK hKpatch hlambda hLambda t x y hx hy
  have hdiffAbs := hdiff.abs
  have hpoint : ∀ᵐ y ∂(volume : Measure (Space d)).restrict
      (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ,
      |diff y| ≤ (2 * Lambda) * radial y := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet.compl] with y hy
    dsimp [diff, radial, q]
    exact patchedExteriorDifference_pointwise hK hKpatch hlambda hLambda t x y hx hy
  have hmono : (∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ, |diff y|) ≤
      ∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ, (2 * Lambda) * radial y :=
    integral_mono_ae hdiffAbs hmajor hpoint
  have hradialSet : (∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ, radial y) ≤
      ∫ y in (Metric.ball x (1 / 9 : ℝ))ᶜ, radial y := by
    exact setIntegral_mono_set hradial
      (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _)
      (Filter.Eventually.of_forall houter)
  have hscale : (1 / 9 : ℝ) ^ (-(2 * s)) = (9 : ℝ) ^ (2 * s) := by
    rw [show (1 / 9 : ℝ) = (9 : ℝ)⁻¹ by norm_num,
      Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 9),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 9)]
    simp
  have hradialIntegral :
      (∫ y in (Metric.ball x (1 / 9 : ℝ))ᶜ, radial y) =
        (d : ℝ) * (volume : Measure (Space d)).real
          (Metric.ball (0 : Space d) 1) * ((1 / 9 : ℝ) ^ (-(2 * s)) / (2 * s)) := by
    have hformula := integral_norm_rpow_compl_ball
      (d := d) (a := -q) hd ha x hR
    have hnum : (d : ℝ) + -q = -(2 * s) := by
      dsimp [q]
      ring
    have hden : -(d : ℝ) - -q = 2 * s := by
      dsimp [q]
      ring
    simpa only [radial, hnum, hden] using hformula
  have hmajorBound :
      (∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ, (2 * Lambda) * radial y) ≤
        2 * Lambda *
          (((d : ℝ) * (volume : Measure (Space d)).real
              (Metric.ball (0 : Space d) 1) / (2 * s)) * (9 : ℝ) ^ (2 * s)) := by
    calc
      _ = (2 * Lambda) *
          (∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ, radial y) := by
        rw [integral_const_mul]
      _ ≤ (2 * Lambda) *
          (∫ y in (Metric.ball x (1 / 9 : ℝ))ᶜ, radial y) :=
        mul_le_mul_of_nonneg_left hradialSet
          (mul_nonneg (by norm_num) (hlambda.le.trans hLambda))
      _ = _ := by rw [hradialIntegral, hscale]; ring
  have habs : |∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ, diff y| ≤
      ∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ, |diff y| :=
    abs_integral_le_integral_abs
  refine ⟨hdiff, ?_, ?_⟩
  · exact hdiffAbs
  · simpa only [diff] using habs.trans (hmono.trans hmajorBound)

/-- The actual literal patch instantiates the two-kernel radial estimate. -/
theorem patchedExteriorDifference_integrable_bound
    (hd : 0 < d) {s lambda Lambda : ℝ} {K : Kernel d}
    (hs : 0 < s) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) {x : Space d}
    (hx : x ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ)) :
    IntegrableOn
        (fun y =>
          (patchedKernel K s lambda Lambda hlambda hLambda t x y).toReal -
            (K t x y).toReal)
        (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ volume ∧
    IntegrableOn
        (fun y =>
          |(patchedKernel K s lambda Lambda hlambda hLambda t x y).toReal -
            (K t x y).toReal|)
        (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ volume ∧
    |∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ,
        (patchedKernel K s lambda Lambda hlambda hLambda t x y).toReal -
          (K t x y).toReal| ≤
      2 * Lambda *
        (((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) / (2 * s)) * (9 : ℝ) ^ (2 * s)) := by
  exact kernelExteriorDifference_integrable_bound hd hs hK
    (patchedKernel_isElliptic hs hlambda hLambda hK) hlambda hLambda t hx

/-- Multiplication by the literal patched-kernel exterior coefficient is bounded
on `I × (Ω ∩ B(0,6/9))` in every time exponent, including infinity. The result
retains the actual restricted mixed norm of the original function. -/
theorem patchedExteriorDifference_mixedLpNorm_le
    (hd : 0 < d) {s lambda Lambda : ℝ} {K : Kernel d}
    (hs : 0 < s) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ≥0∞) (I : Set ℝ) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Ω ∩ Metric.ball (0 : Space d) (6 / 9 : ℝ))))) :
    mixedLpNorm p ∞ I (Ω ∩ Metric.ball (0 : Space d) (6 / 9 : ℝ))
        (fun z => u z *
          (∫ y in (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ,
            (patchedKernel K s lambda Lambda hlambda hLambda z.1 z.2 y).toReal -
              (K z.1 z.2 y).toReal)) ≤
      ENNReal.ofReal
        (2 * Lambda *
          (((d : ℝ) * (volume : Measure (Space d)).real
              (Metric.ball (0 : Space d) 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))) *
        mixedLpNorm p ∞ I (Ω ∩ Metric.ball (0 : Space d) (6 / 9 : ℝ)) u := by
  classical
  let E : Set (Space d) := Ω ∩ Metric.ball (0 : Space d) (6 / 9 : ℝ)
  let U : Set (Space d) := Metric.ball (0 : Space d) (7 / 9 : ℝ)
  let C : ℝ := 2 * Lambda *
    (((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
  let μI : Measure ℝ := (volume : Measure ℝ).restrict I
  let μE : Measure (Space d) := (volume : Measure (Space d)).restrict E
  let Kpatch := patchedKernel K s lambda Lambda hlambda hLambda
  let humeas : AEMeasurable u (volume.restrict (I ×ˢ E)) := hu.aemeasurable
  let w : SpaceTime d → ℝ := humeas.mk u
  let g : SpaceTime d × Space d → ℝ := fun q =>
    if q.1.2 ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ) then
      (Kpatch q.1.1 q.1.2 q.2).toReal - (K q.1.1 q.1.2 q.2).toReal
    else 0
  let J : SpaceTime d → ℝ := fun z => ∫ y in Uᶜ, g (z, y)
  let G : SpaceTime d → ℝ := fun z => w z * J z
  have hE : MeasurableSet E := by
    dsimp [E]
    exact hΩ.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hcoord : Measurable (fun q : SpaceTime d × Space d =>
      ((q.1.1, (q.1.2, q.2)) : ℝ × Space d × Space d)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hKpatchMeas : Measurable
      (fun z : ℝ × Space d × Space d =>
        (Kpatch z.1 z.2.1 z.2.2).toReal) := by
    have h := patchedKernel_measurable hlambda hLambda hK
    exact ENNReal.measurable_toReal.comp h
  have hKMeas : Measurable
      (fun z : ℝ × Space d × Space d => (K z.1 z.2.1 z.2.2).toReal) :=
    ENNReal.measurable_toReal.comp hK.1
  have hg : Measurable g := by
    dsimp [g, Kpatch]
    have hpatch := hKpatchMeas.comp hcoord
    have hkernel := hKMeas.comp hcoord
    have hset : MeasurableSet
        {q : SpaceTime d × Space d | q.1.2 ∈
          Metric.ball (0 : Space d) (6 / 9 : ℝ)} :=
      Metric.isOpen_ball.measurableSet.preimage measurable_fst.snd
    exact Measurable.ite hset (hpatch.sub hkernel) measurable_const
  have hJmeas : Measurable J := by
    dsimp [J, U]
    exact (hg.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Space d)).restrict
        (Metric.ball (0 : Space d) (7 / 9 : ℝ))ᶜ)).measurable
  have hJ_eq (z : SpaceTime d)
      (hz : z.2 ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ)) :
      J z = ∫ y in Uᶜ,
        (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal := by
    simp only [J, g, ite_eq_left hz]
  have hJbound (z : SpaceTime d)
      (hz : z.2 ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ)) : |J z| ≤ C := by
    rw [hJ_eq z hz]
    have h := patchedExteriorDifference_integrable_bound
      hd hs hK hlambda hLambda z.1 hz
    simpa only [C] using h.2.2
  have hw : Measurable w := humeas.measurable_mk
  have hGmeas : Measurable G := by
    dsimp [G]
    exact hw.mul hJmeas
  have hrep :
      (fun z : SpaceTime d => u z *
        (∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)) =ᵐ[
          (volume : Measure (SpaceTime d)).restrict (I ×ˢ E)] G := by
    have hspaceAE : ∀ᵐ z : SpaceTime d ∂volume.restrict (I ×ˢ E), z.2 ∈ E :=
      (ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono (subset_univ I) (subset_refl E))
        (ae_restrict_mem ((MeasurableSet.univ : MeasurableSet (univ : Set ℝ)).prod hE))).mono
          (fun _ hz => hz.2)
    filter_upwards [humeas.ae_eq_mk, hspaceAE] with z hzw hzE
    have hz : z.2 ∈ Metric.ball (0 : Space d) (6 / 9 : ℝ) :=
      inter_subset_right hzE
    change u z * (∫ y in Uᶜ, (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal) =
      w z * J z
    rw [hzw, ← hJ_eq z hz]
  have hspatial (t : ℝ) :
      eLpNorm (fun x : Space d => G (t, x)) ∞ μE ≤
        ENNReal.ofReal C *
          eLpNorm (fun x : Space d => w (t, x)) ∞ μE := by
    apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' ∞
      ((hGmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem hE] with x hx
    have hcoef := hJbound (t, x) (inter_subset_right hx)
    have hcoefENN : ‖J (t, x)‖ₑ ≤ ENNReal.ofReal C := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hcoef
    calc
      ‖G (t, x)‖ₑ = ‖w (t, x)‖ₑ * ‖J (t, x)‖ₑ := by
        dsimp [G]
        rw [eNorm_mul]
      _ ≤ ‖w (t, x)‖ₑ * ENNReal.ofReal C :=
        mul_le_mul_of_nonneg_left hcoefENN bot_le
      _ = ENNReal.ofReal C * ‖w (t, x)‖ₑ := by rw [mul_comm]
  let Gnorm : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x : Space d => G (t, x)) ∞ μE
  let Wnorm : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x : Space d => w (t, x)) ∞ μE
  have hGnormMeas : AEStronglyMeasurable Gnorm μI := by
    exact (measurable_spatial_eLpNorm ∞ E G hGmeas).aestronglyMeasurable.restrict
  have htime : ∀ᵐ t ∂μI, ‖Gnorm t‖ₑ ≤ ENNReal.ofReal C * ‖Wnorm t‖ₑ :=
    Filter.Eventually.of_forall fun t => by
      simpa only [Gnorm, Wnorm, eNorm_eq_self] using hspatial t
  have houter := eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hGnormMeas htime
  have hGnorm : mixedLpNorm p ∞ I E G ≤
      ENNReal.ofReal C * mixedLpNorm p ∞ I E w := by
    simpa only [mixedLpNorm, Gnorm, Wnorm, μI, μE] using houter
  have huNorm : mixedLpNorm p ∞ I E u = mixedLpNorm p ∞ I E w :=
    mixedLpNorm_congr_ae p ∞ I E humeas.ae_eq_mk
  calc
    _ = mixedLpNorm p ∞ I E G := mixedLpNorm_congr_ae p ∞ I E hrep
    _ ≤ ENNReal.ofReal C * mixedLpNorm p ∞ I E w := hGnorm
    _ = ENNReal.ofReal C * mixedLpNorm p ∞ I E u := by rw [← huNorm]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
