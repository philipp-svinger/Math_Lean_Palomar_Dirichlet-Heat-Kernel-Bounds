/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedRescaledData
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationPowerMomentGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalFirstMomentTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Physical terminal spatial moment from the actual original PDE and an actual
physical first-moment induction bound. The affine spatial Jacobian leaves the
radius-dependent loss `R^(-2s)` in the data constant. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Transport an actual spatial `MemLp` certificate through a spatial affine
map. A measurable model is made from the unit-scale certificate, then pushed
back to the actual physical function by the affine AE map. -/
private theorem physicalTerminal_spatial_power_pull
    {d : ℕ} (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (A : Set (Space d)) (hA : MeasurableSet A)
    (f : Space d → ℝ) (q : ℝ) (hq : 0 < q)
    (hm : MemLp
      (fun x => f (spatialAffine x₀ R hR O x)) (ENNReal.ofReal q)
      ((volume : Measure (Space d)).restrict
        (spatialAffine x₀ R hR O ⁻¹' A))) :
    MemLp f (ENNReal.ofReal q) ((volume : Measure (Space d)).restrict A) ∧
    eLpNorm f (ENNReal.ofReal q) ((volume : Measure (Space d)).restrict A) ^ q =
      ENNReal.ofReal (R ^ d) *
        eLpNorm (fun x => f (spatialAffine x₀ R hR O x))
          (ENNReal.ofReal q)
          ((volume : Measure (Space d)).restrict
            (spatialAffine x₀ R hR O ⁻¹' A)) ^ q := by
  let S := spatialAffine x₀ R hR O
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict A
  let ν : Measure (Space d) := (volume : Measure (Space d)).restrict (S ⁻¹' A)
  let fR : Space d → ℝ := fun x => f (S x)
  let fm := hm.aestronglyMeasurable.mk fR
  have hfm : Measurable fm := hm.aestronglyMeasurable.measurable_mk
  have heq : fR =ᵐ[ν] fm := hm.aestronglyMeasurable.ae_eq_mk
  let g : Space d → ℝ := fun y => fm (S.symm y)
  have hg : Measurable g := hfm.comp S.symm.continuous.measurable
  have hfeq : f =ᵐ[μ] g := by
    have hh := spatialAffine_ae_push x₀ R hR O A heq
    filter_upwards [hh] with y hy
    change f (S (S.symm y)) = fm (S.symm y) at hy
    simpa only [S.apply_symm_apply] using hy
  have hf : AEStronglyMeasurable f μ := hg.aestronglyMeasurable.congr hfeq.symm
  have hcomp : fR =ᵐ[ν] (fun x => g (S x)) := by
    filter_upwards [heq] with x hx
    simpa only [g, S.symm_apply_apply] using hx
  have hmomentMeas :
      Measurable (fun y => ENNReal.ofReal (|g y| ^ q)) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.rpow_const (fun _ => Or.inr hq.le)).measurable.comp hg)
  have hscale :
      eLpNorm fR (ENNReal.ofReal q) ν ^ q =
        ENNReal.ofReal ((R ^ d)⁻¹) *
          eLpNorm f (ENNReal.ofReal q) μ ^ q := by
    rw [eLpNorm_real_rpow_eq_lintegral ν q hq fR hm.aestronglyMeasurable,
      eLpNorm_real_rpow_eq_lintegral μ q hq f hf]
    calc
      _ = ∫⁻ x, ENNReal.ofReal (|g (S x)| ^ q) ∂ν := by
        apply lintegral_congr_ae
        filter_upwards [hcomp] with x hx
        rw [hx]
      _ = _ := by
        rw [show (∫⁻ x, ENNReal.ofReal (|f x| ^ q) ∂μ) =
            ∫⁻ x, ENNReal.ofReal (|g x| ^ q) ∂μ from
          lintegral_congr_ae
            (hfeq.fun_comp (fun a : ℝ => ENNReal.ofReal (|a| ^ q)))]
        exact spatialAffine_lintegral_restrict x₀ R hR O A hA _ hmomentMeas
  have hD : 0 < R ^ d := pow_pos hR d
  have hcancel :
      ENNReal.ofReal (R ^ d) * ENNReal.ofReal ((R ^ d)⁻¹) = 1 := by
    rw [← ENNReal.ofReal_mul hD.le, mul_inv_cancel₀ hD.ne', ENNReal.ofReal_one]
  have hidentity :
      eLpNorm f (ENNReal.ofReal q) μ ^ q =
        ENNReal.ofReal (R ^ d) * eLpNorm fR (ENNReal.ofReal q) ν ^ q := by
    rw [hscale, ← mul_assoc, hcancel, one_mul]
  have hfinite : eLpNorm f (ENNReal.ofReal q) μ ^ q < ∞ := by
    rw [hidentity]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hq.le hm.eLpNorm_ne_top)
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hq)).2
    ((ENNReal.rpow_lt_top_iff_of_pos hq).mp hfinite), hidentity⟩

private theorem physicalTerminal_rescale_moment_bound
    {d : ℕ} {R Cgain Cdata Sunit Sorig A M e : ℝ} {k h : Space d}
    (hR : 0 < R) (hCgain : 0 ≤ Cgain) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (htail : 1 + Sunit ≤ (1 + Cdata) * (1 + Sorig))
    (hk : ‖k‖ = R⁻¹ * ‖h‖) :
    (R ^ d) * (Cgain * (1 + Sunit) * (M * A) * ‖k‖ ^ e) ≤
      ((R ^ d) * Cgain * (1 + Cdata) * A * (R⁻¹) ^ e) *
        (1 + Sorig) * M * ‖h‖ ^ e := by
  calc
    _ ≤ (R ^ d) * (Cgain * ((1 + Cdata) * (1 + Sorig)) * (M * A) * ‖k‖ ^ e) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htail hCgain)
            (mul_nonneg hM hA)) (Real.rpow_nonneg (norm_nonneg k) _))
        (pow_nonneg hR.le d)
    _ = _ := by
      rw [hk, Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg h)]
      ring

/-- Actual physical terminal power-moment producer. The radius is fixed before
one constant is chosen. Its factored coefficient is exactly the unit-data and
spatial-Jacobian coefficient, algebraically `C_gain * (1 + C_data) * R^(-2s)`.
-/
theorem publicWeak_physical_terminal_power_moment_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (p β : ℝ) (hp : 2 ≤ p) (hβ : 0 < β)
    (R : ℝ) (hR : 0 < R) (hRsmall : R ≤ (1 : ℝ) / 8)
    (hRtime : R ^ (2 * s) ≤ (1 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞ →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      ∀ x₀ : Space d, ‖x₀‖ ≤ (1 : ℝ) / 2 →
      ∀ b : ℝ, b ∈ Icc (-(1 : ℝ) / 2) 0 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ h : Space d, ‖h‖ ≤ R / 256 →
        (∫ t in Ioo (b - R ^ (2 * s)) b,
          ∫ x in ball x₀ (R / 2),
            |u (t, x + h) - u (t, x)| ^ p) ≤ M * ‖h‖ ^ (p * β)) →
      ∀ h : Space d, ‖h‖ ≤ R / 256 →
      ∀ᵐ t ∂(volume : Measure ℝ).restrict
        (Ioo (b - R ^ (2 * s) / 2) b),
        MemLp (fun x => u (t, x + h) - u (t, x))
          (ENNReal.ofReal (p + 1))
          (volume.restrict (ball x₀ (R / 8))) ∧
        (eLpNorm (fun x => u (t, x + h) - u (t, x))
          (ENNReal.ofReal (p + 1))
          (volume.restrict (ball x₀ (R / 8)))) ^ (p + 1) ≤
          ENNReal.ofReal
            (C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) *
              M * ‖h‖ ^ (p * β)) := by
  obtain ⟨Cdata, hCdata, hdata⟩ :=
    publicWeak_normalized_rescaled_data (lambda := lambda) (Lambda := Lambda)
      hd hs0 hs1 R hR hRsmall hRtime
  obtain ⟨Cgain, hCgain, hgain⟩ :=
    publicWeak_translation_power_moment_gain
      hd hs0 hs1 hlambda hLambda p β hp hβ
  let D : ℝ := R ^ ((d : ℝ) + 2 * s)
  let A : ℝ := D⁻¹ * R ^ (p * β)
  let C : ℝ := (R ^ d) * Cgain * (1 + Cdata) * A * (R⁻¹) ^ (p * β)
  have hD : 0 < D := by dsimp [D]; exact Real.rpow_pos_of_pos hR _
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal x₀ hx₀ b hb M hM hmoment h hh
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine b x₀ R s hR O
  let T := timeAffine b R s hR
  let S := spatialAffine x₀ R hR O
  let uR : SpaceTime d → ℝ := fun z => u (P z)
  let J : Set ℝ := Ioo (b - R ^ (2 * s)) b
  let Iinner : Set ℝ := Ioo (b - R ^ (2 * s) / 2) b
  let Bphysical : Set (Space d) := ball x₀ (R / 8)
  let k : Space d := R⁻¹ • h
  obtain ⟨hKR, htransR, huR, hlocalR, htailR, htailBound⟩ :=
    hdata hK hu htrans htail hlocal x₀ hx₀ b hb
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hq : 0 < p + 1 := by linarith only [hp]
  have hJI : J ⊆ Ioo (-1 : ℝ) 0 :=
    Ioo_subset_Ioo (by have := hb.1; linarith only [this, hRtime]) hb.2
  have hAESM : AEStronglyMeasurable u
      (volume.restrict (J ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono hJI Subset.rfl) le_rfl)
  have hballsub : ball x₀ (2 * R) ⊆ ball (0 : Space d) 2 := by
    intro y hy
    have hdist : ‖y - x₀‖ < 2 * R := by
      simpa only [mem_ball, dist_eq_norm] using hy
    have hn : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
      calc
        ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    have hy0 : ‖y‖ < 2 := by linarith only [hdist, hn, hx₀, hRsmall]
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hy0
  have hlocalJ : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (J ×ˢ ball x₀ (2 * R)), |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hJI hballsub) hlocal
  have hunitMoment : ∀ a : Space d, ‖a‖ ≤ (1 : ℝ) / 256 →
      (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) (1 / 2),
        |uR (t, x + a) - uR (t, x)| ^ p) ≤
          (M * A) * ‖a‖ ^ (p * β) := by
    intro a ha
    have hRa : ‖R • a‖ ≤ R / 256 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      nlinarith only [ha, hR]
    have hscale := physical_first_moment_transport
      hd hs0 b x₀ hR hp0 a ha u hAESM hlocalJ
    have hbound := hmoment (R • a) hRa
    rw [hscale.2.2]
    calc
      D⁻¹ * (∫ t in J, ∫ x in ball x₀ (R / 2),
          |u (t, x + R • a) - u (t, x)| ^ p) ≤
          D⁻¹ * (M * ‖R • a‖ ^ (p * β)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hD.le)
      _ = (M * A) * ‖a‖ ^ (p * β) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
          Real.mul_rpow hR.le (norm_nonneg a)]
        dsimp [A]
        ring
  have hkNorm : ‖k‖ = R⁻¹ * ‖h‖ := by
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hk : ‖k‖ ≤ (1 : ℝ) / 256 := by
    rw [hkNorm]
    calc
      R⁻¹ * ‖h‖ ≤ R⁻¹ * (R / 256) :=
        mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR.le)
      _ = (1 : ℝ) / 256 := by field_simp [hR.ne']
  have hMunit : 0 ≤ M * A := mul_nonneg hM hA.le
  obtain ⟨_, _, hterminal⟩ :=
    hgain hKR huR htransR htailR hlocalR (M * A) hMunit hunitMoment k hk
  have htimePre : T ⁻¹' Iinner = Ioo (-1 / 2 : ℝ) 0 := by
    have hform : Iinner =
        Ioo (b + R ^ (2 * s) * (-1 / 2)) (b + R ^ (2 * s) * 0) := by
      dsimp [Iinner]; ring_nf
    have hsymm (a : ℝ) :
        T.symm (b + R ^ (2 * s) * a) = a := by
      rw [timeAffine_symm_apply]
      field_simp [(Real.rpow_pos_of_pos hR (2 * s)).ne']
      ring
    rw [hform, timeAffine_preimage_Ioo, hsymm, hsymm]
  rw [← htimePre] at hterminal
  have hterminalTime := timeAffine_ae_push b R s hR Iinner hterminal
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [O, spatialAffine_apply]
  have hBpre : S ⁻¹' Bphysical = ball (0 : Space d) (1 / 8) := by
    have hx := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 8)
    rw [hcenter, mul_one_div] at hx
    exact hx
  have htimeId (t : ℝ) : T (T.symm t) = t := T.apply_symm_apply t
  have hRk : R • k = h := by
    simp only [k, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hshift (t : ℝ) (x a : Space d) :
      P (T.symm t, x + a) = (t, S x + R • a) := by
    change (T (T.symm t), spatialAffine x₀ R hR O (x + a)) =
      (t, spatialAffine x₀ R hR O x + R • a)
    rw [htimeId]
    simp [O, spatialAffine_apply, smul_add, add_assoc]
  have hshiftDelta (t : ℝ) (x : Space d) :
      uR (T.symm t, x + k) - uR (T.symm t, x) =
        u (t, S x + h) - u (t, S x) := by
    have hbase : P (T.symm t, x) = (t, S x) := by
      simpa only [add_zero, smul_zero] using hshift t x 0
    dsimp only [uR]
    rw [hshift t x k, hbase, hRk]
  let Sorig : ℝ :=
    (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
  let Sunit : ℝ :=
    (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 uR).toReal
  have htailReal : Sunit ≤ Cdata * (1 + Sorig) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htailBound
    simpa only [Sunit, Sorig,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ Cdata * (1 +
        (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal))] using ht
  have htailOne : 1 + Sunit ≤ (1 + Cdata) * (1 + Sorig) := by
    have hSorig : 0 ≤ Sorig := ENNReal.toReal_nonneg
    nlinarith only [htailReal, hSorig]
  filter_upwards [hterminalTime] with t ht
  rcases ht with ⟨hmemUnit, hboundUnit⟩
  let f : Space d → ℝ := fun y => u (t, y + h) - u (t, y)
  have hcomp :
      (fun x => uR (T.symm t, x + k) - uR (T.symm t, x)) =
        (fun x => f (S x)) := by
    funext x
    simpa only [f] using hshiftDelta t x
  have hmemScaled : MemLp (fun x => f (S x)) (ENNReal.ofReal (p + 1))
      (volume.restrict (S ⁻¹' Bphysical)) := by
    rw [hBpre, ← hcomp]
    exact hmemUnit
  have hboundScaled :
      eLpNorm (fun x => f (S x)) (ENNReal.ofReal (p + 1))
        (volume.restrict (S ⁻¹' Bphysical)) ^ (p + 1) ≤
      ENNReal.ofReal (Cgain * (1 + Sunit) * (M * A) * ‖k‖ ^ (p * β)) := by
    rw [← hcomp, hBpre]
    exact hboundUnit
  obtain ⟨hmemPhysical, hscale⟩ :=
    physicalTerminal_spatial_power_pull x₀ R hR O Bphysical
      Metric.isOpen_ball.measurableSet f (p + 1) hq hmemScaled
  refine ⟨hmemPhysical, ?_⟩
  rw [hscale]
  calc
    ENNReal.ofReal (R ^ d) *
        eLpNorm (fun x => f (S x)) (ENNReal.ofReal (p + 1))
          (volume.restrict (S ⁻¹' Bphysical)) ^ (p + 1) ≤
      ENNReal.ofReal (R ^ d) *
        ENNReal.ofReal
          (Cgain * (1 + Sunit) * (M * A) * ‖k‖ ^ (p * β)) :=
            mul_le_mul_of_nonneg_left hboundScaled bot_le
    _ = ENNReal.ofReal ((R ^ d) *
          (Cgain * (1 + Sunit) * (M * A) * ‖k‖ ^ (p * β))) :=
            (ENNReal.ofReal_mul (pow_nonneg hR.le d)).symm
    _ ≤ ENNReal.ofReal (C * (1 + Sorig) * M * ‖h‖ ^ (p * β)) := by
      exact ENNReal.ofReal_le_ofReal (physicalTerminal_rescale_moment_bound
        hR hCgain.le hA.le hM htailOne hkNorm)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
