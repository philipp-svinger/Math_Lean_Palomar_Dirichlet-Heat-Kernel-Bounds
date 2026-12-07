/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedRescaledData
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationPowerMomentGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalFirstMomentTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The joint spacetime component of one power-moment gain in physical coordinates. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Pull an actual finite joint moment through the affine map. The measurable
model is built from the UNIT MemLp certificate, not postulated for raw u. -/
private theorem physicalJoint_power_pull
    {d : ℕ} (b : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (f : SpaceTime d → ℝ) (q : ℝ) (hq : 0 < q)
    (hm : MemLp (fun z => f (spacetimeAffine b x₀ R s hR
      (LinearIsometryEquiv.refl ℝ (Space d)) z)) (ENNReal.ofReal q)
      (volume.restrict (spacetimeAffine b x₀ R s hR
        (LinearIsometryEquiv.refl ℝ (Space d)) ⁻¹' A))) :
    MemLp f (ENNReal.ofReal q) (volume.restrict A) ∧
    eLpNorm f (ENNReal.ofReal q) (volume.restrict A) ^ q =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        eLpNorm (fun z => f (spacetimeAffine b x₀ R s hR
          (LinearIsometryEquiv.refl ℝ (Space d)) z)) (ENNReal.ofReal q)
          (volume.restrict (spacetimeAffine b x₀ R s hR
            (LinearIsometryEquiv.refl ℝ (Space d)) ⁻¹' A)) ^ q := by
  obtain ⟨hf, hscale⟩ := spacetime_eLpNorm_power_affine b x₀ R s q hR hq
    (LinearIsometryEquiv.refl ℝ (Space d)) A hA f hm
  have hD : 0 < R ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hR _
  refine ⟨hf, ?_⟩
  rw [hscale, ← mul_assoc, ← ENNReal.ofReal_mul hD.le,
    mul_inv_cancel₀ hD.ne', ENNReal.ofReal_one, one_mul]

/-- Actual physical joint gain. The positive radius is fixed before C; the
Jacobian/shift coefficient in C is exactly the R^(-2s) scaling loss.
This statement deliberately makes no physical terminal-time assertion. -/
theorem publicWeak_physical_joint_power_moment_gain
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
          ∫ x in ball x₀ (R / 2), |u (t, x + h) - u (t, x)| ^ p) ≤
            M * ‖h‖ ^ (p * β)) →
      ∀ h : Space d, ‖h‖ ≤ R / 256 →
      let v : SpaceTime d → ℝ := fun z =>
        u (z.1, z.2 + (2 : ℝ) • h) - 2 * u (z.1, z.2 + h) + u z
      MemLp v (ENNReal.ofReal (p + 1))
        (volume.restrict (Ioo (b - R ^ (2 * s) / 2) b ×ˢ ball x₀ (R / 16))) ∧
      eLpNorm v (ENNReal.ofReal (p + 1))
        (volume.restrict (Ioo (b - R ^ (2 * s) / 2) b ×ˢ ball x₀ (R / 16))) ^
          (p + 1) ≤ ENNReal.ofReal
            (C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) *
              M * ‖h‖ ^ (2 * s + p * β)) := by
  obtain ⟨Ct, hCt, hdata⟩ := publicWeak_normalized_rescaled_data
    (lambda := lambda) (Lambda := Lambda) hd hs0 hs1 R hR hRsmall hRtime
  obtain ⟨Cu, hCu, hgain⟩ := publicWeak_translation_power_moment_gain
    hd hs0 hs1 hlambda hLambda p β hp hβ
  let D : ℝ := R ^ ((d : ℝ) + 2 * s)
  let A : ℝ := D⁻¹ * R ^ (p * β)
  let γ : ℝ := 2 * s + p * β
  let C : ℝ := D * Cu * (1 + Ct) * A * (R⁻¹) ^ γ
  have hD : 0 < D := Real.rpow_pos_of_pos hR _
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal x₀ hx₀ b hb M hM hmoment h hh
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine b x₀ R s hR O
  let uR : SpaceTime d → ℝ := fun z => u (P z)
  let J : Set ℝ := Ioo (b - R ^ (2 * s)) b
  let Q : Set (SpaceTime d) :=
    Ioo (b - R ^ (2 * s) / 2) b ×ˢ ball x₀ (R / 16)
  let k : Space d := R⁻¹ • h
  let v : SpaceTime d → ℝ := fun z =>
    u (z.1, z.2 + (2 : ℝ) • h) - 2 * u (z.1, z.2 + h) + u z
  obtain ⟨hKR, htransR, huR, hlocalR, htailR, htailBound⟩ :=
    hdata hK hu htrans htail hlocal x₀ hx₀ b hb
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hq : 0 < p + 1 := by linarith only [hp]
  have hJI : J ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    have hb' : -(1 : ℝ) / 2 ≤ b ∧ b ≤ 0 := hb
    constructor <;> dsimp [J] at ht
    · linarith only [ht.1, hb'.1, hRtime]
    · exact lt_of_lt_of_le ht.2 hb'.2
  have hAESM : AEStronglyMeasurable u
      (volume.restrict (J ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono hJI Subset.rfl) le_rfl)
  have hballsub : ball x₀ (2 * R) ⊆ ball (0 : Space d) 2 := by
    intro y hy
    have hdist : ‖y - x₀‖ < 2 * R := by simpa only [mem_ball, dist_eq_norm] using hy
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
        |uR (t, x + a) - uR (t, x)| ^ p) ≤ (M * A) * ‖a‖ ^ (p * β) := by
    intro a ha
    have hRa : ‖R • a‖ ≤ R / 256 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      nlinarith only [ha, hR]
    have hscale := physical_first_moment_transport hd hs0 b x₀ hR hp0 a ha u hAESM hlocalJ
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
      R⁻¹ * ‖h‖ ≤ R⁻¹ * (R / 256) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR.le)
      _ = (1 : ℝ) / 256 := by field_simp [hR.ne']
  obtain ⟨hmemU, hboundU, _⟩ := hgain hKR huR htransR htailR hlocalR
    (M * A) (mul_nonneg hM hA.le) hunitMoment k hk
  have hshift (z : SpaceTime d) (a : Space d) :
      P (z.1, z.2 + a) = ((P z).1, (P z).2 + R • a) := by
    change (timeAffine b R s hR z.1,
      spatialAffine x₀ R hR O (z.2 + a)) =
        (timeAffine b R s hR z.1, spatialAffine x₀ R hR O z.2 + R • a)
    simp [O, spatialAffine_apply, smul_add, add_assoc]
  have hRk : R • k = h := by
    simp only [k, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hR2k : R • ((2 : ℝ) • k) = (2 : ℝ) • h := by
    rw [smul_comm R (2 : ℝ), hRk]
  have hv : (fun z : SpaceTime d =>
      uR (z.1, z.2 + (2 : ℝ) • k) - 2 * uR (z.1, z.2 + k) + uR z) =
      (fun z => v (P z)) := by
    funext z
    dsimp only [uR, v]
    rw [hshift, hshift, hRk, hR2k]
  have htime (a : ℝ) :
      (timeAffine b R s hR).symm (b + R ^ (2 * s) * a) = a := by
    rw [timeAffine_symm_apply]
    field_simp [(Real.rpow_pos_of_pos hR (2 * s)).ne']
    ring
  have hQpre : P ⁻¹' Q = Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 16) := by
    have ht : (timeAffine b R s hR) ⁻¹' Ioo (b - R ^ (2 * s) / 2) b =
        Ioo (-1 / 2 : ℝ) 0 := by
      have hform : Ioo (b - R ^ (2 * s) / 2) b =
          Ioo (b + R ^ (2 * s) * (-1 / 2)) (b + R ^ (2 * s) * 0) := by
        congr 1 <;> ring
      rw [hform, timeAffine_preimage_Ioo, htime, htime]
    have hx := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 16)
    have hc : spatialAffine x₀ R hR O 0 = x₀ := by simp [O, spatialAffine_apply]
    rw [hc, mul_one_div] at hx
    change (timeAffine b R s hR ⁻¹' Ioo (b - R ^ (2 * s) / 2) b) ×ˢ
      (spatialAffine x₀ R hR O ⁻¹' ball x₀ (R / 16)) = _
    rw [ht, hx]
  rw [hv] at hmemU hboundU
  have hmemPre : MemLp (fun z => v (P z)) (ENNReal.ofReal (p + 1))
      (volume.restrict (P ⁻¹' Q)) := by rw [hQpre]; exact hmemU
  obtain ⟨hmem, hnorm⟩ := physicalJoint_power_pull b x₀ R s hR Q
    (measurableSet_Ioo.prod measurableSet_ball) v (p + 1) hq hmemPre
  have htailReal : (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 uR).toReal ≤
      Ct * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top htailBound
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ Ct *
      (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal))] using ht
  have htailOne : 1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 uR).toReal ≤
      (1 + Ct) * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) := by
    have hS : 0 ≤ (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal :=
      ENNReal.toReal_nonneg
    nlinarith only [htailReal, hS]
  refine ⟨hmem, ?_⟩
  rw [hnorm, hQpre]
  calc
    _ ≤ ENNReal.ofReal D * ENNReal.ofReal
        (Cu * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 uR).toReal) *
          (M * A) * ‖k‖ ^ γ) := mul_le_mul_of_nonneg_left hboundU bot_le
    _ = ENNReal.ofReal (D * (Cu *
        (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 uR).toReal) *
          (M * A) * ‖k‖ ^ γ)) := (ENNReal.ofReal_mul hD.le).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ D * (Cu * ((1 + Ct) *
            (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal)) *
              (M * A) * ‖k‖ ^ γ) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htailOne hCu.le)
                (mul_nonneg hM hA.le))
              (Real.rpow_nonneg (norm_nonneg k) γ)) hD.le
        _ = _ := by
          rw [hkNorm, Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg h)]
          dsimp [C]
          ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
