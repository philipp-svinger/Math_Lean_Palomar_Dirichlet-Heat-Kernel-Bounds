/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedRescaledData
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationPowerMomentGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalFirstMomentTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RealLpMoments
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LocalizedFirstDifference
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One spatial first-difference gain on the smaller open cylinder in physical coordinates. See
Byun2023, `EI` and `before1`, and lines 1312–1490. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Genuine convex power-sum bound; the root-power cancellation is valid also
when A=0. This keeps the final tail and induction constants linear. -/
private theorem physicalFirst_root_add_power
    (q A : ℝ) (hq : 1 ≤ q) (hA : 0 ≤ A) :
    (A ^ (1 / q) + 1) ^ q ≤ (2 : ℝ) ^ (q - 1) * (A + 1) := by
  have hq0 : 0 < q := lt_of_lt_of_le zero_lt_one hq
  have hroot : (A ^ (1 / q)) ^ q = A := by
    rw [← Real.rpow_mul hA, one_div, inv_mul_cancel₀ hq0.ne', Real.rpow_one]
  have hadd : (A ^ (1 / q) + 1) ^ q ≤
      (2 : ℝ) ^ (q - 1) * ((A ^ (1 / q)) ^ q + (1 : ℝ) ^ q) := by
    exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow
      (⟨A ^ (1 / q), Real.rpow_nonneg hA _⟩ : NNReal) 1 hq
  simpa only [hroot, Real.one_rpow] using hadd

/-- Linear absorption, before any PDE context. -/
private theorem physicalFirst_budget
    (c a S M : ℝ) (hc : 0 ≤ c) (ha : 0 ≤ a) (hS : 0 ≤ S) (hM : 0 ≤ M) :
    c * (1 + S) * (M * a) + 1 ≤
      (c * a + 1) * (1 + S) * (M + 1) := by
  have hca : 0 ≤ c * a := mul_nonneg hc ha
  have hcaS : 0 ≤ c * a * S := mul_nonneg hca hS
  have hSM : 0 ≤ S * M := mul_nonneg hS hM
  nlinarith only [hca, hcaS, hSM, hS, hM]

private theorem physicalFirst_moment_of_root_bound
    {N : ℝ≥0∞} {p C A r β budget : ℝ}
    (hp : 1 ≤ p + 1) (hC : 0 ≤ C) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hbudget : A + 1 ≤ budget)
    (hN : N ≤ ENNReal.ofReal (C * (A ^ (1 / (p + 1)) + 1) * r ^ β)) :
    N ^ (p + 1) ≤ ENNReal.ofReal (C ^ (p + 1) * (2 : ℝ) ^ p * budget * r ^ ((p + 1) * β)) := by
  have hp₀ : 0 ≤ p + 1 := zero_le_one.trans hp
  have hroot := physicalFirst_root_add_power (p + 1) A hp hA
  rw [show p + 1 - 1 = p by ring] at hroot
  calc
    _ ≤ ENNReal.ofReal (C * (A ^ (1 / (p + 1)) + 1) * r ^ β) ^ (p + 1) :=
      ENNReal.rpow_le_rpow hN hp₀
    _ = ENNReal.ofReal (C ^ (p + 1) * (A ^ (1 / (p + 1)) + 1) ^ (p + 1) *
        r ^ ((p + 1) * β)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀]
      congr 1
      rw [Real.mul_rpow (by positivity : 0 ≤ C * (A ^ (1 / (p + 1)) + 1))
        (Real.rpow_nonneg hr _), Real.mul_rpow hC (by positivity),
        ← Real.rpow_mul hr, mul_comm β (p + 1)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hfactor := hroot.trans (mul_le_mul_of_nonneg_left hbudget
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p))
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfactor (Real.rpow_nonneg hC _)) (Real.rpow_nonneg hr _)

private theorem physicalFirst_norm_of_moment_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {q A r α β : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hr : 0 ≤ r) (hr₁ : r ≤ 1) (hβ : 0 ≤ β) (hβα : β ≤ α)
    (hf : MemLp f (ENNReal.ofReal q) μ)
    (hmoment : eLpNorm f (ENNReal.ofReal q) μ ^ q ≤ ENNReal.ofReal (A * r ^ (q * α))) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (A ^ (1 / q) * r ^ β) := by
  obtain ⟨_, hNorm⟩ := eLpNorm_le_of_rpow_le μ q A r α hq hA hr (hβ.trans hβα)
    f hf.aestronglyMeasurable hmoment
  exact hNorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' hr hr₁ hβ hβα) (Real.rpow_nonneg hA _)))

private theorem physicalFirst_child_preimage
    {d : ℕ} (b : ℝ) (x₀ : Space d) {R s : ℝ} (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spacetimeAffine b x₀ R s hR O ⁻¹'
      (Ioo (b - R ^ (2 * s) / 2) b ×ˢ ball x₀ (R / 128)) =
        Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 128) := by
  have htime (a : ℝ) :
      (timeAffine b R s hR).symm (b + R ^ (2 * s) * a) = a := by
    rw [timeAffine_symm_apply]
    field_simp [(Real.rpow_pos_of_pos hR (2 * s)).ne']
    ring
  have ht : (timeAffine b R s hR) ⁻¹' Ioo (b - R ^ (2 * s) / 2) b =
      Ioo (-1 / 2 : ℝ) 0 := by
    have hform : Ioo (b - R ^ (2 * s) / 2) b =
        Ioo (b + R ^ (2 * s) * (-1 / 2)) (b + R ^ (2 * s) * 0) := by
      congr 1 <;> ring
    rw [hform, timeAffine_preimage_Ioo, htime, htime]
  have hx := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) (1 / 128)
  have hc : spatialAffine x₀ R hR O 0 = x₀ := by simp [spatialAffine_apply]
  rw [hc, mul_one_div] at hx
  change (timeAffine b R s hR ⁻¹' Ioo (b - R ^ (2 * s) / 2) b) ×ˢ
    (spatialAffine x₀ R hR O ⁻¹' ball x₀ (R / 128)) = _
  rw [ht, hx]

/-- Actual conditional first-difference induction step at fixed physical R.
C precedes K/u/x₀/b/M/h; only the displayed physical p-moment is assumed.
The original extended infinity-tail is retained, and h=0 and M=0 are included. -/
theorem publicWeak_physical_first_difference_gain
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (p β βNext : ℝ) (hp : 2 ≤ p) (hβ : 0 < β)
    (hβNext : 0 < βNext) (hβNext1 : βNext < 1)
    (hβgain : βNext ≤ (2 * s + p * β) / (p + 1))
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
      let v : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
      MemLp v (ENNReal.ofReal (p + 1))
        (volume.restrict (Ioo (b - R ^ (2 * s) / 2) b ×ˢ ball x₀ (R / 128))) ∧
      eLpNorm v (ENNReal.ofReal (p + 1))
        (volume.restrict (Ioo (b - R ^ (2 * s) / 2) b ×ˢ ball x₀ (R / 128))) ^
          (p + 1) ≤ ENNReal.ofReal
            (C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal) *
              (M + 1) * ‖h‖ ^ ((p + 1) * βNext)) := by
  have hq0 : 0 < p + 1 := by linarith only [hp]
  have hq1 : 1 ≤ p + 1 := by linarith only [hp]
  obtain ⟨Ct, hCt, hdata⟩ := publicWeak_normalized_rescaled_data
    (lambda := lambda) (Lambda := Lambda) hd hs0 hs1 R hR hRsmall hRtime
  obtain ⟨Cu, hCu, hgain⟩ := publicWeak_translation_power_moment_gain
    hd hs0 hs1 hlambda hLambda p β hp hβ
  obtain ⟨Cc, hCc, hconvert⟩ := localized_first_difference_gain
    (d := d) (-1 / 2) (by norm_num) (by norm_num)
    (p + 1) hq1 βNext hβNext hβNext1
  let D : ℝ := R ^ ((d : ℝ) + 2 * s)
  let aR : ℝ := D⁻¹ * R ^ (p * β)
  let B : ℝ := Cu * (1 + Ct) * aR + 1
  let C : ℝ := D * (Cc ^ (p + 1) * (2 : ℝ) ^ p * B) *
    (R⁻¹) ^ ((p + 1) * βNext)
  have hD : 0 < D := Real.rpow_pos_of_pos hR _
  have haR : 0 < aR := by dsimp [aR]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal x₀ hx₀ b hb M hM hmoment h hh
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine b x₀ R s hR O
  let uR : SpaceTime d → ℝ := fun z => u (P z)
  let J : Set ℝ := Ioo (b - R ^ (2 * s)) b
  let Iinner : Set ℝ := Ioo (-1 / 2 : ℝ) 0
  let Q : Set (SpaceTime d) :=
    Ioo (b - R ^ (2 * s) / 2) b ×ˢ ball x₀ (R / 128)
  let k : Space d := R⁻¹ • h
  let v : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  let S : ℝ := (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u).toReal
  let SR : ℝ := (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 uR).toReal
  let A : ℝ := Cu * (1 + SR) * (M * aR)
  let raw : ℝ := (2 * s + p * β) / (p + 1)
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  have hSR : 0 ≤ SR := ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hraw : 0 < raw := lt_of_lt_of_le hβNext hβgain
  obtain ⟨hKR, htransR, huR, hlocalR, htailR, htailBound⟩ :=
    hdata hK hu htrans htail hlocal x₀ hx₀ b hb
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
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
        |uR (t, x + a) - uR (t, x)| ^ p) ≤ (M * aR) * ‖a‖ ^ (p * β) := by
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
      _ = (M * aR) * ‖a‖ ^ (p * β) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR,
          Real.mul_rpow hR.le (norm_nonneg a)]
        dsimp [aR]
        ring
  have hkNorm : ‖k‖ = R⁻¹ * ‖h‖ := by
    simp only [k, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hk : ‖k‖ ≤ (1 : ℝ) / 256 := by
    rw [hkNorm]
    calc
      R⁻¹ * ‖h‖ ≤ R⁻¹ * (R / 256) := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hR.le)
      _ = (1 : ℝ) / 256 := by field_simp [hR.ne']
  have hinnerSub : Iinner ⊆ Ioo (-1 : ℝ) 0 := Ioo_subset_Ioo (by norm_num) le_rfl
  have hAESMinner : AEStronglyMeasurable uR
      (volume.restrict (Iinner ×ˢ (univ : Set (Space d)))) :=
    huR.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono hinnerSub Subset.rfl) le_rfl)
  have hlocalInner : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Iinner ×ˢ ball (0 : Space d) (1 / 16)), |uR z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hinnerSub (ball_subset_ball (by norm_num))) hlocalR
  have hsecond : ∀ a : Space d, 0 < ‖a‖ → ‖a‖ < (1 : ℝ) / 256 →
      eLpNorm (fun z : SpaceTime d =>
        uR (z.1, z.2 + (2 : ℝ) • a) - 2 * uR (z.1, z.2 + a) + uR z)
        (ENNReal.ofReal (p + 1))
        (volume.restrict (Iinner ×ˢ ball (0 : Space d) (1 / 16))) ≤
          ENNReal.ofReal (A ^ (1 / (p + 1)) * ‖a‖ ^ βNext) := by
    intro a _ha0 ha
    obtain ⟨hmem2, hpower2, _⟩ := hgain hKR huR htransR htailR hlocalR
      (M * aR) (mul_nonneg hM haR.le) hunitMoment a ha.le
    have hexp : (p + 1) * raw = 2 * s + p * β := by
      dsimp [raw]
      field_simp [hq0.ne']
    exact physicalFirst_norm_of_moment_bound hq0 hA (norm_nonneg a)
      (ha.le.trans (by norm_num)) hβNext.le hβgain hmem2 (by rw [hexp]; exact hpower2)
  obtain ⟨hmemU, hnormU⟩ := hconvert uR hAESMinner hlocalInner
    (A ^ (1 / (p + 1))) (Real.rpow_nonneg hA _) hsecond k hk
  have htailReal : SR ≤ Ct * (1 + S) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top htailBound).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have htailOne : 1 + SR ≤ (1 + Ct) * (1 + S) := by
    nlinarith only [htailReal, hS]
  have hAbound : A + 1 ≤ B * (1 + S) * (M + 1) := by
    calc
      A + 1 ≤ (Cu * (1 + Ct)) * (1 + S) * (M * aR) + 1 := by
        dsimp only [A]
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left htailOne hCu.le) (mul_nonneg hM haR.le)
        nlinarith only [hm]
      _ ≤ B * (1 + S) * (M + 1) :=
        physicalFirst_budget (Cu * (1 + Ct)) aR S M (by positivity) haR.le hS hM
  have hunitPower := physicalFirst_moment_of_root_bound hq1 hCc.le hA (norm_nonneg k)
    hAbound hnormU
  have hshift (z : SpaceTime d) (a : Space d) :
      P (z.1, z.2 + a) = ((P z).1, (P z).2 + R • a) := by
    change (timeAffine b R s hR z.1,
      spatialAffine x₀ R hR O (z.2 + a)) =
        (timeAffine b R s hR z.1, spatialAffine x₀ R hR O z.2 + R • a)
    simp [O, spatialAffine_apply, smul_add, add_assoc]
  have hRk : R • k = h := by
    simp only [k, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  have hv : (fun z : SpaceTime d => uR (z.1, z.2 + k) - uR z) =
      (fun z => v (P z)) := by
    funext z
    dsimp only [uR, v]
    rw [hshift, hRk]
  have hQpre : P ⁻¹' Q = Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 128) :=
    physicalFirst_child_preimage b x₀ hR O
  rw [hv] at hmemU hunitPower
  have hmemPre : MemLp (fun z => v (P z)) (ENNReal.ofReal (p + 1))
      (volume.restrict (P ⁻¹' Q)) := by rw [hQpre]; exact hmemU
  let U : ℝ := Cc ^ (p + 1) * (2 : ℝ) ^ p * B *
    (1 + S) * (M + 1) * ‖k‖ ^ ((p + 1) * βNext)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hboundPre : eLpNorm (fun z => v (P z)) (ENNReal.ofReal (p + 1))
      (volume.restrict (P ⁻¹' Q)) ^ (p + 1) ≤ ENNReal.ofReal U := by
    rw [hQpre]
    simpa only [U, mul_assoc] using hunitPower
  obtain ⟨hmem, hphysical⟩ := spacetime_eLpNorm_power_physical_bound
    b x₀ R s (p + 1) U hR hq0 hU O Q
    (measurableSet_Ioo.prod measurableSet_ball) v hmemPre hboundPre
  refine ⟨hmem, hphysical.trans_eq ?_⟩
  congr 1
  change D * U = C * (1 + S) * (M + 1) * ‖h‖ ^ ((p + 1) * βNext)
  dsimp only [U]
  rw [hkNorm, Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg h)]
  dsimp only [C]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
