/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyInteriorData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyBoundaryCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalInteriorCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! The genuine Campanato oscillation at boundary and interior depth scales. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- On a fixed compact patch, the original domain cylinders have the exact
Campanato power at all small radii in the half cylinder. The same structural
parent fits both the boundary excess and the original interior data. -/
theorem morrey_campanato_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := Ioo (-1 : ℝ) 0
        let D := Ω ∩ ball (0 : Space d) 1
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := mixedLpNorm q r I D f
        let β := min (s - ε) (2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q))
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball 0 1 \ Ω))] 0 →
        F < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ (t₀ : ℝ) (x₀ : Space d), (t₀, x₀) ∈ cylinder s Ω (1 / 2) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
          (∫ z in centeredCylinder s Ω t₀ x₀ ρ, |u z - cylinderAverage s Ω t₀ x₀ ρ u|) ≤
            C * ρ ^ ((d : ℝ) + 2 * s + β) * (M + S.toReal + F.toReal) := by
  have hTwoS : 0 < 2 * s := by positivity
  let a := (1 / 2 : ℝ) ^ (2 * s)
  have ha : a < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hTwoS
  let Rcap := ((1 - a) / 2) ^ (2 * s)⁻¹
  have hCap : 0 < Rcap := Real.rpow_pos_of_pos (by linarith only [ha]) _
  have hCapPower : Rcap ^ (2 * s) = (1 - a) / 2 :=
    Real.rpow_inv_rpow (by linarith only [ha]) hTwoS.ne'
  let p : ℝ := (d : ℝ) + 2 * s
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let β := min (s - ε) (2 * s - k)
  have hβ : 0 < β := lt_min (by linarith only [hεs]) (by dsimp only [k]; linarith only [hgap])
  have hβs : β < s := (min_le_left _ _).trans_lt (by linarith only [hε])
  have hβmax : β < min (2 * s) 1 := lt_min (hβs.trans (by linarith only [hs])) (hβs.trans hs₁)
  have hβF : β ≤ 2 * s - k := min_le_right _ _
  obtain ⟨C₀, R₀, hC₀, hR₀, hR₀16, hR₀cap, hData⟩ :=
    morrey_interior_depth_and_excess_on_compact_patch_exists
      hd hs hs₁ hds hα hσ hσs hε hεs hlambda hLambda hq hr hgap hΩ hΩc Rcap hCap
  obtain ⟨C₁, hC₁, hInterior⟩ := Interior.publicWeak_physical_interior_campanato_exists
    (d := d) hs hs₁ hds hσ (hσs.trans (by linarith only [hs])) hlambda hLambda hβ hβmax hq hr hβF
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let Cb := 2 * (3 : ℝ) ^ s * C₀
  let Ci := V * C₁ * C₀
  let C := Cb + Ci
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hCb : 0 < Cb := by dsimp only [Cb]; positivity
  have hCi : 0 < Ci := by dsimp only [Ci]; positivity
  refine ⟨C, R₀, add_pos hCb hCi, hR₀, hR₀16, ?_⟩
  intro K hK hKH u f M hM I D S F β' hu hZero hF hHeight hS t₀ x₀ hz ρ hρ hρR
  let J := backwardInterval s t₀ R₀
  let B := Ω ∩ ball x₀ R₀
  let G := M + S.toReal + F.toReal
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have ht : t₀ ∈ Ioo (-a) 0 := hz.1
  have hx : x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 2) := hz.2
  have hR₀pow : R₀ ^ (2 * s) ≤ (1 - a) / 2 :=
    (Real.rpow_le_rpow hR₀.le hR₀cap hTwoS.le).trans_eq hCapPower
  have ht₀ : t₀ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [ht.1, ha], ht.2⟩
  have hJ : J ⊆ I := Ioo_subset_Ioo (by linarith only [ht.1, ha, hR₀pow]) ht.2.le
  have hBall : ball x₀ R₀ ⊆ ball (0 : Space d) 1 := by
    have hn : ‖x₀‖ < (1 / 2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx.2
    apply ball_subset_of_center_distance
    simp only [sub_zero]
    linarith only [hn, hR₀16]
  have hB : B ⊆ D := inter_subset_inter_right Ω hBall
  have hWeak := IsWeakSolution.restrict s K I J D B u f hu isOpen_Ioo hJ
    (hΩ.1.inter isOpen_ball) hB
  let Sj := tailTimeNorm ∞ J s 1 (0 : Space d) u
  let Fj := mixedLpNorm q r J B f
  let A := M + Sj.toReal + Fj.toReal
  have hSj : Sj ≤ S := eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hJ)
  have hFj : Fj ≤ F := frozen_mixed_source_norm_mono q r hJ hB hu.2.2.2.2.1
  have hAG : A ≤ G :=
    add_le_add (add_le_add le_rfl (ENNReal.toReal_mono hS.ne hSj)) (ENNReal.toReal_mono hF.ne hFj)
  obtain ⟨hAll, hDepthData⟩ := hData K hK hKH t₀ x₀ ht₀ hx u f M hM hWeak
    (ae_restrict_of_ae_restrict_of_subset (prod_mono hJ (sdiff_subset_sdiff_left hBall)) hZero)
    (hFj.trans_lt hF) (ae_restrict_of_ae_restrict_of_subset (prod_mono_left hJ) hHeight)
    (hSj.trans_lt hS)
  have hPowAdd : s + (p + min (s - k) (-ε)) = p + β := by
    dsimp only [β]
    rcases le_total (s - k) (-ε) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith only [h])]
      ring
    · rw [min_eq_right h, min_eq_left (by linarith only [h])]
      ring
  by_cases hDepth : boundaryDistance Ω x₀ ≤ 2 * ρ
  · obtain ⟨hω, hExcess⟩ := hAll ρ hρ hρR
    let Q := centeredCylinder s Ω t₀ x₀ ρ
    have hJρ : backwardInterval s t₀ ρ ⊆ J :=
      backwardInterval_subset (sub_le_sub_left (radius_two_mul_s_mono hs hρ hρR) _) le_rfl
    have huQ : AEStronglyMeasurable u (volume.restrict Q) := hWeak.2.2.2.1.mono_measure
      (Measure.restrict_mono_set _ (prod_mono hJρ (subset_univ _)))
    obtain ⟨_, hOsc⟩ := morrey_boundary_scale_oscillation_le_weighted_mass
      hs hρ Ω hΩ.1 hΩc x₀ hDepth u huQ hω
    have hWmass :
        (∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s) ≤ morreyExcess s σ Ω t₀ x₀ ρ u := by
      unfold morreyExcess
      exact le_add_of_nonneg_right (by positivity)
    have hCalc : (∫ z in Q, |u z - cylinderAverage s Ω t₀ x₀ ρ u|) ≤
        Cb * ρ ^ (p + β) * G := by
      refine hOsc.trans ((mul_le_mul_of_nonneg_left (hWmass.trans
        (hExcess.trans (mul_le_mul_of_nonneg_left hAG (by positivity)))) (by positivity)).trans_eq
          ?_)
      change (2 * (3 : ℝ) ^ s * ρ ^ s) *
        (C₀ * ρ ^ (p + min (s - k) (-ε)) * G) = Cb * ρ ^ (p + β) * G
      rw [show (2 * (3 : ℝ) ^ s * ρ ^ s) * (C₀ * ρ ^ (p + min (s - k) (-ε)) * G) =
          Cb * (ρ ^ s * ρ ^ (p + min (s - k) (-ε))) * G by dsimp only [Cb]; ring,
        ← Real.rpow_add hρ, hPowAdd]
    exact hCalc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCi.le) (by positivity)) hG)
  · let R := min (boundaryDistance Ω x₀ / 2) R₀
    let J₁ := backwardInterval s t₀ R
    let U := ball x₀ R
    obtain ⟨T, hT, hR, huR, hFR, htR, hBudget⟩ := hDepthData
    have hRR₀ : R ≤ R₀ := min_le_right _ _
    have hρR' : ρ ≤ R := le_min (by linarith only [lt_of_not_ge hDepth]) hρR
    have hR1 : R ≤ 1 := hRR₀.trans (hR₀16.trans (by norm_num))
    have hJ₁J : J₁ ⊆ J := backwardInterval_subset
      (sub_le_sub_left (radius_two_mul_s_mono hs hR hRR₀) _) le_rfl
    have hUB : U ⊆ ball (0 : Space d) 1 :=
      (ball_subset_ball hRR₀).trans hBall
    have hFit : centeredCylinder s (univ : Set (Space d)) t₀ x₀ R ⊆ cylinder s univ 1 := by
      simpa only [centeredCylinder, univ_inter, cylinder, Real.one_rpow, I] using
        prod_mono (hJ₁J.trans hJ) hUB
    have hKR : IsHolderKernelOn s σ Lambda (centeredCylinder s univ t₀ x₀ R) K := by
      intro t x y hxt hyt
      exact hKH t x y (hFit hxt) (hFit hyt)
    have hUmeas : AEStronglyMeasurable u (volume.restrict (J₁ ×ˢ U)) :=
      huR.2.2.2.1.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ U)))
    have hEqMass : (eLpNorm u 1 (volume.restrict (J₁ ×ˢ U))).toReal = ∫ z in J₁ ×ˢ U, |u z| := by
      rw [eLpNorm_one_eq_lintegral_eNorm hUmeas]
      simp only [Real.eNorm_eq_ofReal_abs]
      exact (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => abs_nonneg _)
        (by simpa only [Real.norm_eq_abs] using hUmeas.norm)).symm
    have hOsc := hInterior K hK t₀ x₀ R hR hR1 hKR u f T hT huR hFR htR ρ hρ hρR'
    have hSimpl : cylinderMeanOscillation s (univ : Set (Space d)) t₀ x₀ ρ u ≤
        C₁ * C₀ * ρ ^ β * G := by
      change cylinderMeanOscillation s (univ : Set (Space d)) t₀ x₀ ρ u ≤
        C₁ * (ρ / R) ^ β *
          (R ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict (J₁ ×ˢ U))).toReal +
            T + R ^ (2 * s - k) * (mixedLpNorm q r J₁ U f).toReal) at hOsc
      rw [hEqMass, show -(d : ℝ) - 2 * s = -p by dsimp only [p]; ring] at hOsc
      have hBudget' := hBudget.trans (mul_le_mul_of_nonneg_left hAG (by positivity))
      refine hOsc.trans ((mul_le_mul_of_nonneg_left hBudget' (by positivity)).trans_eq ?_)
      rw [Real.div_rpow hρ.le hR.le]
      have hRβ : R ^ β ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
      field_simp [hRβ]; rfl
    have hUΩ : U ⊆ Ω :=
      (ball_subset_ball ((min_le_left _ _).trans (by
        linarith only [boundaryDistance_nonneg Ω x₀]))).trans
        (ball_boundaryDistance_subset hx.1 hΩ.1 hΩc)
    have hBρ : ball x₀ ρ ⊆ Ω := (ball_subset_ball hρR').trans hUΩ
    have hQeq : centeredCylinder s Ω t₀ x₀ ρ =
        centeredCylinder s (univ : Set (Space d)) t₀ x₀ ρ := by
      simp only [centeredCylinder, univ_inter, inter_eq_right.mpr hBρ]
    have hAverage : cylinderAverage s Ω t₀ x₀ ρ u = cylinderAverage s univ t₀ x₀ ρ u := by
      unfold cylinderAverage
      rw [hQeq]
    rw [hQeq, hAverage]
    let Q := centeredCylinder s (univ : Set (Space d)) t₀ x₀ ρ
    have hQvol : (volume : Measure (SpaceTime d)) Q = ENNReal.ofReal (ρ ^ p * V) := by
      simpa only [Q, centeredCylinder, univ_inter, p, V] using interior_cylinder_volume_eq hd s t₀
        x₀ hρ
    have hQfin : (volume : Measure (SpaceTime d)) Q ≠ ∞ := hQvol ▸ ENNReal.ofReal_ne_top
    rw [← cylinderMeanOscillation_mul_volume s univ t₀ x₀ ρ hQfin u]
    change (volume : Measure (SpaceTime d)).real Q * _ ≤ _
    rw [measureReal_def, hQvol, ENNReal.toReal_ofReal (by positivity)]
    calc
      _ ≤ (ρ ^ p * V) * (C₁ * C₀ * ρ ^ β * G) :=
        mul_le_mul_of_nonneg_left hSimpl (by positivity)
      _ = Ci * ρ ^ (p + β) * G := by rw [Real.rpow_add hρ p β]; dsimp only [Ci]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCb.le) (by positivity)) hG

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
