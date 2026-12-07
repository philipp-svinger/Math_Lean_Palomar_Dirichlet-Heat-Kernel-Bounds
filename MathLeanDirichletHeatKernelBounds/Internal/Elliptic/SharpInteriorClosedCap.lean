/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.EighthPatchCampanatoHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BallC1AlphaDomain
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicPatchFit
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalInteriorCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! Mixed-source sharp interior Hölder estimates through the closure of the half cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

/-- The interior estimate at order s on a normalized, closed half cylinder.
The solution is controlled by its whole-space height and the actual mixed
source. A containing smooth ball supplies geometry for Campanato embedding. -/
theorem sharp_interior_holder_on_closed_unit_half_exists
    {d : ℕ} {s σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let B := ball (0 : Space d) 1
      let A := cylinder s (univ : Set (Space d)) (1 / 2)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let F := mixedLpNorm q r J B f
        IsWeakSolution s K J B u f →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u z| ≤ M) →
        F < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s s (closure A) v ≤ ENNReal.ofReal (C * (M + F.toReal)) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let p := (d : ℝ) + 2 * s
  have hForcing : s ≤ 2 * s - k := by dsimp only [k]; linarith only [hGap]
  obtain ⟨Ci, hCi, hInterior⟩ := Interior.publicWeak_physical_interior_campanato_exists
    (γ := s) hs hs₁ hds hσ (hσs.trans (by linarith only [hs])) hlower hupper
    hs (lt_min (by linarith only [hs]) hs₁) hq hr hForcing
  obtain ⟨Rfit, hRfit, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 1 / 2) (b := 3 / 4) hs (by norm_num) (by norm_num)
  let a := min Rfit (1 / 8 : ℝ)
  have ha : 0 < a := lt_min hRfit (by norm_num)
  have ha₁ : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  obtain ⟨Ct, hCt, hTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  let D := ball (0 : Space d) 2
  have hD : IsC1AlphaDomain (1 / 2) D :=
    isC1AlphaDomain_ball hd (1 / 2) (by norm_num) (by norm_num) 0 2 (by norm_num)
  have hDc : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd isBounded_ball
  obtain ⟨Ce, hCe, hEmbed⟩ := campanato_holder_on_closed_origin_patch_exists
    (inner := 1 / 2) (outer := 3 / 4) hd hs hs hs₁ (by linarith only [hs])
    (by norm_num : (0 : ℝ) < 1 / 2) ha (by norm_num) (by norm_num) D hD hDc
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let G := V + Ct + 1
  let A₀ := V * Ci * a ^ (-s) * G
  have hA₀ : 0 < A₀ := by dsimp only [A₀, G]; positivity
  let C := Ce * (A₀ + V)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J B A K hK hKH u f M hM F hu huM hF
  let N := M + F.toReal
  have hN : 0 ≤ N := add_nonneg hM ENNReal.toReal_nonneg
  have hMN : M ≤ N := le_add_of_nonneg_right ENNReal.toReal_nonneg
  let P := cylinder s D (3 / 4)
  have hD' (b : ℝ) (hb : b ≤ 2) : D ∩ ball (0 : Space d) b = ball 0 b :=
    inter_eq_right.mpr (ball_subset_ball hb)
  have hA : cylinder s D (1 / 2) = A := by
    change cylinder s D (1 / 2) = cylinder s univ (1 / 2)
    rw [cylinder, cylinder, univ_inter, hD' _ (by norm_num)]
  have hPJ : P ⊆ J ×ˢ (univ : Set (Space d)) := by
    intro z hz
    have ht := hz.1.1
    have hPow : (3 / 4 : ℝ) ^ (2 * s) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
    exact ⟨⟨by linarith only [ht, hPow], hz.1.2⟩, mem_univ _⟩
  have hQ : centeredCylinder s D 0 0 (3 / 4) = P := centeredCylinder_zero_eq _ _ _
  obtain ⟨hInt, hMass⟩ := cylinder_abs_mass_le_of_ae_height hd s 0 0
    (show (0 : ℝ) < 3 / 4 by norm_num) D u
    (by rw [hQ]; exact hu.2.2.2.1.mono_measure (Measure.restrict_mono hPJ le_rfl)) hM
    (by rw [hQ]; exact ae_restrict_of_ae_restrict_of_subset hPJ huM)
  rw [hQ] at hInt hMass
  have hPMass : (∫ z in P, |u z|) ≤ V * N := by
    refine hMass.trans (mul_le_mul ?_ hMN hM (le_of_lt hV))
    exact mul_le_of_le_one_right hV.le (Real.rpow_le_one (by norm_num) (by norm_num)
      (show 0 ≤ (d : ℝ) + 2 * s by positivity))
  have hOsc (z : SpaceTime d) (hz : z ∈ cylinder s D (1 / 2)) (ρ : ℝ)
      (hρ : 0 < ρ) (hρa : ρ ≤ a) :
      (∫ w in centeredCylinder s D z.1 z.2 ρ, |u w - cylinderAverage s D z.1 z.2 ρ u|) ≤
        A₀ * N * ρ ^ (p + s) := by
    rw [hA] at hz
    obtain ⟨hI, hB⟩ := hFit z.1 z.2 hz a ha (min_le_left _ _)
    let I := backwardInterval s z.1 a
    let E := ball z.2 a
    let Q := centeredCylinder s univ z.1 z.2 a
    have hIJ : I ⊆ J := hI.trans (by
      have hPow : (3 / 4 : ℝ) ^ (2 * s) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
      exact Ioo_subset_Ioo (by linarith only [hPow]) le_rfl)
    have hEB : E ⊆ B := hB.trans (ball_subset_ball (by norm_num))
    have hEa : Q ⊆ J ×ˢ (univ : Set (Space d)) := prod_mono hIJ (subset_univ _)
    have hKHₐ : IsHolderKernelOn s σ upper Q K := by
      intro t x y hx hy
      exact hKH t x y (hEa hx) (hEa hy)
    have huₐ := IsWeakSolution.restrict s K J I B E u f hu isOpen_Ioo hIJ isOpen_ball hEB
    have hFa := frozen_mixed_source_norm_mono q r hIJ hEB hu.2.2.2.2.1
    have hFaFin := hFa.trans_lt hF
    have hFaReal := ENNReal.toReal_mono hF.ne hFa
    have hTa := (hTail (-1) 0 (by norm_num) z.2 (a / 2) M
      (half_pos ha) hM ∞ u hu.2.2.2.1 huM).1
    have hTa' := ae_restrict_of_ae_restrict_of_subset hIJ hTa
    obtain ⟨hIntA, hMassA⟩ := cylinder_abs_mass_le_of_ae_height hd s z.1 z.2 ha univ u
      (hu.2.2.2.1.mono_measure (Measure.restrict_mono hEa le_rfl)) hM
      (ae_restrict_of_ae_restrict_of_subset hEa huM)
    have hLp : (eLpNorm u 1 (volume.restrict Q)).toReal = ∫ w in Q, |u w| := by
      rw [eLpNorm_one_eq_lintegral_eNorm hIntA.aestronglyMeasurable]
      simp only [Real.eNorm_eq_ofReal_abs]
      rw [← ofReal_integral_eq_lintegral_ofReal hIntA.abs
        (Eventually.of_forall fun _ => abs_nonneg _)]
      exact ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _)
    have hNormalized :
        a ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict Q)).toReal ≤ V * M := by
      rw [hLp, show -(d : ℝ) - 2 * s = -p by dsimp only [p]; ring]
      refine (mul_le_mul_of_nonneg_left hMassA (Real.rpow_nonneg ha.le _)).trans_eq ?_
      change a ^ (-p) * (V * a ^ p * M) = _
      rw [show a ^ (-p) * (V * a ^ p * M) = (a ^ (-p) * a ^ p) * (V * M) by ring,
        ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
    have hSource : a ^ (2 * s - k) * (mixedLpNorm q r I E f).toReal ≤ F.toReal := by
      refine (mul_le_of_le_one_left ENNReal.toReal_nonneg
        (Real.rpow_le_one ha.le ha₁ ?_)).trans hFaReal
      linarith only [hForcing, hs]
    have hBudget : a ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict Q)).toReal +
        Ct * M + a ^ (2 * s - k) * (mixedLpNorm q r I E f).toReal ≤ G * N := by
      have hNM : F.toReal ≤ N := le_add_of_nonneg_left hM
      calc
        _ ≤ V * M + Ct * M + F.toReal := add_le_add (add_le_add hNormalized le_rfl) hSource
        _ ≤ V * N + Ct * N + N := add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hMN hV.le) (mul_le_mul_of_nonneg_left hMN hCt.le)) hNM
        _ = _ := by dsimp only [G]; ring
    have hMean := hInterior K hK z.1 z.2 a ha ha₁ hKHₐ u f (Ct * M)
      (mul_nonneg hCt.le hM) huₐ hFaFin hTa' ρ hρ hρa
    have hFitD : ball z.2 ρ ⊆ D := (ball_subset_ball hρa).trans
      (hB.trans (ball_subset_ball (by norm_num)))
    have hQEq : centeredCylinder s D z.1 z.2 ρ = centeredCylinder s univ z.1 z.2 ρ := by
      rw [centeredCylinder, centeredCylinder, univ_inter, inter_eq_right.mpr hFitD]
    have hm : cylinderAverage s D z.1 z.2 ρ u = cylinderAverage s univ z.1 z.2 ρ u := by
      dsimp only [cylinderAverage]
      rw [hQEq]
    rw [hm, hQEq, ← cylinderMeanOscillation_mul_volume s univ z.1 z.2 ρ
      (centeredCylinder_volume_ne_top hd s z.1 ρ z.2 hρ univ) u]
    have hMean' : cylinderMeanOscillation s univ z.1 z.2 ρ u ≤ Ci * (ρ / a) ^ s * (G * N) :=
      hMean.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Q, centeredCylinder, univ_inter] using hBudget) (by positivity))
    calc
      _ ≤ (V * ρ ^ p) * (Ci * (ρ / a) ^ s * (G * N)) := mul_le_mul
        (centeredCylinder_volume_real_upper hd s z.1 ρ z.2 hρ univ) hMean'
        (cylinderMeanOscillation_nonneg s univ z.1 z.2 ρ u) (by positivity)
      _ = _ := by
        dsimp only [A₀]
        rw [Real.div_rpow hρ.le ha.le, Real.rpow_neg ha.le, Real.rpow_add hρ p s]
        ring
  obtain ⟨v, hv, hvCont, hvNorm⟩ := hEmbed u (A₀ * N) (V * N)
    (mul_nonneg hA₀.le hN) (mul_nonneg hV.le hN) hInt hPMass hOsc
  rw [hA] at hv hvCont hvNorm
  have hEq : Ce * (A₀ * N + V * N) = C * N := by dsimp only [C]; ring
  rw [hEq] at hvNorm
  exact ⟨v, hv, hvCont, hvNorm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
