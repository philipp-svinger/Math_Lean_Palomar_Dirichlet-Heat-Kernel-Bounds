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
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData

/-! The unit interior Hölder step from buffered height and tail data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal.Elliptic
open Variational.Applications
open scoped ENNReal

/-- The all-center unit interior Campanato estimate embeds to a true Hölder
representative on the closed-top half cylinder. The radius `a` is chosen from
the fixed geometry before the solution, height, tail, or source data. -/
theorem unit_interior_holder_from_buffer_exists
    {d : ℕ} {s σ lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
    ∃ a C : ℝ, 0 < a ∧ a ≤ 1 / 8 ∧ 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let B := ball (0 : Space d) 1
      let Q1 := J ×ˢ B
      let Q34 := cylinder s (univ : Set (Space d)) (3 / 4)
      let I34 := backwardInterval s 0 (3 / 4)
      let A := cylinder s (univ : Set (Space d)) (1 / 2)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper Q1 K →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
        let F := mixedLpNorm q r J B f
        IsWeakSolution s K J B u f →
        (∀ᵐ z ∂volume.restrict Q34, |u z| ≤ M) →
        F < ∞ →
        (∀ x : Space d, x ∈ ball 0 (5 / 8) →
          ∀ᵐ t ∂volume.restrict I34,
            tail s (a / 2) x u t ≤ ENNReal.ofReal T) →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn A u v ∧ ContinuousOn v (closure A) ∧
          parabolicHolderNorm s γ (closure A) v ≤
            ENNReal.ofReal (C * (M + T + F.toReal)) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hγlt := (lt_min_iff.mp hγmax)
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  let β := 2 * s - k
  have hβ : 0 ≤ β := by dsimp only [β, k]; linarith only [hγ, hγF]
  obtain ⟨Ci, hCi, hInterior⟩ :=
    Interior.publicWeak_physical_interior_campanato_exists
      (γ := γ) hs hs₁ hds hσ hσs hlower hupper hγ hγmax hq hr hγF
  obtain ⟨Rfit, hRfit, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 5 / 8) (b := 3 / 4) hs (by norm_num) (by norm_num)
  let a := min Rfit (1 / 8 : ℝ)
  have ha : 0 < a := lt_min hRfit (by norm_num)
  have ha₈ : a ≤ 1 / 8 := min_le_right _ _
  have ha₁ : a ≤ 1 := ha₈.trans (by norm_num)
  let D := ball (0 : Space d) 2
  have hD : IsC1AlphaDomain (1 / 2) D :=
    isC1AlphaDomain_ball hd (1 / 2) (by norm_num) (by norm_num) 0 2 (by norm_num)
  have hDc : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd isBounded_ball
  obtain ⟨Ce, hCe, hEmbed⟩ :=
    campanato_holder_on_closed_origin_patch_exists
      (inner := 1 / 2) (outer := 5 / 8) hd hs hγ hγlt.2 hγlt.1
      (by norm_num : (0 : ℝ) < 1 / 2) ha (by norm_num) (by norm_num) D hD hDc
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let G := V + 2
  let p := (d : ℝ) + 2 * s
  let A0 := V * Ci * a ^ (-γ) * G
  have hA0 : 0 < A0 := by dsimp only [A0, G]; positivity
  let C := Ce * (A0 + V)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨a, C, ha, ha₈, hC, ?_⟩
  intro J B Q1 Q34 I34 A K hK hKH u f M T hM hT F hu huM hF hTail
  let N := M + T + F.toReal
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hMN : M ≤ N := by dsimp only [N]; linarith only [hM, hT, ENNReal.toReal_nonneg (a := F)]
  have hTN : T ≤ N := by dsimp only [N]; linarith only [hM, hT, ENNReal.toReal_nonneg (a := F)]
  have hFN : F.toReal ≤ N := by dsimp only [N]; linarith only [hM, hT]
  let P := cylinder s D (5 / 8)
  have hD' (b : ℝ) (hb : b ≤ 2) : D ∩ ball (0 : Space d) b = ball 0 b :=
    inter_eq_right.mpr (ball_subset_ball hb)
  have hA : cylinder s D (1 / 2) = A := by
    change cylinder s D (1 / 2) = cylinder s univ (1 / 2)
    rw [cylinder, cylinder, univ_inter, hD' _ (by norm_num)]
  have hPUniv : P = cylinder s univ (5 / 8) := by
    change cylinder s D (5 / 8) = cylinder s univ (5 / 8)
    rw [cylinder, cylinder, univ_inter, hD' _ (by norm_num)]
  have hP34 : P ⊆ Q34 := by
    rw [hPUniv]
    change cylinder s univ (5 / 8) ⊆ cylinder s univ (3 / 4)
    rw [← centeredCylinder_zero_eq s univ (5 / 8),
      ← centeredCylinder_zero_eq s univ (3 / 4)]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  have hPJ : P ⊆ J ×ˢ (univ : Set (Space d)) := by
    intro z hz
    have ht := hz.1.1
    have hPow : (5 / 8 : ℝ) ^ (2 * s) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
    exact ⟨⟨by linarith only [ht, hPow], hz.1.2⟩, mem_univ _⟩
  have hQp : centeredCylinder s D 0 0 (5 / 8) = P := centeredCylinder_zero_eq _ _ _
  obtain ⟨hInt, hMass⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.Elliptic.cylinder_abs_mass_le_of_ae_height
      hd s 0 0 (show (0 : ℝ) < 5 / 8 by norm_num) D u
      (by rw [hQp]; exact hu.2.2.2.1.mono_measure (Measure.restrict_mono hPJ le_rfl))
      hM (by rw [hQp]; exact ae_restrict_of_ae_restrict_of_subset hP34 huM)
  rw [hQp] at hInt hMass
  have hPMass : (∫ z in P, |u z|) ≤ V * N := by
    refine hMass.trans (mul_le_mul ?_ hMN hM hV.le)
    exact mul_le_of_le_one_right hV.le
      (Real.rpow_le_one (by norm_num) (by norm_num) (show 0 ≤ p by positivity))
  have hPow34 : (3 / 4 : ℝ) ^ (2 * s) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hs₂
  have hI34J : backwardInterval s 0 (3 / 4) ⊆ J := by
    exact Ioo_subset_Ioo (by linarith only [hPow34]) le_rfl
  have hHalfToFiveEighths :
      cylinder s (univ : Set (Space d)) (1 / 2) ⊆ cylinder s univ (5 / 8) := by
    rw [← centeredCylinder_zero_eq s univ (1 / 2),
      ← centeredCylinder_zero_eq s univ (5 / 8)]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  have hOsc (z : SpaceTime d) (hz : z ∈ cylinder s D (1 / 2)) (ρ : ℝ)
      (hρ : 0 < ρ) (hρa : ρ ≤ a) :
      (∫ w in centeredCylinder s D z.1 z.2 ρ,
        |u w - cylinderAverage s D z.1 z.2 ρ u|) ≤ A0 * N * ρ ^ (p + γ) := by
    rw [hA] at hz
    have hz58 : z ∈ cylinder s univ (5 / 8) := hHalfToFiveEighths hz
    obtain ⟨hI, hBfit⟩ := hFit z.1 z.2 hz58 a ha (min_le_left _ _)
    let I := backwardInterval s z.1 a
    let E := ball z.2 a
    let Q := centeredCylinder s univ z.1 z.2 a
    have hI1 : I ⊆ J := hI.trans hI34J
    have hE1 : E ⊆ B := hBfit.trans (ball_subset_ball (by norm_num))
    have hQJ : Q ⊆ J ×ˢ (univ : Set (Space d)) := by
      change centeredCylinder s univ z.1 z.2 a ⊆ J ×ˢ (univ : Set (Space d))
      rw [centeredCylinder]
      exact prod_mono hI1 (subset_univ _)
    have hQ1 : Q ⊆ Q1 := by
      change centeredCylinder s univ z.1 z.2 a ⊆ J ×ˢ B
      rw [centeredCylinder, univ_inter]
      exact prod_mono hI1 hE1
    have hQ34 : Q ⊆ Q34 := by
      change centeredCylinder s univ z.1 z.2 a ⊆ cylinder s univ (3 / 4)
      simp only [centeredCylinder, cylinder, univ_inter]
      exact Set.prod_mono (by simpa only [backwardInterval, zero_sub] using hI) hBfit
    have hKHₐ : IsHolderKernelOn s σ upper Q K := by
      intro t x y hx hy
      exact hKH t x y (hQ1 hx) (hQ1 hy)
    have huₐ := IsWeakSolution.restrict s K J I B E u f hu isOpen_Ioo hI1 isOpen_ball hE1
    have hFa := frozen_mixed_source_norm_mono q r hI1 hE1 hu.2.2.2.2.1
    have hFaFin := hFa.trans_lt hF
    have hFaReal := ENNReal.toReal_mono hF.ne hFa
    have hTa := hTail z.2 hz58.2.2
    have hTa' := ae_restrict_of_ae_restrict_of_subset hI hTa
    obtain ⟨hIntA, hMassA⟩ :=
      MathLeanDirichletHeatKernelBounds.Internal.Elliptic.cylinder_abs_mass_le_of_ae_height
        hd s z.1 z.2 ha univ u
        (hu.2.2.2.1.mono_measure (Measure.restrict_mono hQJ le_rfl)) hM
        (ae_restrict_of_ae_restrict_of_subset hQ34 huM)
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
    have hSource : a ^ β * (mixedLpNorm q r I E f).toReal ≤ F.toReal := by
      refine (mul_le_of_le_one_left ENNReal.toReal_nonneg
        (Real.rpow_le_one ha.le ha₁ hβ)).trans hFaReal
    have hBudget :
        a ^ (-(d : ℝ) - 2 * s) * (eLpNorm u 1 (volume.restrict Q)).toReal + T +
          a ^ β * (mixedLpNorm q r I E f).toReal ≤ G * N := by
      calc
        _ ≤ V * M + T + F.toReal :=
          add_le_add (add_le_add hNormalized le_rfl) hSource
        _ ≤ V * N + N + N :=
          add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hMN hV.le) hTN) hFN
        _ = _ := by dsimp only [G]; ring
    have hMean := hInterior K hK z.1 z.2 a ha ha₁ hKHₐ u f T hT
      huₐ hFaFin hTa' ρ hρ hρa
    have hFitD : ball z.2 ρ ⊆ D := (ball_subset_ball hρa).trans
      (hBfit.trans (ball_subset_ball (by norm_num)))
    have hQEq : centeredCylinder s D z.1 z.2 ρ = centeredCylinder s univ z.1 z.2 ρ := by
      rw [centeredCylinder, centeredCylinder, univ_inter, inter_eq_right.mpr hFitD]
    have hm : cylinderAverage s D z.1 z.2 ρ u = cylinderAverage s univ z.1 z.2 ρ u := by
      dsimp only [cylinderAverage]
      rw [hQEq]
    rw [hm, hQEq, ← cylinderMeanOscillation_mul_volume s univ z.1 z.2 ρ
      (centeredCylinder_volume_ne_top hd s z.1 ρ z.2 hρ univ) u]
    have hMean' :
        cylinderMeanOscillation s univ z.1 z.2 ρ u ≤ Ci * (ρ / a) ^ γ * (G * N) :=
      hMean.trans (mul_le_mul_of_nonneg_left
        (by simpa only [Q, centeredCylinder, univ_inter] using hBudget) (by positivity))
    calc
      _ ≤ (V * ρ ^ p) * (Ci * (ρ / a) ^ γ * (G * N)) := mul_le_mul
        (centeredCylinder_volume_real_upper hd s z.1 ρ z.2 hρ univ) hMean'
        (cylinderMeanOscillation_nonneg s univ z.1 z.2 ρ u) (by positivity)
      _ = _ := by
        dsimp only [A0]
        rw [Real.div_rpow hρ.le ha.le, Real.rpow_neg ha.le, Real.rpow_add hρ p γ]
        ring
  obtain ⟨v, hv, hvCont, hvNorm⟩ := hEmbed u (A0 * N) (V * N)
    (mul_nonneg hA0.le hN) (mul_nonneg hV.le hN) hInt hPMass hOsc
  rw [hA] at hv hvCont hvNorm
  have hEq : Ce * (A0 * N + V * N) = C * N := by dsimp only [C]; ring
  exact ⟨v, hv, hvCont, by simpa only [hEq] using hvNorm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
