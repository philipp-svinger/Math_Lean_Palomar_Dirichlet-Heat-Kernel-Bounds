/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1Replacement
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FrozenCorrectionBudget
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DistanceIntegrals

/-! The physical weighted comparison for the original caloric replacement
on sufficiently small cylinders around a fixed (C^{1,\alpha}) domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open scoped ENNReal Topology

/-- Weighted freezing for the original local data. The same correction
gives the homogeneous comparison, zero initial trace, actual section
supremum and the two depth-weighted errors. Weighted integrability of
the original data on the parent cylinder follows from the domain and
the local height bound. -/
theorem frozen_weighted_replacement_with_integrability_exists
    {d : ℕ} (hd : 0 < d) {s α σ lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 ≤ σ) (hσs : σ < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩne : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let I₈ := backwardInterval s t₀ (8 * R)
      let B₈ := ball x₀ (8 * R)
      let D₈ := Ω ∩ B₈
      let D := Ω ∩ ball x₀ R
      let S := tailTimeNorm ∞ I₈ s 1 (0 : Space d) u
      let F := (mixedLpNorm q r I₈ D₈ f).toReal
      let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
      IsWeakSolution s K I₈ D₈ u f →
      u =ᵐ[volume.restrict (I₈ ×ˢ (B₈ \ Ω))] 0 →
      mixedLpNorm q r I₈ D₈ f < ∞ →
      (∀ᵐ z ∂volume.restrict (I₈ ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
      S < ∞ →
      (∀ᵐ t ∂volume.restrict I₈, modifiedTail s σ (ball 0 1) (4 * R) x₀ u t ≤ ENNReal.ofReal T) →
      ∃ w : SpaceTime d → ℝ,
        let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc a t₀),
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))
        IsWeakSolution s (frozenKernel K t₀ x₀) I D (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ D → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ D → Tendsto
          (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2 (volume.restrict A))
          (𝓝[>] a) (𝓝 0)) ∧
        AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧ N < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (I₈ ×ˢ D₈) volume ∧
        IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ D) volume ∧
        (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) +
          (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * N.toReal ≤
        C * (R ^ σ * ((∫ z in I₈ ×ˢ D₈, |u z| / boundaryDistance Ω z.2 ^ s) +
          R ^ ((d : ℝ) + 2 * s) * (max (8 * R) (boundaryDistance Ω x₀)) ^ (-s) * T) +
          R ^ ((d : ℝ) + 3 * s) * (M + S.toReal + R ^ (-k) * F)) := by
  obtain ⟨C₀, hC₀, hL1⟩ := frozen_replacement_l1_budget_exists
    hd hs hs₁ hds hσ hσs hlambda hLambda hq hr hgap
  let P := frontier Ω ∩ closedBall (0 : Space d) 1
  have hP : IsCompact P := (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  obtain ⟨C, Rh, hC, hRh, hWeighted⟩ :=
    ReplacementEstimates.frozen_weighted_budget_of_l1_correction_exists
    (σ := σ) hd hs hα.1 hΩ hΩne hP inter_subset_left C₀ hC₀
  obtain ⟨δ, hδ, _, _, hDepthIntegrable⟩ := integral_boundaryDistance_neg_rpow
    hd hΩ hα hΩne (0 : Space d) 1 s ⟨hs, hs₁⟩
  obtain ⟨Ri, hRi, hIntegrable⟩ :=
    ReplacementEstimates.frozen_correction_weighted_integrable_on_compact_patch_exists
      hd hs hα.1 hΩ hΩne hP inter_subset_left
  let R₀ := min (1 / 16 : ℝ) (min Rh (min Ri (δ / 8)))
  refine ⟨C, R₀, hC, lt_min (by norm_num) (lt_min hRh (lt_min hRi (by positivity))), ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ R hR hR₀ u f M T hM hT a I I₈ B₈ D₈ D S F k'
    hweak hzero hsource hlocal hS hTtail
  have hRsmall : R ≤ 1 / 16 := hR₀.trans (min_le_left ..)
  have hRh' : R ≤ Rh := (hR₀.trans (min_le_right ..)).trans (min_le_left ..)
  have hRi' : R ≤ Ri := ((hR₀.trans (min_le_right ..)).trans (min_le_right ..)).trans
    (min_le_left _ _)
  have hRδ : 8 * R ≤ δ := by
    have h := ((hR₀.trans (min_le_right ..)).trans (min_le_right ..)).trans
      (min_le_right Ri (δ / 8))
    linarith
  have hx₀' : dist x₀ (0 : Space d) < 1 / 2 := hx₀
  have hxUnit : x₀ ∈ ball (0 : Space d) 1 := mem_ball.mpr (by linarith)
  have hcover : frontier Ω ∩ closedBall x₀ R ⊆ P := by
    intro x hx
    have hdist : dist x x₀ ≤ R := hx.2
    exact ⟨hx.1, mem_closedBall.mpr ((dist_triangle x x₀ 0).trans (by linarith))⟩
  have hB₈ : B₈ ⊆ ball (0 : Space d) 1 := by
    intro x hx
    have hdist : dist x x₀ < 8 * R := hx
    exact mem_ball.mpr ((dist_triangle x x₀ 0).trans_lt (by linarith))
  have hD₈ : D₈ ⊆ ball (0 : Space d) 1 := inter_subset_right.trans hB₈
  have hu₈ : AEStronglyMeasurable u (volume.restrict (I₈ ×ˢ D₈)) :=
    hweak.2.2.2.1.mono_measure
      (Measure.restrict_mono_set _ (prod_mono_right (subset_univ _)))
  have hWeight : IntegrableOn (fun x => boundaryDistance Ω x ^ (-s)) D₈ volume :=
    (hDepthIntegrable x₀ hxUnit (8 * R) (by positivity) hRδ).1
  have hInt : IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (I₈ ×ˢ D₈) volume := by
    let μ : Measure ℝ := volume.restrict I₈
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hProd : IntegrableOn (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ (-s))
        (I₈ ×ˢ D₈) volume := by
      rw [IntegrableOn, spacetime_restrict_eq_prod]
      exact hWeight.comp_snd μ
    have hdMeas : Measurable (fun z : SpaceTime d => boundaryDistance Ω z.2 ^ s) :=
      ((continuous_infDist_pt Ωᶜ).measurable.comp measurable_snd).pow_const s
    have hMeas : AEStronglyMeasurable (fun z => |u z| / boundaryDistance Ω z.2 ^ s)
        (volume.restrict (I₈ ×ˢ D₈)) := by
      change AEStronglyMeasurable
        ((fun z => |u z|) / fun z => boundaryDistance Ω z.2 ^ s) (volume.restrict (I₈ ×ˢ D₈))
      simpa only [Real.norm_eq_abs] using
        (hu₈.aemeasurable.norm.div hdMeas.aemeasurable).aestronglyMeasurable
    apply (hProd.const_mul M).mono' hMeas
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono_right hD₈) hlocal]
      with z hz
    have hδx := boundaryDistance_nonneg Ω z.2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (abs_nonneg _) (Real.rpow_nonneg hδx _)),
      div_eq_mul_inv, ← Real.rpow_neg hδx]
    exact mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg hδx _)
  obtain ⟨w, hv, hwz, htrace, hw, hN, hE, hbudget⟩ :=
    hL1 Ω hΩ.1 K hK hHolder t₀ x₀ ht₀ hx₀ R hR hRsmall u f M T hM hT
      hweak hzero hsource hlocal hS hTtail
  let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc a t₀),
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))
  have hAEzero : w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball).compl :
        MeasurableSet (I ×ˢ Dᶜ))] with z hz
    exact hwz z.1 z.2 hz.2
  have hsections (t : ℝ) (ht : t ∈ I) :
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal N.toReal := by
    rw [ENNReal.ofReal_toReal hN.ne]
    exact le_iSup_of_le t (le_iSup_of_le (Ioo_subset_Ioc_self ht) le_rfl)
  have hWInt := hIntegrable t₀ x₀ R N.toReal hR hRi' ENNReal.toReal_nonneg hcover
    w hw hAEzero hE hsections
  exact ⟨w, hv, hwz, htrace, hw, hN, hE, hInt, hWInt,
    hWeighted t₀ x₀ R N.toReal (M + S.toReal) T (R ^ (-k') * F) hR hRh'
      ENNReal.toReal_nonneg (add_nonneg hM ENNReal.toReal_nonneg) hT
      (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
      hcover u w hzero hInt hw hAEzero hE hsections hbudget⟩

/-- The original weighted estimate follows from the same correction
and closed-top section bounds. -/
theorem frozen_weighted_replacement_exists
    {d : ℕ} (hd : 0 < d) {s α σ lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 ≤ σ) (hσs : σ < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩne : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let I₈ := backwardInterval s t₀ (8 * R)
      let B₈ := ball x₀ (8 * R)
      let D₈ := Ω ∩ B₈
      let D := Ω ∩ ball x₀ R
      let S := tailTimeNorm ∞ I₈ s 1 (0 : Space d) u
      let F := (mixedLpNorm q r I₈ D₈ f).toReal
      let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
      IsWeakSolution s K I₈ D₈ u f →
      u =ᵐ[volume.restrict (I₈ ×ˢ (B₈ \ Ω))] 0 →
      mixedLpNorm q r I₈ D₈ f < ∞ →
      (∀ᵐ z ∂volume.restrict (I₈ ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
      S < ∞ →
      (∀ᵐ t ∂volume.restrict I₈, modifiedTail s σ (ball 0 1) (4 * R) x₀ u t ≤ ENNReal.ofReal T) →
      ∃ w : SpaceTime d → ℝ,
        let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc a t₀),
          eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))
        IsWeakSolution s (frozenKernel K t₀ x₀) I D (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ D → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ D → Tendsto
          (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2 (volume.restrict A))
          (𝓝[>] a) (𝓝 0)) ∧
        AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧ N < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) +
          (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * N.toReal ≤
        C * (R ^ σ * ((∫ z in I₈ ×ˢ D₈, |u z| / boundaryDistance Ω z.2 ^ s) +
          R ^ ((d : ℝ) + 2 * s) * (max (8 * R) (boundaryDistance Ω x₀)) ^ (-s) * T) +
          R ^ ((d : ℝ) + 3 * s) * (M + S.toReal + R ^ (-k) * F)) := by
  obtain ⟨C, R₀, hC, hR₀, hMain⟩ := frozen_weighted_replacement_with_integrability_exists
    hd hs hs₁ hds hα hσ hσs hlambda hLambda hq hr hgap hΩ hΩne
  refine ⟨C, R₀, hC, hR₀, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ R hR hR₀' u f M T hM hT a I I₈ B₈ D₈ D S F k
    hWeak hZero hSource hLocal hFar hTail
  obtain ⟨w, hV, hSupport, hTrace, hMeas, hN, hE, _, _, hBudget⟩ :=
    hMain K hK hHolder t₀ x₀ ht₀ hx₀ R hR hR₀' u f M T hM hT
      hWeak hZero hSource hLocal hFar hTail
  exact ⟨w, hV, hSupport, hTrace, hMeas, hN, hE, hBudget⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
