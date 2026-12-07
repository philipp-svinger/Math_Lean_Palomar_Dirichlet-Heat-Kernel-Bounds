/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryAffineData
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedOriginalDataWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.QuantitativeTailRecenter
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import Mathlib.Tactic.Finiteness

/-! Normalize the original unit data on an actual physical boundary cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The original unit data of Theorem 1.2 normalize on any fixed physical
cap whose spatial and buffered-time ranges lie in the unit cylinder. The
normalized equation, zero trace, kernel conditions, and all three normalized
data norms use the actual pullback domain `X ⁻¹' Ω`. The positive finite data
constant is fixed before the cap center, time, orientation, kernel, solution,
and forcing. -/
theorem boundary_harnack_physical_data_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s) :
    ∀ (R τ : ℝ), (hR : 0 < R) → (hR₁ : R ≤ 1) →
      (hτ : 1 / 2 ≤ τ) → (hτ₁ : τ < 1) →
      ∃ C : ℝ, 0 < C ∧ ENNReal.ofReal C < ∞ ∧
        ∀ (Ω : Set (Space d)), IsC1AlphaDomain α Ω →
        ∀ (t₀ : ℝ) (x₀ : Space d) (O : Space d ≃ₗᵢ[ℝ] Space d),
          ball x₀ R ⊆ ball (0 : Space d) 1 →
          backwardInterval s t₀ R ⊆ backwardInterval s 0 τ →
          ∀ K : Kernel d, IsEllipticKernel s lower upper K →
            IsHolderKernelOn s σ upper (cylinder s univ 1) K →
            ∀ (u f : SpaceTime d → ℝ),
              IsWeakSolution s K (Ioo (-1 : ℝ) 0)
                (Ω ∩ ball (0 : Space d) 1) u f →
              u =ᵐ[volume.restrict
                (Ioo (-1 : ℝ) 0 ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
              eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
                  eLpNorm (tail s (1 / 2) 0 u) p
                    (volume.restrict (Ioo (-1 : ℝ) 0)) +
                  mixedLpNorm q r (Ioo (-1 : ℝ) 0)
                    (Ω ∩ ball (0 : Space d) 1) f ≤ 1 →
              let J := Ioo (-1 : ℝ) 0
              let _I := backwardInterval s t₀ R
              let _B := ball x₀ R
              let B₁ := ball (0 : Space d) 1
              let X := spatialAffine x₀ R hR O
              let P := spacetimeAffine t₀ x₀ R s hR O
              let Ω₁ := X ⁻¹' Ω
              let K₁ := rescaleKernel K s t₀ x₀ R hR O
              let U (z : SpaceTime d) := u (P z)
              let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
              IsWeakSolution s K₁ J (Ω₁ ∩ B₁) U F ∧
                U =ᵐ[volume.restrict (J ×ˢ (B₁ \ Ω₁))] 0 ∧
                IsEllipticKernel s lower upper K₁ ∧
                IsHolderKernelOn s σ upper (cylinder s univ 1) K₁ ∧
                (eLpNorm U 2 (volume.restrict (cylinder s Ω₁ 1)) +
                    tailTimeNorm p J s (1 / 2) 0 U +
                    mixedLpNorm q r J (Ω₁ ∩ B₁) F ≤ ENNReal.ofReal C) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  obtain ⟨Ctail, _, hTail⟩ :=
    Interior.publicWeak_buffered_weightedTail_original_L2_bound
      hd hs hs₁ hds q r hq hr hGap' lower upper hlower hupper
  intro R τ hR hR₁ hτ hτ₁
  have hτpos : 0 < τ := by linarith
  have hτpow : τ ^ (2 * s) < 1 := Real.rpow_lt_one hτpos.le hτ₁ hs₂
  have hτJ : backwardInterval s 0 τ ⊆ Ioo (-1 : ℝ) 0 := by
    exact Ioo_subset_Ioo (by linarith only [hτpow]) le_rfl
  let n : ℝ := (d : ℝ) + 2 * s
  let k : ℝ := (d : ℝ) + s + 1
  let Lbound : ℝ≥0∞ :=
    ENNReal.ofReal ((R ^ n)⁻¹) ^ invExponent (2 : ℝ≥0∞)
  let Tbound : ℝ≥0∞ :=
    ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
      ENNReal.ofReal ((3 : ℝ) ^ n * (R * (1 / 2)) ^ (-(d : ℝ))) *
      ENNReal.ofReal (Ctail * (2 / (1 - τ)) ^ k)
  let Nbound : ℝ≥0∞ := Lbound + Tbound + 1
  have hNboundFinite : Nbound < ∞ := by
    dsimp only [Nbound, Lbound, Tbound]
    finiteness
  have hNboundPos : 0 < Nbound := zero_lt_one.trans_le (le_add_left le_rfl)
  let C : ℝ := Nbound.toReal
  refine ⟨C, ENNReal.toReal_pos hNboundPos.ne' hNboundFinite.ne, ENNReal.ofReal_lt_top, ?_⟩
  intro Ω hΩ t₀ x₀ O hBall hIτ K hK hKH u f hWeak hZero hData
  let J : Set ℝ := Ioo (-1 : ℝ) 0
  let D : Set (Space d) := Ω ∩ ball (0 : Space d) 1
  let I : Set ℝ := backwardInterval s t₀ R
  let B : Set (Space d) := ball x₀ R
  let B₁ : Set (Space d) := ball (0 : Space d) 1
  let X := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let Ω₁ := X ⁻¹' Ω
  let K₁ := rescaleKernel K s t₀ x₀ R hR O
  let U (z : SpaceTime d) := u (P z)
  let F (z : SpaceTime d) := R ^ (2 * s) * f (P z)
  have hIJ : I ⊆ J := hIτ.trans hτJ
  have hB₁ : B ⊆ B₁ := by simpa only [B, B₁] using hBall
  have hCenterBall : x₀ ∈ B := by
    simpa only [B, mem_ball, dist_self] using hR
  have hx₀ : x₀ ∈ B₁ := hB₁ hCenterBall
  have hSub : Ω ∩ B ⊆ D := by
    intro x hx
    exact ⟨hx.1, hB₁ hx.2⟩
  have hWeakLocal : IsWeakSolution s K I (Ω ∩ B) u f := by
    exact IsWeakSolution.restrict s K J I D (Ω ∩ B) u f hWeak
      isOpen_Ioo hIJ (hΩ.1.inter isOpen_ball) hSub
  have hCapExterior : I ×ˢ (B \ Ω) ⊆ J ×ˢ (B₁ \ Ω) := by
    exact Set.prod_mono hIJ (by
      intro x hx
      exact ⟨hB₁ hx.1, hx.2⟩)
  have hZeroLocal : u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hCapExterior hZero
  have hData' :
      eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
        tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f ≤ 1 := by
    simpa only [tailTimeNorm, J, D] using hData
  have hOriginalMass := unit_weak_l2_norm_eq_and_finite Ω hΩ.1 K u f hWeak hZero
  have hLdata : eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) ≤ 1 :=
    (le_add_right (le_add_right le_rfl)).trans hData'
  have hTdata : tailTimeNorm p J s (1 / 2) 0 u ≤ 1 :=
    (le_add_right (le_add_left le_rfl)).trans hData'
  have hFdata : mixedLpNorm q r J D f ≤ 1 := (le_add_left le_rfl).trans hData'
  have hSumFull :
      eLpNorm u 2 (volume.restrict (J ×ˢ B₁)) +
          tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f ≤ 1 := by
    rw [hOriginalMass.1]
    exact hData'
  have hWeighted := hTail τ hτ hτ₁ p hp.le Ω hΩ.1 K hK u f hWeak hZero
    (hFdata.trans_lt ENNReal.one_lt_top) (hTdata.trans_lt ENNReal.one_lt_top)
  let Wbound : ℝ≥0∞ := ENNReal.ofReal (Ctail * (2 / (1 - τ)) ^ k)
  have hWeightedLocal : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict I) ≤ Wbound := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hIτ le_rfl)).trans ?_
    exact hWeighted.trans ((mul_le_mul' le_rfl hSumFull).trans_eq (mul_one Wbound))
  have hMeasGlobal : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hWeak.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono hIJ (subset_univ _)) le_rfl)
  have hTailRecenter := Interior.tailTimeNorm_le_uniform_weightedTailTimeNorm
    hd hs (r := R * (1 / 2)) (by positivity) (by linarith only [hR₁]) x₀
    (show ‖x₀‖ ≤ 1 from
      (by simpa only [B₁, mem_ball, dist_zero_right] using hx₀ : ‖x₀‖ < 1).le)
    p I u hMeasGlobal
  have hTailLocal : tailTimeNorm p I s (R * (1 / 2)) x₀ u ≤
      ENNReal.ofReal ((3 : ℝ) ^ n * (R * (1 / 2)) ^ (-(d : ℝ))) * Wbound := by
    exact hTailRecenter.trans (mul_le_mul' le_rfl hWeightedLocal)
  have hAffineData := sharp_boundary_equation_affine_data
    hd hs Ω hΩ.1 K t₀ x₀ R hR O q r u f hWeakLocal hZeroLocal
  rcases hAffineData with ⟨hWeak₁, hZero₁, hFScale⟩
  have hK₁ : IsEllipticKernel s lower upper K₁ :=
    IsEllipticKernel.rescale hK t₀ x₀ R hR O
  have hCapInAmbient : centeredCylinder s univ t₀ x₀ R ⊆ J ×ˢ B₁ := by
    change I ×ˢ (univ ∩ B) ⊆ J ×ˢ B₁
    exact Set.prod_mono hIJ (inter_subset_right.trans hB₁)
  have hCapInUnit : centeredCylinder s univ t₀ x₀ R ⊆ cylinder s univ 1 := by
    simpa only [cylinder, Real.one_rpow, univ_inter] using hCapInAmbient
  have hKHCap : IsHolderKernelOn s σ upper (centeredCylinder s univ t₀ x₀ R) K := by
    intro t x y hx hy hxy δ hδ z hz
    exact hKH t x y (hCapInUnit hx) (hCapInUnit hy) hxy δ hδ z hz
  have hKH₁ : IsHolderKernelOn s σ upper (cylinder s univ 1) K₁ := by
    have h := IsHolderKernelOn.rescale hKHCap hs hσ (hlower.le.trans hupper)
      t₀ x₀ R hR hR₁ O
    rw [spacetimeAffine_preimage_cylinder] at h
    simpa only [cylinder, univ_inter, Real.one_rpow] using h
  have hAmeas : MeasurableSet (centeredCylinder s Ω t₀ x₀ R) :=
    measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball)
  have hCap : centeredCylinder s Ω t₀ x₀ R ⊆ cylinder s Ω 1 := by
    simpa only [cylinder, Real.one_rpow, centeredCylinder, I, B, J, D] using Set.prod_mono hIJ hSub
  have hNorm := spacetime_eLpNorm_affine_of_aestronglyMeasurable t₀ x₀ (s := s) hR O
    hAmeas (hMeasGlobal.mono_measure
      (Measure.restrict_mono (Set.prod_mono le_rfl (subset_univ _)) le_rfl)) 2
  rw [spacetimeAffine_preimage_centeredCylinder t₀ x₀ R s hR O Ω] at hNorm
  have hL2Normed : eLpNorm U 2 (volume.restrict (cylinder s Ω₁ 1)) ≤ Lbound := by
    simp only [cylinder, Real.one_rpow, U, Ω₁, X, P, Lbound, n]
    rw [hNorm]
    exact (mul_le_mul' le_rfl ((eLpNorm_mono_measure _ (Measure.restrict_mono hCap le_rfl)).trans
      hLdata)).trans_eq (mul_one _)
  have hβ : 0 < 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) := by
    linarith only [hGap, hs]
  let β : ℝ := 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)
  have hFLocal : mixedLpNorm q r I (Ω ∩ B) f ≤ mixedLpNorm q r J D f :=
    Variational.Applications.frozen_mixed_source_norm_mono q r hIJ hSub
      hWeak.2.2.2.2.1
  have hFNormed : mixedLpNorm q r J (Ω₁ ∩ B₁) F ≤ 1 := by
    have hScale' : mixedLpNorm q r J (Ω₁ ∩ B₁) F =
        ENNReal.ofReal (R ^ β) * mixedLpNorm q r I (Ω ∩ B) f := by
      simpa only [J, B₁, B, I, F, P, β] using hFScale
    rw [hScale']
    have hfactor : ENNReal.ofReal (R ^ β) ≤ 1 := by
      dsimp only [β]
      exact ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hR.le hR₁ hβ.le)
    exact (mul_le_mul' hfactor hFLocal).trans
      (by rw [one_mul]; exact hFdata)
  have hAffineTail := ordinary_tail_time_norm_affine hd hs p t₀ x₀ hR O
    (ρ := 1 / 2) (by norm_num) u hMeasGlobal
  have hTNormed : tailTimeNorm p J s (1 / 2) 0 U ≤ Tbound := by
    change tailTimeNorm p J s (1 / 2) 0 U =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) * tailTimeNorm p I s (R * (1 / 2)) x₀ u
      at hAffineTail
    rw [hAffineTail]
    dsimp only [Tbound]
    rw [mul_assoc]
    exact mul_le_mul' le_rfl hTailLocal
  refine ⟨hWeak₁, hZero₁, hK₁, hKH₁, ?_⟩
  rw [show ENNReal.ofReal C = Nbound from ENNReal.ofReal_toReal hNboundFinite.ne]
  exact add_le_add (add_le_add hL2Normed hTNormed) hFNormed

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
