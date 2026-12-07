/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FrozenCorrectionDepth
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceSectionSup

/-! The actual trace and Hardy budget of a zero-exterior Hopf correction. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational ReplacementEstimates
open scoped ENNReal

/-- A squared bound on the actual represented trace and full energy controls
every section on the parent ball and the full Sobolev seminorm. -/
theorem hopf_barrier_defect_sections_le
    {d : ℕ} {s t₀ R A : ℝ} (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    (hA : 0 ≤ A) (w : SpaceTime d → ℝ) :
    let a := t₀ - R ^ (2 * s)
    let I := backwardInterval s t₀ R
    let D := Ω ∩ ball x₀ R
    let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
    ∀ h : ℝ → Lp ℝ 2 (volume.restrict D),
      (∀ t ∈ Icc a t₀, (h t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => w (t, x)) →
      (∀ t x, x ∉ D → w (t, x) = 0) →
      (∀ t ∈ Icc a t₀, ‖h t‖ ^ 2 + E.toReal ≤ A ^ 2) →
      (∀ t ∈ Icc a t₀,
        eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤ ENNReal.ofReal A) ∧
      (a ≤ t₀ → E.toReal ^ (1 / 2 : ℝ) ≤ A) := by
  intro a I D E h hRep hZero hBudget
  have hD : MeasurableSet D := hΩ.measurableSet.inter measurableSet_ball
  constructor
  · intro t ht
    have htTrace := hBudget t ht
    have htSq : ‖h t‖ ^ 2 ≤ A ^ 2 :=
      (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans htTrace
    have htBound := (sq_le_sq₀ (norm_nonneg _) hA).1 htSq
    have hZeroAE : (fun x => w (t, x)) =ᵐ[volume.restrict (ball x₀ R \ D)] 0 := by
      apply ae_restrict_of_forall_mem (measurableSet_ball.diff hD)
      exact fun x hx => hZero t x hx.2
    have hNorm := eLpNorm_localZero_le D (ball x₀ R) hD (fun x => w (t, x)) hZeroAE
    have hEq : eLpNorm (fun x => w (t, x)) 2 (volume.restrict D) =
        ENNReal.ofReal ‖h t‖ := by
      rw [eLpNorm_congr_ae (hRep t ht).symm, ← Lp.eNorm_def, ofReal_norm]
    exact hNorm.trans (hEq.trans_le (ENNReal.ofReal_le_ofReal htBound))
  · intro ha
    have ht : E.toReal ≤ A ^ 2 := (le_add_of_nonneg_left (sq_nonneg _)).trans
      (hBudget t₀ ⟨ha, le_rfl⟩)
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq hA]
    exact Real.sqrt_le_sqrt ht

/-- At a boundary center the actual depth-weighted correction mass, together
with its section budget, gains the factor R^(d/2+s) from the Hardy estimate. -/
theorem hopf_boundary_correction_weighted_le_exists
    {d : ℕ} (hd : 0 < d) {s α : ℝ} (hs : 0 < s) (hα : 0 < α)
    {Ω P : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (hP : IsCompact P) (hPF : P ⊆ frontier Ω) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ frontier Ω →
      ∀ {R A : ℝ}, 0 < R → R ≤ R₀ → 0 ≤ A →
        frontier Ω ∩ closedBall x₀ R ⊆ P →
      ∀ w : SpaceTime d → ℝ,
        let I := backwardInterval s t₀ R
        let D := Ω ∩ ball x₀ R
        let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
        AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
        (∀ t x, x ∉ D → w (t, x) = 0) →
        E < ∞ → E.toReal ^ (1 / 2 : ℝ) ≤ A →
        (∀ t ∈ I, eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
          ENNReal.ofReal A) →
        IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ D) volume ∧
        (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) +
          R ^ ((d : ℝ) / 2 + s) * A ≤ C * R ^ ((d : ℝ) / 2 + s) * A := by
  obtain ⟨C, R₁, hC, hR₁, hBound⟩ :=
    frozen_correction_actual_depth_bound_on_compact_patch_exists hd hs hα hΩ hΩc hP hPF
  obtain ⟨R₂, hR₂, hInt⟩ :=
    frozen_correction_weighted_integrable_on_compact_patch_exists hd hs hα hΩ hΩc hP hPF
  refine ⟨2 * C, min R₁ R₂, by positivity, lt_min hR₁ hR₂, ?_⟩
  intro t₀ x₀ hx₀ R A hR hFit hA hCover w I D E hw hZero hE hEpow hSec
  have hZeroAE : w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    apply ae_restrict_of_forall_mem
      (measurableSet_Ioo.prod (hΩ.1.measurableSet.inter measurableSet_ball).compl)
    exact fun z hz => hZero z.1 z.2 hz.2
  have hxComp : x₀ ∈ Ωᶜ := by
    rw [hΩ.1.frontier_eq] at hx₀
    exact hx₀.2
  have hDepth : boundaryDistance Ω x₀ = 0 := infDist_zero_of_mem hxComp
  have hFactor : (max R (boundaryDistance Ω x₀)) ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) =
      R ^ ((d : ℝ) / 2 + s) := by
    rw [hDepth, max_eq_left hR.le, ← Real.rpow_add hR]
    congr 1
    ring
  refine ⟨hInt t₀ x₀ R A hR (hFit.trans (min_le_right _ _)) hA hCover w
    hw hZeroAE hE hSec, ?_⟩
  have hWeighted := hBound t₀ x₀ R A hR (hFit.trans (min_le_left _ _)) hA hCover w
    hw hZeroAE hE hSec
  rw [hFactor] at hWeighted
  refine hWeighted.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl hEpow)
    (by positivity)).trans_eq ?_)
  ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
