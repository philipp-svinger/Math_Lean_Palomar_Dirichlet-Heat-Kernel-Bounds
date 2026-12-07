/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfSmallScaleFreezing
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfWeightedCorrection
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSubtraction

/-! The child's actual comparison for the difference of the two barriers. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational Variational.Applications
open scoped ENNReal

/-- A sharp small-radius correction of the variable barrier is also the
correction of the actual defect. Subtract the original frozen barrier from
its homogeneous comparison. The child's genuine zero trace, weighted
mass and section bound all concern that same correction. -/
theorem hopf_defect_child_correction_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {Ω P : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (hP : IsCompact P) (hPF : P ⊆ frontier Ω) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ frontier Ω ∩ ball (0 : Space d) (1 / 2) →
      ∀ {ε r A : ℝ}, 0 < ε → ε ≤ 1 → 0 < r → r ≤ ε / 8 → r ≤ r₀ → 0 ≤ A →
        frontier Ω ∩ closedBall x₀ r ⊆ P →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (φ φ₀ : SpaceTime d → ℝ),
        let I := backwardInterval s t₀ r
        let J := backwardInterval s t₀ ε
        let D := Ω ∩ ball x₀ r
        let E := Ω ∩ ball x₀ ε
        let a := t₀ - r ^ (2 * s)
        let K₀ := frozenKernel K t₀ x₀
        let u (z : SpaceTime d) := φ z - φ₀ z
        IsWeakSolution s K J E φ 0 →
        IsWeakSolution s K₀ J E φ₀ 0 →
        φ =ᵐ[volume.restrict (J ×ˢ (ball x₀ ε \ Ω))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |φ z| ≤ 1) →
        (∀ᵐ z ∂volume.restrict (centeredCylinder s univ t₀ x₀ (ε / 2)),
          |φ z| ≤ A * ε ^ (-s) * ‖z.2 - x₀‖ ^ s) →
        ∃ (w : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)) (L : ℝ),
          0 ≤ L ∧ IsWeakSolution s K₀ I D (fun z => u z - w z) 0 ∧
          (∀ t x, x ∉ D → w (t, x) = 0) ∧
          ContinuousOn h (Icc a t₀) ∧ h a = 0 ∧
          (∀ t ∈ Icc a t₀, (h t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => w (t, x)) ∧
          AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧
          (∀ t ∈ Icc a t₀, eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ r)) ≤
            ENNReal.ofReal L) ∧
          IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ D) volume ∧
          (∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s) + r ^ ((d : ℝ) / 2 + s) * L ≤
            C * (1 + A) * ε ^ (-s) * r ^ ((d : ℝ) + 2 * s + σ) := by
  obtain ⟨C₀, hC₀, hSmall⟩ := hopf_small_scale_freezing_correction_exists
    hd hs hs₁ hds hσ hσs hlower hupper
  obtain ⟨C₁, r₀, hC₁, hr₀, hHardy⟩ :=
    hopf_boundary_correction_weighted_le_exists hd hs hα hΩ hΩc hP hPF
  let C := C₁ * Real.sqrt C₀
  refine ⟨C, r₀, mul_pos hC₁ (Real.sqrt_pos.2 hC₀), hr₀, ?_⟩
  intro t₀ x₀ ht₀ hx₀ ε r A hε hε₁ hr hrε hrsmall hA hCover K hK hHolder φ φ₀ I J D E a K₀ u
    hφ hφ₀ hZero hBound hHeight
  let L := Real.sqrt C₀ * (1 + A) * ε ^ (-s) * r ^ ((d : ℝ) / 2 + s + σ)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hrε' : r ≤ ε := by linarith only [hrε, hε]
  have hIJ : I ⊆ J := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hr hrε') _) le_rfl
  have hDE : D ⊆ E := inter_subset_inter_right _ (ball_subset_ball hrε')
  have hD : IsOpen D := hΩ.1.inter isOpen_ball
  have hφ₀r := IsWeakSolution.restrict s K₀ J I E D φ₀ 0 hφ₀ isOpen_Ioo hIJ hD hDE
  obtain ⟨w, h, hv, hwZero, hh, hh₀, hRep, hE, hEstimate⟩ :=
    hSmall Ω hΩ.1 t₀ x₀ ht₀ hx₀.2 ε r A hε hε₁ hr hrε hA K hK hHolder φ hφ hZero hBound hHeight
  have hv' : IsWeakSolution s K₀ I D (fun z => u z - w z) 0 := by
    have hEq : (fun z => (φ z - w z) - φ₀ z) = (fun z => u z - w z) := by
      funext z
      dsimp only [u]
      ring
    change IsWeakSolution s K₀ I D (fun z => u z - w z) (fun _ => 0)
    rw [← hEq]
    exact publicWeakSolution_sub_sameSource hv hφ₀r
  have hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) := by
    have hφM : AEStronglyMeasurable φ (volume.restrict (I ×ˢ univ)) :=
      hφ.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono_left hIJ) le_rfl)
    have hM := hφM.sub hv.2.2.2.1
    have hEq : (fun z => φ z - (φ z - w z)) = w := by
      funext z
      ring
    exact hEq ▸ hM
  have hRep' (t : ℝ) (ht : t ∈ Icc a t₀) :
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => w (t, x) := by
    obtain ⟨hm, he⟩ := hRep t ht
    exact he ▸ hm.coeFn_toLp
  have hLsq : L ^ 2 = C₀ * (1 + A) ^ 2 * ε ^ (-(2 * s)) *
      r ^ ((d : ℝ) + 2 * s + 2 * σ) := by
    have hPow (q : ℝ) (hq : 0 < q) (a : ℝ) : (q ^ a) ^ 2 = q ^ (a + a) := by
      rw [pow_two, ← Real.rpow_add hq]
    dsimp only [L]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hC₀.le, hPow ε hε, hPow r hr]
    rw [show -s + -s = -(2 * s) by ring,
      show ((d : ℝ) / 2 + s + σ) + ((d : ℝ) / 2 + s + σ) = (d : ℝ) + 2 * s + 2 * σ by ring]
  let Y := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
  have ha : a ≤ t₀ := sub_le_self _ (Real.rpow_nonneg hr.le _)
  have hSq (t : ℝ) (ht : t ∈ Icc a t₀) : ‖h t‖ ^ 2 + Y.toReal ≤ L ^ 2 := by
    have hTrace := (traceWeightedSup_spec ha (fun _ => 1) continuous_const h hh).2.1 t ht
    have hBound : ‖h t‖ ^ 2 ≤ 2 * traceWeightedSup a t₀ (fun _ => 1) h := by
      simp only [one_pow, one_mul] at hTrace
      linarith only [hTrace]
    exact (add_le_add hBound le_rfl).trans (hEstimate.trans_eq hLsq.symm)
  obtain ⟨hSec, hEnergy⟩ := hopf_barrier_defect_sections_le Ω hΩ.1 x₀ hL w h hRep' hwZero hSq
  obtain ⟨hInt, hMass⟩ := hHardy t₀ x₀ hx₀.1 hr hrsmall hL hCover w hw hwZero hE
    (hEnergy ha) (fun t ht => hSec t (Ioo_subset_Icc_self ht))
  refine ⟨w, h, L, hL, hv', hwZero, hh, hh₀, hRep', hw, hSec, hInt, hMass.trans_eq ?_⟩
  dsimp only [L, C]
  calc
    _ = (C₁ * Real.sqrt C₀) * (1 + A) * ε ^ (-s) *
      (r ^ ((d : ℝ) / 2 + s) * r ^ ((d : ℝ) / 2 + s + σ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hr]
      congr 2
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
