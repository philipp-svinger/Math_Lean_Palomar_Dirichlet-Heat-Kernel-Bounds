/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierBoundaryData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalHomogeneousBoundaryClosure
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientSectionContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundedPatchDistanceMoment

/-! A single closed-top representative for the homogeneous quotient estimates. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A single representative of the original weak solution transfers every
measured quotient-section bound to its closed time interval. Integrability
of the actual inverse barrier supplies the majorant at the curved boundary. -/
theorem homogeneous_barrier_quotient_closed_sections_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1) (hb : 0 < b)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (t₀ : ℝ) (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 8))
    (R : ℝ) (hR : 0 < R) (hR₈ : R ≤ 1 / 8)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (hψ : Continuous ψ) (T : ℝ) (hT : 0 ≤ T) :
    let I := backwardInterval s t₀ R
    let B := ball x₀ R
    let Q := I ×ˢ (Ω ∩ B)
    let q (z : SpaceTime d) := u z / ψ z.2
    let c := ⨍ z in Q, q z ∂volume
    let U (z : SpaceTime d) := u z - c * ψ z.2
    IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
    IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
    u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
    IntegrableOn q Q volume →
    (∀ x ∈ Ω ∩ B, b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ 1) →
    (∀ x ∈ B \ Ω, ψ x = 0) →
    (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
    let A := centeredCylinder s Ω t₀ x₀ (R / 8)
    ∃ v : SpaceTime d → ℝ, ContinuousOn v (closure A) ∧ u =ᵐ[volume.restrict A] v ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 8 → ∀ M : ℝ,
        (∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
          (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤ M) →
        ∀ t ∈ Icc (t₀ - ρ ^ (2 * s)) t₀,
          (∫ x in Ω ∩ ball x₀ ρ, |v (t, x) / ψ x - cylinderAverage s Ω t₀ x₀ ρ q|) ≤ M := by
  intro I B Q q c U hu hψWeak hZero hq hPowers hψZero hTail A
  let J := (R ^ s)⁻¹
  have hRp : 0 < R ^ s := Real.rpow_pos_of_pos hR _
  have hJ : 0 < J := inv_pos.mpr hRp
  have hψB (x : Space d) (hx : x ∈ Ω ∩ B) : 0 < ψ x ∧ ψ x ≤ J * R ^ s := by
    obtain ⟨hl, hu⟩ := hPowers x hx
    have hdPos := boundaryDistance_pos hΩ.1 hΩc hx.1
    refine ⟨(mul_pos hb (Real.rpow_pos_of_pos hdPos _)).trans_le hl, ?_⟩
    rwa [show J * R ^ s = 1 from inv_mul_cancel₀ hRp.ne']
  obtain ⟨hUWeak, hUZero, hUInt, hUTail, _⟩ :=
    homogeneous_barrier_shift_boundary_data hd hR hJ hT Ω hΩ.1 (fun _ => K) x₀ u ψ
      hu hψWeak hZero hq hψB hψZero hTail
  obtain ⟨w, hCont, hEq⟩ := parabolic_homogeneous_physical_l1_boundary_closure_rep_exists
    hd hs hs₁ hds hlower hupper hα Ω hΩ hΩc K hK hTrans t₀ x₀ R hR
      U ((2 : ℝ) ^ (2 * s) * T) (by positivity) hUWeak hUZero hUInt hUTail
  let v (z : SpaceTime d) := w z + c * ψ z.2
  have hv : ContinuousOn v (closure A) :=
    hCont.add (continuous_const.mul (hψ.comp continuous_snd)).continuousOn
  have hvEq : u =ᵐ[volume.restrict A] v := by
    filter_upwards [hEq] with z hz
    change u z - c * ψ z.2 = w z at hz
    dsimp only [v]
    rw [← hz, sub_add_cancel]
  obtain ⟨_, _, hMoment⟩ :=
    DistanceIntegrals.integral_boundaryDistance_neg_rpow_on_bounded_patch_exists
      hd hΩ hα hΩc (1 / 8) (1 / 8) s ⟨hs, hs₁⟩
  refine ⟨v, hv, hvEq, ?_⟩
  intro ρ hρ hρA M hM
  let Dρ := Ω ∩ ball x₀ ρ
  let Iρ := backwardInterval s t₀ ρ
  let Qρ := Iρ ×ˢ Dρ
  have hρR : ρ ≤ R := hρA.trans (by linarith only [hR])
  have hOpen : IsOpen Dρ := hΩ.1.inter isOpen_ball
  have hDb : IsCompact (closure Dρ) :=
    (isBounded_ball.subset (show Dρ ⊆ ball x₀ ρ from inter_subset_right)).isCompact_closure
  have hFit : Qρ ⊆ A := centeredCylinder_mono hs hρ hρA
  have hPos (x : Space d) (hx : x ∈ Dρ) : 0 < ψ x :=
    (hψB x ⟨hx.1, ball_subset_ball hρR hx.2⟩).1
  have hLT : t₀ - ρ ^ (2 * s) < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hρ _)
  have hvρ : ContinuousOn v (Icc (t₀ - ρ ^ (2 * s)) t₀ ×ˢ closure Dρ) := by
    have hCl : closure Qρ = Icc (t₀ - ρ ^ (2 * s)) t₀ ×ˢ closure Dρ := by
      change closure (Ioo (t₀ - ρ ^ (2 * s)) t₀ ×ˢ Dρ) = _
      rw [closure_prod_eq, closure_Ioo hLT.ne]
    rw [← hCl]
    exact hv.mono (closure_mono hFit)
  obtain ⟨hDistInt, _⟩ := hMoment x₀ hx₀ ρ hρ (hρR.trans hR₈)
  have hInv : IntegrableOn (fun x => (ψ x)⁻¹) Dρ volume :=
    integrableOn_inv_barrier_of_distance_moment hb Ω Dρ hΩ.1 hΩc hOpen.measurableSet
      inter_subset_left ψ hψ
      (fun x hx => (hPowers x ⟨hx.1, ball_subset_ball hρR hx.2⟩).1) hDistInt
  exact spatial_quotient_section_abs_integral_le_closed_of_ae hLT Dρ hOpen.measurableSet hDb u v ψ
    (cylinderAverage s Ω t₀ x₀ ρ q) M hvρ hψ hPos hInv
    (ae_restrict_of_ae_restrict_of_subset hFit hvEq) hM

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
