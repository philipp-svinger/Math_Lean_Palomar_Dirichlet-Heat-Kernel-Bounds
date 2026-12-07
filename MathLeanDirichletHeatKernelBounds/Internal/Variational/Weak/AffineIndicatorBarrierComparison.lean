/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBufferedComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorBallOperator
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineIndicatorBarrierResidual
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineIndicatorBarrierTrace

/-! Comparison of the actual affine elliptic-indicator barrier with the
constructed parabolic exterior-indicator solution. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- A positive barrier slope can be chosen from the lower ellipticity mass and
interval length before the upper ellipticity bound or kernel is supplied. -/
theorem exteriorIndicator_barrier_slope_exists {d : ℕ} {s «λ» R a b : ℝ}
    (hlambda : 0 < «λ») (hR : 0 < R) (hab : a < b)
    {B : Set (Space d)} (hbB : Bornology.IsBounded B) (hBpos : 0 < volume B) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ exteriorIndicatorMass s «λ» R B / 2 ∧
      κ * (b - a) ≤ 1 / 2 := by
  have hm := exteriorIndicatorMass_pos (s := s) hlambda hR hbB hBpos
  have hT : 0 < b - a := sub_pos.mpr hab
  refine ⟨min (exteriorIndicatorMass s «λ» R B / 2) ((1 / 2) / (b - a)),
    lt_min (half_pos hm) (div_pos (by norm_num) hT), min_le_left _ _, ?_⟩
  exact (le_div_iff₀ hT).mp (min_le_right _ _)

/-- An affine-in-time barrier built from the stationary indicator solution lies below the
parabolic exterior-indicator solution almost everywhere. Both have continuous interior traces
starting at zero. -/
theorem exteriorIndicator_affine_barrier_comparison_exists
    {d : ℕ} (hd : 0 < d) {s «λ» a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b) (hlambda : 0 < «λ»)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (hBpos : 0 < volume B) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (R : ℝ) (hR : 0 < R) (hupper : ∀ x ∈ D, ∀ y ∈ B, ‖x - y‖ ≤ R) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ exteriorIndicatorMass s «λ» R B / 2 ∧
      κ * (b - a) ≤ 1 / 2 ∧
      ∀ (Λ : ℝ) (K0 : Space d → Space d → ℝ≥0∞)
        (hK : IsEllipticKernel s «λ» Λ (fun _ => K0)) (hΛ : «λ» ≤ Λ),
      let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
        hD.measurableSet hB hbD hbB δ hδ hsep
      let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
        (0 : HsZero d s D →L[ℝ] ℝ) g
      let p : SpaceTime d → ℝ := fun z =>
        κ * (z.1 - a) * ψ z.2 + (1 / 2 : ℝ) * B.indicator (fun _ => 1) z.2
      ∃ (φ : SpaceTime d → ℝ) (h hp : ℝ → Lp ℝ 2 (volume.restrict D)),
        IsWeakSolution s (fun _ => K0) (Ioo a b) D φ (fun _ => 0) ∧
        (∀ t x, x ∉ D → φ (t, x) = B.indicator (fun _ => 1) x) ∧
        ContinuousOn h (Icc a b) ∧ h a = 0 ∧
        (∀ t, ∃ hm : MemLp (fun x => φ (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => φ (t, x)) = h t) ∧
        ContinuousOn hp (Icc a b) ∧ hp a = 0 ∧
        (∀ t, ∃ hm : MemLp (fun x => p (t, x)) 2 (volume.restrict D),
          hm.toLp (fun x => p (t, x)) = hp t) ∧
        (∀ t ∈ Icc a b,
          (hp t : Space d → ℝ) ≤ᵐ[volume.restrict D] (h t : Space d → ℝ)) ∧
        p ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] φ := by
  classical
  obtain ⟨κ, hκ, hκmass, hκtime⟩ :=
    exteriorIndicator_barrier_slope_exists (s := s) hlambda hR hab hbB hBpos
  refine ⟨κ, hκ, hκmass, hκtime, ?_⟩
  intro Λ K0 hK hΛ
  let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
    hD.measurableSet hB hbD hbB δ hδ hsep
  let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
    (0 : HsZero d s D →L[ℝ] ℝ) g
  let p : SpaceTime d → ℝ := fun z =>
    κ * (z.1 - a) * ψ z.2 + (1 / 2 : ℝ) * B.indicator (fun _ => 1) z.2
  let f : SpaceTime d → ℝ := fun z =>
    κ * ψ z.2 + (1 / 2 : ℝ) * (-(∫ y in B, (K0 z.2 y).toReal))
  have hpWeak : IsWeakSolution s (fun _ => K0) (Ioo a b) D p f :=
    elliptic_exterior_indicator_affine_barrier_isWeakSolution hd hs hs1 hab
      D B hD hB hbD hbB δ hδ hsep K0 hK hlambda hΛ κ
  have hf : f ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] 0 :=
    elliptic_exterior_indicator_affine_barrier_residual_nonpos hd hs hs1
      D B hD hB hbD hbB hBpos hδ hsep hR hupper K0 hK hlambda hΛ κ hκ.le hκmass
  obtain ⟨hp, hpcont, hpinit, hpsections, hpExt⟩ :=
    elliptic_exterior_indicator_affine_barrier_trace_data hd hs hs1 hab
      D B hD hB hbD hbB δ hδ hsep K0 hK hlambda hΛ hκ.le hκtime
  have hc : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict (Ioo a b)) :=
    memLp_const 1
  obtain ⟨φ, h, hWeak, hExt, hcont, hinit, hsections, _, _⟩ :=
    exteriorBall_parabolic_solution_exists hd hs hs1 hab D B hD hB hbD hbB
      δ hδ hsep (fun _ => K0) hK hlambda hΛ (fun _ => 1) hc 0
  have hpTrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hp t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => p (t, x)) := by
    exact Eventually.of_forall fun t => by
      obtain ⟨hm, heq⟩ := hpsections t
      rw [← heq]
      exact hm.coeFn_toLp
  have hTrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x)) := by
    exact Eventually.of_forall fun t => by
      obtain ⟨hm, heq⟩ := hsections t
      rw [← heq]
      exact hm.coeFn_toLp
  have hpExtOpen : p ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)]
      (fun z => B.indicator (fun _ => 1) z.2) :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono Ioo_subset_Icc_self Subset.rfl) hpExt
  have hExtOrder : p ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] φ := by
    filter_upwards [hpExtOpen,
      ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz hzD
    simpa only [hExt z.1 z.2 hzD.2, one_mul] using hz
  have hInitOrder : (hp a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (h a : Space d → ℝ) := by
    rw [hpinit, hinit]
  have horder := weakSubSup_buffered_comparison hd s a b hs hs1 hab D p φ f
    (fun _ => 0) (weakSolution_isWeakSubsolution hpWeak)
    (weakSolution_isWeakSupersolution hWeak) hf hExtOrder hp h hpcont hcont
    hpTrace hTrace hInitOrder (hlambda.le.trans hΛ) hK.1
    (fun t x y hxy => (hK.2.2 t x y hxy).2)
  refine ⟨φ, h, hp, hWeak, ?_, hcont, hinit, hsections, hpcont, hpinit,
    hpsections, horder.1, horder.2⟩
  intro t x hx
  simpa only [one_mul] using hExt t x hx

end MathLeanDirichletHeatKernelBounds.Internal.Variational
