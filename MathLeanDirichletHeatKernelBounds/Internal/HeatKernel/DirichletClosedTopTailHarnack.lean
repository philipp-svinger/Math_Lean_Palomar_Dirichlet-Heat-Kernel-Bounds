/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalPositiveTailWeakHarnack
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletPointEvaluation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The tail Harnack estimate at the genuine closed top of an evolution strip. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Interior
open scoped ENNReal

/-- A genuine weak continuation across the terminal time supplies a
Harnack window containing that time. The estimate is transferred to the
given continuous left trace. -/
theorem dirichlet_closed_top_tail_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b T R : ℝ), 0 < R → a ≤ b - (3 / 2) * R ^ (2 * s) →
      b + (1 / 2) * R ^ (2 * s) ≤ T →
      ∀ (Ω : Set (Space d)) (x : Space d), ball x (16 * R / 7) ⊆ Ω →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (w v : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo a T) Ω v 0 →
        (∀ᵐ z ∂volume.restrict (Ioo a T ×ˢ (univ : Set (Space d))), 0 ≤ v z) →
        ContinuousOn w (Ioc a b ×ˢ Ω) →
        w =ᵐ[volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] v →
        (let p := R ^ (2 * s)
         let I := Ioo (b - (3 / 2) * p) (b + (1 / 2) * p)
         tailTimeNorm ∞ I s (8 * R / 7) x v < ∞) →
        let p := R ^ (2 * s)
        let J := Ioo (b - (19 / 16) * p) (b - (13 / 16) * p)
        tailTimeNorm 1 J s (R / 8) x w ≤ ENNReal.ofReal (C * p * w (b, x)) := by
  obtain ⟨C, hC, hHarnack⟩ :=
    publicWeak_physical_positive_tail_weak_harnack_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro a b T R hR ha hT Ω x hBall K hK w v hWeak hVPos hWCont hEq hTail p J
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  let t₀ := b - p / 2
  let I := Ioo (t₀ - p) (t₀ + p)
  let B := ball x (16 * R / 7)
  let F := Ioo (t₀ + p * (3 / 8)) (t₀ + p * (5 / 8)) ×ˢ ball x (R / 8)
  let L := Ioo (b - p / 8) b ×ˢ ball x (R / 8)
  have hIleft : t₀ - p = b - (3 / 2) * p := by dsimp [t₀]; ring
  have hIright : t₀ + p = b + (1 / 2) * p := by dsimp [t₀]; ring
  have hI : I ⊆ Ioo a T := by
    change Ioo (t₀ - p) (t₀ + p) ⊆ Ioo a T
    rw [hIleft, hIright]
    exact Ioo_subset_Ioo ha hT
  have hJ : J = Ioo (t₀ + p * (-11 / 16)) (t₀ + p * (-5 / 16)) := by
    change Ioo (b - (19 / 16) * p) (b - (13 / 16) * p) = _
    rw [show t₀ + p * (-11 / 16) = b - (19 / 16) * p by dsimp [t₀]; ring,
      show t₀ + p * (-5 / 16) = b - (13 / 16) * p by dsimp [t₀]; ring]
  have hL : L ⊆ F := by
    apply Set.prod_mono _ Subset.rfl
    intro t ht
    exact ⟨by dsimp [t₀]; linarith only [ht.1], by dsimp [t₀]; linarith only [ht.2, hp]⟩
  have hSmallBall : ball x (R / 8) ⊆ Ω :=
    (ball_subset_ball (by linarith only [hR])).trans hBall
  have hLTime : Ioo (b - p / 8) b ⊆ Ioo a b :=
    Ioo_subset_Ioo (by linarith only [ha, hp]) le_rfl
  have hLD : L ⊆ Ioo a b ×ˢ Ω := Set.prod_mono hLTime hSmallBall
  have hLCont := hWCont.mono
    (hLD.trans (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl))
  have hWeakLocal : IsWeakSolution s K I B v 0 :=
    IsWeakSolution.restrict s K (Ioo a T) I Ω B v 0 hWeak isOpen_Ioo hI isOpen_ball hBall
  have hPos : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), 0 ≤ v z :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hI Subset.rfl) hVPos
  have hTL : tailTimeNorm ∞ I s (8 * R / 7) x v < ∞ := by
    change tailTimeNorm ∞ (Ioo (t₀ - p) (t₀ + p)) s (8 * R / 7) x v < ∞
    rw [hIleft, hIright]
    exact hTail
  have hResult := hHarnack t₀ x R hR K hK v hWeakLocal ∞ (by simp) hTL hPos
  have hFinite : tailTimeNorm 1 J s (R / 8) x v < ∞ := by
    rw [hJ]
    exact hResult.1
  have hTailEq : tailTimeNorm 1 J s (R / 8) x w = tailTimeNorm 1 J s (R / 8) x v := by
    have hJSub : J ⊆ Ioo a b :=
      Ioo_subset_Ioo (by linarith only [ha, hp]) (by linarith only [hp])
    have hJAE := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hJSub (Subset.rfl : (univ : Set (Space d)) ⊆ univ)) hEq
    apply eLpNorm_congr_ae
    filter_upwards [ae_slices_of_ae_spacetime_restrict hJAE] with t ht
    have hSpace : (fun y => w (t, y)) =ᵐ[volume] (fun y => v (t, y)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact tail_congr_ae s (R / 8) x t hSpace
  let A := (tailTimeNorm 1 J s (R / 8) x v).toReal
  have hAEL : ∀ᵐ z ∂volume.restrict L, A ≤ C * p * w z := by
    have hH : ∀ᵐ z ∂volume.restrict F,
        tailTimeNorm 1 J s (R / 8) x v ≤ ENNReal.ofReal (C * p * v z) := by
      rw [hJ]
      exact hResult.2
    have hWL : w =ᵐ[volume.restrict L] v :=
      ae_restrict_of_ae_restrict_of_subset
        (hLD.trans (Set.prod_mono Subset.rfl (subset_univ Ω))) hEq
    have hV : ∀ᵐ z ∂volume.restrict L, 0 ≤ v z :=
      ae_restrict_of_ae_restrict_of_subset
        (hLD.trans (Set.prod_mono (Ioo_subset_Ioo le_rfl (by linarith only [hT, hp]))
          (subset_univ Ω))) hVPos
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hL hH, hWL, hV] with z hz he hpz
    rw [he]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hz).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hC.le hp.le) hpz))
  have hOpen : IsOpen L := isOpen_Ioo.prod isOpen_ball
  have hLe : ∀ z ∈ L, A ≤ C * p * w z :=
    leOn_of_ae_le_continuousOn volume hOpen continuousOn_const
      (continuousOn_const.mul hLCont) hAEL
  have hX : x ∈ ball x (R / 8) := mem_ball_self (by positivity)
  have hZ : (b, x) ∈ closure L := by
    change (b, x) ∈ closure (Ioo (b - p / 8) b ×ˢ ball x (R / 8))
    rw [closure_prod_eq, closure_Ioo (sub_lt_self _ (by positivity : 0 < p / 8)).ne]
    exact ⟨⟨sub_le_self _ (by positivity), le_rfl⟩, subset_closure hX⟩
  have hIn : (b, x) ∈ Ioc a b ×ˢ Ω := ⟨⟨by linarith only [ha, hp], le_rfl⟩, hSmallBall hX⟩
  have hCont : ContinuousWithinAt (fun z => C * p * w z) L (b, x) :=
    (continuousWithinAt_const.mul (hWCont (b, x) hIn)).mono
      (hLD.trans (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl))
  have hFinal := ContinuousWithinAt.closure_le hZ continuousWithinAt_const hCont hLe
  rw [hTailEq, ← ENNReal.ofReal_toReal hFinite.ne]
  exact ENNReal.ofReal_le_ofReal hFinal

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
