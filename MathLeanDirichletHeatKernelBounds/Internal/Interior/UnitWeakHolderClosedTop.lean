/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitWeakHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTopHolderExtension
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Tactic.NormNum

/-! Baseline parabolic Hölder representatives for actual bounded unforced
public weak solutions with the original finite infinity-tail datum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An actual bounded unforced weak solution has an AE equal continuous
representative on the proper quarter-cylinder, with data-only parabolic
Hölder exponent and coefficient. -/
theorem publicWeak_unit_bounded_parabolic_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ beta C : ℝ, 0 < beta ∧ beta < min 1 (2 * s) ∧ 0 < C ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (ball (0 : Space d) 1) u (fun _ => 0) →
        tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2) (0 : Space d) u < ∞ →
      ∀ A : ℝ, 0 ≤ A →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ A) →
        ∃ v : {z : SpaceTime d // z ∈
            Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → ℝ,
          Continuous v ∧
          HolderWith (Real.toNNReal (2 * C *
              (A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2) (0 : Space d) u).toReal)))
            (Real.toNNReal (min beta (beta / (2 * s)))) v ∧
          (∀ᵐ z : {z : SpaceTime d // z ∈
              Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} ∂
            (volume : Measure (SpaceTime d)).comap
              (Subtype.val : {z : SpaceTime d // z ∈
                Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)} → SpaceTime d),
            u z.val = v z) ∧
          ∀ z w : {z : SpaceTime d // z ∈
            Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)},
            |v z - v w| ≤ C *
              (‖z.val.2 - w.val.2‖ ^ beta +
                |z.val.1 - w.val.1| ^ (beta / (2 * s))) *
              (A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2)
                (0 : Space d) u).toReal) := by
  obtain ⟨beta, C, hbeta, hbetaCap, hC, hUnit⟩ :=
    publicWeak_unit_bounded_parabolic_holder_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨beta, C, hbeta, hbetaCap, hC, ?_⟩
  intro K hK u hWeak hTail A hA hLocal
  let M : ℝ := A + (tailTimeNorm ∞ (Ioo (-1) 0) s (1 / 2)
    (0 : Space d) u).toReal
  have hM : 0 ≤ M := add_nonneg hA ENNReal.toReal_nonneg
  obtain ⟨vD, _hvD, hHolderD, hAED, hParabolicD⟩ :=
    hUnit K hK u hWeak hTail A hA hLocal
  have hAlpha : 0 < Real.toNNReal (min beta (beta / (2 * s))) :=
    Real.toNNReal_pos.mpr
      (lt_min hbeta (div_pos hbeta (mul_pos (by norm_num) hs0)))
  obtain ⟨vE, hvE, hHolderE, hParabolicE, hAgree⟩ :=
    exists_holderWith_extension_to_closedTop_quarterCylinder
      hs0 hbeta hC.le hM _ _ hAlpha vD hHolderD hParabolicD
  let D : Set (SpaceTime d) :=
    Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  let E : Set (SpaceTime d) :=
    Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 4)
  have hDmeas : MeasurableSet D := measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  have hEmeas : MeasurableSet E := measurableSet_Ioc.prod Metric.isOpen_ball.measurableSet
  have hDE : D ⊆ E := by
    intro z hz
    exact ⟨⟨hz.1.1, hz.1.2.le⟩, hz.2⟩
  have hMeasure : (volume : Measure (SpaceTime d)).restrict D =
      (volume : Measure (SpaceTime d)).restrict E :=
    spacetime_volume_restrict_Ioo_eq_Ioc _ _ _
  have hAmbientD : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D,
      ∀ hz : z ∈ D, u z = vE ⟨z, hDE hz⟩ := by
    apply (ae_restrict_iff_subtype hDmeas).mpr
    filter_upwards [hAED] with z hz
    intro hzMem
    calc
      u z.val = vD z := hz
      _ = vE ⟨z.val, hDE hzMem⟩ := (hAgree z).symm
  rw [hMeasure] at hAmbientD
  have hDae : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E, z ∈ D := by
    rw [← hMeasure]
    exact ae_restrict_mem hDmeas
  have hAmbientE : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict E,
      ∀ hz : z ∈ E, u z = vE ⟨z, hz⟩ := by
    filter_upwards [hAmbientD, hDae] with z hz hDz
    intro hzMem
    exact hz hDz
  have hAE : ∀ᵐ z : E ∂((volume : Measure (SpaceTime d)).comap
      (Subtype.val : E → SpaceTime d)), u z.val = vE z := by
    have h := (ae_restrict_iff_subtype hEmeas).mp hAmbientE
    filter_upwards [h] with z hz
    exact hz z.property
  exact ⟨vE, hvE, hHolderE, hAE, hParabolicE⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
