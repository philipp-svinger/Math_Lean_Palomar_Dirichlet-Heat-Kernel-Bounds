/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenKernelTimeErrors
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.LocalCenteredModifiedTail

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelPairAssembly

/-! The full frozen-kernel difference pairing follows from the four actual
regional errors, local centered modified-tail estimate, and original infinity-tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory MeasureTheory.Measure Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

variable {d : ℕ}

/-- The full signed frozen-kernel difference pairing is integrable and its
absolute integral is controlled by the four regional error estimate. The
literal moving-average modified tail and its time `L²` datum are supplied by
the bounded centered-tail theorem, rather than assumed as inputs. -/
theorem frozenKernel_fullError_time_integrable_young_of_tail
    (hd : 0 < d) {s alpha : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lambda Lambda : ℝ) (K : Kernel d),
        0 < lambda → lambda ≤ Lambda →
        IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R U epsilon : ℝ),
          t₀ ∈ Ioo (-1 : ℝ) 0 →
          x₀ ∈ ball (0 : Space d) (1 / 2) →
          0 < R → R ≤ 1 / 8 → 0 ≤ U → 0 < epsilon →
          ∀ (u w : SpaceTime d → ℝ),
            AEStronglyMeasurable u
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d)))) →
            AEStronglyMeasurable w
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d)))) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              MemLocalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                (fun x => u (t, x))) →
            (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
              fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                (fun x => u (t, x))) < ∞ →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀), MemHs s (fun x => w (t, x))) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              (fun x => w (t, x)) =ᵐ[
                (volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
                  (fun _ => 0)) →
            (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
              fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) < ∞ →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ ball (0 : Space d) 1),
              |u z| ≤ U) →
            tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1
              (0 : Space d) u < ∞ →
            (∃ Cbounded : ℝ, 0 < Cbounded ∧
              ∀ᵐ t ∂(volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀),
                modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                  (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t ≤
                ENNReal.ofReal (Cbounded * U)) ∧
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t < ∞) ∧
            MemLp
              (fun t : ℝ =>
                (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                  (fun z => u z - (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal)
              2 ((volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀)) ∧
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                (u (z.1, z.2.1) - u (z.1, z.2.2)) *
                  (w (z.1, z.2.1) - w (z.1, z.2.2)) *
                  ((frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal))
              ((volume : Measure (ℝ × (Space d × Space d))).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d × Space d)))) ∧
            (∫ z : ℝ × (Space d × Space d),
              |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
                (w (z.1, z.2.1) - w (z.1, z.2.2)) *
                ((frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                  (K z.1 z.2.1 z.2.2).toReal)|
              ∂(volume.restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d × Space d))))) ≤
              epsilon *
                  (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                    fractionalEnergy s Set.univ Set.univ
                      (fun x => w (t, x))).toReal +
                (C * Lambda ^ 2 / epsilon) *
                  (R ^ (2 * alpha) *
                      (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                        fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                          (fun x => u (t, x))).toReal +
                    R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
                      (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                        (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                          (fun z => u z -
                            (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
                    R ^ ((d : ℝ) + 4 * s) * (U + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1
                      (0 : Space d) u).toReal) ^ 2) := by
  obtain ⟨C, hC, hFour⟩ :=
    frozenKernel_fourErrors_time_integrable_young_of_tail hd hs hsone halpha halpha2s
  obtain ⟨Ctail, hCtail, hTailForInterval⟩ :=
    local_centeredModifiedTail_time_memLp_two hd hs halpha halpha2s
  refine ⟨C, hC, ?_⟩
  intro lambda Lambda K hlambda hLambda hK hHolder t₀ x₀ R U epsilon
    ht₀ hx₀ hR hRsmall hU hepsilon u w hu hw huLocal huEnergy hwHs
    hwzero hwEnergy hUbound hOriginalTail
  let I : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let B : Set (Space d) := ball x₀ R
  let B2 : Set (Space d) := ball x₀ (2 * R)
  let Y : Set (Space d) := ball (0 : Space d) 1 \ B2
  let Yout : Set (Space d) := (ball (0 : Space d) 1)ᶜ
  let μt : Measure ℝ := (volume : Measure ℝ).restrict I
  let m : ℝ → ℝ := fun t => ⨍ y in B, u (t, y) ∂volume
  have hI : t₀ - R ^ (2 * s) < t₀ := by
    have hpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
    linarith only [hpow]
  have hBunit : ball x₀ R ⊆ ball (0 : Space d) 1 := by
    intro x hx
    have hxnorm : ‖x - x₀‖ < R := by
      simpa only [mem_ball, dist_eq_norm] using hx
    have hx₀norm : ‖x₀‖ < 1 / 2 := by
      simpa only [mem_ball, dist_zero_right] using hx₀
    have hxunit : ‖x‖ < 1 := by
      calc
        ‖x‖ = ‖(x - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ < 1 := by linarith only [hxnorm, hx₀norm, hRsmall]
    simpa only [mem_ball, dist_zero_right] using hxunit
  have hTailBounded := hTailForInterval
    (t₀ - R ^ (2 * s)) t₀ hI x₀ R U hR hU hBunit
    u hu hUbound
  rcases hTailBounded with ⟨hTailBound, hTailFinite, hTailL2⟩
  have hFourApplied := hFour lambda Lambda K hlambda hLambda hK hHolder
    t₀ x₀ R U epsilon ht₀ hx₀ hR hRsmall hU hepsilon u w hu hw
    huLocal huEnergy hwHs hwzero hwEnergy hUbound hOriginalTail
  rcases hFourApplied with ⟨hF1raw, hF2raw, hF3raw, hF4raw, hregionalBound⟩
  have hwzeroPair := frozenKernel_fullPair_zero_outside I B
    Metric.isOpen_ball.measurableSet w hw hwzero
  have hBsubset : B ⊆ B2 := by
    intro x hx
    apply Metric.mem_ball.mpr
    exact lt_trans (Metric.mem_ball.mp hx) (by linarith only [hR])
  have hBmeas : MeasurableSet B := by
    dsimp [B]
    exact Metric.isOpen_ball.measurableSet
  have hB2meas : MeasurableSet B2 := by
    dsimp [B2]
    exact Metric.isOpen_ball.measurableSet
  have hYmeas : MeasurableSet Y := by
    dsimp [Y]
    exact Metric.isOpen_ball.measurableSet.diff hB2meas
  have hYoutMeas : MeasurableSet Yout := by
    dsimp [Yout]
    exact Metric.isOpen_ball.measurableSet.compl
  have hF1 : Integrable (frozenKernelFullNearError K t₀ x₀ u w)
      (μt.prod ((volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2))) := by
    dsimp only [I, μt, B2, frozenKernelFullNearError, frozenKernelFullDelta]
    exact hF1raw
  have hF2 : Integrable (frozenKernelFullMeanXError K t₀ x₀ u w m)
      (μt.prod ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y))) := by
    dsimp only [I, μt, B, B2, Y, m, frozenKernelFullMeanXError,
      frozenKernelFullDelta]
    exact hF2raw
  have hF3 : Integrable (frozenKernelFullMeanYError K t₀ x₀ u w m)
      (μt.prod ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y))) := by
    dsimp only [I, μt, B, B2, Y, m, frozenKernelFullMeanYError,
      frozenKernelFullDelta]
    exact hF3raw
  have hF4 : Integrable (frozenKernelFullExteriorError K t₀ x₀ u w)
      (μt.prod ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Yout))) := by
    dsimp only [I, μt, B, Yout, frozenKernelFullExteriorError,
      frozenKernelFullDelta]
    exact hF4raw
  have hBound' :
      (∫ z, frozenKernelFullNearError K t₀ x₀ u w z
          ∂(μt.prod ((volume : Measure (Space d × Space d)).restrict (B2 ×ˢ B2)))) +
        2 * (∫ z, frozenKernelFullMeanXError K t₀ x₀ u w m z
          ∂(μt.prod ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) +
        2 * (∫ z, frozenKernelFullMeanYError K t₀ x₀ u w m z
          ∂(μt.prod ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Y)))) +
        2 * (∫ z, frozenKernelFullExteriorError K t₀ x₀ u w z
          ∂(μt.prod ((volume : Measure (Space d × Space d)).restrict (B ×ˢ Yout)))) ≤
      epsilon * (∫⁻ t in I, fractionalEnergy s Set.univ Set.univ
        (fun x => w (t, x))).toReal +
        (C * Lambda ^ 2 / epsilon) *
          (R ^ (2 * alpha) * (∫⁻ t in I,
            fractionalEnergy s B2 B2 (fun x => u (t, x))).toReal +
           R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
             (∫ t in I, (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
               (fun z => u z - m t) t).toReal ^ 2) +
           R ^ ((d : ℝ) + 4 * s) * (U + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1 (0 : Space
             d) u).toReal) ^ 2) := by
    dsimp only [I, μt, B, B2, Y, Yout, m,
      frozenKernelFullNearError, frozenKernelFullMeanXError,
      frozenKernelFullMeanYError, frozenKernelFullExteriorError,
      frozenKernelFullDelta]
    exact hregionalBound
  rcases frozenKernel_fullPair_from_fourErrors hK t₀ x₀ I B B2 Y Yout rfl rfl
      u w m hu hw hBsubset hBmeas hB2meas hYmeas hYoutMeas
      hF1 hF2 hF3 hF4 hwzeroPair
      _ hBound' with ⟨hDint, hDabsolute⟩
  refine ⟨⟨Ctail, hCtail, hTailBound⟩, hTailFinite, hTailL2, hDint, ?_⟩
  simpa only [I, B, B2, m] using hDabsolute

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
end
