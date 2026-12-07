/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitJointPowerMoments
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InfiniteMoserIteration
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.RegularizedInverseProductLimit
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Buffered unit weak Harnack for the original natural unforced quadratic class.
The polynomial inverse-power iteration is applied on global volume. The only
logarithmic offset is the one already cancelled inside the joint moments.
No raw endpoint value or continuous representative identification is used. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- Actual unit weak Harnack with independently selected past radius and
buffered future radii. Constants precede the kernel, solution and tail data.
The original extended tail exponent may equal infinity. -/
theorem publicWeak_unit_weak_harnack_at_radii_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (thetaPast thetaInner thetaOuter : ℝ)
    (hPast0 : 0 < thetaPast) (hPast1 : thetaPast < 1)
    (hInner0 : 0 < thetaInner) (hInnerOuter : thetaInner < thetaOuter)
    (hOuter1 : thetaOuter < 1) :
    ∃ q C : ℝ, q = 1 / 2 ∧ 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
        let Qpast : Set (SpaceTime d) :=
          Ioo (-1 / 2 - thetaPast / 2 : ℝ) (-1 / 2 + thetaPast / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaPast / 2)
        let Qfuture : Set (SpaceTime d) :=
          Ioo (1 / 2 - thetaInner / 2 : ℝ) (1 / 2 + thetaInner / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaInner / 2)
        eLpNorm u (ENNReal.ofReal q) (volume.restrict Qpast) < ∞ ∧
        ∀ᵐ z ∂volume.restrict Qfuture,
          eLpNorm u (ENNReal.ofReal q) (volume.restrict Qpast) ≤
            ENNReal.ofReal (C * u z) := by
  have hInner1 : thetaInner < 1 := hInnerOuter.trans hOuter1
  have hOuter0 : 0 < thetaOuter := hInner0.trans hInnerOuter
  obtain ⟨q, Cjoint, hqEq, hq0, hq1, hCjoint, hjoint⟩ :=
    publicWeak_unit_joint_power_moments_at_radii_exists hd hs0 hs1 hlambda hLambda
      thetaPast thetaOuter hPast0 hPast1 hOuter0 hOuter1
  obtain ⟨gamma, Cgain, m, hgamma, _hgamma2, hCgain, hm, hproducer⟩ :=
    publicWeak_unit_power_reverse_gain hd hs0 hs1 hlambda hLambda
  obtain ⟨Cinf, mInf, hCinf, hmInf, hinfinite⟩ :=
    polynomial_one_gain_infinite_moser_iteration_exists (α := SpaceTime d)
      thetaInner gamma m Cgain hInner0 hInner1 hgamma hm hCgain
  let D : ℝ := Cinf * (1 + q) ^ mInf * (thetaOuter - thetaInner) ^ (-mInf)
  have hD : 0 < D := mul_pos
    (mul_pos (lt_of_lt_of_le zero_lt_one hCinf)
      (Real.rpow_pos_of_pos (by linarith only [hq0]) _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hInnerOuter) _)
  let B : ℝ := D ^ (1 / q)
  have hB : 0 < B := Real.rpow_pos_of_pos hD _
  refine ⟨q, B * Cjoint, hqEq, hq0, hq1, mul_pos hB hCjoint, ?_⟩
  intro K hK u hu pTail hpTail htail hnonneg
  dsimp only
  let P : Set (SpaceTime d) := Ioo (-1) 1 ×ˢ (univ : Set (Space d))
  let Qpast : Set (SpaceTime d) :=
    Ioo (-1 / 2 - thetaPast / 2) (-1 / 2 + thetaPast / 2) ×ˢ
      Metric.ball (0 : Space d) (thetaPast / 2)
  let U : ℝ → Set (SpaceTime d) := fun r =>
    Ioo (1 / 2 - r / 2) (1 / 2 + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2)
  have hPastP : Qpast ⊆ P := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
      linarith only [hz.1.1, hz.1.2, hPast1]
  have hUP (r : ℝ) (hr : r < 1) : U r ⊆ P := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩ <;>
      linarith only [hz.1.1, hz.1.2, hr]
  have hUmeas : ∀ r : ℝ, thetaInner ≤ r → r < 1 → MeasurableSet (U r) := by
    intro r _ _
    exact measurableSet_Ioo.prod measurableSet_ball
  have hUnested : ∀ r R : ℝ, thetaInner ≤ r → r ≤ R → R < 1 → U r ⊆ U R := by
    intro r R _ hrR _ z hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith only [hz.1.1, hrR]
    · linarith only [hz.1.2, hrR]
    · exact Metric.ball_subset_ball (by linarith only [hrR]) hz.2
  have hum : AEStronglyMeasurable u (volume.restrict P) := hu.2.2.2.1
  have huPast : AEStronglyMeasurable u (volume.restrict Qpast) :=
    hum.mono_measure (Measure.restrict_mono hPastP le_rfl)
  have hnonnegPast : ∀ᵐ z ∂volume.restrict Qpast, 0 ≤ u z :=
    hnonneg.filter_mono (ae_mono (Measure.restrict_mono hPastP le_rfl))
  have hnonnegFuture : ∀ᵐ z ∂volume.restrict (U thetaInner), 0 ≤ u z :=
    hnonneg.filter_mono (ae_mono (Measure.restrict_mono (hUP thetaInner hInner1) le_rfl))
  have hproduct : ∀ ε : ℝ, 0 < ε →
      eLpNorm (fun z => u z + ε) (ENNReal.ofReal q) (volume.restrict Qpast) *
        eLpNorm (fun z => (u z + ε)⁻¹) ∞ (volume.restrict (U thetaInner)) ≤
          ENNReal.ofReal (B * Cjoint) := by
    intro ε hε
    let um : SpaceTime d → ℝ := hum.aemeasurable.mk u
    let V : SpaceTime d → ℝ := fun z => max (um z) 0 + ε
    let F : SpaceTime d → ℝ := fun z => (V z)⁻¹
    have hV : Measurable V :=
      (hum.aemeasurable.measurable_mk.max measurable_const).add measurable_const
    have hVpos (z : SpaceTime d) : 0 < V z :=
      add_pos_of_nonneg_of_pos (le_max_right _ _) hε
    have hF : Measurable F := hV.inv
    have hrep : (fun z => (u z + ε)⁻¹) =ᵐ[volume.restrict P] F := by
      filter_upwards [hum.aemeasurable.ae_eq_mk, hnonneg] with z hz hz0
      dsimp only [F, V, um]
      rw [← hz, max_eq_left hz0]
    have hnorm (r : ℝ) (hr : r < 1) (p : ℝ≥0∞) :
        eLpNorm F p (volume.restrict (U r)) =
          eLpNorm (fun z => (u z + ε)⁻¹) p (volume.restrict (U r)) := by
      exact eLpNorm_congr_ae
        (hrep.filter_mono (ae_mono (Measure.restrict_mono (hUP r hr) le_rfl))).symm
    have hactual := hproducer K hK u hu pTail hpTail htail hnonneg ε hε
    have hsource : ∀ R : ℝ, thetaInner < R → R < 1 →
        ∀ p : ℝ, 0 < p → eLpNorm F (ENNReal.ofReal p) (volume.restrict (U R)) < ∞ := by
      intro R hθR hR p hp
      rw [hnorm R hR]
      exact ((hactual (1 / 2) (by norm_num) ((thetaInner + R) / 2) R
        (by linarith only [hInner0, hθR]) (by linarith only [hθR]) hR).2 p hp).1
    have hgain : ∀ r R : ℝ, thetaInner ≤ r → r < R → R < 1 →
        ∀ p : ℝ, 0 < p →
          eLpNorm F (ENNReal.ofReal (p * gamma)) (volume.restrict (U r)) ≤
            ENNReal.ofReal (Cgain * (1 + p) ^ m * (R - r) ^ (-m)) ^ (1 / p) *
              eLpNorm F (ENNReal.ofReal p) (volume.restrict (U R)) := by
      intro r R hθr hrR hR p hp
      rw [hnorm r (hrR.trans hR), hnorm R hR]
      exact ((hactual (1 / 2) (by norm_num) r R
        (by linarith only [hInner0, hθr]) hrR hR).2 p hp).2
    have hi := (hinfinite volume F hF U hUmeas hUnested hsource hgain).1
      thetaInner thetaOuter q le_rfl hInnerOuter hOuter1 hq0
    rw [hnorm thetaInner hInner1, hnorm thetaOuter hOuter1] at hi
    have hiB : eLpNorm (fun z => (u z + ε)⁻¹) ∞ (volume.restrict (U thetaInner)) ≤
        ENNReal.ofReal B *
          eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q)
            (volume.restrict (U thetaOuter)) := by
      change eLpNorm (fun z => (u z + ε)⁻¹) ∞ (volume.restrict (U thetaInner)) ≤
        ENNReal.ofReal D ^ (1 / q) *
          eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q)
            (volume.restrict (U thetaOuter)) at hi
      rw [ENNReal.ofReal_rpow_of_pos hD] at hi
      exact hi
    have hj := (hjoint K hK u hu pTail hpTail htail hnonneg ε hε).2.2
    calc
      _ ≤ eLpNorm (fun z => u z + ε) (ENNReal.ofReal q) (volume.restrict Qpast) *
          (ENNReal.ofReal B * eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q)
            (volume.restrict (U thetaOuter))) := by
        gcongr
      _ = ENNReal.ofReal B *
          (eLpNorm (fun z => u z + ε) (ENNReal.ofReal q) (volume.restrict Qpast) *
            eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q)
              (volume.restrict (U thetaOuter))) := by ac_rfl
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal Cjoint := by
        exact mul_le_mul_of_nonneg_left hj bot_le
      _ = ENNReal.ofReal (B * Cjoint) := (ENNReal.ofReal_mul hB.le).symm
  have hfinite : eLpNorm u (ENNReal.ofReal q) (volume.restrict Qpast) < ∞ := by
    have hmono : eLpNorm u (ENNReal.ofReal q) (volume.restrict Qpast) ≤
        eLpNorm (fun z => u z + 1) (ENNReal.ofReal q) (volume.restrict Qpast) := by
      apply eLpNorm_mono_ae huPast
      filter_upwards [hnonnegPast] with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hz,
        abs_of_pos (by linarith only [hz] : 0 < u z + 1)]
      linarith only
    exact hmono.trans_lt (hjoint K hK u hu pTail hpTail htail hnonneg 1 (by norm_num)).1
  exact ⟨hfinite, ae_moment_le_of_regularized_inverse_product
    (volume.restrict Qpast) (volume.restrict (U thetaInner)) u u (ENNReal.ofReal q)
    huPast hnonnegPast hnonnegFuture (mul_pos hB hCjoint).le hproduct⟩

/-- Fixed buffered geometry specialization of the actual unit weak Harnack estimate. -/
theorem publicWeak_unit_weak_harnack_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ q C : ℝ, q = 1 / 2 ∧ 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
        let Qpast : Set (SpaceTime d) :=
          Ioo (-1 / 2 - (1 / 2) / 2 : ℝ) (-1 / 2 + (1 / 2) / 2) ×ˢ
            Metric.ball (0 : Space d) ((1 / 2) / 2)
        let Qfuture : Set (SpaceTime d) :=
          Ioo (1 / 2 - (1 / 2) / 2 : ℝ) (1 / 2 + (1 / 2) / 2) ×ˢ
            Metric.ball (0 : Space d) ((1 / 2) / 2)
        eLpNorm u (ENNReal.ofReal q) (volume.restrict Qpast) < ∞ ∧
        ∀ᵐ z ∂volume.restrict Qfuture,
          eLpNorm u (ENNReal.ofReal q) (volume.restrict Qpast) ≤
            ENNReal.ofReal (C * u z) := by
  exact publicWeak_unit_weak_harnack_at_radii_exists hd hs0 hs1 hlambda hLambda
    (1 / 2) (1 / 2) (3 / 4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
