/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! The triangle estimate for the actual quotient-centered shifts. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

theorem barrierQuotientExcess_nonneg
    {d : ℕ} (s : ℝ) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (ψ : Space d → ℝ) (u : SpaceTime d → ℝ) {ρ r : ℝ} (hρ : 0 < ρ) :
    0 ≤ barrierQuotientExcess s Ω t₀ x₀ ψ u ρ r := by
  have hDepth : 0 < max ρ (boundaryDistance Ω x₀) := hρ.trans_le (le_max_left _ _)
  exact add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by positivity)

/-- Linearity of the genuine quotient mean and the ordinary-tail triangle
give subadditivity on finite-tail data. This also covers subtracting the
actual frozen correction by taking `c = -1`. -/
theorem barrier_quotient_excess_add_smul_le
    {d : ℕ} (hd : 0 < d) (s : ℝ) (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d)
    (ψ : Space d → ℝ) (hψ : Continuous ψ) (u w : SpaceTime d → ℝ) (c : ℝ) (hc : |c| ≤ 1)
    {ρ r : ℝ} (hρ : 0 < ρ) :
    let I := backwardInterval s t₀ ρ
    let Q := centeredCylinder s Ω t₀ x₀ ρ
    let v (z : SpaceTime d) := u z + c * w z
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
    IntegrableOn (fun z => u z / ψ z.2) Q volume →
    IntegrableOn (fun z => w z / ψ z.2) Q volume →
    barrierQuotientTailNorm s Ω t₀ x₀ ψ u ρ r < ∞ →
    barrierQuotientTailNorm s Ω t₀ x₀ ψ w ρ r < ∞ →
    IntegrableOn (fun z => v z / ψ z.2) Q volume ∧
      barrierQuotientTailNorm s Ω t₀ x₀ ψ v ρ r < ∞ ∧
      barrierQuotientExcess s Ω t₀ x₀ ψ v ρ r ≤
        barrierQuotientExcess s Ω t₀ x₀ ψ u ρ r + barrierQuotientExcess s Ω t₀ x₀ ψ w ρ r := by
  intro I Q v hu hw hqu hqw hTu hTw
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let ν := (volume : Measure (SpaceTime d)).restrict (I ×ˢ (univ : Set (Space d)))
  let q (a : SpaceTime d → ℝ) (z : SpaceTime d) := a z / ψ z.2
  let m (a : SpaceTime d → ℝ) := cylinderAverage s Ω t₀ x₀ ρ (q a)
  let f (a : SpaceTime d → ℝ) (z : SpaceTime d) := q a z - m a
  let U (a : SpaceTime d → ℝ) := barrierQuotientShift s Ω t₀ x₀ ψ a ρ
  let M (a : SpaceTime d → ℝ) := barrierQuotientMass s Ω t₀ x₀ ψ a ρ
  let T (a : SpaceTime d → ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ a ρ r
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ ρ x₀ hρ Ω)
  have hq : q v = q u + fun z => c * q w z := by
    funext z
    simp only [q, v, Pi.add_apply, add_div, mul_div_assoc]
  have hqv : Integrable (q v) μ := hq ▸ hqu.add (hqw.const_mul c)
  have hm : m v = m u + c * m w := by
    change (⨍ z, q v z ∂μ) = (⨍ z, q u z ∂μ) + c * (⨍ z, q w z ∂μ)
    rw [hq, average_add hqu (hqw.const_mul c), average_const_mul]
  refine ⟨hqv, ?_⟩
  have hMass : M v ≤ M u + M w := by
    change (∫ z, |f v z| ∂μ) ≤ (∫ z, |f u z| ∂μ) + ∫ z, |f w z| ∂μ
    have hInt (a : SpaceTime d → ℝ) (ha : Integrable (q a) μ) :
        Integrable (fun z => |f a z|) μ := (ha.sub (integrable_const _)).abs
    rw [← integral_add (hInt u hqu) (hInt w hqw)]
    apply integral_mono (hInt v hqv) ((hInt u hqu).add (hInt w hqw))
    intro z
    have he : f v z = f u z + c * f w z := by
      dsimp only [f]
      rw [hm, congrFun hq z, Pi.add_apply]
      ring
    calc
      _ = |f u z + c * f w z| := congrArg abs he
      _ ≤ |f u z| + |c| * |f w z| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hc)
  have hShift : U v = fun z => U u z + c * U w z := by
    funext z
    change v z - m v * ψ z.2 = (u z - m u * ψ z.2) + c * (w z - m w * ψ z.2)
    rw [hm]
    dsimp only [v]
    ring
  have hU (a : SpaceTime d → ℝ) (ha : AEStronglyMeasurable a ν) :
      AEStronglyMeasurable (U a) ν :=
    ha.sub ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have huU := hU u hu
  have hwU := hU w hw
  have hvU := hU v (hu.add (hw.const_mul c))
  have hSlices (a : SpaceTime d → ℝ) (ha : AEStronglyMeasurable (U a) ν) :
      ∀ᵐ t ∂volume.restrict I, AEStronglyMeasurable (fun x => U a (t, x)) volume := by
    rw [show ν = (volume.restrict I).prod (volume : Measure (Space d)) by
      dsimp only [ν]
      rw [spacetime_restrict_eq_prod, Measure.restrict_univ]] at ha
    exact ha.prodMk_left
  have hTail (a : SpaceTime d → ℝ) (ha : AEStronglyMeasurable (U a) ν) (hTa : T a < ∞) :
      ∀ᵐ t ∂volume.restrict I, tail s r x₀ (U a) t ≤ ENNReal.ofReal (T a).toReal :=
    (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s r x₀ (U a) ha hTa).2
  have hBound : ∀ᵐ t ∂volume.restrict I,
      tail s r x₀ (U v) t ≤ ENNReal.ofReal ((T u).toReal + (T w).toReal) := by
    filter_upwards [hSlices u huU, hSlices w hwU, hTail u huU hTu, hTail w hwU hTw]
      with t hmu hmw htu htw
    rw [hShift, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
    refine (tail_add_le_ae s r x₀ t hmu.aemeasurable (hmw.const_mul c).aemeasurable).trans ?_
    have hScale : tail s r x₀ (fun z => c * U w z) t ≤ tail s r x₀ (U w) t := by
      rw [tail_smul]
      exact mul_le_of_le_one_left bot_le
        ((ENNReal.ofReal_le_ofReal hc).trans_eq ENNReal.ofReal_one)
    exact add_le_add htu (hScale.trans htw)
  have hNorm : T v ≤ ENNReal.ofReal ((T u).toReal + (T w).toReal) :=
    Variational.Applications.ordinaryTailTimeNorm_top_le_of_ae s r I x₀ (U v) hvU _ hBound
  refine ⟨hNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hTReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    (ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
  let Y := (max ρ (boundaryDistance Ω x₀)) ^ (-s) * ρ ^ ((d : ℝ) + 2 * s)
  have hDepth : 0 < max ρ (boundaryDistance Ω x₀) := hρ.trans_le (le_max_left _ _)
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  change M v + Y * (T v).toReal ≤ (M u + Y * (T u).toReal) + (M w + Y * (T w).toReal)
  exact (add_le_add hMass (mul_le_mul_of_nonneg_left hTReal hY)).trans_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
