/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConstantTailFormula
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Base signed-tail invariants for quadratic oscillation iteration.
The final producer uses the actual extended temporal infinity norm, not a
uniform-tail premise. No pointwise values at time endpoints are used. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem tail_le_tail_add_constant_of_abs_le
    {d : ℕ} (hd : 0 < d) {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (x0 : Space d) (u v : SpaceTime d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (t : ℝ) (h : ∀ y, |v (t, y)| ≤ |u (t, y)| + M) :
    tail s R x0 v t ≤ tail s R x0 u t + ENNReal.ofReal
      (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * M) := by
  let p : ℝ := (d : ℝ) + 2 * s
  have hden (y : Space d) : 0 ≤ ‖y - x0‖ ^ p :=
    Real.rpow_nonneg (norm_nonneg _) _
  have hpoint (y : Space d) :
      ENNReal.ofReal (|v (t, y)| / ‖y - x0‖ ^ p) ≤
        ENNReal.ofReal (M / ‖y - x0‖ ^ p) +
          ENNReal.ofReal (|u (t, y)| / ‖y - x0‖ ^ p) := by
    calc
      _ ≤ ENNReal.ofReal ((|u (t, y)| + M) / ‖y - x0‖ ^ p) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h y) (hden y))
      _ = _ := by
        rw [add_comm (|u (t, y)|) M, add_div]
        exact ENNReal.ofReal_add (div_nonneg hM (hden y))
          (div_nonneg (abs_nonneg _) (hden y))
  have hmeas : Measurable (fun y : Space d =>
      ENNReal.ofReal (M / ‖y - x0‖ ^ p)) := by
    have hpow : Measurable (fun y : Space d => ‖y - x0‖ ^ p) := by fun_prop
    exact ENNReal.measurable_ofReal.comp (measurable_const.div hpow)
  have hint :
      (∫⁻ y in (ball x0 R)ᶜ, ENNReal.ofReal (|v (t, y)| / ‖y - x0‖ ^ p)) ≤
        (∫⁻ y in (ball x0 R)ᶜ, ENNReal.ofReal (M / ‖y - x0‖ ^ p)) +
        (∫⁻ y in (ball x0 R)ᶜ, ENNReal.ofReal (|u (t, y)| / ‖y - x0‖ ^ p)) := by
    calc
      _ ≤ ∫⁻ y in (ball x0 R)ᶜ,
          (ENNReal.ofReal (M / ‖y - x0‖ ^ p) +
            ENNReal.ofReal (|u (t, y)| / ‖y - x0‖ ^ p)) := lintegral_mono hpoint
      _ = _ := by rw [lintegral_add_left hmeas]
  calc
    tail s R x0 v t ≤ tail s R x0 u t + tail s R x0 (fun _ => M) t := by
      unfold tail
      calc
        _ ≤ ENNReal.ofReal (R ^ (2 * s)) *
            ((∫⁻ y in (ball x0 R)ᶜ, ENNReal.ofReal (M / ‖y - x0‖ ^ p)) +
              ∫⁻ y in (ball x0 R)ᶜ,
                ENNReal.ofReal (|u (t, y)| / ‖y - x0‖ ^ p)) :=
          mul_le_mul_of_nonneg_left hint bot_le
        _ = _ := by
          simp only [abs_of_nonneg hM]
          dsimp only [p]
          rw [mul_add]
          ac_rfl
    _ = _ := by rw [ordinaryTail_constant_eq hd hs hR x0 M hM t]

/-- Both signed negative truncations at an arbitrary real level. The original
function need not be measurable; only the added constant kernel is split by
`lintegral_add_left`. The radial coefficient is exact. -/
theorem ordinaryTail_signed_negativePart_le
    {d : ℕ} (hd : 0 < d) {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (x0 : Space d) (u : SpaceTime d → ℝ) (a t : ℝ) :
    tail s R x0 (fun z => negativePart (u z - a)) t ≤
        tail s R x0 u t + ENNReal.ofReal
          (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * |a|) ∧
    tail s R x0 (fun z => negativePart (a - u z)) t ≤
        tail s R x0 u t + ENNReal.ofReal
          (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)) * |a|) := by
  constructor
  · apply tail_le_tail_add_constant_of_abs_le hd hs hR x0 u _ |a| (abs_nonneg a) t
    intro y
    change |max (-(u (t, y) - a)) 0| ≤ |u (t, y)| + |a|
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith only [neg_abs_le (u (t, y)), le_abs_self a]
    · exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  · apply tail_le_tail_add_constant_of_abs_le hd hs hR x0 u _ |a| (abs_nonneg a) t
    intro y
    change |max (-(a - u (t, y))) 0| ≤ |u (t, y)| + |a|
    rw [abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith only [le_abs_self (u (t, y)), neg_abs_le a]
    · exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Finiteness of the actual extended infinity norm yields its actual AE
upper bound. Restricted joint strong measurability prevents the nonmeasurable
zero-norm branch of `eLpNorm`. No finiteness of the time measure is required. -/
theorem ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
    {d : ℕ} (I : Set ℝ) (s R : ℝ) (x0 : Space d) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d)))))
    (hfinite : tailTimeNorm ∞ I s R x0 u < ∞) :
    0 ≤ (tailTimeNorm ∞ I s R x0 u).toReal ∧
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        tail s R x0 u t ≤ ENNReal.ofReal (tailTimeNorm ∞ I s R x0 u).toReal := by
  have hUae := hu.aemeasurable
  let U : SpaceTime d → ℝ := hUae.mk u
  have hU : Measurable U := hUae.measurable_mk
  have hSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun y : Space d => u (t, y)) =ᵐ[volume] (fun y => U (t, y)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := Set.univ) hUae.ae_eq_mk)
  have htailEq : (fun t => tail s R x0 u t) =ᵐ[(volume : Measure ℝ).restrict I]
      (fun t => tail s R x0 U t) := by
    filter_upwards [hSlices] with t ht
    exact tail_congr_ae s R x0 t ht
  have htailMeas : AEMeasurable (fun t => tail s R x0 u t)
      ((volume : Measure ℝ).restrict I) :=
    ((aemeasurable_tail_time s R x0 hU.aemeasurable).mono_measure
      Measure.restrict_le_self).congr htailEq.symm
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  have hnorm : tailTimeNorm ∞ I s R x0 u =
      eLpNormEssSup (fun t => tail s R x0 u t) ((volume : Measure ℝ).restrict I) :=
    eLpNorm_exponent_top htailMeas.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup
    (f := fun t => tail s R x0 u t) (μ := (volume : Measure ℝ).restrict I)] with t ht
  rw [ENNReal.ofReal_toReal hfinite.ne, hnorm]
  simpa only [eNorm_eq_self] using ht

private theorem initial_signed_tail_bounds_of_uniform_tail
    {d : ℕ} (hd : 0 < d) {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (Gamma : ℝ)
    (hGamma : (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) + 1 ≤ Gamma)
    (I : Set ℝ) (x0 : Space d) (u : SpaceTime d → ℝ)
    (A T : ℝ) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x0 R), |u z| ≤ A)
    (htail : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, tail s R x0 u t ≤ ENNReal.ofReal T) :
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x0 R),
      -A ≤ u z ∧ u z ≤ -A + (2 * A + T)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x0 (fun z => negativePart (u z - (-A))) t ≤ ENNReal.ofReal (Gamma * (2 * A + T)) ∧
      tail s R x0 (fun z => negativePart ((-A + (2 * A + T)) - u z)) t ≤
        ENNReal.ofReal (Gamma * (2 * A + T))) := by
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  have hC : 0 ≤ C := (tail_radial_coefficient_pos hd hs).le
  have hG : C + 1 ≤ Gamma := hGamma
  have hw : 0 ≤ 2 * A + T := by linarith only [hA, hT]
  have hAT : 0 ≤ A + T := add_nonneg hA hT
  have hupper : T + C * (A + T) ≤ Gamma * (2 * A + T) := by
    have hmul := mul_le_mul_of_nonneg_right hG hw
    have hCA := mul_nonneg hC hA
    nlinarith only [hmul, hCA, hA]
  have hlower : T + C * A ≤ Gamma * (2 * A + T) :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hT) hC)).trans hupper
  constructor
  · filter_upwards [hlocal] with z hz
    have habs := abs_le.mp hz
    exact ⟨habs.1, by linarith only [habs.2, hT]⟩
  · filter_upwards [htail] with t ht
    have hlo := (ordinaryTail_signed_negativePart_le hd hs hR x0 u (-A) t).1
    have hhi := (ordinaryTail_signed_negativePart_le hd hs hR x0 u (A + T) t).2
    have hsum (M : ℝ) (hM : 0 ≤ M) :
        tail s R x0 u t + ENNReal.ofReal (C * M) ≤ ENNReal.ofReal (T + C * M) := by
      calc
        _ ≤ ENNReal.ofReal T + ENNReal.ofReal (C * M) := add_le_add ht le_rfl
        _ = _ := (ENNReal.ofReal_add hT (mul_nonneg hC hM)).symm
    have hlo' : tail s R x0 (fun z => negativePart (u z - (-A))) t ≤
        ENNReal.ofReal (Gamma * (2 * A + T)) := by
      rw [abs_neg, abs_of_nonneg hA] at hlo
      exact hlo.trans ((hsum A hA).trans (ENNReal.ofReal_le_ofReal hlower))
    have hhi' : tail s R x0 (fun z => negativePart ((A + T) - u z)) t ≤
        ENNReal.ofReal (Gamma * (2 * A + T)) := by
      rw [abs_of_nonneg hAT] at hhi
      exact hhi.trans ((hsum (A + T) hAT).trans (ENNReal.ofReal_le_ofReal hupper))
    have hlevel : -A + (2 * A + T) = A + T := by ring
    exact ⟨hlo', by simpa only [hlevel] using hhi'⟩

/-- Base producer: `Gamma` is fixed before the local size, actual function,
and finite actual infinity-tail norm. With `m=-A`, `omega=2*A+T`, this derives
the local range and BOTH signed negative tails. Zero oscillation is allowed. -/
theorem initial_oscillation_signed_tail_bounds
    {d : ℕ} (hd : 0 < d) {s R : ℝ} (hs : 0 < s) (hR : 0 < R)
    (Gamma : ℝ)
    (hGamma : (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s) + 1 ≤ Gamma)
    (I : Set ℝ) (x0 : Space d) (A : ℝ) (hA : 0 ≤ A) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ (Set.univ : Set (Space d)))))
    (hfinite : tailTimeNorm ∞ I s R x0 u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x0 R), |u z| ≤ A) :
    let T := (tailTimeNorm ∞ I s R x0 u).toReal
    0 ≤ T ∧ 0 ≤ 2 * A + T ∧
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball x0 R),
      -A ≤ u z ∧ u z ≤ -A + (2 * A + T)) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s R x0 (fun z => negativePart (u z - (-A))) t ≤ ENNReal.ofReal (Gamma * (2 * A + T)) ∧
      tail s R x0 (fun z => negativePart ((-A + (2 * A + T)) - u z)) t ≤
        ENNReal.ofReal (Gamma * (2 * A + T))) := by
  dsimp only
  obtain ⟨hT, htail⟩ := ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s R x0 u hu hfinite
  refine ⟨hT, by linarith only [hA, hT], ?_⟩
  exact initial_signed_tail_bounds_of_uniform_tail hd hs hR Gamma hGamma I x0 u A
    (tailTimeNorm ∞ I s R x0 u).toReal hA hT hlocal htail

end MathLeanDirichletHeatKernelBounds.Internal.Interior
