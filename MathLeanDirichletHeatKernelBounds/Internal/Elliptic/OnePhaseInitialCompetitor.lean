/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialProfile
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The literal first-step competitor for the initial one-phase barrier
problem. It has the prescribed exterior values and its positive phase in the
interval `(-1, 0)` is exactly `(-1/2, 0)`. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem onePhaseInitialCompetitor_clip_range (x : Space 1) :
    0 ≤ clip 0 1 ((2 : ℝ) * x 0 + 1) ∧
      clip 0 1 ((2 : ℝ) * x 0 + 1) ≤ 1 := by
  constructor
  · change 0 ≤ max (min ((2 : ℝ) * x 0 + 1) 1) 0
    exact le_max_right _ _
  · change max (min ((2 : ℝ) * x 0 + 1) 1) 0 ≤ 1
    exact max_le (min_le_right _ _) (by norm_num)

private theorem onePhaseInitialCompetitor_left (x : Space 1)
    (hx : x 0 ≤ -1) : clip 0 1 ((2 : ℝ) * x 0 + 1) = 0 := by
  have hshift : (2 : ℝ) * x 0 + 1 ≤ 0 := by linarith
  change max (min ((2 : ℝ) * x 0 + 1) 1) 0 = 0
  rw [min_eq_left (by linarith), max_eq_right hshift]

private theorem onePhaseInitialCompetitor_right (x : Space 1)
    (hx : 0 ≤ x 0) : clip 0 1 ((2 : ℝ) * x 0 + 1) = 1 := by
  have hshift : 1 ≤ (2 : ℝ) * x 0 + 1 := by linarith
  change max (min ((2 : ℝ) * x 0 + 1) 1) 0 = 1
  rw [min_eq_right hshift, max_eq_left (by norm_num)]

private theorem clip_zero_one_pos_iff {a : ℝ} :
    0 < clip 0 1 a ↔ 0 < a := by
  constructor
  · intro hclip
    change 0 < max (min a 1) 0 at hclip
    by_contra hnot
    have ha : a ≤ 0 := le_of_not_gt hnot
    rw [min_eq_left (ha.trans (by norm_num : (0 : ℝ) ≤ 1)),
      max_eq_right ha] at hclip
    exact (lt_irrefl (0 : ℝ)) hclip
  · intro ha
    change 0 < max (min a 1) 0
    exact lt_of_lt_of_le (lt_min ha (by norm_num)) (le_max_left _ _)

private theorem onePhaseInitialCompetitor_slope_lipschitz :
    LipschitzWith 2
      (fun x : Space 1 => (2 : ℝ) * x 0 + 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hcomponent :
      |x (0 : Fin 1) - y (0 : Fin 1)| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - y) (0 : Fin 1))
  calc
    dist ((2 : ℝ) * x 0 + 1) ((2 : ℝ) * y 0 + 1) =
        (2 : ℝ) * |x 0 - y 0| := by
      rw [dist_eq_norm, Real.norm_eq_abs]
      rw [show (2 : ℝ) * x 0 + 1 - ((2 : ℝ) * y 0 + 1) =
        (2 : ℝ) * (x 0 - y 0) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 : ℝ) * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hcomponent (by norm_num)
    _ = ((2 : NNReal) : ℝ) * dist x y := by
      rw [dist_eq_norm]
      rw [NNReal.coe_two]

/-- The clipped ramp is an interaction lift on `(-1, 0)` with an active energy bound uniform over
kernels and times. -/
theorem exists_one_phase_initial_competitor
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    let D : Set (Space 1) :=
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∃ w : InteractionLift 1 s D, ∃ C : ℝ,
      (∀ x, w x = clip 0 1 ((2 : ℝ) * x 0 + 1)) ∧
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
      (∀ x, x 0 ≤ -1 → w x = 0) ∧
      (∀ x, 0 ≤ x 0 → w x = 1) ∧
      (∀ x, 0 < w x ↔ (-1 / 2 : ℝ) < x 0) ∧
      (∀ x, ((-1 / 2 : ℝ) < x 0 ∧ x 0 < 0) ↔
        (x ∈ D ∧ 0 < w x)) ∧
      0 < C ∧
      (∀ (K : Kernel 1), IsEllipticKernel s lower upper K → ∀ t : ℝ,
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t w w z) ≤ C) := by
  classical
  dsimp only
  let D : Set (Space 1) := {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let f : Space 1 → ℝ := fun x => clip 0 1 ((2 : ℝ) * x 0 + 1)
  let h : Space 1 → ℝ := fun x => (1 / 2 : ℝ) * f x
  have hcoord2 : LipschitzWith 2
      (fun x : Space 1 => (2 : ℝ) * x 0 + 1) :=
    onePhaseInitialCompetitor_slope_lipschitz
  have hfLip : LipschitzWith 2 f := by
    change LipschitzWith 2 ((clip 0 1) ∘
      (fun x : Space 1 => (2 : ℝ) * x 0 + 1))
    simpa only [one_mul] using (clip_lipschitz 0 1).comp hcoord2
  have hhLip : LipschitzWith 1 h := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hdiff : |f x - f y| ≤ ((2 : NNReal) : ℝ) * dist x y := by
      simpa only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_two] using
        hfLip.dist_le_mul x y
    calc
      dist (h x) (h y) = (1 / 2 : ℝ) * |f x - f y| := by
        rw [dist_eq_norm, Real.norm_eq_abs]
        dsimp [h]
        rw [show (1 / 2 : ℝ) * f x - (1 / 2 : ℝ) * f y =
          (1 / 2 : ℝ) * (f x - f y) by ring,
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (((2 : NNReal) : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left hdiff (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = ((1 : NNReal) : ℝ) * dist x y := by
        rw [NNReal.coe_two, NNReal.coe_one]
        ring
  have hfRange (x : Space 1) : 0 ≤ f x ∧ f x ≤ 1 := by
    change 0 ≤ max (min ((2 : ℝ) * x 0 + 1) 1) 0 ∧
      max (min ((2 : ℝ) * x 0 + 1) 1) 0 ≤ 1
    exact onePhaseInitialCompetitor_clip_range x
  have hhRange (x : Space 1) : 0 ≤ h x ∧ h x ≤ 1 := by
    dsimp [h]
    constructor
    · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (hfRange x).1
    · exact (mul_le_mul_of_nonneg_left (hfRange x).2
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by norm_num)
  have hgeom := onePhase_initialInterval_geometry
  have hD : MeasurableSet D := hgeom.1.measurableSet
  have hDbounded : Bornology.IsBounded D := hgeom.2.1
  obtain ⟨hhLocal, hhTail⟩ := bounded_lipschitz_memLocalEnergy_and_tail
    (d := 1) (by norm_num) hs0 hs1 D hD hDbounded h hhLip hhRange
  have hwMeas : Measurable (fun x : Space 1 => (2 : ℝ) * h x) :=
    measurable_const.mul hhLip.continuous.measurable
  have hwAEM : AEMeasurable (fun x : Space 1 => (2 : ℝ) * h x)
      ((volume : Measure (Space 1)).restrict (Set.univ : Set (Space 1))) := by
    simpa using hwMeas.aemeasurable
  have hwEnergy : fractionalEnergy s D Set.univ
      (fun x => (2 : ℝ) * h x) < ∞ := by
    rw [fractionalEnergy_smul s (2 : ℝ) D Set.univ h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhLocal.2.2
  have hwTail : weightedTailNorm s (fun x => (2 : ℝ) * h x) < ∞ := by
    rw [weightedTailNorm_smul s (2 : ℝ) h,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hhTail
  have hwLocal : MemLocalEnergy s D Set.univ (fun x => (2 : ℝ) * h x) :=
    ⟨hwAEM, hhLocal.2.1.const_mul 2, hwEnergy⟩
  let w : InteractionLift 1 s D :=
    ⟨(fun x => (2 : ℝ) * h x), hwLocal, hwTail⟩
  have hwFormula (x : Space 1) :
      w x = clip 0 1 ((2 : ℝ) * x 0 + 1) := by
    change (2 : ℝ) * h x = f x
    dsimp [h]
    ring
  have hwRange (x : Space 1) : 0 ≤ w x ∧ w x ≤ 1 := by
    rw [hwFormula x]
    exact hfRange x
  have hwLeft (x : Space 1) (hx : x 0 ≤ -1) : w x = 0 := by
    rw [hwFormula x]
    exact onePhaseInitialCompetitor_left x hx
  have hwRight (x : Space 1) (hx : 0 ≤ x 0) : w x = 1 := by
    rw [hwFormula x]
    exact onePhaseInitialCompetitor_right x hx
  have hwPos (x : Space 1) :
      0 < w x ↔ (-1 / 2 : ℝ) < x 0 := by
    rw [hwFormula x, clip_zero_one_pos_iff]
    constructor
    · intro hx
      linarith
    · intro hx
      nlinarith
  have hwPhase (x : Space 1) :
      ((-1 / 2 : ℝ) < x 0 ∧ x 0 < 0) ↔
        (x ∈ D ∧ 0 < w x) := by
    rw [hwPos x]
    simp only [D, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hx0⟩
      exact ⟨⟨by linarith, hx0⟩, hx⟩
    · rintro ⟨⟨hleft, hx0⟩, hx⟩
      exact ⟨hx, hx0⟩
  let E : ℝ≥0∞ := fractionalEnergy s D Set.univ w
  let B : ℝ≥0∞ := ENNReal.ofReal upper * E
  let C : ℝ := 1 + B.toReal
  have hEfinite : E < ∞ := w.localEnergy.2.2
  have hBfinite : B < ∞ := by
    dsimp [B, E]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hEfinite
  have hBnonneg : 0 ≤ B.toReal := ENNReal.toReal_nonneg
  have hupper0 : 0 ≤ upper := le_trans hlower.le hupper
  have hC : 0 < C := by
    dsimp [C]
    linarith
  have hA : (Dᶜ ×ˢ Dᶜ)ᶜ =
      ((Set.univ : Set (Space 1)) ×ˢ (Set.univ : Set (Space 1))) \
        (Dᶜ ×ˢ Dᶜ) := by
    ext z
    simp
  have hbudget : ∀ (K : Kernel 1), IsEllipticKernel s lower upper K →
      ∀ t : ℝ, (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t w w z) ≤ C := by
    intro K hK t
    let J : ℝ≥0∞ := ∫⁻ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      ENNReal.ofReal ((w z.1 - w z.2) ^ 2) * K t z.1 z.2
    have hpoint (z : Space 1 × Space 1) :
        ENNReal.ofReal ((w z.1 - w z.2) ^ 2) * K t z.1 z.2 ≤
          ENNReal.ofReal upper * fractionalEnergyIntegrand s w z := by
      by_cases hxy : z.1 = z.2
      · simp [fractionalEnergyIntegrand, hxy]
      · have hk : K t z.1 z.2 ≤ ENNReal.ofReal
            (upper / ‖z.1-z.2‖ ^ ((1 : ℝ)+2*s)) := by
          simpa only [Nat.cast_one] using (hK.2.2 t z.1 z.2 hxy).2
        have hsq : 0 ≤ (w z.1 - w z.2) ^ 2 := sq_nonneg _
        calc
          _ ≤ ENNReal.ofReal ((w z.1 - w z.2) ^ 2) *
              ENNReal.ofReal (upper / ‖z.1 - z.2‖ ^ ((1 : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_left hk (by positivity)
          _ = ENNReal.ofReal upper * fractionalEnergyIntegrand s w z := by
            rw [fractionalEnergyIntegrand]
            rw [← ENNReal.ofReal_mul hsq, ← ENNReal.ofReal_mul hupper0]
            congr 1
            ring_nf
    have hJbound : J ≤ B := by
      calc
        J = ∫⁻ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
            ENNReal.ofReal ((w z.1 - w z.2) ^ 2) * K t z.1 z.2 := rfl
        _ ≤ ∫⁻ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
            ENNReal.ofReal upper * fractionalEnergyIntegrand s w z :=
          lintegral_mono hpoint
        _ = B := by
          dsimp [B, E]
          rw [fractionalEnergy, ← hA,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
    have hActive := interactionLift_activeKernelEnergy_eq_integral
      (d := 1) (s := s) (lower := lower) (upper := upper) (K := K)
      (by norm_num) hK hlower hupper t D hD w
    have hJreal : J.toReal ≤ B.toReal := by
      exact ENNReal.toReal_mono hBfinite.ne hJbound
    have hBrealle : B.toReal ≤ C := by
      dsimp [C]
      linarith [hBnonneg]
    calc
      _ = J.toReal := hActive.2.symm
      _ ≤ B.toReal := hJreal
      _ ≤ C := hBrealle
  exact ⟨w, C, hwFormula, hwRange, hwLeft, hwRight, hwPos, hwPhase, hC,
    hbudget⟩

end MathLeanDirichletHeatKernelBounds.Internal
