/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryPublicProjection
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Spatial data of an ancient public weak solution with a continuous
time-independent representative. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- The essential supremum growth on the original backward cylinders
passes to polynomial growth of the continuous stationary representative. -/
theorem stationary_spatial_growth_of_ancient_cylinders
    {d : ℕ} {s β A : ℝ} (hs : 0 < s) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (u : SpaceTime d → ℝ) (v : Space d → ℝ) (hv : Continuous v)
    (hRep : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] (fun z => v z.2))
    (hGrowth : ∀ R : ℝ, 1 ≤ R →
      eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal (A * R ^ β)) :
    ∀ x, |v x| ≤ (A * 2 ^ β) * (1 + ‖x‖ ^ β) := by
  intro x
  let R := 1 + ‖x‖
  have hR : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg x)
  have hTime : 1 ≤ R ^ (2 * s) := Real.one_le_rpow hR (by positivity)
  let Q := cylinder s (univ : Set (Space d)) R
  have hQOpen : IsOpen Q := isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)
  have hQSub : Q ⊆ Iio (0 : ℝ) ×ˢ (univ : Set (Space d)) :=
    fun _ h => ⟨h.1.2, mem_univ _⟩
  have hz : ((-1 / 2 : ℝ), x) ∈ Q := by
    refine ⟨⟨by linarith only [hTime], by norm_num⟩, mem_univ _, mem_ball.mpr ?_⟩
    rw [dist_zero_right]
    exact lt_add_of_pos_left _ one_pos
  let M := A * R ^ β
  have hM : 0 ≤ M := mul_nonneg hA (Real.rpow_nonneg (zero_le_one.trans hR) _)
  have hRaw : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q, |v z.2| ≤ M := by
    have hAe : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Q,
        ‖u z‖ₑ ≤ eLpNormEssSup u (volume.restrict Q) := ae_le_eLpNormEssSup
    filter_upwards [hAe, ae_restrict_of_ae_restrict_of_subset hQSub hRep] with z hz₀ hzRep
    rw [hzRep, ← ofReal_norm, Real.norm_eq_abs] at hz₀
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp
      (hz₀.trans (eLpNormEssSup_le_eLpNorm_top.trans (hGrowth R hR)))
  have hMax : (fun z : SpaceTime d => max (|v z.2|) M) =ᵐ[volume.restrict Q]
      (fun _ => M) := by
    filter_upwards [hRaw] with z hz
    exact max_eq_right hz
  have hCont := (((continuous_abs.comp hv).comp continuous_snd).sup
    (continuous_const (y := M))).continuousOn (s := Q)
  have hEq := Measure.eqOn_of_ae_eq hMax hCont continuousOn_const
    (by rw [hQOpen.interior_eq]; exact subset_closure)
  have hPoint : |v x| ≤ M := max_eq_right_iff.mp (hEq hz)
  have hRBound : R ≤ 2 * max 1 ‖x‖ := by
    dsimp only [R]
    linarith only [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
  have hPow := Real.rpow_le_rpow (zero_le_one.trans hR) hRBound hβ
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (zero_le_one.trans (le_max_left 1 ‖x‖))] at hPow
  have hMaxPow : (max 1 ‖x‖) ^ β ≤ 1 + ‖x‖ ^ β := by
    rcases le_total ‖x‖ 1 with h | h
    · rw [max_eq_left h, Real.one_rpow]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) _)
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
  calc
    |v x| ≤ A * R ^ β := hPoint
    _ ≤ A * (2 ^ β * (max 1 ‖x‖) ^ β) := mul_le_mul_of_nonneg_left hPow hA
    _ = (A * 2 ^ β) * (max 1 ‖x‖) ^ β := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hMaxPow (mul_nonneg hA (by positivity))

/-- Continuity extends the almost-everywhere ancient exterior data to every
point in the closed complementary half-space. -/
theorem stationary_spatial_zero_of_ancient_exterior
    {d : ℕ} (ν : Space d) (hν : ‖ν‖ = 1)
    (u : SpaceTime d → ℝ) (v : Space d → ℝ) (hv : Continuous v)
    (hRep : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] (fun z => v z.2))
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0) :
    ∀ x, inner ℝ x ν ≤ 0 → v x = 0 := by
  let E : Set (Space d) := {x | inner ℝ x ν < 0}
  have hE : IsOpen E := isOpen_lt (continuous_id.inner continuous_const) continuous_const
  let Q := Iio (0 : ℝ) ×ˢ E
  have hQ : IsOpen Q := isOpen_Iio.prod hE
  have hQSub : Q ⊆ Iio (0 : ℝ) ×ˢ (univ : Set (Space d)) :=
    fun _ h => ⟨h.1, mem_univ _⟩
  have hQZero : Q ⊆ Iio (0 : ℝ) ×ˢ {x | inner ℝ x ν ≤ 0} :=
    fun z h => ⟨h.1, by
      change inner ℝ z.2 ν ≤ 0
      exact le_of_lt (show inner ℝ z.2 ν < 0 from h.2)⟩
  have hRepQ : u =ᵐ[(volume : Measure (SpaceTime d)).restrict Q] (fun z => v z.2) :=
    ae_restrict_of_ae_restrict_of_subset hQSub hRep
  have hZeroQ : u =ᵐ[(volume : Measure (SpaceTime d)).restrict Q] (fun _ => 0) :=
    ae_restrict_of_ae_restrict_of_subset hQZero hZero
  have hEq := Measure.eqOn_of_ae_eq (hRepQ.symm.trans hZeroQ)
    (hv.comp continuous_snd).continuousOn continuousOn_const
    (by rw [hQ.interior_eq]; exact subset_closure)
  have hNeg : E ⊆ {x | v x = 0} := by
    intro x hx
    exact hEq (show ((-1 : ℝ), x) ∈ Q from ⟨by norm_num, hx⟩)
  have hClosure := closure_minimal hNeg (isClosed_eq hv continuous_const)
  intro x hx
  apply hClosure
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨x - (ε / 2) • ν, ?_, ?_⟩
  · change inner ℝ (x - (ε / 2) • ν) ν < 0
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    linarith only [hx, hε]
  · rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ε / 2), hν, mul_one]
    linarith only [hε]

/-- Restriction to a common time interval passes every ancient weak cap
equation to the actual stationary representative and recovers the spatial
natural carrier. -/
theorem stationary_halfspace_natural_data_of_ancient_weak
    {d : ℕ} {s : ℝ} (hs : 0 < s)
    (K₀ : Space d → Space d → ℝ≥0∞) (ν : Space d) (hν : ‖ν‖ = 1)
    (u : SpaceTime d → ℝ) (v : Space d → ℝ) (hv : Continuous v)
    (hRep : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] (fun z => v z.2))
    (hWeak : ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) u (fun _ => 0))
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0) :
    (∀ x, inner ℝ x ν ≤ 0 → v x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      weightedTailNorm s v < ∞ ∧
      ∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
          energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  have hZeroV := stationary_spatial_zero_of_ancient_exterior ν hν u v hv hRep hZero
  refine ⟨hZeroV, stationary_halfspace_natural_data_of_isWeakSolution
    (by norm_num : (-1 : ℝ) < 0) hs K₀ ν v hv hZeroV ?_⟩
  intro R _hR
  let L := max 1 R
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  let I := Ioo (-(L ^ (2 * s))) 0
  let J := Ioo (-1 : ℝ) 0
  let D := H ∩ ball (0 : Space d) L
  let E := H ∩ ball (0 : Space d) R
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hPower : 1 ≤ L ^ (2 * s) := Real.one_le_rpow (le_max_left _ _) (by positivity)
  have hJI : J ⊆ I := fun t ht => ⟨(neg_le_neg hPower).trans_lt ht.1, ht.2⟩
  have hED : E ⊆ D := inter_subset_inter_right H (ball_subset_ball (le_max_right _ _))
  have hEq := IsWeakSolution.restrict s (fun _ => K₀) I J D E u (fun _ => 0)
    (hWeak L (le_max_left _ _)) isOpen_Ioo hJI (hH.inter isOpen_ball) hED
  have hSub : J ×ˢ (univ : Set (Space d)) ⊆ Iio (0 : ℝ) ×ˢ univ :=
    fun _ h => ⟨h.1.2, h.2⟩
  exact IsWeakSolution.congr_ae s (fun _ => K₀) J E u (fun z => v z.2) (fun _ => 0)
    (fun _ => 0) hEq (ae_restrict_of_ae_restrict_of_subset hSub hRep) EventuallyEq.rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational
