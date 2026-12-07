/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughHalflineHeight
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedEquationRestriction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughPhysicalInteriorRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughStationaryL1Height
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import Mathlib.MeasureTheory.Measure.OpenPos
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Interior order-`s` control on the positive part of a rough half-line solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

private theorem raw_unit_center_geometry (x₀ : Space 1)
    (hx₀ : 1 / 10 ≤ x₀ 0)
    (hx₁ : x₀ 0 ≤ 2 / 3) :
    ‖x₀‖ ≤ 2 / 3 ∧
      ball x₀ (1 / 32) ⊆ {x : Space 1 | 0 < x 0} ∧
      ball x₀ (1 / 32) ⊆ ball (0 : Space 1) 1 ∧
      ball x₀ (1 / 32) ⊆ closedBall (0 : Space 1) (3 / 4) ∧
      ball x₀ (1 / 32) ⊆ ball (0 : Space 1) (4 / 3) ∧
      ball x₀ (1 / 16) ⊆ ball (0 : Space 1) (4 / 3) := by
  have hxnorm : ‖x₀‖ = |x₀ 0| := one_dimensional_norm_eq_abs_coordinate x₀
  have hxnormle : ‖x₀‖ ≤ 2 / 3 := by
    rw [hxnorm, abs_of_pos (by linarith : 0 < x₀ 0)]
    exact hx₁
  have hnear (z : Space 1) (hz : z ∈ ball x₀ (1 / 32)) :
      ‖z - x₀‖ < 1 / 32 := by
    simpa only [mem_ball, dist_eq_norm] using hz
  have htriangle (z : Space 1) : ‖z‖ ≤ ‖z - x₀‖ + ‖x₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (z - x₀) x₀
  have hhalf (z : Space 1) (hz : z ∈ ball x₀ (1 / 32)) : z ∈ {x : Space 1 | 0 < x 0} := by
    have hsmall := hnear z hz
    rw [one_dimensional_norm_eq_abs_coordinate] at hsmall
    change |z 0 - x₀ 0| < 1 / 32 at hsmall
    change 0 < z 0
    linarith only [(abs_lt.mp hsmall).1, hx₀]
  have hball1 (z : Space 1) (hz : z ∈ ball x₀ (1 / 32)) :
      z ∈ ball (0 : Space 1) 1 := by
    rw [mem_ball, dist_zero_right]
    linarith only [htriangle z, hnear z hz, hxnormle]
  have hballHeight (z : Space 1) (hz : z ∈ ball x₀ (1 / 32)) :
      z ∈ closedBall (0 : Space 1) (3 / 4) := by
    rw [mem_closedBall, dist_zero_right]
    linarith only [htriangle z, hnear z hz, hxnormle]
  have hballEnergy (z : Space 1) (hz : z ∈ ball x₀ (1 / 32)) :
      z ∈ ball (0 : Space 1) (4 / 3) := by
    rw [mem_ball, dist_zero_right]
    linarith only [htriangle z, hnear z hz, hxnormle]
  have hbufferEnergy (z : Space 1) (hz : z ∈ ball x₀ (1 / 16)) :
      z ∈ ball (0 : Space 1) (4 / 3) := by
    have hdist : ‖z - x₀‖ < 1 / 16 := by
      simpa only [mem_ball, dist_eq_norm] using hz
    rw [mem_ball, dist_zero_right]
    linarith only [htriangle z, hdist, hxnormle]
  exact ⟨hxnormle, hhalf, hball1, hballHeight, hballEnergy, hbufferEnergy⟩

/-- At every center in the outer positive annulus, a raw stationary solution
has a local continuous representative and an order-`s` pair estimate. The
source equation is restricted from the original positive unit ball. -/
theorem raw_unit_halfline_local_holder_exists
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space 1 → ℝ), AEMeasurable u (volume : Measure (Space 1)) →
        MemLocalEnergy s (ball (0 : Space 1) (4 / 3))
          (ball (0 : Space 1) (4 / 3)) u →
        weightedTailNorm s u < ⊤ →
        MemLp f ⊤ (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
        (∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
            ∫ z in {x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1,
              f z * (Hs.toL2 s (p : Hs 1 s)) z) →
        u =ᵐ[(volume : Measure (Space 1)).restrict
          (ball (0 : Space 1) 1 \ {x : Space 1 | 0 < x 0})] 0 →
        ∀ W : Space 1 → ℝ, ContinuousOn W (ball (0 : Space 1) 1) →
          u =ᵐ[(volume : Measure (Space 1)).restrict (ball (0 : Space 1) 1)] W →
        ∀ x₀ : Space 1, 1 / 10 ≤ x₀ 0 →
          x₀ 0 ≤ 2 / 3 →
            ∀ x ∈ ball x₀ (ρ * (1 / 64 : ℝ)),
              ∀ y ∈ ball x₀ (ρ * (1 / 64 : ℝ)),
                |W x - W y| ≤
                  C * ((weightedTailNorm s u).toReal +
                    (eLpNorm f ⊤ (volume.restrict
                      ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1))).toReal) *
                    (‖x - y‖ / (1 / 64 : ℝ)) ^ s := by
  have hsAlpha : s < min (2 * s) 1 := by
    apply lt_min
    · linarith
    · exact hs₁
  obtain ⟨ρ, C₀, hρ, hρsmall, hC₀, hphysical⟩ :=
    stationary_publicWeak_forced_physical_interior_holder_representative_exists
      Nat.zero_lt_one hs hs₁ hlower hupper s hs hsAlpha
  obtain ⟨Ch, hCh, hheight⟩ :=
    stationary_forced_dirichlet_ae_weighted_height_exists
      Nat.zero_lt_one hs hs₁ hlower hupper
  obtain ⟨B, hB, htailCompare⟩ :=
    weighted_tail_local_mass_and_tail_comparisons_exists Nat.zero_lt_one hs
  let R : ℝ := 1 / 64
  let Tcoef : ℝ := B * R ^ (-(1 : ℝ))
  let Fcoef : ℝ := R ^ (2 * s)
  let A : ℝ := Ch + Tcoef + Fcoef
  have hR : 0 < R := by norm_num [R]
  have hRle : R ≤ 1 := by norm_num [R]
  have hTcoef : 0 ≤ Tcoef :=
    mul_nonneg hB.le (Real.rpow_nonneg hR.le _)
  have hFcoef : 0 ≤ Fcoef := Real.rpow_nonneg hR.le _
  have hA : 0 < A := by
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg hCh hTcoef) hFcoef
  refine ⟨ρ, C₀ * A, hρ, hρsmall, mul_pos hC₀ hA, ?_⟩
  intro K₀ hK htrans u f hu huEnergy huTail hf hform hzero W hW hUW x₀ hx₀ hx₁
  let N : ℝ := (weightedTailNorm s u).toReal
  let F : ℝ := (eLpNorm f ⊤
    (volume.restrict ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1))).toReal
  let Q : ℝ := N + F
  let M : ℝ := Ch * Q
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hQ : 0 ≤ Q := add_nonneg hN hF
  have hM : 0 ≤ M := mul_nonneg (by linarith : 0 ≤ Ch) hQ
  have hHopen : IsOpen {x : Space 1 | 0 < x 0} := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hheight₀ := hheight {x : Space 1 | 0 < x 0} hHopen K₀ hK u hu huEnergy huTail f hf
    hform hzero
  have hheight : ∀ᵐ z ∂(volume : Measure (Space 1)).restrict
      (closedBall (0 : Space 1) (3 / 4)), |u z| ≤ M := by
    simpa only [M, Q, N, F] using hheight₀
  obtain ⟨hxnorm, hhalf, hball₁, hheightBall, henergyD, henergyU⟩ :=
    raw_unit_center_geometry x₀ hx₀ hx₁
  let D := ball x₀ (1 / 32)
  let U := ball x₀ (1 / 16)
  have hDopen : IsOpen D := isOpen_ball
  have hUopen : IsOpen U := isOpen_ball
  have hDbounded : Bornology.IsBounded D := isBounded_ball
  have hclosure : closure D ⊆ U := by
    calc
      closure (ball x₀ (1 / 32)) ⊆ closedBall x₀ (1 / 32) :=
        closure_ball_subset_closedBall
      _ ⊆ ball x₀ (1 / 16) := closedBall_subset_ball (by norm_num)
  have hlocalEnergy : MemLocalEnergy s D U u := by
    refine ⟨hu.restrict,
      huEnergy.2.1.mono_measure (Measure.restrict_mono_set volume henergyD), ?_⟩
    exact (fractionalEnergy_mono s u henergyD henergyU).trans_lt huEnergy.2.2
  have hDE : D ⊆ {x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1 :=
    fun _ hz => ⟨hhalf hz, hball₁ hz⟩
  have hsourceD := hf.mono_measure (Measure.restrict_mono_set volume hDE)
  have hformD := forced_energyForm_eq_source_on_subset
    (hHopen.measurableSet.inter measurableSet_ball) measurableSet_ball hDE K₀ u f hform
  have hweak : ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) D
        (fun z : SpaceTime 1 => u z.2) (fun z => f z.2) := by
    exact stationary_isWeakSolution_of_buffered_energyForm_eq_source
      Nat.zero_lt_one hs hs₁ hlower hupper K₀ hK D U hDopen hDbounded hUopen
      hclosure u hu hlocalEnergy huTail f hsourceD hformD
  have hheightD : ∀ᵐ z ∂(volume : Measure (Space 1)).restrict D, |u z| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset hheightBall hheight
  have hsourceBound : (eLpNorm f ⊤ (volume.restrict D)).toReal ≤ F :=
    ENNReal.toReal_mono hf.eLpNorm_lt_top.ne
      (eLpNorm_mono_measure f (Measure.restrict_mono_set volume
        hDE))
  have htailBound :
      (tail s R x₀ (fun z : SpaceTime 1 => u z.2) 0).toReal ≤ Tcoef * N := by
    have ht := ((htailCompare u hu huTail).2.2 x₀ (hxnorm.trans (by norm_num)) R hR hRle).2.1
    simpa only [N, R, Tcoef, Nat.cast_one] using ht
  have hD : ball x₀ (2 * R) = D := by
    dsimp only [R, D]
    norm_num
  have hsolver := hphysical K₀ hK htrans x₀ R hR u f hu
  rw [hD] at hsolver
  obtain ⟨_, v, _, huv, hvcont, hpair⟩ := hsolver hsourceD hweak M hM hheightD
  have hsmall : ball x₀ (ρ * R) ⊆ D := ball_subset_ball (by dsimp only [R]; linarith only [hρsmall])
  have hunit := hsmall.trans hball₁
  have hWlocal : W =ᵐ[volume.restrict (ball x₀ (ρ * R))] v :=
    (Filter.EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hunit hUW)).trans
      (ae_restrict_of_ae huv)
  have hWv := Measure.eqOn_open_of_ae_eq hWlocal isOpen_ball (hW.mono hunit) hvcont
  have hbudget : M +
      (tail s R x₀ (fun z : SpaceTime 1 => u z.2) 0).toReal +
      R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict D)).toReal ≤ A * Q := by
    have hTailQ : (tail s R x₀ (fun z : SpaceTime 1 => u z.2) 0).toReal ≤ Tcoef * Q := by
      calc
        _ ≤ Tcoef * N := htailBound
        _ ≤ Tcoef * Q := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right hF) hTcoef
    have hForceQ : R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict D)).toReal ≤ Fcoef * Q := by
      calc
        _ ≤ Fcoef * F := mul_le_mul_of_nonneg_left hsourceBound hFcoef
        _ ≤ Fcoef * Q := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left hN) hFcoef
    calc
      _ ≤ Ch * Q + Tcoef * Q + Fcoef * Q := by
        dsimp only [M]
        exact add_le_add (add_le_add le_rfl hTailQ) hForceQ
      _ = A * Q := by dsimp only [A]; ring
  intro x hx y hy
  have hRpow : 0 ≤ (‖x - y‖ / R) ^ s :=
    Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _
  have hpair' := hpair x hx y hy
  rw [← hWv hx, ← hWv hy] at hpair'
  calc
    |W x - W y| ≤ C₀ *
        (M + (tail s R x₀ (fun z : SpaceTime 1 => u z.2) 0).toReal +
          R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict D)).toReal) *
        (‖x - y‖ / R) ^ s := hpair'
    _ ≤ (C₀ * A) * Q * (‖x - y‖ / R) ^ s := by
      have hcoeff := mul_le_mul_of_nonneg_left hbudget hC₀.le
      exact (mul_le_mul_of_nonneg_right hcoeff hRpow).trans_eq (by ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
end
