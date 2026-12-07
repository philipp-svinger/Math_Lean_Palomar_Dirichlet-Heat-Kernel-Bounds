/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySpatialHolderSlice
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHigherParabolicHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical interior regularity for the original signed natural profile.
The actual stationary equation supplies the public weak solution. A genuine
good time slice and continuity recover the original spatial representative. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem nspih_stationary_tail_time_eq
    {d : ℕ} {a b s R : ℝ} (hab : a < b) (x₀ : Space d)
    (u : Space d → ℝ) :
    tailTimeNorm ∞ (Ioo a b) s R x₀ (fun z => u z.2) =
      tail s R x₀ (fun z => u z.2) 0 := by
  have hμ : (volume : Measure ℝ).restrict (Ioo a b) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero]
    simpa only [Real.volume_Ioo, ENNReal.ofReal_eq_zero] using
      (not_le_of_gt (sub_pos.mpr hab))
  unfold tailTimeNorm
  change eLpNorm (fun _ : ℝ => tail s R x₀ (fun z => u z.2) 0) ∞ _ = _
  rw [eLpNorm_const _ ENNReal.top_ne_zero hμ]
  simp

/-- An actual signed stationary natural weak solution has a pointwise physical
interior Hölder estimate for every exponent below `min (2*s) 1`. The constants
precede the kernel, geometry, original profile and local height. -/
theorem natural_stationary_physical_interior_holder_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (γ : ℝ) (hγ : 0 < γ) (hγMax : γ < min (2 * s) 1) :
    ∃ rho C : ℝ, 0 < rho ∧ rho ≤ (1 / 4 : ℝ) ∧ 0 < C ∧
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ L : ℝ, 0 < L →
          MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
        weightedTailNorm s u < ⊤ →
        (∀ p : HsZero d s (ball x₀ (2 * R)),
          energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ (2 * R)),
          |u x| ≤ M) →
        tail s R x₀ (fun z : SpaceTime d => u z.2) 0 < ⊤ ∧
        ∀ x ∈ ball x₀ (rho * R), ∀ y ∈ ball x₀ (rho * R),
          |u x - u y| ≤
            C * (M + (tail s R x₀ (fun z : SpaceTime d => u z.2) 0).toReal) *
              (‖x - y‖ / R) ^ γ := by
  obtain ⟨tau, rho, C, htau, _htauSmall, hrho, hrhoSmall, hC, hHigher⟩ :=
    Interior.publicWeak_physical_higher_parabolic_holder_closedTop_exists
      hd hs0 hs1 hlower hupper γ hγ hγMax
  refine ⟨rho, C, hrho, hrhoSmall, hC, ?_⟩
  intro K0 hK htrans x₀ R hR u hucont huLocal hutail hform M hM hlocal
  have hRpow : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have htime : (0 : ℝ) - R ^ (2 * s) < 0 := sub_neg.mpr hRpow
  have hweak := Variational.natural_stationary_isWeakSolution_of_energyForm_eq_zero
    hd hs0 hs1 hlower hupper K0 hK u hucont huLocal hutail
    (ball x₀ (2 * R)) isOpen_ball isBounded_ball hform
    (0 - R ^ (2 * s)) 0 htime
  have hlocalST : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (0 - R ^ (2 * s)) 0 ×ˢ ball x₀ (2 * R)), |u z.2| ≤ M := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hlocal
  have htailEq := nspih_stationary_tail_time_eq (s := s) (R := R) htime x₀ u
  have htailFinite : tail s R x₀ (fun z : SpaceTime d => u z.2) 0 < ⊤ :=
    tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hutail x₀ R hR
  have htailTime : tailTimeNorm ∞ (Ioo (0 - R ^ (2 * s)) 0) s R x₀
      (fun z : SpaceTime d => u z.2) < ⊤ := by
    rw [htailEq]
    exact htailFinite
  obtain ⟨v, hvcont, hvrep, hvbound⟩ := hHigher 0 x₀ R hR
    (fun _ : ℝ => K0) hK (fun z : SpaceTime d => u z.2) hweak
    (fun _ x y a => htrans x y a) M hM hlocalST htailTime
  have hshortTime : (0 : ℝ) - tau * R ^ (2 * s) < 0 :=
    sub_neg.mpr (mul_pos htau hRpow)
  let A : ℝ := C * (M + (tail s R x₀ (fun z : SpaceTime d => u z.2) 0).toReal)
  let B : ℝ := A / R ^ γ
  have hspatial : ∀ t (ht : t ∈ Ioc (0 - tau * R ^ (2 * s)) 0),
      ∀ x (hx : x ∈ ball x₀ (rho * R)),
      ∀ y (hy : y ∈ ball x₀ (rho * R)),
        |v ⟨(t, x), ht, hx⟩ - v ⟨(t, y), ht, hy⟩| ≤ B * ‖x - y‖ ^ γ := by
    intro t ht x hx y hy
    have h := hvbound ⟨(t, x), ht, hx⟩ ⟨(t, y), ht, hy⟩
    rw [htailEq] at h
    have hγtime : γ / (2 * s) ≠ 0 :=
      (div_pos hγ (mul_pos (by norm_num : (0 : ℝ) < 2) hs0)).ne'
    simp only [sub_self, abs_zero, zero_div, Real.zero_rpow hγtime, add_zero] at h
    calc
      _ ≤ A * (‖x - y‖ / R) ^ γ := h
      _ = B * ‖x - y‖ ^ γ := by
        dsimp only [B]
        rw [Real.div_rpow (norm_nonneg _) hR.le]
        ring
  obtain ⟨w, hwcont, hwrep, hwbound⟩ :=
    exists_stationary_spatial_holder_slice hshortTime x₀ u v hvcont hvrep hspatial
  let V : Set (Space d) := ball x₀ (rho * R)
  let μ : Measure V := (volume : Measure (Space d)).comap Subtype.val
  let : μ.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure (Space d))
      (isOpen_ball : IsOpen V).isOpenEmbedding_subtypeVal
  have huVcont : Continuous (fun x : V => u x) := hucont.comp continuous_subtypeVal
  have hueq : (fun x : V => u x) = w :=
    Measure.eq_of_ae_eq (μ := μ) hwrep huVcont hwcont
  refine ⟨htailFinite, ?_⟩
  intro x hx y hy
  have hb := hwbound ⟨x, hx⟩ ⟨y, hy⟩
  rw [← hueq] at hb
  calc
    _ ≤ B * ‖x - y‖ ^ γ := hb
    _ = C * (M + (tail s R x₀ (fun z : SpaceTime d => u z.2) 0).toReal) *
        (‖x - y‖ / R) ^ γ := by
      dsimp only [A, B]
      rw [Real.div_rpow (norm_nonneg _) hR.le]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
