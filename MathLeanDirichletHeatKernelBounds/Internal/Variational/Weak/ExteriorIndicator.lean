/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior

/-! A separated exterior indicator has finite interaction energy without global `Hs` membership.
Positive separation bounds the energy denominator on the only contributing pairs,
`D × B` and `B × D`; boundedness makes these cross regions finite in measure.
The tail integrand is bounded by the indicator of `B`, whose measure is finite. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MathLeanDirichletHeatKernelBounds.Internal MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- A bounded measurable indicator at positive distance from `D` is an actual
interaction lift. Its interaction is supported only on the two cross regions. -/
noncomputable def separatedIndicator_interactionLift
    (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (D B : Set (Space d)) (hDmeas : MeasurableSet D)
    (hBmeas : MeasurableSet B) (hDbounded : Bornology.IsBounded D)
    (hBbounded : Bornology.IsBounded B) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖) :
    InteractionLift d s D := by
  classical
  let v : Space d → ℝ := B.indicator (fun _ => 1)
  let p : ℝ := (d : ℝ) + 2 * s
  let C : Set (Space d × Space d) := (D ×ˢ B) ∪ (B ×ˢ D)
  let E : Set (Space d × Space d) := energyInteraction D univ
  have hp : 0 < p := by
    dsimp [p]
    exact add_pos (Nat.cast_pos.mpr hd) (mul_pos (by norm_num) hs.1)
  have hnotB_on_D : ∀ x ∈ D, x ∉ B := by
    intro x hxD hxB
    have hzero : δ ≤ (0 : ℝ) := by simpa using hsep x hxD x hxB
    exact (not_le_of_gt hδ) hzero
  have hCmeas : MeasurableSet C := by
    dsimp [C]
    exact (hDmeas.prod hBmeas).union (hBmeas.prod hDmeas)
  have hCbounded : Bornology.IsBounded C := by
    dsimp [C]
    exact (hDbounded.prod hBbounded).union (hBbounded.prod hDbounded)
  have hCfinite : (volume : Measure (Space d × Space d)) C < ∞ :=
    hCbounded.measure_lt_top
  have hEmeas : MeasurableSet E := by
    dsimp [E, energyInteraction]
    exact (MeasurableSet.univ.prod MeasurableSet.univ).diff
      (hDmeas.compl.prod hDmeas.compl)
  have htailBound : weightedTailNorm s v ≤ (volume : Measure (Space d)) B := by
    unfold weightedTailNorm
    calc
      (∫⁻ y, ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ p)) ≤
          ∫⁻ y, B.indicator (fun _ => (1 : ℝ≥0∞)) y := lintegral_mono (by
            intro y
            by_cases hy : y ∈ B
            · have hv : |v y| = 1 := by simp [v, hy]
              have hden : 1 ≤ (1 + ‖y‖) ^ p :=
                Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg y)) hp.le
              have hdenpos : 0 < (1 + ‖y‖) ^ p :=
                Real.rpow_pos_of_pos (by positivity) p
              have hquot : |v y| / (1 + ‖y‖) ^ p ≤ 1 := by
                rw [hv]
                exact (div_le_one hdenpos).2 hden
              calc
                ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ p) ≤ 1 :=
                  by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hquot
                _ = B.indicator (fun _ => (1 : ℝ≥0∞)) y := by
                  simp [Set.indicator, hy]
            · simp [v, Set.indicator, hy])
      _ = (volume : Measure (Space d)) B := by
        rw [lintegral_indicator hBmeas, lintegral_const]
        simp
  have htail : weightedTailNorm s v < ∞ := by
    apply lt_of_le_of_lt htailBound
    exact hBbounded.measure_lt_top
  have hdom : ∀ z : Space d × Space d,
      (E.indicator (fractionalEnergyIntegrand s v)) z ≤
        C.indicator (fun _ => ENNReal.ofReal (1 / δ ^ p)) z := by
    intro z
    by_cases hzE : z ∈ E
    · have hD_or : z.1 ∈ D ∨ z.2 ∈ D := by
        by_contra hn
        apply hzE.2
        have hn' : z.1 ∉ D ∧ z.2 ∉ D := not_or.mp hn
        exact hn'
      by_cases hxB : z.1 ∈ B
      · rcases hD_or with hxDin | hyDin
        · exact (hnotB_on_D z.1 hxDin hxB).elim
        · have hyB : z.2 ∉ B := hnotB_on_D z.2 hyDin
          have hzC : z ∈ C := Or.inr ⟨hxB, hyDin⟩
          have hdist : δ ≤ ‖z.2 - z.1‖ := hsep z.2 hyDin z.1 hxB
          have hpow : δ ^ p ≤ ‖z.1 - z.2‖ ^ p := by
            apply Real.rpow_le_rpow hδ.le
            · simpa [norm_sub_rev] using hdist
            · exact hp.le
          have hquot : 1 / ‖z.1 - z.2‖ ^ p ≤ 1 / δ ^ p := by
            apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hδ p)
            exact hpow
          have hdiff : (v z.1 - v z.2) ^ 2 = 1 := by
            simp [v, hxB, hyB]
          have hval : fractionalEnergyIntegrand s v z ≤
              ENNReal.ofReal (1 / δ ^ p) := by
            rw [fractionalEnergyIntegrand, hdiff]
            exact ENNReal.ofReal_le_ofReal hquot
          simpa only [Set.indicator_of_mem hzE, Set.indicator_of_mem hzC] using hval
      · by_cases hyB : z.2 ∈ B
        · rcases hD_or with hxDin | hyDin
          · have hxB' : z.1 ∉ B := hnotB_on_D z.1 hxDin
            have hzC : z ∈ C := Or.inl ⟨hxDin, hyB⟩
            have hdist : δ ≤ ‖z.1 - z.2‖ := hsep z.1 hxDin z.2 hyB
            have hpow : δ ^ p ≤ ‖z.1 - z.2‖ ^ p :=
              Real.rpow_le_rpow hδ.le hdist hp.le
            have hquot : 1 / ‖z.1 - z.2‖ ^ p ≤ 1 / δ ^ p := by
              apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos hδ p)
              exact hpow
            have hdiff : (v z.1 - v z.2) ^ 2 = 1 := by
              simp [v, hxB', hyB]
            have hval : fractionalEnergyIntegrand s v z ≤
                ENNReal.ofReal (1 / δ ^ p) := by
              rw [fractionalEnergyIntegrand, hdiff]
              exact ENNReal.ofReal_le_ofReal hquot
            simpa only [Set.indicator_of_mem hzE, Set.indicator_of_mem hzC] using hval
          · exact (hnotB_on_D z.2 hyDin hyB).elim
        · have hzC : z ∉ C := by
            rintro (⟨_, hyB'⟩ | ⟨hxB', _⟩)
            · exact hyB hyB'
            · exact hxB hxB'
          simp [fractionalEnergyIntegrand, v, Set.indicator, hxB, hyB, hzE, hzC]
    · simp [Set.indicator, hzE]
  have henergyBound : fractionalEnergy s D univ v ≤
      ENNReal.ofReal (1 / δ ^ p) * (volume : Measure (Space d × Space d)) C := by
    change (∫⁻ z in E, fractionalEnergyIntegrand s v z) ≤ _
    rw [← lintegral_indicator hEmeas]
    calc
      (∫⁻ z, E.indicator (fractionalEnergyIntegrand s v) z) ≤
          ∫⁻ z, C.indicator (fun _ => ENNReal.ofReal (1 / δ ^ p)) z :=
        lintegral_mono hdom
      _ = ENNReal.ofReal (1 / δ ^ p) * (volume : Measure (Space d × Space d)) C := by
        rw [lintegral_indicator hCmeas, lintegral_const]
        simp
  have henergy : fractionalEnergy s D univ v < ∞ := by
    apply lt_of_le_of_lt henergyBound
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hCfinite
  have hvzero : v =ᵐ[(volume : Measure (Space d)).restrict D] 0 := by
    filter_upwards [ae_restrict_mem hDmeas] with x hxD
    simp [v, hnotB_on_D x hxD]
  refine ⟨v, ?_, htail⟩
  refine ⟨(measurable_const.indicator hBmeas).aemeasurable.restrict, ?_, henergy⟩
  exact (memLp_congr_ae hvzero).mpr MemLp.zero

@[simp] theorem separatedIndicator_interactionLift_apply
    (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (D B : Set (Space d)) (hDmeas : MeasurableSet D)
    (hBmeas : MeasurableSet B) (hDbounded : Bornology.IsBounded D)
    (hBbounded : Bornology.IsBounded B) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖) :
    (separatedIndicator_interactionLift hd hs D B hDmeas hBmeas hDbounded
      hBbounded δ hδ hsep : Space d → ℝ) = B.indicator (fun _ => 1) := rfl

theorem separatedIndicator_interactionLift_zero_on_D
    (hd : 0 < d) {s : ℝ} (hs : 0 < s ∧ s < 1)
    (D B : Set (Space d)) (hDmeas : MeasurableSet D)
    (hBmeas : MeasurableSet B) (hDbounded : Bornology.IsBounded D)
    (hBbounded : Bornology.IsBounded B) (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖) (x : Space d) (hxD : x ∈ D) :
    separatedIndicator_interactionLift hd hs D B hDmeas hBmeas hDbounded
      hBbounded δ hδ hsep x = 0 := by
  rw [separatedIndicator_interactionLift_apply]
  have hxB : x ∉ B := by
    intro hxB
    have hzero : δ ≤ (0 : ℝ) := by simpa using hsep x hxD x hxB
    exact (not_le_of_gt hδ) hzero
  simp [Set.indicator, hxB]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
