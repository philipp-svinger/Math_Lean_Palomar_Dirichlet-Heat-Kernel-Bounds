/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.PositivePhaseGluing
import Mathlib.Tactic.Linarith

/-! Finite-measure phase estimates for buffered recovery comparisons. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A negative plateau suppresses new positive phase outside `A`; on `A`,
positivity of the buffered prelimit competitor forces positivity of `b + w`.
The baseline phase remains the actual `a` phase. -/
theorem positive_phase_negative_plateau_increment_le
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (D A : Set α) (hA_meas : MeasurableSet A) (hAD : A ⊆ D)
    (hD_finite : μ D ≠ ∞)
    (a b w η : α → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hη_nonneg : ∀ x, 0 ≤ η x)
    (hη_one : ∀ x ∈ A, η x = 1)
    (hw_zero : ∀ x ∉ A, w x = 0)
    (herr : ∀ᵐ x ∂μ.restrict A, |a x - b x| ≤ ε / 2) :
    (μ (D ∩ {x | 0 < a x + w x - ε * η x})).toReal -
        (μ (D ∩ {x | 0 < a x})).toReal ≤
      (μ (A ∩ {x | 0 < b x + w x})).toReal -
        (μ (A ∩ {x | 0 < a x})).toReal := by
  let P : Set α := D ∩ {x | 0 < a x + w x - ε * η x}
  let B : Set α := D ∩ {x | 0 < a x}
  let Q : Set α := A ∩ {x | 0 < b x + w x}
  let C : Set α := A ∩ {x | 0 < a x}
  have hfinite (S : Set α) (hSD : S ⊆ D) : μ S ≠ ∞ :=
    measure_ne_top_of_subset hSD hD_finite
  have hPsub : P ⊆ D := fun _ hx => hx.1
  have hBsub : B ⊆ D := fun _ hx => hx.1
  have hQsub : Q ⊆ D := fun _ hx => hAD hx.1
  have hinner : ∀ᵐ x ∂μ, x ∈ P ∩ A → x ∈ Q := by
    have herr' : ∀ᵐ x ∂μ, x ∈ A → |a x - b x| ≤ ε / 2 :=
      (ae_restrict_iff' hA_meas).1 herr
    filter_upwards [herr'] with x hxerr
    intro hx
    have hxA : x ∈ A := hx.2
    have hxP : x ∈ D ∩ {y | 0 < a y + w y - ε * η y} := by
      simpa only [P, Set.mem_inter_iff, Set.mem_ofPred_eq] using hx.1
    have hη : η x = 1 := hη_one x hxA
    have hpos : 0 < b x + w x := by
      have hxP' : 0 < a x + w x - ε := by simpa [hη] using hxP.2
      have hhigh : a x - b x ≤ ε / 2 := (abs_le.mp (hxerr hxA)).2
      linarith only [hxP', hhigh, hε]
    exact ⟨hxA, hpos⟩
  have houter : P \ A ⊆ B \ A := by
    intro x hx
    have hxP : x ∈ D ∩ {y | 0 < a y + w y - ε * η y} := by
      simpa only [P, Set.mem_inter_iff, Set.mem_ofPred_eq] using hx.1
    have hw : w x = 0 := hw_zero x hx.2
    have ha : 0 < a x := by
      have hη := hη_nonneg x
      have hmul : 0 ≤ ε * η x := mul_nonneg hε.le hη
      have hxPpos : 0 < a x + w x - ε * η x := hxP.2
      rw [hw] at hxPpos
      linarith only [hxPpos, hmul]
    exact ⟨⟨hxP.1, ha⟩, hx.2⟩
  have hBinner : B ∩ A = C := by
    ext x
    simp only [B, C, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨_, hxa⟩, hxA⟩
      exact ⟨hxA, hxa⟩
    · rintro ⟨hxA, hxa⟩
      exact ⟨⟨hAD hxA, hxa⟩, hxA⟩
  have hsplitP : (μ P).toReal =
      (μ (P ∩ A)).toReal + (μ (P \ A)).toReal := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := P) (t := A)
      hA_meas (hfinite P hPsub)
    simpa [Measure.real] using h.symm
  have hsplitB : (μ B).toReal =
      (μ C).toReal + (μ (B \ A)).toReal := by
    have h := measureReal_inter_add_sdiff (μ := μ) (s := B) (t := A)
      hA_meas (hfinite B hBsub)
    simpa [Measure.real, hBinner] using h.symm
  have hinnerReal : (μ (P ∩ A)).toReal ≤ (μ Q).toReal :=
    ENNReal.toReal_mono (hfinite Q hQsub) (measure_mono_ae hinner)
  have houterReal : (μ (P \ A)).toReal ≤ (μ (B \ A)).toReal :=
    ENNReal.toReal_mono
      (hfinite (B \ A) (Set.sdiff_subset.trans hBsub)) (measure_mono houter)
  rw [hsplitP, hsplitB]
  linarith only [hinnerReal, houterReal]

/-- Actual buffered prelimit comparisons imply the limit phase comparison once
the separate real energy increments converge. The missed-positive-volume
producer controls the only baseline-phase loss. -/
theorem buffered_phase_comparison_limit_nonneg
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A : Set α) (hA_meas : MeasurableSet A) (hA_finite : μ A ≠ ∞)
    (D : ℕ → Set α) (hD_finite : ∀ n, μ (D n) ≠ ∞)
    (hAD : ∀ n, A ⊆ D n)
    (a : ℕ → α → ℝ) (b w : α → ℝ)
    (ha_meas : ∀ n, AEMeasurable (a n) (μ.restrict A))
    (hb_meas : AEMeasurable b (μ.restrict A))
    (hconv : ∀ᵐ x ∂μ.restrict A,
      Tendsto (fun n => a n x) atTop (𝓝 (b x)))
    (hw_zero : ∀ᵐ x ∂μ.restrict Aᶜ, w x = 0)
    (η : ℕ → α → ℝ) (hη_nonneg : ∀ n x, 0 ≤ η n x)
    (hη_one : ∀ n x, x ∈ A → η n x = 1)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (herr : ∀ n, ∀ᵐ x ∂μ.restrict A,
      |a n x - b x| ≤ ε n / 2)
    (M : ℕ → ℝ) (Mlim : ℝ) (hM_nonneg : ∀ n, 0 ≤ M n)
    (hM : Tendsto M atTop (𝓝 Mlim))
    (E : ℕ → ℝ) (Elim : ℝ) (hE : Tendsto E atTop (𝓝 Elim))
    (hcomparison : ∀ n, 0 ≤ E n + M n *
      ((μ (D n ∩ {x | 0 < a n x + w x - ε n * η n x})).toReal -
        (μ (D n ∩ {x | 0 < a n x})).toReal)) :
    0 ≤ Elim + Mlim *
      ((μ (A ∩ {x | 0 < b x + w x})).toReal -
        (μ (A ∩ {x | 0 < b x})).toReal) := by
  let wA : α → ℝ := A.indicator w
  have hw_zero_global : ∀ᵐ x ∂μ, x ∉ A → w x = 0 :=
    (ae_restrict_iff' hA_meas.compl).1 hw_zero
  have hwA_eq : wA =ᵐ[μ] w := by
    filter_upwards [hw_zero_global] with x hx
    by_cases hxA : x ∈ A
    · simp [wA, hxA]
    · simp [wA, hxA, hx hxA]
  have hphaseComp (n : ℕ) :
      (μ (D n ∩ {x | 0 < a n x + w x - ε n * η n x})).toReal =
        (μ (D n ∩ {x | 0 < a n x + wA x - ε n * η n x})).toReal := by
    have hset : D n ∩ {x | 0 < a n x + w x - ε n * η n x} =ᵐ[μ]
        D n ∩ {x | 0 < a n x + wA x - ε n * η n x} := by
      filter_upwards [hwA_eq] with x hx
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [hx]
    exact congrArg ENNReal.toReal (measure_congr hset)
  have hphaseTarget :
      (μ (A ∩ {x | 0 < b x + w x})).toReal =
        (μ (A ∩ {x | 0 < b x + wA x})).toReal := by
    have hset : A ∩ {x | 0 < b x + w x} =ᵐ[μ]
        A ∩ {x | 0 < b x + wA x} := by
      filter_upwards [hwA_eq] with x hx
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      rw [hx]
    exact congrArg ENNReal.toReal (measure_congr hset)
  have hmiss := positive_phase_missed_volume_tendsto_zero
    μ A hA_meas hA_finite a b ha_meas hb_meas hconv
  let targetIncrement : ℝ :=
    (μ (A ∩ {x | 0 < b x + wA x})).toReal -
      (μ (A ∩ {x | 0 < b x})).toReal
  let missed : ℕ → ℝ := fun n =>
    (μ (A ∩ {x | 0 < b x} ∩ {x | a n x ≤ 0})).toReal
  have hmissed : Tendsto missed atTop (𝓝 0) := by
    simpa only [missed] using hmiss
  have hbaseLoss (n : ℕ) :
      (μ (A ∩ {x | 0 < b x})).toReal -
        (μ (A ∩ {x | 0 < a n x})).toReal ≤ missed n := by
    let T : Set α := A ∩ {x | 0 < b x}
    let C : Set α := A ∩ {x | 0 < a n x}
    let F : Set α := A ∩ {x | 0 < b x} ∩ {x | a n x ≤ 0}
    have hsubset : T ⊆ C ∪ F := by
      intro x hx
      by_cases hxa : 0 < a n x
      · exact Or.inl ⟨hx.1, hxa⟩
      · exact Or.inr ⟨hx, le_of_not_gt hxa⟩
    have hfinite (S : Set α) (hSA : S ⊆ A) : μ S ≠ ∞ :=
      measure_ne_top_of_subset hSA hA_finite
    have hCFsubA : C ∪ F ⊆ A := by
      intro x hx
      rcases hx with hx | hx
      · exact hx.1
      · exact hx.1.1
    have hreal : (μ T).toReal ≤ (μ C).toReal + (μ F).toReal := by
      calc
        (μ T).toReal ≤ (μ (C ∪ F)).toReal :=
          ENNReal.toReal_mono (hfinite (C ∪ F) hCFsubA) (measure_mono hsubset)
        _ ≤ (μ C).toReal + (μ F).toReal := by
          simpa only [Measure.real] using (measureReal_union_le (μ := μ) C F)
    dsimp [T, C, F, missed] at hreal ⊢
    linarith [hreal]
  let phaseUpper : ℕ → ℝ := fun n =>
    (μ (D n ∩ {x | 0 < a n x + w x - ε n * η n x})).toReal -
      (μ (D n ∩ {x | 0 < a n x})).toReal
  have hphaseBound (n : ℕ) : phaseUpper n ≤ targetIncrement + missed n := by
    have hbuffer := positive_phase_negative_plateau_increment_le μ (D n) A
      hA_meas (hAD n) (hD_finite n) (a n) b wA (η n) (ε n) (hε n)
      (hη_nonneg n) (hη_one n) (by
        intro x hx
        simp [wA, hx]) (herr n)
    have hbuffer' : phaseUpper n ≤
        (μ (A ∩ {x | 0 < b x + wA x})).toReal -
          (μ (A ∩ {x | 0 < a n x})).toReal := by
      dsimp only [phaseUpper]
      rw [hphaseComp n]
      exact hbuffer
    dsimp [targetIncrement]
    dsimp [missed] at hbaseLoss
    linarith only [hbuffer', hbaseLoss n]
  have hnonneg (n : ℕ) :
      0 ≤ E n + M n * (targetIncrement + missed n) := by
    have hscaled : M n * phaseUpper n ≤
        M n * (targetIncrement + missed n) :=
      mul_le_mul_of_nonneg_left (hphaseBound n) (hM_nonneg n)
    have hactual : 0 ≤ E n + M n * phaseUpper n := hcomparison n
    linarith only [hactual, hscaled]
  have hlimit : Tendsto
      (fun n => E n + M n * (targetIncrement + missed n)) atTop
      (𝓝 (Elim + Mlim * targetIncrement)) := by
    have htarget : Tendsto (fun n => targetIncrement + missed n) atTop
        (𝓝 targetIncrement) := by
      simpa using tendsto_const_nhds.add hmissed
    simpa only using hE.add (hM.mul htarget)
  have := ge_of_tendsto hlimit (Filter.Eventually.of_forall hnonneg)
  have htargetIncrement :
      (μ (A ∩ {x | 0 < b x + w x})).toReal -
          (μ (A ∩ {x | 0 < b x})).toReal = targetIncrement := by
    dsimp [targetIncrement]
    rw [hphaseTarget]
  rw [htargetIncrement]
  exact this

end MathLeanDirichletHeatKernelBounds.Internal
