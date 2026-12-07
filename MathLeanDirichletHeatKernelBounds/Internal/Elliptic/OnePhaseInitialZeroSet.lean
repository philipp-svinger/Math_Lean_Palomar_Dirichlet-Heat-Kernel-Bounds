/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialCompetitor
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialMinimizer
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The first-step zero-set consequence of the literal one-phase minimization
problem on `(-1, 0)`. The threshold is fixed by the clipped ramp before a
kernel or time is chosen. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

private theorem one_phase_initial_minimizer_zero_set_positive_of_minimum
    {s : ℝ} {K : Kernel 1} {D : Set (Space 1)} {t M C : ℝ}
    (hD : D = {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0})
    (ha : 0 < (volume
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 ≤ -1 / 2}).toReal)
    (hCa : C / (volume
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 ≤ -1 / 2}).toReal < M)
    (g w u : Variational.InteractionLift 1 s D)
    (hgLeft : ∀ x, x 0 ≤ -1 → g x = 0)
    (hgRight : ∀ x, 0 ≤ x 0 → g x = 1)
    (hwLeft : ∀ x, x 0 ≤ -1 → w x = 0)
    (hwRight : ∀ x, 0 ≤ x 0 → w x = 1)
    (hwPos : ∀ x, 0 < w x ↔ (-1 / 2 : ℝ) < x 0)
    (huExterior : ∀ᵐ x ∂volume.restrict Dᶜ, u x = g x)
    (huNonneg : ∀ᵐ x ∂volume, 0 ≤ u x)
    (hBudget : (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      energyIntegrand K t w w z) ≤ C)
    (hMinimum : ∀ v : Variational.InteractionLift 1 s D,
      (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal) :
    0 < volume (D ∩ {x | u x = 0}) := by
  classical
  let P : Set (Space 1) := {x | (-1 / 2 : ℝ) < x 0 ∧ x 0 < 0}
  let Z : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 ≤ -1 / 2}
  have hDmeas : MeasurableSet D := by
    rw [hD]
    exact onePhase_initialInterval_geometry.1.measurableSet
  have hDfinite : volume D < ∞ := by
    rw [hD]
    exact onePhase_initialInterval_geometry.2.1.measure_lt_top
  have hZmeas : MeasurableSet Z := by
    change MeasurableSet
      ((fun x : Space 1 => x 0) ⁻¹' Ioc (-1 : ℝ) (-1 / 2))
    exact measurableSet_Ioc.preimage
      ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).continuous.measurable)
  have hPsub : P ⊆ D := by
    intro x hx
    rw [hD]
    change (-1 : ℝ) < x 0 ∧ x 0 < 0
    dsimp [P] at hx
    exact ⟨by linarith, hx.2⟩
  have hZsub : Z ⊆ D := by
    intro x hx
    rw [hD]
    change (-1 : ℝ) < x 0 ∧ x 0 < 0
    dsimp [Z] at hx
    exact ⟨hx.1, by linarith⟩
  have hPfinite : volume P < ∞ :=
    (measure_mono hPsub).trans_lt hDfinite
  have hZfinite : volume Z < ∞ :=
    (measure_mono hZsub).trans_lt hDfinite
  let a : ℝ := (volume Z).toReal
  change 0 < a at ha
  change C / a < M at hCa
  have hDunion : D = P ∪ Z := by
    rw [hD]
    ext x
    simp only [mem_ofPred_eq, mem_union, P, Z]
    constructor
    · rintro ⟨hxleft, hxright⟩
      by_cases hcut : x 0 ≤ -1 / 2
      · exact Or.inr ⟨hxleft, hcut⟩
      · exact Or.inl ⟨lt_of_not_ge hcut, hxright⟩
    · rintro (⟨hxhalf, hxright⟩ | ⟨hxleft, hxcut⟩)
      · exact ⟨by linarith, hxright⟩
      · exact ⟨hxleft, by linarith⟩
  have hdisjoint : Disjoint P Z := by
    refine Set.disjoint_left.mpr ?_
    intro x hxP hxZ
    dsimp [P, Z] at hxP hxZ
    linarith
  have hpartition : (volume D).toReal =
      (volume P).toReal + (volume Z).toReal := by
    rw [hDunion, measure_union hdisjoint hZmeas,
      ENNReal.toReal_add hPfinite.ne hZfinite.ne]
  have hphasew : D ∩ {x | 0 < w x} = P := by
    ext x
    change (x ∈ D ∧ 0 < w x) ↔
      (-1 / 2 : ℝ) < x 0 ∧ x 0 < 0
    have hxD : x ∈ D ↔ (-1 : ℝ) < x 0 ∧ x 0 < 0 := by
      rw [hD]
      rfl
    rw [hxD, hwPos x]
    constructor
    · rintro ⟨⟨_, hxright⟩, hxhalf⟩
      exact ⟨hxhalf, hxright⟩
    · rintro ⟨hxhalf, hxright⟩
      exact ⟨⟨by linarith, hxright⟩, hxhalf⟩
  have hExtUw : (u : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
      (w : Space 1 → ℝ) := by
    filter_upwards [huExterior, ae_restrict_mem hDmeas.compl]
      with x hxu hxcomp
    change u x = g x at hxu
    have hxnot : ¬ ((-1 : ℝ) < x 0 ∧ x 0 < 0) := by
      simpa only [mem_compl_iff, hD, mem_ofPred_eq] using hxcomp
    rcases not_and_or.mp hxnot with hleft | hright
    · have hxle : x 0 ≤ -1 := le_of_not_gt hleft
      calc
        u x = g x := hxu
        _ = 0 := hgLeft x hxle
        _ = w x := (hwLeft x hxle).symm
    · have hxge : 0 ≤ x 0 := le_of_not_gt hright
      calc
        u x = g x := hxu
        _ = 1 := hgRight x hxge
        _ = w x := (hwRight x hxge).symm
  by_contra hpositive
  have hzero : volume (D ∩ {x | u x = 0}) = 0 :=
    le_antisymm (le_of_not_gt hpositive) bot_le
  have hnozero : ∀ᵐ x ∂volume, x ∈ D → u x ≠ 0 := by
    rw [ae_iff]
    have hsets : {x : Space 1 | ¬ (x ∈ D → u x ≠ 0)} =
        D ∩ {x | u x = 0} := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, not_imp, not_not]
    rw [hsets, hzero]
  have hphaseEq : (D ∩ {x | 0 < u x}) =ᵐ[volume] D := by
    filter_upwards [huNonneg, hnozero] with x hnonneg hnz
    have hxphase : (x ∈ D ∧ 0 < u x) ↔ x ∈ D := by
      constructor
      · exact fun hx => hx.1
      · intro hxD
        exact ⟨hxD, lt_of_le_of_ne hnonneg (hnz hxD).symm⟩
    exact hxphase
  have hphaseu : volume (D ∩ {x | 0 < u x}) = volume D :=
    measure_congr hphaseEq
  let Ju : ℝ := ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z
  let Jw : ℝ := ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t w w z
  have hJu : 0 ≤ Ju := by
    dsimp [Ju]
    apply integral_nonneg
    intro z
    exact mul_nonneg (mul_self_nonneg _) ENNReal.toReal_nonneg
  have hJw : Jw ≤ C := hBudget
  have hcompare := hMinimum w hExtUw.symm
  rw [hphaseu, hphasew] at hcompare
  have hcompare' : Ju + M * (volume D).toReal ≤
      Jw + M * (volume P).toReal := by
    simpa only [Ju, Jw] using hcompare
  have hcompareSplit : Ju +
      (M * (volume P).toReal + M * (volume Z).toReal) ≤
        Jw + M * (volume P).toReal := by
    calc
      _ = Ju + M * ((volume P).toReal + (volume Z).toReal) := by ring
      _ = Ju + M * (volume D).toReal := by rw [← hpartition]
      _ ≤ Jw + M * (volume P).toReal := hcompare'
  have hcompareCancel :
      (Ju + M * (volume Z).toReal) + M * (volume P).toReal ≤
        Jw + M * (volume P).toReal := by
    calc
      _ = Ju + (M * (volume P).toReal + M * (volume Z).toReal) := by ring
      _ ≤ Jw + M * (volume P).toReal := hcompareSplit
  have hbase : Ju + M * (volume Z).toReal ≤ Jw :=
    (add_le_add_iff_right (M * (volume P).toReal)).mp hcompareCancel
  have hMa : M * a ≤ C := by
    dsimp [a]
    exact (le_add_of_nonneg_left hJu).trans (hbase.trans hJw)
  have hCaLt : C < M * a := by
    have hmul := mul_lt_mul_of_pos_right hCa ha
    calc
      C = (C / a) * a := (div_mul_cancel₀ C (ne_of_gt ha)).symm
      _ < M * a := hmul
  exact (not_lt_of_ge hMa) hCaLt

/-- There is a uniform large-penalty threshold for which every actual
one-phase minimizer with the initial exterior profile has a zero set of
positive measure inside `(-1, 0)`. The threshold is chosen before the kernel
and time. -/
theorem exists_one_phase_initial_interval_minimizer_zero_set
    {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ M₀ : ℝ, 1 < M₀ ∧
      ∀ (K : Kernel 1), IsEllipticKernel s lower upper K →
        ∀ t M : ℝ, M₀ < M →
          let D : Set (Space 1) :=
            {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
          ∃ g u : Variational.InteractionLift 1 s D,
            (∀ x, g x = clip 0 1 (x 0 + 1)) ∧
            (∀ᵐ x ∂volume.restrict Dᶜ, u x = g x) ∧
            (∀ᵐ x ∂volume, 0 ≤ u x) ∧
            (∀ v : Variational.InteractionLift 1 s D,
              (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
                  (u : Space 1 → ℝ) →
              (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
                  M * (volume (D ∩ {x | 0 < u x})).toReal ≤
                (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
                  M * (volume (D ∩ {x | 0 < v x})).toReal) ∧
            0 < volume (D ∩ {x | u x = 0}) := by
  classical
  dsimp only
  obtain ⟨w, C, _, _, hwLeft, hwRight, hwPos, _, _, hBudget⟩ :=
    exists_one_phase_initial_competitor hs0 hs1 hlower hupper
  let D : Set (Space 1) :=
    {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let Z : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 ≤ -1 / 2}
  have hDfinite : volume D < ∞ :=
    onePhase_initialInterval_geometry.2.1.measure_lt_top
  have hZsub : Z ⊆ D := by
    intro x hx
    dsimp [Z, D] at hx ⊢
    exact ⟨hx.1, by linarith⟩
  have hZfinite : volume Z < ∞ :=
    (measure_mono hZsub).trans_lt hDfinite
  let U : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < -1 / 2}
  let e : Space 1 ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  have he (x : Space 1) : e x = x 0 := rfl
  have hUpre : U = e ⁻¹' Ioo (-1 : ℝ) (-1 / 2) := by
    ext x
    simp only [U, mem_ofPred_eq, mem_preimage, mem_Ioo, he]
  have hUopen : IsOpen U := by
    rw [hUpre]
    exact isOpen_Ioo.preimage e.continuous
  have hUnonempty : U.Nonempty := by
    refine ⟨e.symm (-3 / 4), ?_⟩
    rw [hUpre]
    change (-1 : ℝ) < e (e.symm (-3 / 4)) ∧
      e (e.symm (-3 / 4)) < -1 / 2
    rw [e.apply_symm_apply]
    norm_num
  have hUZ : U ⊆ Z := by
    intro x hx
    dsimp [U, Z] at hx ⊢
    exact ⟨hx.1, hx.2.le⟩
  have hZpos : 0 < volume Z :=
    (hUopen.measure_pos (μ := volume) hUnonempty).trans_le
      (measure_mono hUZ)
  let a : ℝ := (volume Z).toReal
  have ha : 0 < a := by
    dsimp [a]
    exact ENNReal.toReal_pos hZpos.ne' hZfinite.ne
  refine ⟨max 2 (C / a), ?_, ?_⟩
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  · intro K hK t M hM
    have hMnonneg : 0 ≤ M := by
      have hM0pos : 0 < max 2 (C / a) :=
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)
      exact hM0pos.le.trans hM.le
    obtain ⟨g, u, hgFormula, _, hgLeft, hgRight, huExterior,
      huNonneg, _, _, hMinimum⟩ :=
      exists_one_phase_initial_interval_minimizer
        hs0 hs1 hK hlower hupper t M hMnonneg
    have hCaM : C / a < M := (le_max_right _ _).trans_lt hM
    have hzero : 0 < volume (D ∩ {x | u x = 0}) :=
      one_phase_initial_minimizer_zero_set_positive_of_minimum
        (D := D) (t := t) (M := M) (C := C)
        rfl ha hCaM g w u hgLeft hgRight hwLeft hwRight hwPos
        huExterior huNonneg (hBudget K hK t) hMinimum
    exact ⟨g, u, hgFormula, huExterior, huNonneg, hMinimum, hzero⟩

end MathLeanDirichletHeatKernelBounds.Internal
