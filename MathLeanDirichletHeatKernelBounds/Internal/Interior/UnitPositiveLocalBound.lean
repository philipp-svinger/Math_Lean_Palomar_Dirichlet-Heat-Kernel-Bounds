/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPositiveCoupledRecurrences
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitInitialIterationData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.CoupledIteration
import MathLeanDirichletHeatKernelBounds.Internal.Interior.VanishingLevelMass
import MathLeanDirichletHeatKernelBounds.Internal.Interior.IterationGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Positive unit local boundedness for the original public weak solution.
The actual coupled recurrences, uniform initial height and vanishing level
mass are composed without additional response or measurability premises.
Signed bounds, physical-radius scaling and finite-Lp tail bounds are separate. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal

/-- A public weak solution with local zero exterior data is bounded above on
the half unit cylinder by its actual whole-unit-cylinder L² norm and a height
controlling the original mixed source and ordinary tail. The constant is
chosen before the domain, kernel, solution, source and height. -/
theorem publicWeak_unit_positive_local_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (q r qprime rprime : ℝ≥0∞)
    [ENNReal.HolderConjugate q qprime] [ENNReal.HolderConjugate r rprime]
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ K : Kernel d,
      IsEllipticKernel s lambda Lambda K → ∀ u f : SpaceTime d → ℝ,
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ H : ℝ, 0 ≤ H →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) f ≤ ENNReal.ofReal H →
      (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal H) →
      u ≤ᵐ[volume.restrict
        (Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2))]
        fun _ => C *
          ((eLpNorm u 2 (volume.restrict
            (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))).toReal + H) := by
  let κ : ℝ := (2 * s - 2 * s * invExponent q - (d : ℝ) * invExponent r) / (d : ℝ)
  let Q : ℝ≥0∞ := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent q))
  let P : ℝ≥0∞ := ENNReal.ofReal (2 * (1 + κ) / (1 - invExponent r))
  let δ : ℝ := 2 * s / ((d : ℝ) + 2 * s)
  let bIteration : ℝ := 2 ^ ((d : ℝ) + 4)
  have factory := strict_mixed_iteration_holder_exponents (d : ℝ) s hs0 hds
    q r qprime rprime hgap
  rcases factory with ⟨hκ, _hqprime, _hrprime, hQ, hQfin, hP, hPfin,
    _hU, _hUfin, _hV, _hVfin, _hPmax, _hcritical, _hQT, _hPT⟩
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ : 0 < δ := div_pos (by positivity) (by positivity)
  have hbIteration : 1 < bIteration :=
    Real.one_lt_rpow (by norm_num) (by positivity : 0 < (d : ℝ) + 4)
  have recurrence := publicWeak_unit_positiveLevel_coupled_recurrences hd hs0 hs1 hds
    q r qprime rprime hq hr hgap lambda Lambda hlambda hLambda
  refine recurrence.elim ?_
  intro M hM
  have numerical := coupled_small_data_recurrence M bIteration δ κ
    (zero_lt_one.trans_le hM.1) hbIteration hδ hκ
  refine numerical.elim ?_
  intro epsilon hepsilon
  let epsilon0 : ℝ := min 1 (epsilon / 2)
  have hepsilon0 : 0 < epsilon0 := lt_min zero_lt_one (div_pos hepsilon.1 zero_lt_two)
  have hepsilonOne : epsilon0 ≤ 1 := min_le_left _ _
  have hepsilonHalf : epsilon0 ≤ epsilon / 2 := min_le_right _ _
  let m : ℝ≥0∞ := max Q P
  have hm : m < ∞ := max_lt_iff.mpr ⟨hQfin, hPfin⟩
  have hQ1 : 1 ≤ Q := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hQ.le
  have hP1 : 1 ≤ P := (by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hP.le
  have initial := exists_unit_initial_iteration_data (d := d) s hs0 Q P m hQ1 hP1 hm
    (le_max_left _ _) (le_max_right _ _) epsilon0 hepsilon0
  refine initial.elim ?_
  intro M0 hM0
  let C : ℝ := 2 * M0
  have hC : 1 ≤ C := by
    dsimp [C]
    linarith only [hM0.1]
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK u f hu hzero H hH hfheight htailheight
  let I1 : Set ℝ := Ioo (-1) 0
  let D1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let Qhalf : Set (SpaceTime d) :=
    Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  have hzeroFull : u =ᵐ[volume.restrict (I1 ×ˢ (D1 \ (Ω ∩ D1)))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Set.prod_mono Subset.rfl ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have regional := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    (Ω ∩ D1) D1 u f hu Metric.isOpen_ball.measurableSet hzeroFull
  have huL2 : MemLp u 2 (volume.restrict (I1 ×ˢ D1)) := regional.1
  let A : ℝ := (eLpNorm u 2 (volume.restrict (I1 ×ˢ D1))).toReal
  have hA : 0 ≤ A := ENNReal.toReal_nonneg
  have hsum : 0 ≤ A + H := add_nonneg hA hH
  have hhalfPow : (1 / 2 : ℝ) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hhalfTime : Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ⊆ I1 := by
    intro t ht
    exact ⟨(neg_le_neg hhalfPow).trans_lt ht.1, ht.2⟩
  have hhalfUnit : Qhalf ⊆ I1 ×ˢ D1 := Set.prod_mono hhalfTime
    (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1))
  change u ≤ᵐ[volume.restrict Qhalf] fun _ => C * (A + H)
  by_cases hsumZero : A + H = 0
  · have hAZero : A = 0 := by linarith only [hsumZero, hA, hH]
    have hzeroUnit := ae_eq_zero_of_unit_L2_norm_toReal_eq_zero u huL2 hAZero
    have hzeroHalf : u =ᵐ[volume.restrict Qhalf] 0 :=
      ae_restrict_of_ae_restrict_of_subset hhalfUnit hzeroUnit
    filter_upwards [hzeroHalf] with z hz
    rw [hsumZero, mul_zero]
    exact hz.le
  · have hsumPos : 0 < A + H := lt_of_le_of_ne hsum (Ne.symm hsumZero)
    let N : ℝ := M0 * (A + H)
    have initialData := hM0.2 u huL2 H hH hsumPos
    have hN : 0 < N := initialData.1
    have hHN : H ≤ N := initialData.2.1
    let rho : ℕ → ℝ := fun n => (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (n + 2)
    let level : ℕ → ℝ := fun n => N + N * (1 - (1 / 2 : ℝ) ^ n)
    let I : ℕ → Set ℝ := fun n => Ioo (-(rho n) ^ (2 * s)) 0
    let B : ℕ → Set (Space d) := fun n => Metric.ball (0 : Space d) (rho n)
    let mass : ℕ → ℝ≥0∞ := fun n => ∫⁻ z in I n ×ˢ B n,
      ENNReal.ofReal (levelPositivePart (level n) (u z) ^ 2)
    let indicatorNorm : ℕ → ℝ≥0∞ := fun n => mixedLpNorm Q P (I n) (B n)
      (fun z => if level n < u z then (1 : ℝ) else 0)
    let Y : ℕ → ℝ := fun n => ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ * mass n).toReal
    let Z : ℕ → ℝ := fun n => (indicatorNorm n ^ (2 : ℕ)).toReal
    have hrho0 : rho 0 = 3 / 4 := by norm_num [rho]
    have hlevel0 : level 0 = N := by
      simp only [level, pow_zero, sub_self, mul_zero, add_zero]
    have hI0 : I 0 = Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 :=
      congrArg (fun radius : ℝ => Ioo (-(radius ^ (2 * s))) 0) hrho0
    have hB0 : B 0 = Metric.ball (0 : Space d) (3 / 4) :=
      congrArg (fun radius : ℝ => Metric.ball (0 : Space d) radius) hrho0
    have hYinit : Y 0 ≤ epsilon0 := by
      change ((ENNReal.ofReal N ^ (2 : ℕ))⁻¹ *
        (∫⁻ z in I 0 ×ˢ B 0,
          ENNReal.ofReal (levelPositivePart (level 0) (u z) ^ 2))).toReal ≤ epsilon0
      rw [hI0, hB0, hlevel0]
      exact initialData.2.2.2.1
    have hZinit : Z 0 ≤ epsilon0 := by
      change (mixedLpNorm Q P (I 0) (B 0)
        (fun z => if level 0 < u z then (1 : ℝ) else 0) ^ (2 : ℕ)).toReal ≤ epsilon0
      rw [hI0, hB0, hlevel0]
      exact initialData.2.2.2.2.2
    have hYnonneg (n : ℕ) : 0 ≤ Y n := ENNReal.toReal_nonneg
    have hZnonneg (n : ℕ) : 0 ≤ Z n := ENNReal.toReal_nonneg
    have hZpower : Z 0 ^ (1 + κ) ≤ Z 0 :=
      Real.rpow_le_self_of_le_one (hZnonneg 0) (hZinit.trans hepsilonOne)
        (by linarith only [hκ])
    have hinitCombined : Y 0 + Z 0 ^ (1 + κ) ≤ epsilon := by
      have hz := hZpower.trans hZinit
      linarith only [hYinit, hz, hepsilonHalf]
    have hfN : mixedLpNorm q r I1 (Ω ∩ D1) f ≤ ENNReal.ofReal N :=
      hfheight.trans (ENNReal.ofReal_le_ofReal hHN)
    have htailN : ∀ᵐ t ∂volume.restrict I1,
        tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal N := by
      filter_upwards [htailheight] with t ht
      exact ht.trans (ENNReal.ofReal_le_ofReal hHN)
    have actual := hM.2 Ω hΩ K hK u f hu hzero N hN hfN htailN
    have hfinite (n : ℕ) : mass n < ∞ := (actual.1 n).1
    have hlimits := hepsilon.2 Y Z hYnonneg hZnonneg hinitCombined actual.2.1 actual.2.2
    have hmassEq (n : ℕ) : (mass n).toReal = N ^ 2 * Y n := by
      dsimp [Y]
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hN.le]
      field_simp [hN.ne']
    have hmassLimit : Tendsto (fun n => (mass n).toReal) atTop (nhds 0) := by
      have hfunctions : (fun n => (mass n).toReal) = (fun n => N ^ 2 * Y n) :=
        funext hmassEq
      rw [hfunctions]
      have hconst : Tendsto (fun _ : ℕ => N ^ 2) atTop (nhds (N ^ 2)) := tendsto_const_nhds
      simpa only [mul_zero] using hconst.mul hlimits.1
    have geometry := unit_iteration_geometry N hN
    have hfixedSubset : ∀ n, Qhalf ⊆ I n ×ˢ B n := by
      intro n
      have hg := geometry.1 n
      have hradius : (1 / 2 : ℝ) ≤ rho n :=
        hg.1.le.trans (hg.2.1.le.trans hg.2.2.1.le)
      have htime : Ioo (-((1 / 2 : ℝ) ^ (2 * s))) 0 ⊆ I n :=
        Set.Ioo_subset_Ioo
          (neg_le_neg (Real.rpow_le_rpow (by norm_num) hradius (by positivity))) le_rfl
      exact Set.prod_mono htime (Metric.ball_subset_ball hradius)
    have hlevels : ∀ n, level n ≤ 2 * N := by
      intro n
      have hg := geometry.1 n
      exact hg.2.2.2.2.2.2.2.2.1.le.trans hg.2.2.2.2.2.2.2.2.2.1.le
    have huHalf : AEStronglyMeasurable u (volume.restrict Qhalf) :=
      huL2.aestronglyMeasurable.mono_measure (Measure.restrict_mono hhalfUnit le_rfl)
    have hbounded := ae_le_of_level_mass_tendsto_zero volume Qhalf
      (fun n => I n ×ˢ B n) hfixedSubset u huHalf level (2 * N) hlevels hfinite hmassLimit
    filter_upwards [hbounded] with z hz
    calc
      u z ≤ 2 * N := hz
      _ = C * (A + H) := by dsimp [C, N]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Interior
