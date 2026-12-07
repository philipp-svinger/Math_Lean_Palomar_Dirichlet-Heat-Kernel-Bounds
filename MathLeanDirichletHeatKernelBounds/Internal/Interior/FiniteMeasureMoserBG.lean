/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteMoserIteration
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NormalizedFiniteBG
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SubprobabilityNormalization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-target Moser and Bombieri--Giusti on an actual finite geometric
measure. The positive normalization is produced internally, before the
function, and target moment finiteness is never a premise. -/

public section
open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

/-- An actual one-gain family and logarithmic distribution bound yield a
uniform finite moment. The measure may have any finite mass. -/
theorem finite_measure_moser_bg_exists {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (hμ : μ Set.univ < ∞)
    (theta gamma q eta m A c0 : ℝ)
    (hθ0 : 0 < theta) (hθ1 : theta < 1) (hγ : 1 < gamma) (hq : 0 < q)
    (hη0 : 0 < eta) (hη1 : eta < 1) (hm : 0 < m) (hA : 1 ≤ A) (hc0 : 0 < c0) :
    ∃ M : ℝ, 0 < M ∧
      ∀ f : α → ℝ, Measurable f → (∀ x, 0 < f x) →
      ∀ U : ℝ → Set α,
        (∀ r, theta ≤ r → r < 1 → MeasurableSet (U r)) →
        (∀ r R, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R) →
        (∀ level : ℝ, 0 < level →
          μ {x | level < Real.log (f x)} ≤ ENNReal.ofReal (c0 / level)) →
        (∀ R : ℝ, theta < R → R < 1 →
          ∀ p : ℝ, 0 < p → p < q →
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞) →
        (∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
          ∀ p : ℝ, 0 < p → p < q →
            eLpNorm f (ENNReal.ofReal (p * gamma)) (μ.restrict (U r)) ≤
              ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
                eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) →
        eLpNorm f (ENNReal.ofReal q) (μ.restrict (U theta)) ≤ ENNReal.ofReal M := by
  obtain ⟨c, hc, hc1, hmass, hdom⟩ := exists_subprobability_rescaling μ hμ
  let ν : Measure α := ENNReal.ofReal c • μ
  have hAc : 1 ≤ A / c := by
    apply (le_div_iff₀ hc).2
    simpa only [one_mul] using hc1.trans hA
  obtain ⟨C, mOut, hC, hmOut, hMoser⟩ :=
    finite_moser_iteration_reverse_family_exists (α := α)
      theta gamma q eta m (A / c) hθ0 hθ1 hγ hq hη0 hη1 hm hAc
  obtain ⟨M0, hM0, hBG⟩ := normalized_finite_bg_exists (α := α)
    theta q eta mOut C c0 hθ0 hθ1 hq hη0 hη1 hmOut hC hc0
  refine ⟨c ^ (-(1 / q)) * M0,
    mul_pos (Real.rpow_pos_of_pos hc _) hM0, ?_⟩
  intro f hf hfpos U hUmeas hUnested htail hsource hgain
  have hsourceν : ∀ R : ℝ, theta < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < q →
        eLpNorm f (ENNReal.ofReal p) (ν.restrict (U R)) < ∞ := by
    intro R hθR hR1 p hp hpq
    exact lt_of_le_of_lt
      (eLpNorm_mono_measure f (Measure.restrict_mono le_rfl hdom))
      (hsource R hθR hR1 p hp hpq)
  have hgainν : ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < q →
        eLpNorm f (ENNReal.ofReal (p * gamma)) (ν.restrict (U r)) ≤
          ENNReal.ofReal ((A / c) * (R - r) ^ (-m)) ^ (1 / p) *
            eLpNorm f (ENNReal.ofReal p) (ν.restrict (U R)) := by
    intro r R hθr hrR hR1 p hp hpq
    have hbase : 0 ≤ A * (R - r) ^ (-m) :=
      mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (sub_pos.mpr hrR).le _)
    have h := one_gain_rescaling μ f (U r) (U R) hc hc1 hp hbase
      (ENNReal.ofReal (p * gamma)) (hgain r R hθr hrR hR1 p hp hpq)
    have hcoeff : A * (R - r) ^ (-m) / c = (A / c) * (R - r) ^ (-m) := by ring
    simpa only [ν, hcoeff] using h
  obtain ⟨hreverseν, _hTargetFiniteν⟩ :=
    hMoser ν hmass f hf U hUmeas hUnested hsourceν hgainν
  have htailν : ∀ level : ℝ, 0 < level →
      ν {x | level < Real.log (f x)} ≤ ENNReal.ofReal (c0 / level) := by
    intro level hlevel
    exact (hdom _).trans (htail level hlevel)
  have hsourceBG : ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < min 1 (eta * q) →
        eLpNorm f (ENNReal.ofReal p) (ν.restrict (U R)) < ∞ := by
    intro r R hθr hrR hR1 p hp hpmin
    have hηq : eta * q < q := by simpa using mul_lt_mul_of_pos_right hη1 hq
    exact hsourceν R (hθr.trans_lt hrR) hR1 p hp
      ((hpmin.trans_le (min_le_right _ _)).trans hηq)
  have hscaled : eLpNorm f (ENNReal.ofReal q) (ν.restrict (U theta)) ≤
      ENNReal.ofReal M0 :=
    hBG ν hmass f hf hfpos U hUmeas hUnested htailν hreverseν hsourceBG
  exact eLpNorm_restrict_bound_of_rescaled_bound μ (U theta) f hc hq hscaled

end MathLeanDirichletHeatKernelBounds.Internal.Interior
