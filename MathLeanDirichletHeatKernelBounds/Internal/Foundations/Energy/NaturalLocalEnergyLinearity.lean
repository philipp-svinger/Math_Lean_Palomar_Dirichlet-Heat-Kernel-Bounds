/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Linear combinations of natural regional-energy profiles, and actual form
linearity against bounded-domain HsZero tests. Only the test is globally Hs. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Filter
open scoped ENNReal

/-- Continuous regional-energy profiles with finite linear weighted tails are
closed under arbitrary real linear combinations. This algebraic closure does
not require an elliptic kernel or positivity of the order. -/
theorem natural_local_energy_linear_combination
    {d : ℕ} {s : ℝ} (u v : Space d → ℝ)
    (hucont : Continuous u) (hvcont : Continuous v)
    (huLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) u)
    (hvLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) v)
    (hutail : weightedTailNorm s u < ⊤) (hvtail : weightedTailNorm s v < ⊤)
    (a b : ℝ) :
    Continuous (fun x => a * u x + b * v x) ∧
      (∀ R : ℝ, 0 < R →
        MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R)
          (fun x => a * u x + b * v x)) ∧
      weightedTailNorm s (fun x => a * u x + b * v x) < ⊤ := by
  have ha : Continuous (fun x => a * u x) := continuous_const.mul hucont
  have hb : Continuous (fun x => b * v x) := continuous_const.mul hvcont
  refine ⟨ha.add hb, ?_, ?_⟩
  · intro R hR
    have huR := huLocal R hR
    have hvR := hvLocal R hR
    refine ⟨(ha.add hb).measurable.aemeasurable.restrict,
      (huR.2.1.const_smul a).add (hvR.2.1.const_smul b), ?_⟩
    have hsum := fractionalEnergy_add_le s (ball (0 : Space d) R)
      (ball (0 : Space d) R) (v := fun x => a * u x) (w := fun x => b * v x)
      ha.measurable
    rw [fractionalEnergy_smul, fractionalEnergy_smul] at hsum
    apply hsum.trans_lt
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (by norm_num)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top huR.2.2),
        ENNReal.mul_lt_top (by norm_num)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvR.2.2)⟩
  · have hsum := weightedTailNorm_add_le s
      (v := fun x => a * u x) (w := fun x => b * v x) ha.measurable
    rw [weightedTailNorm_smul, weightedTailNorm_smul] at hsum
    exact hsum.trans_lt (ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hutail,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvtail⟩)

/-- A natural-carrier profile pairs absolutely integrably with every actual
HsZero representative on a bounded measurable domain. Pointwise compact
support of the representative is not required. -/
theorem natural_local_energy_hsZero_pair_integrable
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) u)
    (hutail : weightedTailNorm s u < ⊤)
    (D : Set (Space d)) (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (p : HsZero d s D) :
    Integrable (energyIntegrand K t u (Hs.toL2 s (p : Hs d s)))
      (volume : Measure (Space d × Space d)) := by
  obtain ⟨R, hR, hDR⟩ := hDb.subset_ball_lt (0 : ℝ) (0 : Space d)
  let U : Set (Space d) := ball 0 (R + 1)
  have hR1 : 0 < R + 1 := by linarith only [hR]
  have hDU : D ⊆ U := hDR.trans (ball_subset_ball (by linarith))
  have hclosure : closure D ⊆ U := by
    intro x hx
    have hclosed := closure_ball_subset_closedBall (closure_mono hDR hx)
    have hdist := mem_closedBall.mp hclosed
    exact mem_ball.mpr (lt_of_le_of_lt hdist (by linarith))
  have hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxnorm : ‖x‖ < R := by
      simpa only [mem_ball, dist_zero_right] using hDR hx
    have hynorm : R + 1 ≤ ‖y‖ := by
      apply le_of_not_gt
      intro h
      exact hy (mem_ball.mpr (by simpa only [dist_zero_right] using h))
    have ht := norm_add_le (y - x) x
    have htri : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      simpa only [sub_add_cancel, norm_sub_rev] using ht
    linarith only [hxnorm, hynorm, htri]
  have huBig := huLocal (R + 1) hR1
  have hu : MemLocalEnergy s D U u :=
    ⟨huBig.1, huBig.2.1.mono_measure (Measure.restrict_mono_set volume hDU),
      (fractionalEnergy_mono s u hDU (Subset.rfl)).trans_lt huBig.2.2⟩
  exact localEnergy_testPair_integrable hd hs0 hK hlower hupper t D U
    hDb hDm measurableSet_ball hclosure 1 zero_lt_one hsep
    u (Hs.toL2 s (p : Hs d s)) hu hucont.measurable.aemeasurable.restrict hutail
    (Hs.memHs_rep s (p : Hs d s)) (HsZero.exterior_ae_zero s D p)

private theorem naturalLinearity_form_eq_product
    {d : ℕ} (K : Kernel d) (t : ℝ) (u w : Space d → ℝ)
    (hint : Integrable (energyIntegrand K t u w)
      (volume : Measure (Space d × Space d))) :
    energyForm K t u w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t u w z := by
  unfold energyForm
  rw [integral_space_pair_eq_iterated _ hint]
  rfl

/-- Actual form linearity for natural regional-energy profiles against every
bounded-domain HsZero test. The original profiles need not be globally L2 or
Hs. The kernel may depend on time; the identity holds at every fixed time. -/
theorem natural_energyForm_linear_combination
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (u v : Space d → ℝ) (hucont : Continuous u) (hvcont : Continuous v)
    (huLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) u)
    (hvLocal : ∀ R : ℝ, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) v)
    (hutail : weightedTailNorm s u < ⊤) (hvtail : weightedTailNorm s v < ⊤)
    (D : Set (Space d)) (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (p : HsZero d s D) (a b : ℝ) :
    energyForm K t (fun x => a * u x + b * v x) (Hs.toL2 s (p : Hs d s)) =
      a * energyForm K t u (Hs.toL2 s (p : Hs d s)) +
        b * energyForm K t v (Hs.toL2 s (p : Hs d s)) := by
  obtain ⟨hwcont, hwLocal, hwtail⟩ := natural_local_energy_linear_combination
    u v hucont hvcont huLocal hvLocal hutail hvtail a b
  let w : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have huPair := natural_local_energy_hsZero_pair_integrable hd hs0 hK hlower hupper
    t u hucont huLocal hutail D hDb hDm p
  have hvPair := natural_local_energy_hsZero_pair_integrable hd hs0 hK hlower hupper
    t v hvcont hvLocal hvtail D hDb hDm p
  have hwPair := natural_local_energy_hsZero_pair_integrable hd hs0 hK hlower hupper
    t (fun x => a * u x + b * v x) hwcont hwLocal hwtail D hDb hDm p
  have hpoint : energyIntegrand K t (fun x => a * u x + b * v x) w =
      (fun z => a * energyIntegrand K t u w z + b * energyIntegrand K t v w z) := by
    funext z
    dsimp only [energyIntegrand]
    ring
  change energyForm K t (fun x => a * u x + b * v x) w =
    a * energyForm K t u w + b * energyForm K t v w
  rw [naturalLinearity_form_eq_product K t _ w hwPair,
    naturalLinearity_form_eq_product K t u w huPair,
    naturalLinearity_form_eq_product K t v w hvPair]
  rw [hpoint, integral_add (huPair.const_mul a) (hvPair.const_mul b),
    integral_const_mul, integral_const_mul]
  ring

end MathLeanDirichletHeatKernelBounds.Internal
