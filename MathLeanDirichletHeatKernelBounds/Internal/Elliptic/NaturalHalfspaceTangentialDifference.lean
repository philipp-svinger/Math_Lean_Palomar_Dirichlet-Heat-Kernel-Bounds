/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Signed tangential increments of natural halfspace weak solutions.
Only the correction/test carriers have global Hs membership. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

private theorem nhdt_shift_apply {d : ℕ} (a x : Space d) :
    spatialAffine a 1 zero_lt_one (LinearIsometryEquiv.refl ℝ (Space d)) x = x + a := by
  rw [spatialAffine_apply]
  change a + (1 : ℝ) • x = x + a
  rw [one_smul, add_comm]

/-- Translation preserves the centered local-energy carrier and finite weighted
tail, with the physical center moved before taking the pullback. -/
theorem natural_stationary_shift_carrier
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s)
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hutail : weightedTailNorm s u < ⊤) (a : Space d) :
    Continuous (fun x => u (x + a)) ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L)
        (fun x => u (x + a))) ∧
      weightedTailNorm s (fun x => u (x + a)) < ⊤ := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine a 1 zero_lt_one O
  have hS (x : Space d) : S x = x + a := nhdt_shift_apply a x
  refine ⟨hucont.comp (continuous_id.add continuous_const), ?_, ?_⟩
  · intro L hL
    have hbigPos : 0 < ‖a‖ + L + 1 := by linarith only [norm_nonneg a, hL]
    have hsub : ball a L ⊆ ball (0 : Space d) (‖a‖ + L + 1) := by
      intro y hy
      have hyNorm : ‖y - a‖ < L := by simpa only [mem_ball, dist_eq_norm] using hy
      have htri : ‖y‖ ≤ ‖y - a‖ + ‖a‖ := by
        simpa only [sub_add_cancel] using norm_add_le (y - a) a
      apply mem_ball.mpr
      rw [dist_zero_right]
      linarith only [hyNorm, htri]
    have hbig := huLocal (‖a‖ + L + 1) hbigPos
    have hphysical : MemLocalEnergy s (ball a L) (ball a L) u :=
      ⟨hucont.measurable.aemeasurable.restrict,
        hbig.2.1.mono_measure (Measure.restrict_mono_set volume hsub),
        (fractionalEnergy_mono s u hsub hsub).trans_lt hbig.2.2⟩
    have hpre : S ⁻¹' ball a L = ball (0 : Space d) L := by
      have hh := spatialAffine_preimage_ball a 1 zero_lt_one O (0 : Space d) L
      change S ⁻¹' ball (S (0 : Space d)) (1 * L) = ball (0 : Space d) L at hh
      have hSzero : S (0 : Space d) = a := by
        simpa only [zero_add] using hS 0
      simpa only [hSzero, one_mul] using hh
    have hlocal := MemLocalEnergy.comp_spatialAffine s 1 (ball a L) (ball a L)
      measurableSet_ball measurableSet_ball u hphysical a 1 zero_lt_one O
    change MemLocalEnergy s (S ⁻¹' ball a L) (S ⁻¹' ball a L)
      (fun x => 1 * u (S x)) at hlocal
    rw [hpre] at hlocal
    simpa only [one_mul, hS] using hlocal
  · have ht := weightedTailNorm_spatialAffine_lt_top hd s hs0 u
      hucont.measurable hutail a 1 zero_lt_one O
    change weightedTailNorm s (fun x => u (S x)) < ⊤ at ht
    simpa only [hS] using ht

/-- Translate a centered or off-center weak equation on a bounded set to
any test domain whose translated image is contained in that set. -/
theorem natural_stationary_shift_form_on_subset
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (a : Space d) (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hutail : weightedTailNorm s u < ⊤)
    {D E : Set (Space d)} (hDb : Bornology.IsBounded D) (hDm : MeasurableSet D)
    (hED : E ⊆ (fun x => x + a) ⁻¹' D)
    (heq : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (q : HsZero d s E) :
    energyForm (fun _ : ℝ => K0) 0 (fun x => u (x + a))
      (Hs.toL2 s (q : Hs d s)) = 0 := by
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine a 1 zero_lt_one O
  have hS (x : Space d) : S x = x + a := nhdt_shift_apply a x
  have hsub : E ⊆ S ⁻¹' D := by
    intro x hx
    change S x ∈ D
    rw [hS]
    exact hED hx
  let qBig : HsZero d s (S ⁻¹' D) := HsZero.mono s hsub q
  have hqcoe : (qBig : Hs d s) = (q : Hs d s) := by
    unfold qBig HsZero.mono
    exact Submodule.coe_inclusion _ q
  obtain ⟨p, hp⟩ := exists_hsZero_of_spatialAffine s 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    D a 1 zero_lt_one O qBig
  have hpAE : (fun x => Hs.toL2 s (p : Hs d s) (S x)) =ᵐ[volume]
      (Hs.toL2 s (q : Hs d s) : Space d → ℝ) := by
    simpa only [one_mul, hqcoe] using hp
  have htime : timeAffine 0 1 s zero_lt_one 0 = 0 := by
    simp only [timeAffine_apply, mul_zero, add_zero]
  have hFi : Integrable
      (energyIntegrand (fun _ : ℝ => K0) (timeAffine 0 1 s zero_lt_one 0)
        u (Hs.toL2 s (p : Hs d s))) (volume : Measure (Space d × Space d)) := by
    rw [htime]
    exact natural_local_energy_hsZero_pair_integrable hd hs0 hK hlower hupper
      0 u hucont huLocal hutail D hDb hDm p
  have hkernel : energyFormScaledKernel (fun _ : ℝ => K0) s 0 a 1 zero_lt_one O =
      (fun _ : ℝ => K0) := by
    funext t x y
    change ENNReal.ofReal ((1 : ℝ) ^ ((d : ℝ) + 2 * s)) * K0 (S x) (S y) = K0 x y
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul, hS x, hS y]
    exact htrans x y a
  have hscaled := energyForm_rescale_of_integrable (fun _ : ℝ => K0) s 1 1
    u (Hs.toL2 s (p : Hs d s)) 0 a 1 zero_lt_one O 0 hFi
  rw [hkernel, htime, heq p, mul_zero] at hscaled
  change energyForm (fun _ : ℝ => K0) 0 (fun x => 1 * u (S x))
    (fun x => 1 * Hs.toL2 s (p : Hs d s) (S x)) = 0 at hscaled
  have hzeroPull : energyForm (fun _ : ℝ => K0) 0 (fun x => u (x + a))
      (fun x => Hs.toL2 s (p : Hs d s) (S x)) = 0 := by
    simpa only [one_mul, hS] using hscaled
  have hcongr := energyForm_congr_ae (fun _ : ℝ => K0) 0
    (EventuallyEq.rfl : (fun x => u (x + a)) =ᵐ[volume] (fun x => u (x + a))) hpAE
  exact hcongr.symm.trans hzeroPull

/-- A shift with nonnegative normal component preserves the homogeneous
half-space equation. The translated test is supported in a larger positive cap. -/
theorem natural_halfspace_forward_shift_equation
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (nu a : Space d) (ha : 0 ≤ inner ℝ a nu)
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (heq : ∀ L : ℝ, 0 < L →
      ∀ p : HsZero d s (ball (0 : Space d) L ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ R : ℝ, 0 < R →
      ∀ q : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 (fun x => u (x + a))
          (Hs.toL2 s (q : Hs d s)) = 0 := by
  intro R hR q
  let L : ℝ := R + ‖a‖ + 1
  have hL : 0 < L := by dsimp only [L]; linarith only [hR, norm_nonneg a]
  let D : Set (Space d) := ball 0 L ∩ {x | 0 < inner ℝ x nu}
  have hHopen : IsOpen {x : Space d | 0 < inner ℝ x nu} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hDb : Bornology.IsBounded D := Metric.isBounded_ball.subset inter_subset_left
  have hDm : MeasurableSet D := measurableSet_ball.inter hHopen.measurableSet
  have hsub : ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu} ⊆ (fun x => x + a) ⁻¹' D := by
    intro x hx
    change x + a ∈ ball (0 : Space d) L ∩ {y | 0 < inner ℝ y nu}
    constructor
    · have hxNorm : ‖x‖ < R := by simpa only [mem_ball, dist_zero_right] using hx.1
      have htri : ‖x + a‖ ≤ ‖x‖ + ‖a‖ := norm_add_le x a
      rw [mem_ball, dist_zero_right]
      dsimp only [L]
      linarith only [hxNorm, htri]
    · change 0 < inner ℝ (x + a) nu
      rw [inner_add_left]
      exact add_pos_of_pos_of_nonneg hx.2 ha
  exact natural_stationary_shift_form_on_subset hd hs0 hlower hupper K0 hK htrans a
    u hucont huLocal hutail hDb hDm hsub (heq L hL) q

private theorem nhdt_difference_identity (q U V : ℝ) :
    q * U + (-q) * V = q * (U - V) := by ring

/-- A signed forward increment remains a natural-energy solution of the same
weak equation. Its exterior values are those of the translated difference. -/
theorem natural_halfspace_forward_increment_data
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (nu : Space d)
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (heq : ∀ L : ℝ, 0 < L →
      ∀ p : HsZero d s (ball (0 : Space d) L ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (a : Space d) (ha : 0 ≤ inner ℝ a nu) (q : ℝ) :
    let v : Space d → ℝ := fun x => q * (u (x + a) - u x)
    Continuous v ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) v) ∧
      weightedTailNorm s v < ⊤ ∧
      ∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
          energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  dsimp only
  let us : Space d → ℝ := fun x => u (x + a)
  let v : Space d → ℝ := fun x => q * (u (x + a) - u x)
  obtain ⟨huscont, husLocal, hustail⟩ :=
    natural_stationary_shift_carrier hd hs0 u hucont huLocal hutail a
  have hshiftEq := natural_halfspace_forward_shift_equation hd hs0 hlower hupper K0 hK htrans
    nu a ha u hucont huLocal hutail heq
  have hfun : (fun x => q * us x + (-q) * u x) = v := by
    funext x
    exact nhdt_difference_identity q (u (x + a)) (u x)
  obtain ⟨hcomboCont, hcomboLocal, hcomboTail⟩ :=
    natural_local_energy_linear_combination us u huscont hucont husLocal huLocal
      hustail hutail q (-q)
  have hvcont : Continuous v :=
    Eq.mp (congrArg (fun f : Space d → ℝ => Continuous f) hfun) hcomboCont
  have hvLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) v := by
    intro L hL
    exact Eq.mp (congrArg (fun f : Space d → ℝ =>
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) f) hfun) (hcomboLocal L hL)
  have hvtail : weightedTailNorm s v < ⊤ :=
    Eq.mp (congrArg (fun f : Space d → ℝ => weightedTailNorm s f < ⊤) hfun) hcomboTail
  refine ⟨hvcont, hvLocal, hvtail, ?_⟩
  intro R hR p
  have hHopen : IsOpen {x : Space d | 0 < inner ℝ x nu} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hDb : Bornology.IsBounded
      (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}) :=
    Metric.isBounded_ball.subset inter_subset_left
  have hDm : MeasurableSet
      (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}) :=
    measurableSet_ball.inter hHopen.measurableSet
  let E : (Space d → ℝ) → ℝ := fun f =>
    energyForm (fun _ : ℝ => K0) 0 f (Hs.toL2 s (p : Hs d s))
  have hlinear : E (fun x => q * us x + (-q) * u x) = q * E us + (-q) * E u :=
    natural_energyForm_linear_combination hd hs0 hK hlower hupper 0
      us u huscont hucont husLocal huLocal hustail hutail
      (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}) hDb hDm p q (-q)
  have hshiftzero : E us = 0 := hshiftEq R hR p
  have huvalue : E u = 0 := heq R hR p
  have hzero : q * E us + (-q) * E u = 0 := by
    simp only [hshiftzero, huvalue, mul_zero, add_zero]
  have hvalue := congrArg E hfun
  change E v = 0
  clear_value E
  exact hvalue.symm.trans (hlinear.trans hzero)

/-- Every signed tangential increment of a natural halfspace weak solution
has the same natural carrier and solves the same homogeneous cap equations.
Positive s suffices for this transport; no upper restriction on s is needed. -/
theorem natural_halfspace_tangential_increment_data
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (u : Space d → ℝ) (hucont : Continuous u)
    (huzero : ∀ x, inner ℝ x nu ≤ 0 → u x = 0)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (heq : ∀ L : ℝ, 0 < L →
      ∀ p : HsZero d s (ball (0 : Space d) L ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (a : Space d) (ha : inner ℝ a nu = 0) (q : ℝ) :
    let v : Space d → ℝ := fun x => q * (u (x + a) - u x)
    Continuous v ∧
      (∀ x, inner ℝ x nu ≤ 0 → v x = 0) ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) v) ∧
      weightedTailNorm s v < ⊤ ∧
      ∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
          energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  have _ := hnu
  obtain ⟨hvcont, hvLocal, hvtail, hvEq⟩ :=
    natural_halfspace_forward_increment_data hd hs0 hlower hupper K0 hK htrans nu
      u hucont huLocal hutail heq a ha.ge q
  refine ⟨hvcont, ?_, hvLocal, hvtail, hvEq⟩
  · intro x hx
    have hxa : inner ℝ (x + a) nu ≤ 0 := by
      rw [inner_add_left, ha, add_zero]
      exact hx
    change q * (u (x + a) - u x) = 0
    rw [huzero (x + a) hxa, huzero x hx, sub_self, mul_zero]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
