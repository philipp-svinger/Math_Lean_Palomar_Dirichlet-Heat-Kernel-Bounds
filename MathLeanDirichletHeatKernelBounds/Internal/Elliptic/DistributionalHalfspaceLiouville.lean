/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.MollifiedHalfspaceDistribution
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.DistributionalLevelEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceWeakDistributionalEquivalence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError

/-! The distributional half-space Liouville theorem of Ros–Oton and Weidner.
The local energy on balls meeting the plane is obtained from the equation. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- The original distributional hypotheses yield regional Sobolev energy across
the plane. The mollified equations apply to tests with positive boundary clearance. -/
theorem distributional_halfspace_memLocalEnergy {d : ℕ} (hd : 0 < d)
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hβ : 0 ≤ β) (hβ₂ : β < 2 * s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (hzero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (heq : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ {x | 0 < inner ℝ x ν} →
      (∫ x, u x * (∫ h : Space d,
        (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (hgrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) :
    ∀ (x₀ : Space d) (R : ℝ), 0 < R → MemLocalEnergy s (ball x₀ R) (ball x₀ R) u := by
  have hG (x : Space d) : |u x| ≤ (2 * A) * (1 + ‖x‖) ^ β := by
    have h₁ : (1 : ℝ) ≤ (1 + ‖x‖) ^ β :=
      Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hβ
    have h₂ : ‖x‖ ^ β ≤ (1 + ‖x‖) ^ β :=
      Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) hβ
    apply (hgrowth x).trans
    calc
      _ ≤ A * ((1 + ‖x‖) ^ β + (1 + ‖x‖) ^ β) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hA
      _ = _ := by ring
  obtain ⟨hsmooth, hconv, _, T, _, htail⟩ := hsMollifySeq_regularization_bounds hd hu hβ hβ₂ hG
  apply memLocalEnergy_of_smooth_halfspace_regularizations hd hs hs₁ hlower hupper
    K₀ hK htrans ν (hsMollifySeq u) u hsMollifyRadius tendsto_hsMollifyRadius
    hsmooth hu hconv hzero T (Eventually.of_forall htail)
  apply Eventually.of_forall
  intro n φ hφ hφc hφs
  exact hsMollify_distributional_halfspace_equation hd hs hs₁ hlower hupper hβ hβ₂ K₀ hK
    ν hν u hu (2 * A) (by positivity) hG heq (hsMollifyRadius_pos n)
    (hsMollifyRadius_le_one n) φ hφ hφc hφs

/-- For each kernel and normal, one normalized normal barrier classifies every
continuous distributional solution with growth exponent in (0,2s). The value
at the unit normal gives the coefficient, including in the subcritical case. -/
theorem distributional_halfspace_liouville {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ) (_hd : 0 < d) (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ ν : Space d, ‖ν‖ = 1 → ∃ b : Space 1 → ℝ,
      let B := fun x : Space d => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
      Continuous B ∧ (∀ x, 0 ≤ B x) ∧ B ν = 1 ∧ (∀ x, inner ℝ x ν ≤ 0 → B x = 0) ∧
      (∀ x y, inner ℝ x ν ≤ inner ℝ y ν → B x ≤ B y) ∧
      (∀ x, 0 < inner ℝ x ν → c * (inner ℝ x ν) ^ s ≤ B x ∧ B x ≤ C * (inner ℝ x ν) ^ s) ∧
      (∀ x y, |B x - B y| ≤ C * (dist x y) ^ s) ∧
      weightedTailNorm s B < ⊤ ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B) ∧
      (∀ R : ℝ, 0 < R → ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν}),
        energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0) ∧
      ∀ (β : ℝ), 0 < β → β < 2 * s →
      ∀ (u : Space d → ℝ), Continuous u → weightedTailNorm s u < ⊤ →
      (∀ x, inner ℝ x ν ≤ 0 → u x = 0) →
      (∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ {x | 0 < inner ℝ x ν} →
        (∫ x, u x * (∫ h : Space d,
          (2 * φ x - φ (x + h) - φ (x - h)) * (K₀ 0 h).toReal)) = 0) →
      ∀ A : ℝ, 0 ≤ A → (∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) →
        u = (u ν) • B ∧ (β < s → u = 0) := by
  obtain ⟨c, C, hc, hC, hbar⟩ := exists_normalized_unique_natural_normal_barrier_uniform_dimension
    hs hs₁ hlower hupper
  refine ⟨c, C, hc, hC, ?_⟩
  intro d hd K₀ hK htrans ν hν
  obtain ⟨b, hB, hpos, hzero, hmono, hpower, hholder, htail, hlocal, hform, hone, huniq⟩ :=
    hbar d hd K₀ hK htrans ν hν
  let B := fun x : Space d => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  refine ⟨b, hB, hpos, hone, hzero, hmono, hpower, hholder, htail, hlocal, hform, ?_⟩
  intro β hβ hβ₂ u hu hutail huzero heq A hA hgrowth
  have hreg := distributional_halfspace_memLocalEnergy hd hs hs₁ hlower hupper hβ.le hβ₂
    K₀ hK htrans ν hν u hu huzero heq A hA hgrowth
  have hweak := (natural_halfspace_weak_equation_iff_smooth_operator_pairing_zero
    hd hs hs₁ hlower hupper K₀ hK htrans u hu (hreg 0) hutail ν hν).mpr
    (fun φ hφ hφc hφs => ⟨(natural_energyForm_eq_half_smooth_operator_pairing hd hs hs₁
      hlower hupper K₀ hK htrans u hu (hreg 0) hutail φ hφ hφc).1, heq φ hφ hφc hφs⟩)
  have huform (R : ℝ) (hR : 0 < R) (p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball 0 R)) :
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0 :=
    energyForm_harmonic_on_subdomain (show {x : Space d | 0 < inner ℝ x ν} ∩ ball 0 R ⊆
      ball 0 R ∩ {x : Space d | 0 < inner ℝ x ν} from fun _ h => ⟨h.2, h.1⟩) (hweak R hR) p
  obtain ⟨hsmall, hlarge⟩ := flat_halfspace_liouville hd hs hs₁ hlower hupper hβ hβ₂
    K₀ hK htrans ν hν u hu (hreg 0) huzero huform A hA hgrowth
  refine ⟨?_, hsmall⟩
  by_cases h : β < s
  · rw [hsmall h]
    simp
  · obtain ⟨b', k, hb', hpos', hone', hzero', hlocal', htail', hform', hu'⟩ :=
      hlarge (le_of_not_gt h)
    let B' := fun x : Space d => b' (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
    have hsame : B' = B := huniq _ hb' hpos' hzero' hlocal' htail' hform' hone'
    change u = k • B' at hu'
    rw [hsame] at hu'
    have hk := congrFun hu' ν
    change u ν = k * B ν at hk
    rw [show B ν = 1 from hone, mul_one] at hk
    rw [hk]
    exact hu'

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
