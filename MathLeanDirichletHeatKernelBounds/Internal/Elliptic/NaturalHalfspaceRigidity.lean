/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceGlobalComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ComparablePositiveConeProportionality
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import Mathlib.Tactic.Ring

/-! Rigidity of nonnegative natural-carrier solutions on a halfspace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

theorem natural_halfspace_nonnegative_profiles_proportional
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y)
    (u v : Space d → ℝ) (hucont : Continuous u) (hvcont : Continuous v)
    (hun : ∀ x, 0 ≤ u x) (hvn : ∀ x, 0 ≤ v x)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u)
    (hvLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) v)
    (hutail : weightedTailNorm s u < ⊤) (hvtail : weightedTailNorm s v < ⊤)
    (huzero : ∀ x, ⟪x, nu⟫_ℝ ≤ 0 → u x = 0)
    (hvzero : ∀ x, ⟪x, nu⟫_ℝ ≤ 0 → v x = 0)
    (hue : ∀ L : ℝ, 0 < L →
      ∀ p : HsZero d s ({x | 0 < ⟪x, nu⟫_ℝ} ∩ ball (0 : Space d) L),
        energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (hve : ∀ L : ℝ, 0 < L →
      ∀ p : HsZero d s ({x | 0 < ⟪x, nu⟫_ℝ} ∩ ball (0 : Space d) L),
        energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) = 0)
    (hvnu : 0 < v nu) :
    ∃ k : ℝ, 0 ≤ k ∧ u = k • v := by
  classical
  let H : Set (Space d) := {x | 0 < ⟪x, nu⟫_ℝ}
  have hHopen : IsOpen H := isOpen_lt continuous_const
    (continuous_id.inner continuous_const)
  let P : (Space d → ℝ) → Prop := fun f =>
    Continuous f ∧
      (∀ L : ℝ, 0 < L →
        MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) f) ∧
      weightedTailNorm s f < ⊤ ∧
      (∀ x, ⟪x, nu⟫_ℝ ≤ 0 → f x = 0) ∧
      (∀ L : ℝ, 0 < L →
        ∀ p : HsZero d s (H ∩ ball (0 : Space d) L),
          energyForm (fun _ : ℝ => K0) 0 f (Hs.toL2 s (p : Hs d s)) = 0)
  have huP : P u := ⟨hucont, huLocal, hutail, huzero, hue⟩
  have hvP : P v := ⟨hvcont, hvLocal, hvtail, hvzero, hve⟩
  have hcombo_mem : ∀ (f g : Space d → ℝ), P f → P g → ∀ a b : ℝ,
      P (fun x => a * f x + b * g x) := by
    intro f g hf hg a b
    rcases hf with ⟨hfcont, hfLocal, hftail, hfzero, hfeq⟩
    rcases hg with ⟨hgcont, hgLocal, hgtail, hgzero, hgeq⟩
    have hcomb := natural_local_energy_linear_combination f g hfcont hgcont
      hfLocal hgLocal hftail hgtail a b
    refine ⟨hcomb.1, hcomb.2.1, hcomb.2.2, ?_, ?_⟩
    · intro x hx
      change a * f x + b * g x = 0
      rw [hfzero x hx, hgzero x hx]
      simp
    · intro L hL p
      have hform := natural_energyForm_linear_combination hd hs0 hK hlower hupper 0 f g
        hfcont hgcont hfLocal hgLocal hftail hgtail
        (H ∩ ball (0 : Space d) L)
        (isBounded_ball.subset inter_subset_right)
        (hHopen.measurableSet.inter measurableSet_ball) p a b
      rw [hfeq L hL p, hgeq L hL p] at hform
      simpa only [mul_zero, zero_add] using hform
  let V : Submodule ℝ (Space d → ℝ) := {
    carrier := {f : Space d → ℝ | P f}
    zero_mem' := by
      have hzeroFun : (fun x : Space d => (0 : ℝ) * u x + 0 * v x) =
          (0 : Space d → ℝ) := by
        funext x
        simp
      change P (0 : Space d → ℝ)
      rw [← hzeroFun]
      exact hcombo_mem u v huP hvP 0 0
    add_mem' := by
      intro f g hf hg
      change P f at hf
      change P g at hg
      have haddFun : (fun x : Space d => (1 : ℝ) * f x + 1 * g x) = f + g := by
        funext x
        simp
      change P (f + g)
      rw [← haddFun]
      exact hcombo_mem f g hf hg 1 1
    smul_mem' := by
      intro c f hf
      change P f at hf
      have hsmulFun : (fun x : Space d => c * f x + 0 * f x) = c • f := by
        funext x
        simp [Pi.smul_apply, smul_eq_mul]
      change P (c • f)
      rw [← hsmulFun]
      exact hcombo_mem f f hf hf c 0
  }
  have huV : u ∈ V := by
    change P u
    exact huP
  have hvV : v ∈ V := by
    change P v
    exact hvP
  have hvne : v ≠ (0 : Space d → ℝ) := by
    intro hzero
    exact (ne_of_gt hvnu) (congrFun hzero nu)
  obtain ⟨A, hA, hglobal⟩ :=
    natural_halfspace_global_point_normalized_comparison_exists hd hs0 hs1 hlower hupper
  have hreference (f : Space d → ℝ) (hf : P f)
      (hnonneg : ∀ x, 0 ≤ f x) (hne : f ≠ 0) :
      0 < f nu ∧ ∀ x, f x * v nu ≤ A * f nu * v x := by
    rcases hf with ⟨hfcont, hfLocal, hftail, hfzero, hfeq⟩
    have hcmp := hglobal nu hnu K0 hK htrans f v hfcont hvcont hnonneg hvn
      hfLocal hvLocal hftail hvtail hfzero hvzero hfeq hve hvnu
    have hpos : 0 < f nu := by
      by_cases hpos : 0 < f nu
      · exact hpos
      · have hle : f nu ≤ 0 := le_of_not_gt hpos
        have hzero : f nu = 0 := le_antisymm hle (hnonneg nu)
        have hfzeroFun : f = 0 := by
          funext x
          have hbound : f x * v nu ≤ 0 := by simpa [hzero] using hcmp x
          have hprod : f x * v nu = 0 :=
            le_antisymm hbound (mul_nonneg (hnonneg x) hvnu.le)
          exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hvnu)
        exact False.elim (hne hfzeroFun)
    exact ⟨hpos, hcmp⟩
  have hcompare : ∀ f g : Space d → ℝ, f ∈ V → g ∈ V →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) → f ≠ 0 → g ≠ 0 →
        ∃ M : ℝ, 0 < M ∧ (∀ x, f x ≤ M * g x) ∧ (∀ x, g x ≤ M * f x) := by
    intro f g hf hg hfn hgn hfne hgne
    change P f at hf
    change P g at hg
    obtain ⟨hfp, _⟩ := hreference f hf hfn hfne
    obtain ⟨hgp, _⟩ := hreference g hg hgn hgne
    rcases hf with ⟨hfcont, hfLocal, hftail, hfzero, hfeq⟩
    rcases hg with ⟨hgcont, hgLocal, hgtail, hgzero, hgeq⟩
    have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
    let Mfg : ℝ := A * f nu / g nu
    let Mgf : ℝ := A * g nu / f nu
    have hMfg : 0 < Mfg := by
      dsimp [Mfg]
      exact div_pos (mul_pos hApos hfp) hgp
    have hMgf : 0 < Mgf := by
      dsimp [Mgf]
      exact div_pos (mul_pos hApos hgp) hfp
    have hfg := hglobal nu hnu K0 hK htrans f g hfcont hgcont hfn hgn
      hfLocal hgLocal hftail hgtail hfzero hgzero hfeq hgeq hgp
    have hgf := hglobal nu hnu K0 hK htrans g f hgcont hfcont hgn hfn
      hgLocal hfLocal hgtail hftail hgzero hfzero hgeq hfeq hfp
    refine ⟨max Mfg Mgf, lt_of_lt_of_le hMfg (le_max_left _ _), ?_, ?_⟩
    · intro x
      have hdiv : f x ≤ (A * f nu * g x) / g nu :=
        (le_div_iff₀ hgp).2 (hfg x)
      calc
        f x ≤ (A * f nu * g x) / g nu := hdiv
        _ = Mfg * g x := by dsimp [Mfg]; ring
        _ ≤ max Mfg Mgf * g x :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hgn x)
    · intro x
      have hdiv : g x ≤ (A * g nu * f x) / f nu :=
        (le_div_iff₀ hfp).2 (hgf x)
      calc
        g x ≤ (A * g nu * f x) / f nu := hdiv
        _ = Mgf * f x := by dsimp [Mgf]; ring
        _ ≤ max Mfg Mgf * f x :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (hfn x)
  exact exists_nonneg_smul_eq_of_comparable_nonnegative_submodule
    V hcompare u v huV hvV hun hvn hvne

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
