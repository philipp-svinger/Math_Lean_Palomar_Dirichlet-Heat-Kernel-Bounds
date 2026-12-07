/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.NormPowerDerivativeHolder
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fixed upper graph domain used in the bounded Hopf comparison model. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

open Metric Set
open scoped InnerProductSpace ENNReal NNReal Topology

/-- The fixed upper graph domain with boundary profile of order `1 + α`. -/
def hopfUpperGraphDomain {d : ℕ} (α : ℝ) (e : Space d) : Set (Space d) :=
  {x | 0 < inner ℝ x e + ‖x - (inner ℝ x e) • e‖ ^ (1 + α)}

private theorem isConnected_of_upper_graph
    {d : ℕ} {D : Set (Space d)} (e : Space d)
    (P : Space d →L[ℝ] Space d) (L : Space d →L[ℝ] ℝ) (ψ : Space d → ℝ)
    (hPe : P e = 0) (hLe : L e = 1)
    (hPshift : ∀ (x : Space d) (t : ℝ), P (x + t • e) = P x)
    (hψ : Continuous ψ)
    (hSide : ∀ x, x ∈ D ↔ -(ψ (P x) + L x) < 0) : IsConnected D := by
  let H : Set (Space d) := {x | 0 < L x}
  let F : Space d → Space d := fun x => x - ψ (P x) • e
  have hHconv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change 0 < L (a • x + b • y)
    simp only [map_add, map_smul, smul_eq_mul]
    have hcoeff : 0 < a ∨ 0 < b := by
      by_contra h
      push Not at h
      have ha0 : a = 0 := le_antisymm h.1 ha
      have hb0 : b = 0 := le_antisymm h.2 hb
      rw [ha0, hb0] at hab
      norm_num at hab
    rcases hcoeff with ha' | hb'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx.le) (mul_pos hb' hy)
  have hHconnected : IsConnected H := by
    refine ⟨⟨e, ?_⟩, hHconv.isPreconnected⟩
    change 0 < L e
    rw [hLe]
    norm_num
  have hFcontinuous : Continuous F := by
    dsimp only [F]
    exact continuous_id.sub ((hψ.comp P.continuous).smul continuous_const)
  have hImage : D = F '' H := by
    ext x
    constructor
    · intro hx
      have hx' : 0 < L x + ψ (P x) := by
        have hNeg := (hSide x).1 hx
        change -(ψ (P x) + L x) < 0 at hNeg
        linarith only [hNeg]
      let y : Space d := x + ψ (P x) • e
      have hy : y ∈ H := by
        change 0 < L y
        dsimp only [y]
        rw [map_add, map_smul, hLe, smul_eq_mul, mul_one]
        exact hx'
      have hFy : F y = x := by
        dsimp only [F, y]
        rw [hPshift x (ψ (P x))]
        abel
      exact ⟨y, hy, hFy⟩
    · rintro ⟨y, hy, rfl⟩
      apply (hSide (F y)).2
      have hPF : P (F y) = P y := by
        dsimp only [F]
        rw [map_sub, map_smul, hPe, smul_zero, sub_zero]
      have hLF : L (F y) = L y - ψ (P y) := by
        dsimp only [F]
        rw [map_sub, map_smul, hLe, smul_eq_mul, mul_one]
      change 0 < L y at hy
      rw [hPF, hLF]
      linarith only [hy]
  rw [hImage]
  exact hHconnected.image F hFcontinuous.continuousOn

/-- The upper graph model is a connected `C¹,ᵅ` domain with zero on its boundary. -/
theorem hopf_upper_graph_domain_isC1Alpha
    {d : ℕ} {α : ℝ} (hα : 0 < α) (hα₁ : α ≤ 1)
    (e : Space d) (he : ‖e‖ = 1) :
    IsC1AlphaDomain α (hopfUpperGraphDomain α e) ∧
      (0 : Space d) ∈ frontier (hopfUpperGraphDomain α e) := by
  let D := hopfUpperGraphDomain α e
  let p := 1 + α
  let P : Space d →L[ℝ] Space d :=
    ContinuousLinearMap.id ℝ (Space d) - (innerSL ℝ e).smulRight e
  let L : Space d →L[ℝ] ℝ := innerSL ℝ e
  let ψ : Space d → ℝ := fun y => ‖y‖ ^ p
  let ρ : Space d → ℝ := fun x => -(ψ (P x) + L x)
  have hp : 1 < p := by dsimp only [p]; linarith only [hα]
  have hp0 : 0 < p := by dsimp only [p]; linarith only [hα]
  have hαp : 0 < 1 + α := by linarith only [hα]
  have hP_apply (x : Space d) : P x = x - (inner ℝ x e) • e := by
    simp only [P, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_comm]
  have hL_apply (x : Space d) : L x = inner ℝ x e := by
    simp only [L, innerSL_apply_apply, real_inner_comm]
  have hPe : P e = 0 := by
    rw [hP_apply]
    simp [he]
  have hLe : L e = 1 := by
    rw [hL_apply, real_inner_self_eq_norm_sq, he]
    norm_num
  have hPshift (x : Space d) (t : ℝ) : P (x + t • e) = P x := by
    rw [map_add, map_smul, hPe, smul_zero, add_zero]
  have hψcd : ContDiff ℝ 1 ψ := by
    dsimp only [ψ]
    exact contDiff_norm_rpow hp
  have hρcd : ContDiff ℝ 1 ρ := by
    dsimp only [ρ]
    exact ((hψcd.comp P.contDiff).add L.contDiff).neg
  have hSide (x : Space d) : x ∈ D ↔ ρ x < 0 := by
    change 0 < inner ℝ x e + ‖x - (inner ℝ x e) • e‖ ^ (1 + α) ↔ ρ x < 0
    dsimp only [ρ, ψ]
    rw [hP_apply x, hL_apply x]
    constructor <;> intro h <;> linarith only [h]
  have hD_eq : D = {x | ρ x < 0} := Set.ext hSide
  have hOpen : IsOpen D := by
    rw [hD_eq]
    exact isOpen_lt hρcd.continuous continuous_const
  have hConnected : IsConnected D :=
    isConnected_of_upper_graph e P L ψ hPe hLe hPshift hψcd.continuous hSide
  have hψHas (y : Space d) : HasFDerivAt ψ (fderiv ℝ ψ y) y :=
    (hψcd.differentiable one_ne_zero y).hasFDerivAt
  have hCompHas (x : Space d) :
      HasFDerivAt (ψ ∘ P) ((fderiv ℝ ψ (P x)).comp P) x :=
    (hψHas (P x)).comp x P.hasFDerivAt
  have hρHas (x : Space d) :
      HasFDerivAt ρ (-((fderiv ℝ ψ (P x)).comp P + L)) x := by
    dsimp only [ρ]
    exact ((hCompHas x).add L.hasFDerivAt).neg
  have hρformula (x : Space d) :
      fderiv ℝ ρ x = -((fderiv ℝ ψ (P x)).comp P + L) :=
    (hρHas x).fderiv
  have hDsub (y z : Space d) :
      fderiv ℝ ρ y - fderiv ℝ ρ z =
        -((fderiv ℝ ψ (P y) - fderiv ℝ ψ (P z)).comp P) := by
    rw [hρformula y, hρformula z]
    ext v
    simp only [neg_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply]
    ring
  have hPdist (y z : Space d) :
      ‖P y - P z‖ ≤ ‖P‖ * ‖y - z‖ := by
    rw [← map_sub]
    exact P.le_opNorm (y - z)
  have hPpower : ‖P‖ * ‖P‖ ^ α = ‖P‖ ^ (1 + α) := by
    calc
      _ = ‖P‖ ^ (1 : ℝ) * ‖P‖ ^ α := by rw [Real.rpow_one]
      _ = ‖P‖ ^ (1 + α) :=
        (Real.rpow_add' (norm_nonneg P) (ne_of_gt hαp)).symm
  let M : ℝ := (2 * (1 + α)) * ‖P‖ ^ (1 + α)
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hHolderReal (y z : Space d) :
      ‖fderiv ℝ ρ y - fderiv ℝ ρ z‖ ≤ M * ‖y - z‖ ^ α := by
    have hpow : ‖P y - P z‖ ^ α ≤ (‖P‖ * ‖y - z‖) ^ α :=
      Real.rpow_le_rpow (norm_nonneg _) (hPdist y z) hα.le
    calc
      ‖fderiv ℝ ρ y - fderiv ℝ ρ z‖ =
          ‖(fderiv ℝ ψ (P y) - fderiv ℝ ψ (P z)).comp P‖ := by
        rw [hDsub, norm_neg]
      _ ≤ ‖fderiv ℝ ψ (P y) - fderiv ℝ ψ (P z)‖ * ‖P‖ :=
        (fderiv ℝ ψ (P y) - fderiv ℝ ψ (P z)).opNorm_comp_le P
      _ ≤ ((2 * (1 + α)) * ‖P y - P z‖ ^ α) * ‖P‖ := by
        exact mul_le_mul_of_nonneg_right
          (norm_fderiv_norm_rpow_sub_le hα hα₁ (P y) (P z)) (norm_nonneg P)
      _ ≤ ((2 * (1 + α)) * (‖P‖ * ‖y - z‖) ^ α) * ‖P‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (norm_nonneg P)
      _ = M * ‖y - z‖ ^ α := by
        dsimp only [M]
        rw [Real.mul_rpow (norm_nonneg P) (norm_nonneg (y - z))]
        calc
          _ = (2 * (1 + α)) * (‖P‖ * ‖P‖ ^ α) * ‖y - z‖ ^ α := by ring
          _ = _ := by rw [hPpower]
  let C : ℝ≥0 := M.toNNReal
  have hHolder : HolderOnWith C α.toNNReal (fderiv ℝ ρ) univ := by
    intro y _ z _
    rw [edist_dist, edist_dist, Real.coe_toNNReal _ hα.le,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le,
      ← ENNReal.ofReal_coe_nnreal,
      show (C : ℝ) = M from Real.coe_toNNReal _ hM, ← ENNReal.ofReal_mul hM]
    apply ENNReal.ofReal_le_ofReal
    rw [dist_eq_norm]
    exact hHolderReal y z
  have hClosed : closure D ⊆ {x | ρ x ≤ 0} :=
    closure_minimal (fun x hx => (hSide x).mp hx |>.le)
      (isClosed_le hρcd.continuous continuous_const)
  have hDomain : IsC1AlphaDomain α D := by
    refine ⟨hOpen, hConnected, ?_⟩
    intro x hx
    have hx' : x ∈ closure D \ D := by
      simpa only [hOpen.frontier_eq] using hx
    have hρx : ρ x = 0 := by
      apply le_antisymm
      · exact hClosed hx'.1
      · exact le_of_not_gt (fun hρneg => hx'.2 ((hSide x).2 hρneg))
    have hReg : fderiv ℝ ρ x ≠ 0 := by
      intro hz
      have hEval := congrArg (fun A : Space d →L[ℝ] ℝ => A e)
        ((hρformula x).symm.trans hz)
      simp only [neg_apply, add_apply, ContinuousLinearMap.comp_apply,
        hPe, map_zero, hLe, zero_add, zero_apply] at hEval
      norm_num at hEval
    exact ⟨1, one_pos, ρ, hρcd.contDiffOn, hρx, hReg,
      ⟨C, hHolder.mono (subset_univ _)⟩, fun y _ => hSide y⟩
  have hP0 : P (0 : Space d) = 0 := map_zero P
  have hL0 : L (0 : Space d) = 0 := map_zero L
  have hρ0 : ρ (0 : Space d) = 0 := by
    dsimp only [ρ, ψ]
    rw [hP0, hL0, norm_zero, Real.zero_rpow (ne_of_gt hp0)]
    simp
  have h0not : (0 : Space d) ∉ D := by
    intro h
    have hneg : ρ (0 : Space d) < 0 := (hSide 0).mp h
    rw [hρ0] at hneg
    exact (lt_irrefl 0) hneg
  have h0closure : (0 : Space d) ∈ closure D := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let t : ℝ := ε / 2
    have ht : 0 < t := by dsimp only [t]; linarith only [hε]
    have hPt : P (t • e) = 0 := by
      rw [map_smul, hPe, smul_zero]
    have hLt : L (t • e) = t := by
      rw [map_smul, hLe, smul_eq_mul, mul_one]
    have hRay : ρ (t • e) < 0 := by
      dsimp only [ρ, ψ]
      rw [hPt, hLt, norm_zero, Real.zero_rpow (ne_of_gt hp0)]
      simpa only [zero_add] using neg_lt_zero.mpr ht
    refine ⟨t • e, (hSide (t • e)).2 hRay, ?_⟩
    calc
      dist 0 (t • e) = ‖t • e‖ := by rw [dist_eq_norm]; simp
      _ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, he, mul_one]
      _ < ε := by dsimp only [t]; linarith only [hε]
  refine ⟨hDomain, ?_⟩
  change (0 : Space d) ∈ frontier D
  rw [hOpen.frontier_eq]
  exact ⟨h0closure, h0not⟩

end MathLeanDirichletHeatKernelBounds.Internal.DomainClosing

end
