/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift

/-! Compactness of zero-exterior corrections to genuine interaction lifts.

The hypothesis is an analytic relative quadratic budget, not a definition of
one-phase energy or a minimization hypothesis. Only the displacements are
asserted to converge in global L². The fixed lift need not belong to global L².
This is a direct-method prerequisite, not a minimizer existence theorem.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter
open scoped Topology ENNReal

variable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}

private theorem le_max_of_relative_quadratic_budget
    (c L B x : ℝ) (hc : 0 < c) (_hx : 0 ≤ x)
    (hbudget : c * x ^ 2 - 2 * L * x ≤ B) :
    x ≤ max 1 ((2 * L + max B 0) / c) := by
  by_contra h
  have hlarge : max 1 ((2 * L + max B 0) / c) < x := lt_of_not_ge h
  have hx1 : 1 < x := (le_max_left _ _).trans_lt hlarge
  have hratio : (2 * L + max B 0) / c < x :=
    (le_max_right _ _).trans_lt hlarge
  have hcx : 2 * L + max B 0 < c * x := by
    simpa only [mul_comm] using (div_lt_iff₀ hc).1 hratio
  have hprod : (2 * L + max B 0) * x < c * x ^ 2 := by
    calc
      (2 * L + max B 0) * x < (c * x) * x :=
        mul_lt_mul_of_pos_right hcx (lt_trans zero_lt_one hx1)
      _ = c * x ^ 2 := by ring
  have hmax : max B 0 ≤ max B 0 * x :=
    le_mul_of_one_le_right (le_max_right B 0) hx1.le
  have hB : B ≤ max B 0 := le_max_left _ _
  nlinarith only [hbudget, hprod, hmax, hB]

/-- A relative quadratic budget bounds the actual zero-exterior correction.
The constant is selected before the correction, with dependence on the fixed
lift's interaction energy, domain, kernel parameters, time and scalar budget. -/
theorem exists_interactionLift_HsZero_norm_bound_of_relative_budget
    (hd : 0 < d) (hs : 0 < s)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (g : Variational.InteractionLift d s D) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : HsZero d s D,
      hsEnergyForm K t (w : Hs d s) (w : Hs d s) +
        2 * energyForm K t g (Hs.toL2 s (w : Hs d s)) ≤ B →
      ‖w‖ ≤ C := by
  obtain ⟨c, hc, hco⟩ :=
    Variational.kernel_uniform_coercivity hd hs D hD hb hK hlambda hΛ
  let L : ℝ := (Λ / 2) *
    (fractionalEnergy s D Set.univ g).toReal ^ (1 / 2 : ℝ)
  have hL : 0 ≤ L := mul_nonneg
    (div_nonneg (hlambda.le.trans hΛ) (by norm_num))
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hratio : 0 ≤ (2 * L + max B 0) / c :=
    div_nonneg (add_nonneg (mul_nonneg (by norm_num) hL)
      (le_max_right B 0)) hc.le
  refine ⟨max 1 ((2 * L + max B 0) / c),
    hratio.trans (le_max_right _ _), ?_⟩
  intro w hbudget
  have hcoercive : c * ‖w‖ ^ 2 ≤
      hsEnergyForm K t (w : Hs d s) (w : Hs d s) := by
    have hw := hco t w
    rw [kernelBilin_apply] at hw
    exact hw
  have hpair : |energyForm K t g (Hs.toL2 s (w : Hs d s))| ≤ L * ‖w‖ :=
    Variational.interactionLiftFunctional_bound hd hK hlambda hΛ t g w
  have hlower : -(L * ‖w‖) ≤
      energyForm K t g (Hs.toL2 s (w : Hs d s)) := (abs_le.mp hpair).1
  have hquadratic : c * ‖w‖ ^ 2 - 2 * L * ‖w‖ ≤ B := by
    linarith only [hcoercive, hlower, hbudget]
  exact le_max_of_relative_quadratic_budget c L B ‖w‖ hc (norm_nonneg w) hquadratic

/-- Adding any zero-exterior correction preserves the lift's genuine local
energy and finite weighted tail, and agrees with its exterior datum a.e. -/
theorem interactionLift_add_HsZero_admissible
    (hd : 0 < d) (hs : 0 < s)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (g : Variational.InteractionLift d s D) (w : HsZero d s D) :
    (fun x => g x + (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x)
        =ᵐ[volume.restrict Dᶜ] (g : Space d → ℝ) ∧
      MemLocalEnergy s D Set.univ
        (fun x => g x + (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x) ∧
      weightedTailNorm s
        (fun x => g x + (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x) < ∞ := by
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [HsZero.exterior_ae_zero s D w] with x hx
    change (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x = 0 at hx
    simp only [hx, add_zero]
  · exact (Variational.interactionLift_add g
      (Variational.hsZero_interactionLift hd hs D hD.measurableSet hb w)).localEnergy
  · exact (Variational.interactionLift_add g
      (Variational.hsZero_interactionLift hd hs D hD.measurableSet hb w)).tail

private theorem interactionCompact_zeroExterior_ae_subsequence
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hb : Bornology.IsBounded D) (C : ℝ)
    (u : ℕ → HsZero d s D) (hu : ∀ n, ‖u n‖ ≤ C) :
    ∃ w : HsZero d s D, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => Hs.toL2 s (u (k n) : Hs d s)) atTop
        (𝓝 (Hs.toL2 s (w : Hs d s))) ∧
      ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => (Hs.toL2 s (u (k n) : Hs d s) : Space d → ℝ) x)
          atTop (𝓝 ((Hs.toL2 s (w : Hs d s) : Space d → ℝ) x)) := by
  obtain ⟨v, k, hk, hlim⟩ := HsZero.exists_L2_subsequence hd hs hs1 D hb C u hu
  obtain ⟨w, hw, _⟩ := HsZero.of_L2_limit_of_norm_bound s D
    (fun n => u (k n)) v C hlim (fun n => hu (k n))
  obtain ⟨j, hj, hstrong, hae⟩ := L2_exists_ae_subsequence
    (fun n => Hs.toL2 s (u (k n) : Hs d s)) v hlim
  refine ⟨w, k ∘ j, hk.comp hj, ?_, ?_⟩
  · simpa only [hw, Function.comp_apply] using hstrong
  · filter_upwards [hae] with x hx
    simpa only [hw, Function.comp_apply] using hx

/-- A common relative quadratic budget gives a single strictly monotone
subsequence with strong global L² convergence of displacements and global a.e.
convergence of the actual affine functions. The limit retains exterior data,
local interaction energy and a finite weighted tail. No global L² condition is
imposed on the fixed lift or the affine functions. -/
theorem exists_interactionLift_HsZero_ae_subsequence_of_relative_budget
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (g : Variational.InteractionLift d s D) (B : ℝ)
    (u : ℕ → HsZero d s D)
    (hbudget : ∀ n, hsEnergyForm K t (u n : Hs d s) (u n : Hs d s) +
      2 * energyForm K t g (Hs.toL2 s (u n : Hs d s)) ≤ B) :
    ∃ w : HsZero d s D, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => Hs.toL2 s (u (k n) : Hs d s)) atTop
        (𝓝 (Hs.toL2 s (w : Hs d s))) ∧
      (∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => g x + (Hs.toL2 s (u (k n) : Hs d s) : Space d → ℝ) x)
          atTop (𝓝 (g x + (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x))) ∧
      (fun x => g x + (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x)
        =ᵐ[volume.restrict Dᶜ] (g : Space d → ℝ) ∧
      MemLocalEnergy s D Set.univ
        (fun x => g x + (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x) ∧
      weightedTailNorm s
        (fun x => g x + (Hs.toL2 s (w : Hs d s) : Space d → ℝ) x) < ∞ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  obtain ⟨C, _, hC⟩ := exists_interactionLift_HsZero_norm_bound_of_relative_budget
    hd hs D hD hb hK hlambda hΛ t g B
  have hu : ∀ n, ‖u n‖ ≤ C := fun n => hC (u n) (hbudget n)
  obtain ⟨w, k, hk, hstrong, hae⟩ :=
    interactionCompact_zeroExterior_ae_subsequence hd hs hs1 D hb C u hu
  have hadmissible := interactionLift_add_HsZero_admissible hd hs D hD hb g w
  refine ⟨w, k, hk, hstrong, ?_, hadmissible.1,
    hadmissible.2.1, hadmissible.2.2⟩
  filter_upwards [hae] with x hx
  exact tendsto_const_nhds.add hx

end MathLeanDirichletHeatKernelBounds.Internal
