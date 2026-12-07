/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! Affine compactness from a genuine fixed-time kernel energy budget.

This is the global `Hs` exterior-data case of the compactness step in
Ros-Oton--Weidner's direct method. It does not construct a minimizer and does
not represent the larger `V^s` exterior-data class or growing blow-up limits.
The argument applies in positive dimension for every `0 < s < 1`.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}

private theorem sub_mem_HsZero_of_exterior_ae_eq
    (D : Set (Space d)) (v g : Hs d s)
    (hvg : (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
      (Hs.toL2 s g : Space d → ℝ)) :
    v - g ∈ HsZero d s D := by
  have heq : hsExteriorCLM s D v = hsExteriorCLM s D g := by
    apply Lp.ext
    exact (LpToLpRestrictCLM_coeFn ℝ Dᶜ (Hs.toL2 s v)).trans
      (hvg.trans (LpToLpRestrictCLM_coeFn ℝ Dᶜ (Hs.toL2 s g)).symm)
  change hsExteriorCLM s D (v - g) = 0
  rw [map_sub, heq, sub_self]

private theorem hsEnergyForm_sub_self_le_twice
    (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) (t : ℝ) (v g : Hs d s) :
    hsEnergyForm K t (v - g) (v - g) ≤
      2 * hsEnergyForm K t v v + 2 * hsEnergyForm K t g g := by
  let A : Hs d s →L[ℝ] Hs d s →L[ℝ] ℝ :=
    hsKernelBilin hd hK hlambda hΛ t
  have hnonneg : 0 ≤ A (v + g) (v + g) := by
    change 0 ≤ hsKernelBilin hd hK hlambda hΛ t (v + g) (v + g)
    rw [hsKernelBilin_apply]
    exact (mul_nonneg (div_nonneg hlambda.le (by norm_num))
      ENNReal.toReal_nonneg).trans
        (hsEnergyForm_lower_bound hd hK hlambda hΛ t (v + g))
  have hid : A (v - g) (v - g) + A (v + g) (v + g) =
      2 * A v v + 2 * A g g := by
    simp only [map_sub, map_add, _root_.sub_apply,
      _root_.add_apply]
    ring
  have hle : A (v - g) (v - g) ≤ 2 * A v v + 2 * A g g := by
    linarith only [hnonneg, hid]
  simpa only [A, hsKernelBilin_apply] using hle

/-- A kernel self-energy budget bounds the actual affine displacement in the
global graph norm. The constant is chosen before the competitor and may depend
on the fixed datum and its kernel energy, the domain and ellipticity data, the
time, and the scalar budget. No nonnegativity of the competitor is required. -/
theorem exists_affine_Hs_norm_bound_of_kernel_energy
    (hd : 0 < d) (hs : 0 < s)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (g : Hs d s) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Hs d s,
      (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
        (Hs.toL2 s g : Space d → ℝ) →
      hsEnergyForm K t v v ≤ B → ‖v - g‖ ≤ C := by
  obtain ⟨c, hc, hco⟩ :=
    Variational.kernel_uniform_coercivity hd hs D hD hb hK hlambda hΛ
  refine ⟨Real.sqrt ((2 * B + 2 * hsEnergyForm K t g g) / c),
    Real.sqrt_nonneg _, ?_⟩
  intro v hvg hv
  let w : HsZero d s D :=
    ⟨v - g, sub_mem_HsZero_of_exterior_ae_eq D v g hvg⟩
  have hcoercive : c * ‖v - g‖ ^ 2 ≤
      hsEnergyForm K t (v - g) (v - g) := by
    have hw := hco t w
    rw [kernelBilin_apply] at hw
    exact hw
  have henergy : hsEnergyForm K t (v - g) (v - g) ≤
      2 * B + 2 * hsEnergyForm K t g g :=
    (hsEnergyForm_sub_self_le_twice hd hK hlambda hΛ t v g).trans
      (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)) le_rfl)
  apply Real.le_sqrt_of_sq_le
  apply (le_div_iff₀ hc).2
  simpa only [mul_comm] using hcoercive.trans henergy

/-- A bounded-domain sequence in the affine class of a fixed global `Hs` datum
has an actual zero-exterior `Hs` displacement limit and a strongly convergent
global L² subsequence, provided its fixed-time kernel self-energy is bounded. -/
theorem exists_affine_L2_subsequence_of_kernel_energy
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (g : Hs d s) (B : ℝ)
    (u : ℕ → Hs d s)
    (hexterior : ∀ n, (Hs.toL2 s (u n) : Space d → ℝ)
      =ᵐ[volume.restrict Dᶜ] (Hs.toL2 s g : Space d → ℝ))
    (henergy : ∀ n, hsEnergyForm K t (u n) (u n) ≤ B) :
    ∃ z : HsZero d s D, ∃ k : ℕ → ℕ, StrictMono k ∧
      Tendsto (fun n => Hs.toL2 s (u (k n))) atTop
        (𝓝 (Hs.toL2 s (g + (z : Hs d s)))) := by
  obtain ⟨C, _, hC⟩ := exists_affine_Hs_norm_bound_of_kernel_energy
    hd hs D hD hb hK hlambda hΛ t g B
  let w : ℕ → HsZero d s D := fun n =>
    ⟨u n - g, sub_mem_HsZero_of_exterior_ae_eq D (u n) g (hexterior n)⟩
  have hw : ∀ n, ‖w n‖ ≤ C := fun n => hC (u n) (hexterior n) (henergy n)
  obtain ⟨v, k, hk, hlim⟩ := HsZero.exists_L2_subsequence hd hs hs1 D hb C w hw
  obtain ⟨z, hz, _⟩ := HsZero.of_L2_limit_of_norm_bound s D
    (fun n => w (k n)) v C hlim (fun n => hw (k n))
  refine ⟨z, k, hk, ?_⟩
  rw [← hz] at hlim
  have hconst : Tendsto (fun _ : ℕ => Hs.toL2 s g) atTop
      (𝓝 (Hs.toL2 s g)) := tendsto_const_nhds
  have hsum := hlim.add hconst
  have hfun : (fun n => Hs.toL2 s (u (k n))) =
      (fun n => Hs.toL2 s (w (k n) : Hs d s) + Hs.toL2 s g) := by
    funext n
    change Hs.toL2 s (u (k n)) = Hs.toL2 s ((u (k n) - g) + g)
    rw [sub_add_cancel]
  rw [hfun, Hs.toL2_add, add_comm (Hs.toL2 s g)]
  exact hsum

/-- The same budget produces an actual global `Hs` limit, retaining the exterior
datum and with both strong global L² and a.e. convergence along one subsequence.
This is only the compactness prerequisite of the one-phase direct method. -/
theorem exists_affine_Hs_ae_subsequence_of_kernel_energy
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ) (g : Hs d s) (B : ℝ)
    (u : ℕ → Hs d s)
    (hexterior : ∀ n, (Hs.toL2 s (u n) : Space d → ℝ)
      =ᵐ[volume.restrict Dᶜ] (Hs.toL2 s g : Space d → ℝ))
    (henergy : ∀ n, hsEnergyForm K t (u n) (u n) ≤ B) :
    ∃ v : Hs d s, v - g ∈ HsZero d s D ∧
      (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
        (Hs.toL2 s g : Space d → ℝ) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧
        Tendsto (fun n => Hs.toL2 s (u (k n))) atTop (𝓝 (Hs.toL2 s v)) ∧
        ∀ᵐ x ∂(volume : Measure (Space d)),
          Tendsto (fun n => (Hs.toL2 s (u (k n)) : Space d → ℝ) x)
            atTop (𝓝 ((Hs.toL2 s v : Space d → ℝ) x)) := by
  obtain ⟨z, k, hk, hlim⟩ := exists_affine_L2_subsequence_of_kernel_energy
    hd hs hs1 D hD hb hK hlambda hΛ t g B u hexterior henergy
  obtain ⟨j, hj, hstrong, hae⟩ := L2_exists_ae_subsequence
    (fun n => Hs.toL2 s (u (k n))) (Hs.toL2 s (g + (z : Hs d s))) hlim
  refine ⟨g + (z : Hs d s), ?_, ?_, k ∘ j, hk.comp hj, hstrong, hae⟩
  · simpa only [add_sub_cancel_left] using z.property
  · rw [Hs.toL2_add]
    filter_upwards [(Lp.coeFn_add (Hs.toL2 s g)
      (Hs.toL2 s (z : Hs d s))).restrict,
      HsZero.exterior_ae_zero s D z] with x hx hz
    change (Hs.toL2 s (z : Hs d s) : Space d → ℝ) x = 0 at hz
    simpa only [Pi.add_apply, hz, add_zero] using hx

end MathLeanDirichletHeatKernelBounds.Internal
