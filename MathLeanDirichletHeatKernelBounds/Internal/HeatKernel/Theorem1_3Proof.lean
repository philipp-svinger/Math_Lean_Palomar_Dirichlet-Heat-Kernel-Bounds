/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBoundaryLower
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBoundaryUpper

/-! Proof of the exact frozen two-sided Dirichlet heat-kernel theorem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Set

/-- The exact statement of Theorem 1.3, using one continuous canonical
kernel for the representation and both profile estimates. -/
theorem theorem_1_3_proof {d : ℕ}
    (s α σ «λ» Λ : ℝ) (Ω Ω' : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s) (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ)
    (hΩ : IsC1AlphaDomain α Ω) (hbounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcompact : closure Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (Ioo 0 1 ×ˢ Ω') K →
      ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn
          (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
          (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          heatKernelProfile s Ω t x y / C ≤ p t x y ∧
          p t x y ≤ C * heatKernelProfile s Ω t x y := by
  have hd₀ : 0 < d := Nat.cast_pos.mp ((mul_pos zero_lt_two hs.1).trans hd)
  obtain ⟨c, hc, hLower⟩ := dirichlet_transition_boundary_lower_exists
    hd₀ hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2 hellipticity.1 hellipticity.2
    Ω Ω' hΩ hbounded hΩ' hcompact
  obtain ⟨U, hU, hUpper⟩ := dirichlet_transition_boundary_upper_exists
    hd₀ hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2 hellipticity.1 hellipticity.2
    Ω Ω' hΩ hbounded hΩ' hcompact
  let C := max c⁻¹ U
  have hC : 0 < C := hU.trans_le (le_max_right _ _)
  have hCinv : C⁻¹ ≤ c := by
    have h := one_div_le_one_div_of_le (inv_pos.mpr hc)
      (show c⁻¹ ≤ C from le_max_left _ _)
    simpa only [one_div, inv_inv] using h
  refine ⟨C, hC, ?_⟩
  intro K hK hKH
  have hSub : Ω ⊆ Ω' := subset_closure.trans hcompact
  obtain ⟨k, hTransition⟩ := dirichlet_transition_kernels_exist hd₀ hs.1 hs.2 hd
    hα.1 hα.2 hσ.1 hσ.2 hellipticity.1 hellipticity.2 Ω Ω' hΩ hbounded hΩ' hSub K hK hKH
  obtain ⟨p, hp, hCont, hValue, _, _⟩ := dirichlet_endpoint_family_has_public_kernel
    hd₀ hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2 hellipticity.1 hellipticity.2
      Ω Ω' hΩ hbounded hΩ' hSub K hK hKH k
  have hLo := hLower K hK hKH k
    (fun a m b ha ham hmb hb x y => (hTransition a m b ha ham hmb hb x y).2)
  have hHi := hUpper K hK hKH k
    (fun a m b ha ham hmb hb x y => (hTransition a m b ha ham hmb hb x y).2)
  refine ⟨p, hp, hCont, ?_⟩
  intro t ht x hx y hy
  have hp0 : 0 ≤ heatKernelProfile s Ω t x y := by
    rw [heatKernelProfile_eq_factors]
    apply mul_nonneg (mul_nonneg (heatKernelBoundaryFactor_nonneg s Ω t ht.1 x)
      (heatKernelBoundaryFactor_nonneg s Ω t ht.1 y))
    rw [wholeSpaceHeatKernelProfile_eq_div_max hs.1 ht.1]
    exact div_nonneg ht.1.le (Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _)
  have hEq := hValue t ht ⟨x, hx⟩ ⟨y, hy⟩
  have hLo' := (hLo 0 t le_rfl ht.1 ht.2 ⟨x, hx⟩ ⟨y, hy⟩).trans_eq hEq.symm
  have hHi' := hEq.le.trans (hHi 0 t le_rfl ht.1 ht.2 ⟨x, hx⟩ ⟨y, hy⟩)
  constructor
  · calc
      _ = C⁻¹ * heatKernelProfile s Ω t x y := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ c * heatKernelProfile s Ω t x y := mul_le_mul_of_nonneg_right hCinv hp0
      _ ≤ _ := by simpa only [sub_zero] using hLo'
  · calc
      _ ≤ U * heatKernelProfile s Ω t x y := by simpa only [sub_zero] using hHi'
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hp0

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
