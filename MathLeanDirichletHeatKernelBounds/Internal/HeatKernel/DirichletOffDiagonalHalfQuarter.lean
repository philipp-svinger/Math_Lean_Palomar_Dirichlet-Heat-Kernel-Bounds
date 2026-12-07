/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DeepDonorHalfQuarter
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletHalfQuarterDonorLower

/-! The off-diagonal interior lower bound from the half-quarter time integral. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set Variational

/-- Off-diagonal transition lower bound on bounded open sets. -/
theorem dirichlet_shifted_off_diagonal_lower_from_half_quarter_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth sep : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) (hsep : 0 < sep) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          let L := b - a
          let ℓ := L ^ (1 / (2 * s))
          depth * ℓ ≤ boundaryDistance Ω x.val →
          depth * ℓ ≤ boundaryDistance Ω y.val →
          sep * ℓ ≤ dist x.val y.val →
          c * L / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  let p := 1 / (2 * s)
  let ε := sep * (1 / 4 : ℝ) ^ p
  have hp : 0 < p := by dsimp only [p]; positivity
  have hε : 0 < ε := mul_pos hsep (Real.rpow_pos_of_pos (by norm_num) _)
  have hεsep : ε < sep := mul_lt_of_lt_one_right hsep
    (Real.rpow_lt_one (by norm_num) (by norm_num) hp)
  obtain ⟨C, hC, hupperInt⟩ :=
    dirichlet_reversed_kernel_half_quarter_interior_integral_bounded_open_exists
    hd hs hs₁ hds hlower hupper hDepth hε
  obtain ⟨c, hc, hlowerInt⟩ := dirichlet_half_quarter_donor_lower_integral_bounded_open_exists
    hd hs hs₁ hds hlower hupper hDepth hε hεsep
  refine ⟨c / C, div_pos hc hC, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp a b ha hab hb x y L ℓ hx hy hxy
  obtain ⟨w, hw, hwZero, hstrip⟩ := hupperInt Ω hΩ hBounded K hK
    k hComp a b ha hab hb x
  obtain ⟨hint, hU⟩ := hstrip y hy
  have hD := hlowerInt Ω hΩ hBounded K hK k hComp a b ha hab hb x y
    hx hxy w hw hwZero hint
  have hpair := hD.trans hU
  have hdiv := (div_le_iff₀ hC).mpr (hpair.trans_eq (mul_comm _ _))
  calc
    (c / C) * L / dist x.val y.val ^ ((d : ℝ) + 2 * s) =
        (c * L / dist x.val y.val ^ ((d : ℝ) + 2 * s)) / C := by ring
    _ ≤ _ := hdiv

/-- Case 2 of Proposition 9.2. From one half to three quarters of the total time, the exterior
integral is bounded above by the final transition density and below by the near-diagonal
contribution around the other endpoint. -/
theorem dirichlet_shifted_off_diagonal_lower_from_half_quarter_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper depth sep : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) (hsep : 0 < sep) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          let L := b - a
          let ℓ := L ^ (1 / (2 * s))
          depth * ℓ ≤ boundaryDistance Ω x.val →
          depth * ℓ ≤ boundaryDistance Ω y.val →
          sep * ℓ ≤ dist x.val y.val →
          c * L / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨c, hc, h⟩ := dirichlet_shifted_off_diagonal_lower_from_half_quarter_bounded_open_exists
    hd hs hs₁ hds hlower hupper hDepth hsep
  refine ⟨c, hc, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- Specialization to fixed domain and coefficient regularity exponents. -/
theorem dirichlet_shifted_off_diagonal_lower_from_half_quarter
    {d : ℕ} (hd : 0 < d) {s α σ lower upper depth sep : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hDepth : 0 < depth) (hsep : 0 < sep) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
        (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1)
          (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) =
              ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          let L := b - a
          let ℓ := L ^ (1 / (2 * s))
          depth * ℓ ≤ boundaryDistance Ω x.val →
          depth * ℓ ≤ boundaryDistance Ω y.val →
          sep * ℓ ≤ dist x.val y.val →
          c * L / dist x.val y.val ^ ((d : ℝ) + 2 * s) ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨c, hc, h⟩ := dirichlet_shifted_off_diagonal_lower_from_half_quarter_uniform_exists
    hd hs hs₁ hds hlower hupper hDepth hsep
  exact ⟨c, hc, h α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
