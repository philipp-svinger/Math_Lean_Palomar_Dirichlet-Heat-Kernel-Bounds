/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletNearDiagonalLower
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletOffDiagonalLower
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletOffDiagonalHalfQuarter
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEndpointPublicKernel

/-! The full interior lower estimate in Proposition 9.2. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open scoped ENNReal

/-- Interior transition lower bound for measurable elliptic kernels on bounded open sets. -/
theorem dirichlet_transition_interior_lower_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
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
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          let t := b - a
          let A := t ^ (-(d : ℝ) / (2 * s))
          c * (if x.val = y.val then A
              else min A (t / ‖x.val - y.val‖ ^ ((d : ℝ) + 2 * s))) ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨κ, cNear, hκ, hcNear, hNear⟩ := dirichlet_shifted_near_diagonal_lower_bounded_open_exists
    hd hs hs₁ hds hlower hupper (half_pos hDepth)
  obtain ⟨cFar, hcFar, hFar⟩ :=
    dirichlet_shifted_off_diagonal_lower_from_half_quarter_bounded_open_exists
    hd hs hs₁ hds hlower hupper hDepth hκ
  let c := min cNear cFar
  have hc : 0 < c := lt_min hcNear hcFar
  refine ⟨c, hc, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp
  have hNear' := hNear Ω hΩ hBounded K hK k hComp
  have hFar' := hFar Ω hΩ hBounded K hK k hComp
  intro a b ha hab hb x y hDepthXY t A
  have ht : 0 < t := sub_pos.mpr hab
  let L := t ^ (1 / (2 * s))
  have hL : 0 < L := Real.rpow_pos_of_pos ht _
  have hA : 0 ≤ A := Real.rpow_nonneg ht.le _
  have hPow : A = (L ^ d)⁻¹ := by
    dsimp only [A, L]
    rw [show -(d : ℝ) / (2 * s) = -(1 / (2 * s) * (d : ℝ)) by ring,
      Real.rpow_neg ht.le, Real.rpow_mul ht.le, Real.rpow_natCast]
  let B := t / ‖x.val - y.val‖ ^ ((d : ℝ) + 2 * s)
  change c * (if x.val = y.val then A else min A B) ≤ _
  by_cases hClose : dist x.val y.val ≤ κ * L
  · have hDepth' : (depth / 2) * L ≤ min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) :=
      (mul_le_mul_of_nonneg_right (half_le_self hDepth.le) hL.le).trans hDepthXY
    have hN := hNear' a b ha hab hb x y hDepth' hClose
    have hS : (if x.val = y.val then A else min A B) ≤ A := by
      split_ifs
      · rfl
      · exact min_le_left _ _
    calc
      _ ≤ c * A := mul_le_mul_of_nonneg_left hS hc.le
      _ ≤ cNear * A := mul_le_mul_of_nonneg_right (min_le_left _ _) hA
      _ = cNear / L ^ d := by rw [hPow, div_eq_mul_inv]
      _ ≤ _ := hN
  · have hSep : κ * L < dist x.val y.val := lt_of_not_ge hClose
    have hne : x.val ≠ y.val := dist_pos.mp ((mul_pos hκ hL).trans hSep)
    have hF := hFar' a b ha hab hb x y (hDepthXY.trans (min_le_left _ _))
      (hDepthXY.trans (min_le_right _ _)) hSep.le
    have hB : 0 ≤ B := div_nonneg ht.le (Real.rpow_nonneg (norm_nonneg _) _)
    rw [ite_eq_right hne]
    calc
      _ ≤ c * B := mul_le_mul_of_nonneg_left (min_le_right _ _) hc.le
      _ ≤ cFar * B := mul_le_mul_of_nonneg_right (min_le_right _ _) hB
      _ = cFar * t / dist x.val y.val ^ ((d : ℝ) + 2 * s) := by
        dsimp only [B]
        rw [dist_eq_norm]
        ring
      _ ≤ _ := hF

/-- The interior lower bound applies to a single actual transition family
at all ordered physical endpoints. The constant is fixed before the
domain, kernel, endpoints, and points. -/
theorem dirichlet_transition_interior_lower_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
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
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          let t := b - a
          let A := t ^ (-(d : ℝ) / (2 * s))
          c * (if x.val = y.val then A
              else min A (t / ‖x.val - y.val‖ ^ ((d : ℝ) + 2 * s))) ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨c, hc, h⟩ := dirichlet_transition_interior_lower_bounded_open_exists hd hs hs₁ hds
    hlower hupper hDepth
  refine ⟨c, hc, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- Specialization to fixed domain and coefficient regularity exponents. -/
theorem dirichlet_transition_interior_lower_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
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
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          let t := b - a
          let A := t ^ (-(d : ℝ) / (2 * s))
          c * (if x.val = y.val then A
              else min A (t / ‖x.val - y.val‖ ^ ((d : ℝ) + 2 * s))) ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨c, hc, h⟩ := dirichlet_transition_interior_lower_uniform_exists
    hd hs hs₁ hds hlower hupper hDepth
  exact ⟨c, hc, h α σ hα hαs hσ hσs⟩

/-- The interior lower estimate holds for the same jointly continuous
representative that satisfies the frozen public heat-kernel predicate. -/
theorem dirichlet_public_kernel_interior_lower_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ (Ω Ω' : Set (Space d)) (_hΩ : IsC1AlphaDomain α Ω) (_hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (_hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      ∃ p : ℝ → Space d → Space d → ℝ,
        IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
          (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          depth * t ^ (1 / (2 * s)) ≤ min (boundaryDistance Ω x) (boundaryDistance Ω y) →
          let A := t ^ (-(d : ℝ) / (2 * s))
          c * (if x = y then A else min A (t / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤ p t x y := by
  obtain ⟨c, hc, hLower⟩ := dirichlet_transition_interior_lower_uniform_exists hd hs hs₁ hds
    hlower hupper hDepth
  refine ⟨c, hc, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  obtain ⟨k, hCK⟩ := dirichlet_transition_kernels_exist hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  obtain ⟨p, hp, hCont, hEq, _, _⟩ := dirichlet_endpoint_family_has_public_kernel hd hs hs₁ hds
    hα hαs hσ hσs hlower hupper Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k
  refine ⟨p, hp, hCont, ?_⟩
  intro t ht x hx y hy hdepth
  have h := hLower α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH k
    (fun a m b ha ham hmb hb x y => (hCK a m b ha ham hmb hb x y).2)
    0 t le_rfl ht.1 ht.2.le ⟨x, hx⟩ ⟨y, hy⟩
  have h' := h (by simpa only [sub_zero] using hdepth)
  have hEq' := hEq t ht ⟨x, hx⟩ ⟨y, hy⟩
  exact (by simpa only [sub_zero] using h' :
    c * (if x = y then t ^ (-(d : ℝ) / (2 * s))
      else min (t ^ (-(d : ℝ) / (2 * s))) (t / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤ _).trans_eq hEq'.symm

/-- Specialization to fixed domain and coefficient regularity exponents. -/
theorem dirichlet_public_kernel_interior_lower_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (Ω Ω' : Set (Space d)) (_hΩ : IsC1AlphaDomain α Ω) (_hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (_hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      ∃ p : ℝ → Space d → Space d → ℝ,
        IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
          (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          depth * t ^ (1 / (2 * s)) ≤ min (boundaryDistance Ω x) (boundaryDistance Ω y) →
          let A := t ^ (-(d : ℝ) / (2 * s))
          c * (if x = y then A else min A (t / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) ≤ p t x y := by
  obtain ⟨c, hc, h⟩ := dirichlet_public_kernel_interior_lower_uniform_exists
    hd hs hs₁ hds hlower hupper hDepth
  exact ⟨c, hc, h α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
