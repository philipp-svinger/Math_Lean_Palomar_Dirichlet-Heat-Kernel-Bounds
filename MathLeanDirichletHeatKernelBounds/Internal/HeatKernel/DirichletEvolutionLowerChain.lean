/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionPositivity

/-! Iterating a lower bound for nonnegative data along the actual Dirichlet
two-parameter evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational

/-- The canonical Dirichlet operator preserves almost-everywhere order. -/
theorem dirichlet_evolution_operator_mono_ae
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (u v : Lp ℝ 2 (volume.restrict Ω))
    (hle : ∀ᵐ x ∂volume.restrict Ω, u x ≤ v x) :
    let P := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab.le
    ∀ᵐ x ∂volume.restrict Ω, P u x ≤ P v x := by
  intro P
  have hDiff : 0 ≤ᵐ[volume.restrict Ω] ((v - u : Lp ℝ 2 (volume.restrict Ω)) : Space d → ℝ) := by
    filter_upwards [hle, Lp.coeFn_sub v u] with x hx he
    change 0 ≤ (v - u) x
    rw [he]
    exact sub_nonneg.mpr hx
  have hNonneg := dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ hBounded
    hK hlower hupper (v - u) hDiff b ⟨hab.le, le_rfl⟩
  have hPos : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (P (v - u)) x := hNonneg
  rw [map_sub] at hPos
  filter_upwards [hPos, Lp.coeFn_sub (P v) (P u)] with x hx he
  rw [he] at hx
  exact sub_nonneg.mp hx

/-- A common datum that reproduces a fixed fraction of itself at each step
propagates a lower bound through any finite chain of those time steps. -/
theorem dirichlet_evolution_lower_chain
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (τ : ℕ → ℝ) (hτ : StrictMono τ)
    (φ f : Lp ℝ 2 (volume.restrict Ω))
    {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m)
    (hf : ∀ᵐ x ∂volume.restrict Ω, m * φ x ≤ f x) :
    let P (i j : ℕ) (hij : i ≤ j) :=
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        (τ i) (τ j) (hτ.monotone hij)
    ∀ n : ℕ,
      (∀ j < n, ∀ᵐ x ∂volume.restrict Ω, c * φ x ≤ P j (j + 1) (Nat.le_succ j) φ x) →
      ∀ᵐ x ∂volume.restrict Ω, (m * c ^ n) * φ x ≤ P 0 n (Nat.zero_le n) f x := by
  intro P n
  induction n with
  | zero =>
      intro _
      have hId : P 0 0 le_rfl f = f := evolution_self _ _ (τ 0) f
      rw [hId, pow_zero, mul_one]
      exact hf
  | succ n ih =>
      intro hStep
      let r : ℝ := m * c ^ n
      have hr : 0 ≤ r := mul_nonneg hm (pow_nonneg hc _)
      let u : Lp ℝ 2 (volume.restrict Ω) := r • φ
      have hPrior := ih (fun j hj => hStep j (hj.trans_le (Nat.le_succ n)))
      have hPrior' : ∀ᵐ x ∂volume.restrict Ω, u x ≤ P 0 n (Nat.zero_le n) f x := by
        filter_upwards [hPrior, Lp.coeFn_smul r φ] with x hx hu
        rw [hu]
        exact hx
      have hStepTime : τ n < τ (n + 1) := hτ (Nat.lt_succ_self n)
      have hOrder := dirichlet_evolution_operator_mono_ae hd hs hs₁ hStepTime Ω hΩ
        hBounded hK hlower hupper u (P 0 n (Nat.zero_le n) f) hPrior'
      let L := P n (n + 1) (Nat.le_succ n)
      change ∀ᵐ x ∂volume.restrict Ω, L u x ≤ L (P 0 n (Nat.zero_le n) f) x at hOrder
      have hComp : L (P 0 n (Nat.zero_le n) f) = P 0 (n + 1) (Nat.zero_le (n + 1)) f :=
        evolution_compose _ _ (τ 0) (τ n) (τ (n + 1))
          (hτ.monotone (Nat.zero_le n)) hStepTime.le f
      have hL : L u = r • L φ := L.map_smul r φ
      rw [hComp, hL] at hOrder
      filter_upwards [hOrder, Lp.coeFn_smul r (L φ), hStep n (Nat.lt_succ_self n)]
        with x hx hmul hy
      rw [hmul] at hx
      change r * L φ x ≤ _ at hx
      change c * φ x ≤ L φ x at hy
      calc
        (m * c ^ (n + 1)) * φ x = r * (c * φ x) := by dsimp [r]; rw [pow_succ]; ring
        _ ≤ r * L φ x := mul_le_mul_of_nonneg_left hy hr
        _ ≤ _ := hx

/-- Endpoint changes by equality preserve the very same canonical operator. -/
theorem dirichlet_evolution_operator_eq_of_times
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {a b a' b' : ℝ} (hab : a ≤ b) (hab' : a' ≤ b') (ha : a = a') (hb : b = b') :
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a b hab =
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper a' b' hab' := by
  subst a' b'
  rfl

/-- A lower bound produced by one initial step can seed the remaining
homogeneous chain, using composition on the same ordered times. -/
theorem dirichlet_evolution_lower_chain_after_first
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (τ : ℕ → ℝ) (hτ : StrictMono τ)
    (φ f : Lp ℝ 2 (volume.restrict Ω))
    {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (n : ℕ) :
    let P (i j : ℕ) (hij : i ≤ j) :=
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        (τ i) (τ j) (hτ.monotone hij)
    (∀ᵐ x ∂volume.restrict Ω, m * φ x ≤ P 0 1 (by decide) f x) →
    (∀ j < n, ∀ᵐ x ∂volume.restrict Ω,
      c * φ x ≤ P (j + 1) (j + 1 + 1) (Nat.le_succ (j + 1)) φ x) →
    ∀ᵐ x ∂volume.restrict Ω, (m * c ^ n) * φ x ≤ P 0 (n + 1) (Nat.zero_le _) f x := by
  intro P hFirst hStep
  let τ' (i : ℕ) := τ (i + 1)
  have hτ' : StrictMono τ' := fun _ _ hij => hτ (Nat.add_lt_add_right hij 1)
  let u := P 0 1 (by decide) f
  have hLower := dirichlet_evolution_lower_chain hd hs hs₁ Ω hΩ hBounded
    hK hlower hupper τ' hτ' φ u hc hm hFirst n hStep
  have hComp :
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        (τ' 0) (τ' n) (hτ'.monotone (Nat.zero_le n)) u =
          P 0 (n + 1) (Nat.zero_le _) f :=
    evolution_compose _ _ (τ 0) (τ 1) (τ (n + 1))
      (hτ.monotone (by decide : (0 : ℕ) ≤ 1))
      (hτ'.monotone (Nat.zero_le n)) f
  rw [hComp] at hLower
  exact hLower

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
