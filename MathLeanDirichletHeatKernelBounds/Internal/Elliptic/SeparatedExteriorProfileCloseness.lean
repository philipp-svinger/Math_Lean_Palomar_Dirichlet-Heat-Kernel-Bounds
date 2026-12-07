/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorSharpUpperForDatum
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierDifferenceGlobalHolder

/-! Linear closeness of the exact auxiliary Dirichlet barriers with a
common smooth separated exterior datum. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

/-- The continuous representatives of any two exact finite-energy
Dirichlet solutions with the same separated datum are linearly close
in the spatial Hölder seminorm of order s minus ε. -/
theorem separated_exterior_harmonic_profile_closeness_exists
    {d : ℕ} {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (hε : 0 < ε) (hεs : ε < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (g : Space d → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgCompact : HasCompactSupport g)
    (hgSupp : tsupport g ⊆ (ball (0 : Space d) 3)ᶜ)
    (hgRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₁ K₂ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₁) →
        IsEllipticKernel s lower upper (fun _ : ℝ => K₂) →
        (∀ x y a, K₁ (x + a) (y + a) = K₁ x y) →
        (∀ x y a, K₂ (x + a) (y + a) = K₂ x y) →
      ∀ γ : ℝ, 0 ≤ γ →
        (∀ x y : Space d, x ≠ y →
          |(K₁ x y).toReal - (K₂ x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (u₁ u₂ : Space d → ℝ), MemHs s u₁ → MemHs s u₂ →
        u₁ =ᵐ[volume.restrict Dᶜ] g → u₂ =ᵐ[volume.restrict Dᶜ] g →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 u₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 u₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∃ ψ₁ ψ₂ : Space d → ℝ, u₁ =ᵐ[volume] ψ₁ ∧ u₂ =ᵐ[volume] ψ₂ ∧
        Continuous ψ₁ ∧ Continuous ψ₂ ∧
        (∀ x ∉ D, ψ₁ x = g x ∧ ψ₂ x = g x) ∧
        (∀ x y : Space d,
          |(ψ₁ x - ψ₂ x) - (ψ₁ y - ψ₂ y)| ≤ C * γ * ‖x - y‖ ^ (s - ε)) := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hgZero (x : Space d) (hx : x ∈ ball 0 3) : g x = 0 := by
    by_contra h
    exact (hgSupp (subset_tsupport g h)) hx
  have hgHs := memHs_of_contDiff_compact hd hs hs₁ g hg hgCompact
  obtain ⟨H, hH, hProfile⟩ := separated_exterior_harmonic_sharp_upper_for_datum_exists
    hs hs₁ hds hlower hupper hα hαs D hD hSmall g hg hgCompact hgRange hgZero
  obtain ⟨A, hA, hClose⟩ := barrier_difference_global_holder_bound_exists
    hs hs₁ hds hlower hupper hα hε hεs D hD hSmall g hgHs
  refine ⟨A * (1 + H + 1), by positivity, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hKernel u₁ u₂ hu₁ hu₂ huExt₁ huExt₂ huForm₁ huForm₂
  obtain ⟨ψ₁, hHs₁, hC₁, hExt₁, hZero₁, hRange₁, hForm₁, hUnique₁, hCs₁, _⟩ :=
    hProfile K₁ hK₁ hTrans₁
  obtain ⟨ψ₂, hHs₂, hC₂, hExt₂, _, _, hForm₂, hUnique₂, _, _⟩ := hProfile K₂ hK₂ hTrans₂
  have hCl : closure D ⊆ closedBall (0 : Space d) 2 :=
    closure_minimal (hSmall.trans ball_subset_closedBall) isClosed_closedBall
  have hFront (z : Space d) (hz : z ∈ frontier D) : ψ₁ z = 0 := by
    have hzB : z ∈ ball (0 : Space d) 3 :=
      closedBall_subset_ball (by norm_num) (hCl (frontier_subset_closure hz))
    rw [hD.1.frontier_eq] at hz
    exact hZero₁ z ⟨hzB, hz.2⟩
  have hAbs (x : Space d) : |ψ₁ x| ≤ 1 := by
    rw [abs_of_nonneg (hRange₁ x).1]
    exact (hRange₁ x).2
  have hG₁ : ψ₁ =ᵐ[volume.restrict Dᶜ] g :=
    ae_restrict_of_forall_mem hD.1.measurableSet.compl hExt₁
  have hG₂ : ψ₂ =ᵐ[volume.restrict Dᶜ] g :=
    ae_restrict_of_forall_mem hD.1.measurableSet.compl hExt₂
  have h := hClose K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hKernel ψ₁ ψ₂ hHs₁ hHs₂ hC₁ hC₂
    hFront hG₁ hG₂ hForm₁ hForm₂ H 1 hH.le zero_le_one hAbs hCs₁
  refine ⟨ψ₁, ψ₂, hUnique₁ u₁ hu₁ huExt₁ huForm₁, hUnique₂ u₂ hu₂ huExt₂ huForm₂,
    hC₁, hC₂, fun x hx => ⟨hExt₁ x hx, hExt₂ x hx⟩, ?_⟩
  intro x y
  exact (h x y).trans_eq (by ring)

/-- Pointwise closeness of the auxiliary barrier profiles on the closed half-cap, with exterior
data fixed independently of the kernels. -/
theorem auxiliary_barrier_closeness_on_closed_half_cap_exists
    {d : ℕ} {s lower upper α ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (hε : 0 < ε) (hεs : ε < s)
    (Ω D : Set (Space d)) (_hΩ : IsC1AlphaDomain α Ω) (_h₀ : (0 : Space d) ∈ frontier Ω)
    (hD : IsC1AlphaDomain α D) (_hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2)
    (g : Space d → ℝ) (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (hgCompact : HasCompactSupport g)
    (hgSupp : tsupport g ⊆ (ball (0 : Space d) 3)ᶜ)
    (hgRange : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (_hgNonzero : g ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₁ K₂ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₁) →
        IsEllipticKernel s lower upper (fun _ : ℝ => K₂) →
        (∀ x y a, K₁ (x + a) (y + a) = K₁ x y) →
        (∀ x y a, K₂ (x + a) (y + a) = K₂ x y) →
      ∀ γ : ℝ, 0 < γ →
        (∀ x y : Space d, x ≠ y →
          |(K₁ x y).toReal - (K₂ x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ (ψ₁ ψ₂ : Space d → ℝ), MemHs s ψ₁ → MemHs s ψ₂ →
        Continuous ψ₁ → Continuous ψ₂ →
        ψ₁ =ᵐ[volume.restrict Dᶜ] g → ψ₂ =ᵐ[volume.restrict Dᶜ] g →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₁) 0 ψ₁ (Hs.toL2 s (p : Hs d s)) = 0) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₂) 0 ψ₂ (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ x ∈ closure (Ω ∩ ball (0 : Space d) (1 / 2)),
        ∀ y ∈ closure (Ω ∩ ball (0 : Space d) (1 / 2)),
          |(ψ₁ x - ψ₂ x) - (ψ₁ y - ψ₂ y)| ≤ C * γ * ‖x - y‖ ^ (s - ε) := by
  obtain ⟨C, hC, hClose⟩ := separated_exterior_harmonic_profile_closeness_exists
    hs hs₁ hds hlower hupper hα hαs hε hεs D hD (hOut.trans inter_subset_right)
    g hg hgCompact hgSupp hgRange
  refine ⟨C, hC, ?_⟩
  intro K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂ γ hγ hKernel ψ₁ ψ₂ hHs₁ hHs₂ hC₁ hC₂ hExt₁ hExt₂ hForm₁ hForm₂
    x _ y _
  obtain ⟨v₁, v₂, hEq₁, hEq₂, hv₁, hv₂, _, h⟩ := hClose K₁ K₂ hK₁ hK₂ hTrans₁ hTrans₂
    γ hγ.le hKernel ψ₁ ψ₂ hHs₁ hHs₂ hExt₁ hExt₂ hForm₁ hForm₂
  have h₁ : EqOn ψ₁ v₁ univ := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hEq₁)
    isOpen_univ hC₁.continuousOn hv₁.continuousOn
  have h₂ : EqOn ψ₂ v₂ univ := Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hEq₂)
    isOpen_univ hC₂.continuousOn hv₂.continuousOn
  rw [h₁ (mem_univ x), h₂ (mem_univ x), h₁ (mem_univ y), h₂ (mem_univ y)]
  exact h x y

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
