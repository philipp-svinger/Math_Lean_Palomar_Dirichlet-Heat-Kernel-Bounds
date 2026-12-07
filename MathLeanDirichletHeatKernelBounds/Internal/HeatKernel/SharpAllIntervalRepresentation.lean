/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalRepresentation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.KernelTimeShiftEndpoint
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CompactIntervalIdentity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBoundaryLower
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBoundaryUpper
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensityContinuity

/-! The sharp two-sided Dirichlet heat-kernel profile at all normalized physical time pairs. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set

/-- The two-sided estimate of Theorem 1.3 holds at every pair with `0 ≤ a < b < 1`
for every jointly continuous forward density representing the physical Dirichlet
evolution on all intervals. Both boundary factors use the elapsed time
`b - a`, and the comparison constant is uniform over coefficients and densities. -/
theorem dirichlet_all_interval_forward_density_bounds
    {d : ℕ} (s α σ «λ» Λ : ℝ) (Ω Ω' : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ)
    (hΩ : IsC1AlphaDomain α Ω) (hbounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcompact : closure Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      ∀ p : ℝ → ℝ → Space d → Space d → ℝ,
        (∀ (a b : ℝ), a < b →
          ContinuousOn (fun z : ℝ × Space d × Space d => p a z.1 z.2.1 z.2.2)
            (Ioo a b ×ˢ (Ω ×ˢ Ω))) →
        (∀ (a b : ℝ), a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
          dirichlet_evolution_solution s K Ω a b f
            (fun z => ∫ y in Ω, p a z.1 z.2 y * f y)) →
        ∀ (a b : ℝ), 0 ≤ a → a < b → b < 1 → ∀ x ∈ Ω, ∀ y ∈ Ω,
          heatKernelProfile s Ω (b - a) x y / C ≤ p a b x y ∧
          p a b x y ≤ C * heatKernelProfile s Ω (b - a) x y := by
  classical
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
  obtain ⟨k, hCK⟩ := dirichlet_transition_kernels_on_all_intervals_exist
    hd₀ hs.1 hs.2 hd hellipticity.1 hellipticity.2 Ω hΩ.1 hbounded K hK
  let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
  let kNormalized (ab : S) := k ⟨ab.val, ab.property.2.1⟩
  have hLo := hLower K hK hKH kNormalized
    (fun a m b _ ham hmb _ x y => (hCK a m b ham hmb x y).2)
  have hHi := hUpper K hK hKH kNormalized
    (fun a m b _ ham hmb _ x y => (hCK a m b ham hmb x y).2)
  let q (a b : ℝ) (x y : Space d) :=
    if hab : a < b then (k ⟨(a, b), hab⟩).ambientDensity x y else 0
  have hqValue (a b : ℝ) (hab : a < b) (x y : Space d) :
      q a b x y = (k ⟨(a, b), hab⟩).ambientDensity x y := dite_eq_left hab
  have hqCont (a b : ℝ) (hab : a < b) :
      ContinuousOn (fun z : ℝ × Space d × Space d => q a z.1 z.2.1 z.2.2)
        (Ioo a b ×ˢ (Ω ×ˢ Ω)) :=
    dirichlet_interval_density_continuous hd₀ hs.1 hs.2 hd hellipticity.1 hellipticity.2
      Ω hΩ.1 hbounded K hK k a b hab
  have hqForward (a b : ℝ) (hab : a < b) (f : Lp ℝ 2 (volume.restrict Ω)) :
      dirichlet_evolution_solution s K Ω a b f
        (fun z => ∫ y in Ω, q a z.1 z.2 y * f y) := by
    have h := dirichlet_interval_row_integral_solution hd₀ hs.1 hs.2 hd
      hellipticity.1 hellipticity.2 Ω hΩ.1 hbounded K hK k a b hab f
    convert h using 1
    funext z
    by_cases ht : a < z.1
    · simp only [hqValue a z.1 ht, dite_eq_left ht]
      by_cases hx : z.2 ∈ Ω
      · simp only [ContinuousEndpointKernel.ambientDensity_row _ hx, kernelSectionZero_of_mem _ hx]
      · simp only [fun y => (k ⟨(a, z.1), ht⟩).ambientDensity_eq_zero
          (x := z.2) (y := y) (Or.inl hx), zero_mul, integral_zero,
          kernelSectionZero, dite_eq_right hx]
    · simp only [q, dite_eq_right ht, zero_mul, integral_zero]
  intro p hpCont hpForward
  have hEq := dirichlet_all_interval_forward_density_unique hΩ.1 hpCont hqCont
    hpForward hqForward
  intro a b ha hab hb x hx y hy
  have hpValue : p a b x y =
      (kNormalized ⟨(a, b), ⟨ha, hab, hb.le⟩⟩).density (⟨x, hx⟩, ⟨y, hy⟩) :=
    (hEq a 1 (hab.trans hb) b ⟨hab, hb⟩ x hx y hy).trans
      ((hqValue a b hab x y).trans ((k ⟨(a, b), hab⟩).ambientDensity_of_mem hx hy))
  have ht : 0 < b - a := sub_pos.mpr hab
  have hProfile : 0 ≤ heatKernelProfile s Ω (b - a) x y := by
    rw [heatKernelProfile_eq_factors]
    apply mul_nonneg (mul_nonneg (heatKernelBoundaryFactor_nonneg s Ω _ ht x)
      (heatKernelBoundaryFactor_nonneg s Ω _ ht y))
    rw [wholeSpaceHeatKernelProfile_eq_div_max hs.1 ht]
    exact div_nonneg ht.le (Real.rpow_nonneg ((norm_nonneg _).trans (le_max_right _ _)) _)
  rw [hpValue]
  constructor
  · calc
      _ = C⁻¹ * heatKernelProfile s Ω (b - a) x y := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ c * heatKernelProfile s Ω (b - a) x y := mul_le_mul_of_nonneg_right hCinv hProfile
      _ ≤ _ := hLo a b ha hab hb ⟨x, hx⟩ ⟨y, hy⟩
  · calc
      _ ≤ U * heatKernelProfile s Ω (b - a) x y := hHi a b ha hab hb ⟨x, hx⟩ ⟨y, hy⟩
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hProfile

/-- Physical-time bounds under the strictly negative time-shift condition, with the same
coefficient Hölder bound `Λ`. -/
theorem dirichlet_all_interval_forward_density_bounds_of_negative_time_shifts
    {d : ℕ} (s α σ «λ» Λ : ℝ) (Ω Ω' : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ)
    (hΩ : IsC1AlphaDomain α Ω) (hbounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcompact : closure Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K →
      (∀ t x y, (t, x) ∈ Ioo (0 : ℝ) 1 ×ˢ Ω' → (t, y) ∈ Ioo (0 : ℝ) 1 ×ˢ Ω' → x ≠ y →
        ∀ τ ∈ Ioo (-1 : ℝ) 0, ∀ h ∈ Metric.ball (0 : Space d) 1,
          |(K (t + τ) (x + h) (y + h)).toReal - (K t x y).toReal| ≤
            Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) →
      ∀ p : ℝ → ℝ → Space d → Space d → ℝ,
        (∀ (a b : ℝ), a < b →
          ContinuousOn (fun z : ℝ × Space d × Space d => p a z.1 z.2.1 z.2.2)
            (Ioo a b ×ˢ (Ω ×ˢ Ω))) →
        (∀ (a b : ℝ), a < b → ∀ f : Lp ℝ 2 (volume.restrict Ω),
          dirichlet_evolution_solution s K Ω a b f
            (fun z => ∫ y in Ω, p a z.1 z.2 y * f y)) →
        ∀ (a b : ℝ), 0 ≤ a → a < b → b < 1 → ∀ x ∈ Ω, ∀ y ∈ Ω,
          heatKernelProfile s Ω (b - a) x y / C ≤ p a b x y ∧
          p a b x y ≤ C * heatKernelProfile s Ω (b - a) x y := by
  obtain ⟨C, hC, hBounds⟩ := dirichlet_all_interval_forward_density_bounds
    s α σ «λ» Λ Ω Ω' hs hd hα hσ hellipticity hΩ hbounded hΩ' hcompact
  refine ⟨C, hC, ?_⟩
  intro K hK hShift
  exact hBounds K hK
    ((isHolderKernelOn_iff_negative_time_shifts hs.1 hσ.1 (isOpen_Ioo.prod hΩ') K).2 hShift)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
