/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.UniformDimensionNormalKernelHalfspaceHsBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceCompactHsSubsolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryEquation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationarySubsolution

/-! The same dimension-uniform normal profile supplies the actual public
stationary weak classes. These are ordinary weak existence results. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal InnerProductSpace

/-- The same normal profile is a public weak solution inside the positive
halfspace and a public weak subsolution globally, on every bounded open test
domain and finite time interval. Structural constants precede the dimension. -/
theorem exists_elliptic_kernel_normal_profile_public_weak_classes_uniform_dimension
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ), 0 < d →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (nu : Space d), ‖nu‖ = 1 →
        ∃ b : Space 1 → ℝ,
          let B : Space d → ℝ := fun x =>
            b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
          Continuous B ∧
            (∀ x, 0 ≤ B x) ∧
            (∀ x, inner ℝ x nu ≤ 0 → B x = 0) ∧
            (∀ x y, inner ℝ x nu ≤ inner ℝ y nu → B x ≤ B y) ∧
            (∀ x, 0 < inner ℝ x nu →
              c * (inner ℝ x nu) ^ s ≤ B x ∧ B x ≤ C * (inner ℝ x nu) ^ s) ∧
            (∀ x y, |B x - B y| ≤ C * (dist x y) ^ s) ∧
            weightedTailNorm s B < ⊤ ∧
            (∀ R : ℝ, 0 < R →
              MemLocalEnergy s (ball (0 : Space d) R) (ball (0 : Space d) R) B) ∧
            (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
              D ⊆ {x : Space d | 0 < inner ℝ x nu} →
              ∀ a b : ℝ, a < b →
                IsWeakSolution s (fun _ : ℝ => K0) (Ioo a b) D
                  (fun z : SpaceTime d => B z.2) 0) ∧
            (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
              ∀ a b : ℝ, a < b →
                IsWeakSubsolution s (fun _ : ℝ => K0) (Ioo a b) D
                  (fun z : SpaceTime d => B z.2) 0) := by
  obtain ⟨c, C, hc, hC, hfactory⟩ :=
    exists_elliptic_kernel_normal_profile_hs_weak_barrier_uniform_dimension
      hs0 hs1 hlower hupper
  refine ⟨c, C, hc, hC, ?_⟩
  intro d hd K0 hK htrans nu hnu
  obtain ⟨b, hBcont, hBnonneg, hBzero, hBmono, hBpowers,
    hBholder, hBtail, hBlocal, hBcap⟩ := hfactory d hd K0 hK htrans nu hnu
  let B : Space d → ℝ := fun x =>
    b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
  refine ⟨b, hBcont, hBnonneg, hBzero, hBmono, hBpowers,
    hBholder, hBtail, hBlocal, ?_, ?_⟩
  · intro D hD hbD hDpositive
    obtain ⟨L, hL, hDL⟩ := hbD.subset_ball_lt (0 : ℝ) (0 : Space d)
    let P : Set (Space d) :=
      ball (0 : Space d) L ∩ {x : Space d | 0 < inner ℝ x nu}
    have hDP : D ⊆ P := fun x hx => ⟨hDL hx, hDpositive hx⟩
    have hform : ∀ p : HsZero d s D,
        energyForm (fun _ : ℝ => K0) 0 B (Hs.toL2 s (p : Hs d s)) = 0 := by
      intro p
      let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
      have hv : MemHs s v := Hs.memHs_rep s (p : Hs d s)
      have hvzero : v =ᵐ[(volume : Measure (Space d)).restrict Pᶜ] 0 :=
        ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hDP)
          (HsZero.exterior_ae_zero s D p)
      let q : HsZero d s P := HsZero.ofMemHs s P v hv hvzero
      have hqrep : (Hs.toL2 s (q : Hs d s) : Space d → ℝ) =ᵐ[volume] v := by
        change (Hs.toL2 s (Hs.ofMemHs s v hv) : Space d → ℝ) =ᵐ[volume] v
        exact Hs.ofMemHs_ae s v hv
      have heq := energyForm_congr_ae (fun _ : ℝ => K0) 0
        (Filter.EventuallyEq.rfl : B =ᵐ[volume] B) hqrep
      exact heq.symm.trans (hBcap L hL q)
    exact natural_stationary_isWeakSolution_of_energyForm_eq_zero
      hd hs0 hs1 hlower hupper K0 hK B hBcont hBlocal hBtail D hD hbD hform
  · intro D hD hbD
    have hform : ∀ p : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
        energyForm (fun _ : ℝ => K0) 0 B (Hs.toL2 s (p : Hs d s)) ≤ 0 := by
      intro p hp
      exact nonnegative_halfspace_weak_harmonic_compact_hs_subsolution
        hd hs0 hs1 hlower hupper K0 hK B hBcont hBnonneg nu hBzero
        hBlocal hBtail hBcap D hbD hD.measurableSet p hp
    exact natural_stationary_isWeakSubsolution_of_energyForm_nonpos
      hd hs0 hs1 hlower hupper K0 hK B hBcont hBlocal hBtail D hD hbD hform

end MathLeanDirichletHeatKernelBounds.Internal
