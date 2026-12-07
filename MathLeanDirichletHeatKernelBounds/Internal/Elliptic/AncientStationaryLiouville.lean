/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceLiouville
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AncientStationaryProfile
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.DistributionalHalfspaceLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceWeakDistributionalEquivalence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError

/-! The elliptic conclusion for the time-independent branch of ancient
parabolic half-space Liouville. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- A fixed normalized half-space barrier works for every ancient public
weak solution admitting a continuous stationary representative. The local
energy and growth premises of the elliptic classification come from the
original parabolic weak equations and cylinder bounds. -/
theorem flat_halfspace_liouville_of_stationary_ancient_weak
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) :
    ∃ b : Space 1 → ℝ,
      let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
      Continuous B ∧ (∀ x, 0 ≤ B x) ∧ B ν = 1 ∧ (∀ x, inner ℝ x ν ≤ 0 → B x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B) ∧
      weightedTailNorm s B < ∞ ∧
      (∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
          energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0) ∧
      ∀ (u : SpaceTime d → ℝ) (v : Space d → ℝ), Continuous v →
      (u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] (fun z => v z.2)) →
      (∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
        ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) u (fun _ => 0)) →
      (u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0) →
      ∀ γ : ℝ, 0 < γ → γ < 2 * s → ∀ A : ℝ, 0 < A →
      (∀ R : ℝ, 1 ≤ R → eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal (A * R ^ γ)) →
      ∃ κ : ℝ,
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] (fun z => κ * B z.2) := by
  obtain ⟨_, _, _, _, hBarrier⟩ := distributional_halfspace_liouville hs hs₁ hlower hupper
  obtain ⟨b, hB, hB₀, hBν, hBZero, _, _, _, hBTail, hBLocal, hBEq, hClassify⟩ :=
    hBarrier d hd K₀ hK htrans ν hν
  let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  have hBForm (R : ℝ) (hR : 0 < R) (p : HsZero d s
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R)) :
      energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0 := by
    have hSub : {x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R ⊆
        ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν} := fun _ h => ⟨h.2, h.1⟩
    exact energyForm_harmonic_on_subdomain hSub (hBEq R hR) p
  refine ⟨b, hB, hB₀, hBν, hBZero, hBLocal, hBTail, hBForm, ?_⟩
  intro u v hv hRep hWeak hZero γ hγ hγ₂ A hA hGrowth
  obtain ⟨hvZero, hvLocal, hvTail, hvForm⟩ :=
    stationary_halfspace_natural_data_of_ancient_weak hs K₀ ν hν u v hv hRep hWeak hZero
  have hGrow := stationary_spatial_growth_of_ancient_cylinders hs hγ.le hA.le u v hv hRep hGrowth
  have hVForm (R : ℝ) (hR : 0 < R) (p : HsZero d s
      (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν})) :
      energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0 :=
    energyForm_harmonic_on_subdomain (show ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν} ⊆
      {x | 0 < inner ℝ x ν} ∩ ball 0 R from fun _ h => ⟨h.2, h.1⟩) (hvForm R hR) p
  have hDist := (natural_halfspace_weak_equation_iff_smooth_operator_pairing_zero
    hd hs hs₁ hlower hupper K₀ hK htrans v hv hvLocal hvTail ν hν).mp hVForm
  obtain ⟨hvB, _⟩ := hClassify γ hγ hγ₂ v hv hvTail hvZero
    (fun φ hφ hc hsup => (hDist φ hφ hc hsup).2) (A * 2 ^ γ) (by positivity) hGrow
  refine ⟨v ν, ?_⟩
  filter_upwards [hRep] with z hz
  exact hz.trans (congrFun hvB z.2)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
