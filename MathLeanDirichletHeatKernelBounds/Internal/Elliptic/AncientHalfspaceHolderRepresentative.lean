/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceScaledHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! One continuous ancient representative on the union of the expanding
flat parabolic cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- The scaled estimates belong to one compatible representative on the
entire ancient space-time region. -/
theorem ancient_flat_halfspace_holder_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x | 0 < inner ℝ x ν}
      let A := Iio (0 : ℝ) ×ˢ (univ : Set (Space d))
      ∀ (u : SpaceTime d → ℝ),
      (∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
        (H ∩ ball (0 : Space d) R) u 0) →
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ Hᶜ)] 0 →
      ∀ M : ℝ, 0 ≤ M →
      (∀ R : ℝ, 1 ≤ R →
        eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
          ENNReal.ofReal (M * R ^ γ)) →
      ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v ∧
        (∀ z ∈ A, inner ℝ z.2 ν ≤ 0 → v z = 0) ∧
        ∀ R : ℝ, 1 ≤ R →
          let Q := Ioo (-(R ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (R / 32)
          ∀ z ∈ Q, ∀ w ∈ Q, |v z - v w| ≤ C * M * R ^ (γ - s) *
            (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ)) := by
  classical
  obtain ⟨C, hC, hLocal⟩ := parabolic_flat_halfspace_scaled_holder_exists hd hs hs₁
    hlower hupper hγ hγ₂
  refine ⟨C, hC, ?_⟩
  intro K₀ hK htrans ν hν H A u hu hZero M hM hGrowth
  let Radius := {R : ℝ // 1 ≤ R}
  let Q (r : Radius) := Ioo (-(r.val ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (r.val / 32)
  have hQ (r : Radius) : IsOpen (Q r) := isOpen_Ioo.prod isOpen_ball
  have hSub (r : Radius) : Q r ⊆ A := fun _ hz => ⟨hz.1.2, mem_univ _⟩
  have hCover : A ⊆ ⋃ r, Q r := by
    intro z hz
    have hTimes : ∀ᶠ R : ℝ in atTop, -8 * z.1 < R ^ (2 * s) :=
      (tendsto_rpow_atTop (by positivity : 0 < 2 * s)).eventually (eventually_gt_atTop _)
    have hRadius : ∀ᶠ R : ℝ in atTop, 1 ≤ R ∧
        R ∈ {R : ℝ | z ∈ Ioo (-(R ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (R / 32)} := by
      filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (32 * ‖z.2‖), hTimes]
        with R hR hX hT
      refine ⟨hR, ⟨⟨by linarith only [hT], hz.1⟩, mem_ball.mpr ?_⟩⟩
      rw [dist_zero_right]
      linarith only [hX]
    obtain ⟨R, hR, hzR⟩ := hRadius.exists
    exact mem_iUnion.mpr ⟨⟨R, hR⟩, hzR⟩
  have hF (r : Radius) : ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn (Q r) u v ∧
      (∀ z ∈ Q r, inner ℝ z.2 ν ≤ 0 → v z = 0) ∧
      ∀ z ∈ Q r, ∀ w ∈ Q r, |v z - v w| ≤ C * M * r.val ^ (γ - s) *
        (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ)) :=
    hLocal K₀ hK htrans ν hν u hu hZero M hM hGrowth r.val r.property
  let f (r : Radius) := Classical.choose (hF r)
  have hf (r : Radius) := Classical.choose_spec (hF r)
  obtain ⟨v, hv, hAgree⟩ := continuousRepresentative_glue_openCover Q hQ hSub hCover u f
    (fun r => (hf r).1)
  refine ⟨v, hv, ?_, ?_⟩
  · intro z hz hOut
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hCover hz)
    exact (hAgree r hr).trans ((hf r).2.1 z hr hOut)
  · intro R hR' U z hz w hw
    let r : Radius := ⟨R, hR'⟩
    have hzQ : z ∈ Q r := hz
    have hwQ : w ∈ Q r := hw
    rw [hAgree r hzQ, hAgree r hwQ]
    exact (hf r).2.2 z hzQ w hwQ

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
