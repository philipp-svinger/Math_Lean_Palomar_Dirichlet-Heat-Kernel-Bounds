/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import Mathlib.Tactic.Ring

/-! Recombine the three actual cutoff components with one common barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set

/-- The physical reconstruction equals the sum of its bounded components
on the cap. Dividing all three by the same fixed barrier preserves the
linear identity and bounds the genuine mean oscillation by their sum. -/
theorem boundary_harnack_frozen_mass_of_cutoff_components
    {d : ℕ} (hd : 0 < d) (s : ℝ) (Ω : Set (Space d))
    (t₀ : ℝ) (x₀ : Space d) {R : ℝ} (hR : 0 < R) (ψ : Space d → ℝ)
    (u v w₁ w₂ : SpaceTime d → ℝ) :
    let Q := centeredCylinder s Ω t₀ x₀ R
    let q := fun (f : SpaceTime d → ℝ) z => f z / ψ z.2
    u =ᵐ[volume.restrict Q] (fun z => v z + w₁ z + w₂ z) →
    IntegrableOn (q v) Q volume → IntegrableOn (q w₁) Q volume → IntegrableOn (q w₂) Q volume →
    IntegrableOn (q u) Q volume ∧
      barrierQuotientMass s Ω t₀ x₀ ψ u R ≤
        barrierQuotientMass s Ω t₀ x₀ ψ v R + barrierQuotientMass s Ω t₀ x₀ ψ w₁ R +
          barrierQuotientMass s Ω t₀ x₀ ψ w₂ R := by
  intro Q q hEq hv h₁ h₂
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  have hAdd : q u =ᵐ[μ] (q v + q w₁ + q w₂) := hEq.mono fun z hz => by
    change u z = v z + w₁ z + w₂ z at hz
    change u z / ψ z.2 = v z / ψ z.2 + w₁ z / ψ z.2 + w₂ z / ψ z.2
    rw [hz, add_div, add_div]
  have hu : Integrable (q u) μ := ((hv.add h₁).add h₂).congr hAdd.symm
  let m (f : SpaceTime d → ℝ) := ⨍ z, q f z ∂μ
  have hm : m u = m v + m w₁ + m w₂ := by
    dsimp only [m]
    rw [average_congr hAdd, average_add (hv.add h₁) h₂, average_add hv h₁]
  have hInt (f : SpaceTime d → ℝ) (hf : Integrable (q f) μ) :
      Integrable (fun z => |q f z - m f|) μ := (hf.sub (integrable_const _)).abs
  have hPoint : ∀ᵐ z ∂μ, |q u z - m u| ≤
      |q v z - m v| + |q w₁ z - m w₁| + |q w₂ z - m w₂| := by
    filter_upwards [hAdd] with z hz
    rw [hm, hz]
    simp only [Pi.add_apply]
    rw [show q v z + q w₁ z + q w₂ z - (m v + m w₁ + m w₂) =
      (q v z - m v) + (q w₁ z - m w₁) + (q w₂ z - m w₂) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  refine ⟨hu, ?_⟩
  change (∫ z, |q u z - m u| ∂μ) ≤
    (∫ z, |q v z - m v| ∂μ) + (∫ z, |q w₁ z - m w₁| ∂μ) + (∫ z, |q w₂ z - m w₂| ∂μ)
  calc
    _ ≤ ∫ z, |q v z - m v| + |q w₁ z - m w₁| + |q w₂ z - m w₂| ∂μ :=
      integral_mono_ae (hInt u hu) (((hInt v hv).add (hInt w₁ h₁)).add (hInt w₂ h₂)) hPoint
    _ = _ := by
      have h12 : Integrable (fun z => |q v z - m v| + |q w₁ z - m w₁|) μ :=
        (hInt v hv).add (hInt w₁ h₁)
      rw [integral_add h12 (hInt w₂ h₂), integral_add (hInt v hv) (hInt w₁ h₁)]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
