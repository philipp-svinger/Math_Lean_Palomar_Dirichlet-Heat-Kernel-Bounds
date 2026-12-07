/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcess
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExcessIteration
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation

/-! Iterate the quotient excess at the exact source power, then restrict its local mass. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The Morrey bound and forcing exponent give an error of order `p + β`
in the Campanato recurrence at ratio `1/128`. -/
theorem barrier_quotient_excess_geometric_decay_exists
    {p σ β ε γ A B : ℝ} (hp : 0 < p) (hβ : 0 < β) (hβε : β < ε)
    (hγ : p + β ≤ γ) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (R₀ N : ℝ), 0 < R₀ → R₀ ≤ 1 → 0 ≤ N →
      ∀ (X Φ : ℝ → ℝ),
        (∀ R, 0 < R → 0 ≤ X R) →
        (∀ R, 0 < R → R ≤ R₀ → Φ R ≤ B * R ^ (p - (σ - β)) * N) →
        (∀ R, 0 < R → R ≤ R₀ → ∀ m : ℕ,
          let q := ((128 : ℝ)⁻¹) ^ m
          X (q * R) ≤ A * (q ^ (p + ε) * X R + R ^ σ * Φ R + R ^ γ * N)) →
        ∀ R, 0 < R → R ≤ R₀ → ∀ m : ℕ,
          let ρ := ((128 : ℝ)⁻¹) ^ m * R
          X ρ ≤ C * (X R / R ^ (p + β) + N) * ρ ^ (p + β) := by
  obtain ⟨η, C₀, hη, hC₀, hIter⟩ := geometricScaleIteration A (p + ε) (p + β) 128
    hA (add_pos hp hβ) (by linarith only [hβε]) (by norm_num)
  let D := A * (B + 1)
  let C := C₀ * (1 + D)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R₀ N hR₀ hR₀₁ hN X Φ hPos hMorrey hStep
  have hRec : ∀ R, 0 < R → R ≤ R₀ → ∀ m : ℕ,
      X (((128 : ℝ)⁻¹) ^ m * R) ≤
        A * (((128 : ℝ)⁻¹) ^ ((m : ℝ) * (p + ε)) + 0) * X R +
          (D * N) * R ^ (p + β) := by
    intro R hR hRR₀ m
    let θ := (128 : ℝ)⁻¹
    have hθ : 0 ≤ θ := by dsimp only [θ]; positivity
    have hPow : (θ ^ m) ^ (p + ε) = θ ^ ((m : ℝ) * (p + ε)) := by
      rw [← Real.rpow_natCast θ m, ← Real.rpow_mul hθ]
    have hRpow : R ^ σ * R ^ (p - (σ - β)) = R ^ (p + β) := by
      rw [← Real.rpow_add hR, show σ + (p - (σ - β)) = p + β by ring]
    have hΦ := mul_le_mul_of_nonneg_left (hMorrey R hR hRR₀) (Real.rpow_nonneg hR.le σ)
    have hForce := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hR (hRR₀.trans hR₀₁) hγ) hN
    calc
      _ ≤ A * ((θ ^ m) ^ (p + ε) * X R + R ^ σ * Φ R + R ^ γ * N) := hStep R hR hRR₀ m
      _ ≤ A * ((θ ^ m) ^ (p + ε) * X R + R ^ σ * (B * R ^ (p - (σ - β)) * N) +
          R ^ (p + β) * N) := mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add le_rfl hΦ) hForce) hA.le
      _ = _ := by
        rw [hPow, add_zero, show R ^ σ * (B * R ^ (p - (σ - β)) * N) =
          B * (R ^ σ * R ^ (p - (σ - β))) * N by ring, hRpow]
        dsimp only [D, θ]
        ring
  intro R hR hRR₀ m ρ
  have h := hIter (D * N) R₀ X 0 (mul_nonneg hD.le hN) hR₀ le_rfl hη.le hPos hRec R hR hRR₀ m
  have hX : 0 ≤ X R / R ^ (p + β) :=
    div_nonneg (hPos R hR) (Real.rpow_nonneg hR.le _)
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  refine h.trans ?_
  calc
    _ ≤ C₀ * ((1 + D) * (X R / R ^ (p + β)) + (1 + D) * N) * ρ ^ (p + β) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_left hX (le_add_of_nonneg_right hD.le))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hN)) hC₀.le)
        (Real.rpow_nonneg hρ.le _)
    _ = _ := by dsimp only [C]; ring

/-- At comparable intermediate radii the actual quotient mass is controlled
by twice the larger cylinder's centered mass. -/
theorem barrier_quotient_mass_le_twice_of_radius_le
    {d : ℕ} (hd : 0 < d) {s ρ R : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) (ψ : Space d → ℝ) (u : SpaceTime d → ℝ)
    (hq : IntegrableOn (fun z => u z / ψ z.2) (centeredCylinder s Ω t₀ x₀ R) volume) :
    barrierQuotientMass s Ω t₀ x₀ ψ u ρ ≤ 2 * barrierQuotientMass s Ω t₀ x₀ ψ u R := by
  let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
  let q (z : SpaceTime d) := u z / ψ z.2
  let c := cylinderAverage s Ω t₀ x₀ R q
  let μ := (volume : Measure (SpaceTime d)).restrict (Q ρ)
  let ν := (volume : Measure (SpaceTime d)).restrict (Q R)
  have hR := hρ.trans_le hρR
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ ρ x₀ hρ Ω)
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (centeredCylinder_volume_ne_top hd s t₀ R x₀ hR Ω)
  have hSub := centeredCylinder_mono (D := Ω) (t₀ := t₀) (x₀ := x₀) hs hρ hρR
  have hLocal := integral_abs_sub_average_le_twice_abs_sub_const μ q (hq.mono_set hSub) c
  have hParent : (∫ z, |q z - c| ∂μ) ≤ ∫ z, |q z - c| ∂ν :=
    setIntegral_mono_set (hq.sub (integrable_const c)).abs
      (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hx => hSub hx)
  exact hLocal.trans (mul_le_mul_of_nonneg_left hParent (by norm_num))

/-- A geometric quotient excess bound gives the same all-radius power for
the unnormalized local mass, with every smaller cylinder's own mean. -/
theorem barrier_quotient_mass_all_radii_of_geometric_decay
    {d : ℕ} (hd : 0 < d) {s θ γ R N : ℝ}
    (hs : 0 < s) (hθ : 0 < θ) (hθ₁ : θ < 1) (hγ : 0 ≤ γ) (hR : 0 < R) (hN : 0 ≤ N)
    (Ω : Set (Space d)) (t₀ : ℝ) (x₀ : Space d) (ψ : Space d → ℝ) (u : SpaceTime d → ℝ)
    (hq : IntegrableOn (fun z => u z / ψ z.2) (centeredCylinder s Ω t₀ x₀ R) volume)
    (hDecay : ∀ m : ℕ,
      let r := θ ^ m * R
      barrierQuotientExcess s Ω t₀ x₀ ψ u r (r / 128) ≤ N * r ^ γ) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ R →
      barrierQuotientMass s Ω t₀ x₀ ψ u ρ ≤ (2 * θ⁻¹ ^ γ) * N * ρ ^ γ := by
  intro ρ hρ hρR
  obtain ⟨m, h₁, h₂, h₃⟩ := exists_geometric_radius_bracket hθ hθ₁ hρ hρR
  let r := θ ^ m * R
  have hr := hρ.trans_le h₁
  have hℓ : 0 < max r (boundaryDistance Ω x₀) := hr.trans_le (le_max_left _ _)
  have hMass : barrierQuotientMass s Ω t₀ x₀ ψ u r ≤
      barrierQuotientExcess s Ω t₀ x₀ ψ u r (r / 128) :=
    le_add_of_nonneg_right (by positivity)
  have h := barrier_quotient_mass_le_twice_of_radius_le hd hs hρ h₁ Ω t₀ x₀ ψ u
    (hq.mono_set (centeredCylinder_mono hs hr h₃))
  have hPow := Real.rpow_le_rpow hr.le h₂ hγ
  calc
    _ ≤ 2 * (N * r ^ γ) :=
      h.trans (mul_le_mul_of_nonneg_left (hMass.trans (hDecay m)) (by norm_num))
    _ ≤ 2 * (N * (ρ / θ) ^ γ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow hN) (by norm_num)
    _ = _ := by rw [Real.div_rpow hρ.le hθ.le, Real.inv_rpow hθ.le, div_eq_mul_inv]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
