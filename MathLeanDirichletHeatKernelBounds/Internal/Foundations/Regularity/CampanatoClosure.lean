/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderClosure
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives

/-! Closure and representative estimates for Campanato bounds. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.CampanatoClosure

open MeasureTheory Set Metric
open scoped ENNReal
variable {d : ℕ}

/-- Genuine L¹ oscillation and size data give a public representative, its full
Hölder bound on the smaller closure (including terminal time), and the same
value as every other continuous representative at the fixed reference point. -/
theorem oscillation_to_closure_reference
    (hd : 0 < d) (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (hβone : β < 1) (hβs : β < 2 * s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (Tlo Thi a b ρ Rbox r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀) (htpast : Tlo + r₀ ^ (2 * s) < a)
    (htfuture : b < Thi) (hspace : ρ + r₀ < Rbox)
    (A₀ A L : Set (SpaceTime d)) (hA₀open : IsOpen A₀)
    (rSmall : ℝ) (hrSmall : 0 < rSmall)
    (hA₀cyl : A₀ = cylinder s D rSmall)
    (hA₀meas : MeasurableSet A₀)
    (hA₀fin : (volume : Measure (SpaceTime d)) A₀ ≠ ∞)
    (hA₀time₁ : ∀ z ∈ A₀, a ≤ z.1)
    (hA₀time₂ : ∀ z ∈ A₀, z.1 ≤ b)
    (hA₀space : ∀ z ∈ A₀, dist z.2 X ≤ ρ)
    (hA₀domain : ∀ z ∈ A₀, z.2 ∈ D)
    (hA₀A : A₀ ⊆ A)
    (θdensity : ℝ≥0∞) (hθdensitypos : θdensity ≠ 0)
    (hθdensityfin : θdensity ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ A₀,
      θdensity * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (θ R c C₀ C₁ η : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hη : 0 < η)
    (hC₀rate :
      (((1 / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
        1 / (c * θ ^ (d + 2 * s))) / θ ^ β) ≤ C₀)
    (hC₁rate : 2 * C₀ +
      2 * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c ≤ C₁)
    (hηcap : η ≤ (R / cylinderEnlargementFactor s) ^ β)
    (hL : ∀ z : A, centeredCylinder s D z.val.1 z.val.2 R ⊆ L)
    (hcommon : ∀ z w : A₀, (max z.val.1 w.val.1, z.val.2) ∈ A)
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (huRect : IntegrableOn u (Ioo Tlo Thi ×ˢ (D ∩ ball X Rbox)) volume)
    (huL : IntegrableOn u L volume)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hlower : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      c * r ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 r))
    (hosc : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 r,
        |u w - cylinderAverage s D z.val.1 z.val.2 r u| ∂volume) ≤
          M * r ^ (d + 2 * s + β))
    (hsize : (∫ w in L, |u w| ∂volume) ≤ N)
    (tRef : ℝ) (xRef : Space d) (hRef : (tRef, xRef) ∈ A₀) :
    ∃ (v w : SpaceTime d → ℝ),
      IsContinuousRepresentativeOn A₀ u v ∧
      ContinuousOn w (closure A₀) ∧ Set.EqOn w v A₀ ∧
      parabolicSupNorm (closure A₀) w ≤ parabolicSupNorm A₀ v ∧
      parabolicHolderSeminorm s β (closure A₀) w ≤
        parabolicHolderSeminorm s β A₀ v ∧
      parabolicHolderNorm s β (closure A₀) w ≤
        ENNReal.ofReal (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) +
        ENNReal.ofReal
          (max (C₁ * M)
            (2 * (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) / η)) ∧
      (∀ x ∈ D ∩ ball 0 rSmall,
        (0, x) ∈ closure A₀ ∧
        ENNReal.ofReal |w (0, x)| ≤ parabolicSupNorm A₀ v) ∧
      (∀ v' : SpaceTime d → ℝ, IsContinuousRepresentativeOn A₀ u v' →
        v' (tRef, xRef) = w (tRef, xRef)) := by
  obtain ⟨v, w, hrep, hwcont, hweq, hsup, hsemi, hnorm, htop⟩ :=
    HolderTools.smaller_cylinder_campanato_closure hd s β hs hβ hβone hβs D hD
      Tlo Thi a b ρ Rbox r₀ X hr₀ htpast htfuture hspace
      A₀ A L hA₀open rSmall hrSmall hA₀cyl hA₀meas hA₀fin hA₀time₁ hA₀time₂
      hA₀space hA₀domain hA₀A θdensity hθdensitypos hθdensityfin hden
      θ R c C₀ C₁ η hθ hθ1 hR hc hC₀ hC₁ hη
      hC₀rate hC₁rate hηcap hL hcommon u hmu huRect huL M N hM hN
      hlower hosc hsize
  refine ⟨v, w, hrep, hwcont, hweq, hsup, hsemi, hnorm, htop, ?_⟩
  intro v' hv'
  exact (continuousRepresentative_unique hA₀open hv' hrep hRef).trans (hweq hRef).symm

end MathLeanDirichletHeatKernelBounds.Internal.CampanatoClosure
