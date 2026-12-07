/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Definitions for the main theorems

These definitions specify the cylinders, kernels, weak solutions, and heat-kernel profile
used in Theorems 1.1–1.3. Pointwise conclusions use continuous representatives of weak
solutions. The mixed norms, tails, and parabolic Hölder norm take values in `ℝ≥0∞`.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology

/-- Euclidean `d`-space with its Euclidean norm and Lebesgue measure. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Space-time pairs `(t, x)` with `x` in the ambient space. -/
abbrev SpaceTime (d : ℕ) := ℝ × Space d

/-- A time-dependent interaction kernel taking values in the extended nonnegative reals. -/
abbrev Kernel (d : ℕ) := ℝ → Space d → Space d → ℝ≥0∞

variable {d : ℕ}

/-- The backward cylinder `(-R^(2s), 0) × (Ω ∩ B_R(0))` used in the local estimates. -/
def cylinder (s : ℝ) (Ω : Set (Space d)) (R : ℝ) : Set (SpaceTime d) :=
  Ioo (-(R ^ (2 * s))) 0 ×ˢ (Ω ∩ ball 0 R)

/-- The distance `d_Ω(x)` from `x` to the complement of `Ω`. -/
def boundaryDistance (Ω : Set (Space d)) (x : Space d) : ℝ :=
  infDist x Ωᶜ

/-- An open connected domain with local `C^{1,α}` defining functions of nonzero gradient. -/
def IsC1AlphaDomain (α : ℝ) (Ω : Set (Space d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧
  ∀ x ∈ frontier Ω, ∃ R > 0, ∃ ρ : Space d → ℝ,
    ContDiffOn ℝ 1 ρ (ball x R) ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
    (∃ C : ℝ≥0, HolderOnWith C α.toNNReal (fderiv ℝ ρ) (ball x R)) ∧
    ∀ y ∈ ball x R, y ∈ Ω ↔ ρ y < 0

/-- A measurable symmetric kernel comparable to `‖x - y‖^(-d - 2s)` off the diagonal. -/
def IsEllipticKernel (s «λ» Λ : ℝ) (K : Kernel d) : Prop :=
  Measurable (fun z : ℝ × Space d × Space d ↦ K z.1 z.2.1 z.2.2) ∧
  (∀ t x y, K t x y = K t y x) ∧
  ∀ t x y, x ≠ y →
    ENNReal.ofReal («λ» / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤ K t x y ∧
    K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))

/-- Parabolic Hölder control of the kernel under a time shift and a common translation
of both spatial arguments. The set `A` restricts the unshifted points only. -/
def IsHolderKernelOn (s σ Λ : ℝ) (A : Set (SpaceTime d)) (K : Kernel d) : Prop :=
  ∀ t x y, (t, x) ∈ A → (t, y) ∈ A → x ≠ y →
    ∀ τ ∈ Ioc (-1 : ℝ) 0, ∀ h ∈ ball (0 : Space d) 1,
      |(K (t + τ) (x + h) (y + h)).toReal - (K t x y).toReal| ≤
        Λ * (‖h‖ ^ σ + |τ| ^ (σ / (2 * s))) / ‖x - y‖ ^ ((d : ℝ) + 2 * s)

/-- The mixed norm `L^q(I; L^r(D))`, allowing either exponent to be infinite. -/
def mixedLpNorm (q r : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t ↦ eLpNorm (fun x ↦ u (t, x)) r (volume.restrict D)) q
    (volume.restrict I)

/-- The weighted contribution of `u(t, ·)` outside `B_R(x₀)`, scaled by `R^(2s)`. -/
def tail (s R : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (R ^ (2 * s)) *
    ∫⁻ y in (ball x₀ R)ᶜ,
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))

/-- The weighted `L¹` norm used to control the behavior of a spatial function at infinity. -/
def weightedTailNorm (s : ℝ) (v : Space d → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (|v y| / (1 + ‖y‖) ^ ((d : ℝ) + 2 * s))

/-- The squared fractional seminorm over pairs in `U` with at least one point in `D`. -/
def fractionalEnergy (s : ℝ) (D U : Set (Space d)) (v : Space d → ℝ) : ℝ≥0∞ :=
  ∫⁻ z in (U ×ˢ U) \ (Dᶜ ×ˢ Dᶜ),
    ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s))

/-- The bilinear form `ℰ_t(v,w) = (1/2) ∫∫ (v(x)-v(y))(w(x)-w(y)) K(t,x,y)`. -/
def energyForm (K : Kernel d) (t : ℝ) (v w : Space d → ℝ) : ℝ :=
  (1 / 2) * ∫ x, ∫ y, (v x - v y) * (w x - w y) * (K t x y).toReal

/-- The supremum norm plus the joint Hölder seminorm with time exponent `β/(2s)`
and space exponent `β`. -/
def parabolicHolderNorm (s β : ℝ) (A : Set (SpaceTime d))
    (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  (⨆ z : A, ENNReal.ofReal |u z|) +
    ⨆ z : A, ⨆ w : A, ENNReal.ofReal
      (|u z - u w| / (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
        ‖z.val.2 - w.val.2‖ ^ β))

-- Real division assigns zero to the coincident-point summand in the Hölder seminorm and energy.

open scoped ContDiff in
/-- Square integrability of `φ` and `φt` on `I × ℝᵈ`, with `φt` the weak time
derivative of `φ` for almost every spatial point. -/
def HasWeakTimeDerivative (I : Set ℝ) (φ φt : SpaceTime d → ℝ) : Prop :=
  MemLp φ 2 (volume.restrict (I ×ˢ univ)) ∧
  MemLp φt 2 (volume.restrict (I ×ˢ univ)) ∧
  ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
    ∀ᵐ x : Space d,
      (∫ t in I, φ (t, x) * deriv η t) = -(∫ t in I, φt (t, x) * η t)

/-- The energy test class with weak time derivative `φt`. Test functions have finite
time-integrated fractional energy, are compactly supported in `I × ℝᵈ`, and vanish
almost everywhere on `I × Dᶜ`. -/
def IsWeakTestFunction (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) : Prop :=
  HasWeakTimeDerivative I φ φt ∧
  φ =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 ∧
  HasCompactSupport φ ∧ tsupport φ ⊆ I ×ˢ univ ∧
  (∫⁻ t in I, fractionalEnergy s univ univ (fun x ↦ φ (t, x))) < ∞

/-- The energy-class weak formulation of `∂ₜu - ℒₜu = f` on `I × D`, with the time
derivative moved onto the test function and the spatial term given by `energyForm`.
See the weak-solution definition in Section 2. -/
def IsWeakSolution (s : ℝ) (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) : Prop :=
  IsOpen I ∧ IsOpen D ∧ Bornology.IsBounded D ∧
  AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) ∧
  AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) ∧
  mixedLpNorm ∞ 2 I D u < ∞ ∧ mixedLpNorm 2 2 I D u < ∞ ∧
  (∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
    (∫⁻ t in I, fractionalEnergy s D U (fun x ↦ u (t, x))) < ∞) ∧
  (∫⁻ t in I, weightedTailNorm s (fun x ↦ u (t, x))) < ∞ ∧
  ∀ φ φt, IsWeakTestFunction s I D φ φt →
    Integrable (fun z ↦ u z * φt z) (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z ↦ f z * φ z) (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z : ℝ × Space d × Space d ↦
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) ∧
    -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
        (∫ t in I, energyForm K t (fun x ↦ u (t, x)) (fun x ↦ φ (t, x))) =
      ∫ t in I, ∫ x in D, f (t, x) * φ (t, x)

/-- A continuous function `v` on `A` representing the almost-everywhere class of `u`. -/
def IsContinuousRepresentativeOn (A : Set (SpaceTime d))
    (u v : SpaceTime d → ℝ) : Prop :=
  ContinuousOn v A ∧ u =ᵐ[volume.restrict A] v

/-- Attainment of initial datum `g` as `t → 0+` in `L²` on every compact subset of `Ω`. -/
def HasInitialTrace (Ω : Set (Space d)) (u : SpaceTime d → ℝ) (g : Space d → ℝ) : Prop :=
  ∀ A : Set (Space d), IsCompact A → A ⊆ Ω →
    Tendsto (fun t ↦ eLpNorm (fun x ↦ u (t, x) - g x) 2 (volume.restrict A))
      (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- The Dirichlet heat kernel starting at time zero. For `0 < t < 1` it is nonnegative
and vanishes when either spatial argument lies outside `Ω`. It represents the unique
weak solution with zero exterior data for each `L²` initial datum. See Proposition 9.1. -/
def IsDirichletHeatKernel (s : ℝ) (K : Kernel d) (Ω : Set (Space d))
    (p : ℝ → Space d → Space d → ℝ) : Prop :=
  Measurable (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, 0 ≤ p t x y) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, x ∉ Ω ∨ y ∉ Ω → p t x y = 0) ∧
  ∀ g : Space d → ℝ, MemLp g 2 (volume.restrict Ω) →
    let u : SpaceTime d → ℝ := fun z ↦ ∫ y in Ω, p z.1 z.2 y * g y
    (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      Integrable (fun y ↦ p t x y * g y) (volume.restrict Ω)) ∧
    IsWeakSolution s K (Ioo 0 1) Ω u 0 ∧ HasInitialTrace Ω u g ∧
    ∀ v : SpaceTime d → ℝ, IsWeakSolution s K (Ioo 0 1) Ω v 0 →
      v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ωᶜ)] 0 → HasInitialTrace Ω v g →
      v =ᵐ[volume.restrict (Ioo (0 : ℝ) 1 ×ˢ univ)] u

open Classical in
/-- The stable heat-kernel profile multiplied by a boundary factor for each spatial
argument. The stable factor on the diagonal is `t^(-d/(2s))`. See Theorem 1.3. -/
def heatKernelProfile (s : ℝ) (Ω : Set (Space d)) (t : ℝ) (x y : Space d) : ℝ :=
  (min 1 (boundaryDistance Ω x / t ^ (1 / (2 * s)))) ^ s *
    (min 1 (boundaryDistance Ω y / t ^ (1 / (2 * s)))) ^ s *
    (if x = y then t ^ (-(d : ℝ) / (2 * s))
     else min (t ^ (-(d : ℝ) / (2 * s))) (t / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))

end MathLeanDirichletHeatKernelBounds
