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
# Challenge File: Dirichlet heat kernel estimates for parabolic nonlocal equations

This file states Theorems 1.1(i), 1.1(ii), 1.2, and 1.3 from Philipp Svinger and Marvin Weidner,
*Dirichlet heat kernel estimates for parabolic nonlocal equations* (DOI 10.1016/j.matpur.2026.104024).

The paper treats symmetric, uniformly elliptic kernels that may depend on time and are locally
Hölder continuous in time and under simultaneous translations of both spatial arguments.
It proves sharp boundary Hölder regularity, a parabolic Hopf lemma, a higher-order boundary
Harnack estimate, and two-sided bounds for the Dirichlet heat kernel.

The file imports only Mathlib. The four theorem proofs are left as `sorry` here.
`Solution` supplies proofs under the same declaration names.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology

/-- The ambient Euclidean space of dimension `d`. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Space-time pairs `(t, x)` with `x` in the ambient space. -/
abbrev SpaceTime (d : ℕ) := ℝ × Space d

/-- A time-dependent interaction kernel taking values in the extended nonnegative reals. -/
abbrev Kernel (d : ℕ) := ℝ → Space d → Space d → ℝ≥0∞

variable {d : ℕ}

/-- The backward cylinder `(-R^(2s), 0) × (Ω ∩ B_R(0))` used in the local estimates. -/
def cylinder (s : ℝ) (Ω : Set (Space d)) (R : ℝ) : Set (SpaceTime d) :=
  Ioo (-(R ^ (2 * s))) 0 ×ˢ (Ω ∩ ball 0 R)

/-- Distance to the complement of `Ω`, which gives the distance to the boundary inside `Ω`. -/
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

/-- The bilinear energy associated with `K` at time `t`. -/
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

open scoped ContDiff in
/-- Square integrability of `φ` and `φt` on `I × ℝᵈ`, with `φt` the weak time
derivative of `φ` for almost every spatial point. -/
def HasWeakTimeDerivative (I : Set ℝ) (φ φt : SpaceTime d → ℝ) : Prop :=
  MemLp φ 2 (volume.restrict (I ×ˢ univ)) ∧
  MemLp φt 2 (volume.restrict (I ×ˢ univ)) ∧
  ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
    ∀ᵐ x : Space d,
      (∫ t in I, φ (t, x) * deriv η t) = -(∫ t in I, φt (t, x) * η t)

/-- The energy test class with weak time derivative `φt`. Test functions are compactly
supported in `I × ℝᵈ` and vanish almost everywhere on `I × Dᶜ`. -/
def IsWeakTestFunction (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) : Prop :=
  HasWeakTimeDerivative I φ φt ∧
  φ =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 ∧
  HasCompactSupport φ ∧ tsupport φ ⊆ I ×ˢ univ ∧
  (∫⁻ t in I, fractionalEnergy s univ univ (fun x ↦ φ (t, x))) < ∞

/-- The energy-class weak formulation of `∂ₜu - ℒₜu = f` on `I × D`, with the time
derivative moved onto the test function and the spatial term given by `energyForm`. -/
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

/-- A function continuous on `A` that agrees with `u` almost everywhere there. -/
def IsContinuousRepresentativeOn (A : Set (SpaceTime d))
    (u v : SpaceTime d → ℝ) : Prop :=
  ContinuousOn v A ∧ u =ᵐ[volume.restrict A] v

/-- `L²` convergence to `g` on compact subsets of `Ω` as `t` tends to zero from above. -/
def HasInitialTrace (Ω : Set (Space d)) (u : SpaceTime d → ℝ) (g : Space d → ℝ) : Prop :=
  ∀ A : Set (Space d), IsCompact A → A ⊆ Ω →
    Tendsto (fun t ↦ eLpNorm (fun x ↦ u (t, x) - g x) 2 (volume.restrict A))
      (𝓝[>] (0 : ℝ)) (𝓝 0)

/-- The nonnegative Dirichlet heat kernel starting at time zero. It vanishes when
either spatial argument lies outside `Ω` and represents the unique weak solution for each
`L²` initial datum. -/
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
argument. The stable factor on the diagonal is `t^(-d/(2s))`. -/
def heatKernelProfile (s : ℝ) (Ω : Set (Space d)) (t : ℝ) (x y : Space d) : ℝ :=
  (min 1 (boundaryDistance Ω x / t ^ (1 / (2 * s)))) ^ s *
    (min 1 (boundaryDistance Ω y / t ^ (1 / (2 * s)))) ^ s *
    (if x = y then t ^ (-(d : ℝ) / (2 * s))
     else min (t ^ (-(d : ℝ) / (2 * s))) (t / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))

/-- Paper Theorem 1.1(i). The weak solution has a representative with parabolic `C^s`
regularity up to the boundary on the closed half-cylinder. Its norm is controlled by the local
`L²` norm, the tail, and the source norm. -/
theorem theorem_1_1_i
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (hboundary : (0 : Space d) ∈ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (cylinder s univ 1) K →
      ∀ u f : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u f →
        u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f < ∞ →
        eLpNorm (tail s (1 / 2) 0 u) p (volume.restrict (Ioo (-1) 0)) < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn (cylinder s univ 1) u v ∧
          ContinuousOn v (closure (cylinder s Ω (1 / 2))) ∧
          parabolicHolderNorm s s (closure (cylinder s Ω (1 / 2))) v ≤
            ENNReal.ofReal C *
              (eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
                eLpNorm (tail s (1 / 2) 0 u) p (volume.restrict (Ioo (-1) 0)) +
                mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f) := by
  sorry

/-- Paper Theorem 1.1(ii), the parabolic Hopf lemma. For a nonnegative solution with
nonnegative source, positivity at a point in `Ω ∩ B_{1/2}(0)` at time `-(3/4)^(2s)` gives a lower
bound by a positive multiple of `d_Ω(x)^s` on the half-cylinder. The constant may depend on `u` and `f`. -/
theorem theorem_1_1_ii
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (hboundary : (0 : Space d) ∈ frontier Ω)
    (u f : SpaceTime d → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K →
      IsHolderKernelOn s σ Λ (cylinder s univ 1) K →
      IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u f →
      u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
      mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f < ∞ →
      eLpNorm (tail s (1 / 2) 0 u) p (volume.restrict (Ioo (-1) 0)) < ∞ →
      (∀ᵐ z ∂volume.restrict (cylinder s Ω 1), 0 ≤ f z) →
      (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), 0 ≤ u z) →
      ∃ v : SpaceTime d → ℝ,
        IsContinuousRepresentativeOn (cylinder s univ 1) u v ∧
        ((∃ x₀ ∈ Ω ∩ ball 0 (1 / 2),
            0 < v (-((3 / 4 : ℝ) ^ (2 * s)), x₀)) →
          ∀ z ∈ cylinder s Ω (1 / 2),
            C * boundaryDistance Ω z.2 ^ s ≤ v z) := by
  sorry

/-- Paper Theorem 1.2, the boundary Harnack estimate. The quotient of the two normalized
weak solutions has a parabolic `C^β` representative on the closed half-cylinder. The denominator
and its source are nonnegative, and the denominator is at least `c₀` at the earlier reference
point, at distance `δ` from the boundary. -/
theorem theorem_1_2
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (hboundary : (0 : Space d) ∈ frontier Ω)
    (β c₀ δ : ℝ) (hβ : 0 < β ∧ β ≤ σ)
    (hβqrp : β ≤ min (s - 2 * s * (q⁻¹).toReal - (d : ℝ) * (r⁻¹).toReal)
      (s - 2 * s * (p⁻¹).toReal)) (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (cylinder s univ 1) K →
      ∀ u₁ u₂ f₁ f₂ v₂ : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₁ f₁ →
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₂ f₂ →
        u₁ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        u₂ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        eLpNorm u₁ 2 (volume.restrict (cylinder s Ω 1)) +
          eLpNorm (tail s (1 / 2) 0 u₁) p (volume.restrict (Ioo (-1) 0)) +
          mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₁ ≤ 1 →
        eLpNorm u₂ 2 (volume.restrict (cylinder s Ω 1)) +
          eLpNorm (tail s (1 / 2) 0 u₂) p (volume.restrict (Ioo (-1) 0)) +
          mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₂ ≤ 1 →
        (∀ᵐ z ∂volume.restrict (cylinder s Ω 1), 0 ≤ f₂ z) →
        (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), 0 ≤ u₂ z) →
        IsContinuousRepresentativeOn (cylinder s Ω 1) u₂ v₂ →
        ∀ x₀ ∈ Ω ∩ ball 0 (1 / 2), boundaryDistance Ω x₀ = δ →
          c₀ ≤ v₂ (-((3 / 4 : ℝ) ^ (2 * s)), x₀) →
          ∃ v : SpaceTime d → ℝ,
            IsContinuousRepresentativeOn (cylinder s Ω (1 / 2)) (fun z ↦ u₁ z / u₂ z) v ∧
            ContinuousOn v (closure (cylinder s Ω (1 / 2))) ∧
            parabolicHolderNorm s β (closure (cylinder s Ω (1 / 2))) v ≤ ENNReal.ofReal C := by
  sorry

/-- Paper Theorem 1.3. On a bounded `C^{1,α}` domain, the Dirichlet heat kernel
starting at time zero is jointly continuous on `(0, 1) × Ω × Ω`. It is bounded above and
below by positive multiples of `heatKernelProfile`, including on the diagonal. -/
theorem theorem_1_3
    (s α σ «λ» Λ : ℝ) (Ω Ω' : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s) (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ)
    (hΩ : IsC1AlphaDomain α Ω) (hbounded : Bornology.IsBounded Ω)
    (hΩ' : IsOpen Ω') (hcompact : closure Ω ⊆ Ω') :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (Ioo 0 1 ×ˢ Ω') K →
      ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
        ContinuousOn
          (fun z : ℝ × Space d × Space d ↦ p z.1 z.2.1 z.2.2)
          (Ioo (0 : ℝ) 1 ×ˢ (Ω ×ˢ Ω)) ∧
        ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω,
          heatKernelProfile s Ω t x y / C ≤ p t x y ∧
          p t x y ≤ C * heatKernelProfile s Ω t x y := by
  sorry

end MathLeanDirichletHeatKernelBounds
