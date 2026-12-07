/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceHolderRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceTimeIncrementEstimates
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientTimeIncrementDecay
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AncientTimeIncrement
import Mathlib.Tactic.Linarith

/-! Time independence for the ancient homogeneous flat Liouville problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

/-- Every ancient homogeneous half-space solution with sub-`2s` growth
has a continuous stationary representative. The time quotients satisfy
the same equation and the first flat estimate lowers their growth by
`s`. The second estimate gives spatial constancy of each quotient. -/
theorem ancient_flat_halfspace_stationary_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 ≤ γ) (hγ₂ : γ < 2 * s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (u : SpaceTime d → ℝ)
    (hu : ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R) u 0)
    (hZero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Iio 0 ×ˢ {x | inner ℝ x ν ≤ 0})] 0)
    (M : ℝ) (hM : 0 ≤ M)
    (hGrowth : ∀ R : ℝ, 1 ≤ R →
      eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal (M * R ^ γ)) :
    ∃ v : Space d → ℝ, Continuous v ∧
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ univ)] (fun z => v z.2) := by
  let H : Set (Space d) := {x | 0 < inner ℝ x ν}
  let E : Set (Space d) := {x | inner ℝ x ν ≤ 0}
  let A := Iio (0 : ℝ) ×ˢ (univ : Set (Space d))
  have hA : IsOpen A := isOpen_Iio.prod isOpen_univ
  have hE : IsClosed E := isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hHE : Hᶜ = E := by
    ext x
    change ¬ (0 < inner ℝ x ν) ↔ inner ℝ x ν ≤ 0
    exact not_lt
  have hZero' : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ Hᶜ)] 0 := by
    rwa [hHE]
  obtain ⟨C, hC, hLocal⟩ := ancient_flat_halfspace_holder_representative_exists hd hs hs₁
    hlower hupper hγ hγ₂
  obtain ⟨v, hv, hvZero, hvPair⟩ := hLocal K₀ hK htrans ν hν u hu hZero' M hM hGrowth
  have hvWeak : ∀ R : ℝ, 1 ≤ R → IsWeakSolution s (fun _ => K₀) (Ioo (-(R ^ (2 * s))) 0)
      (H ∩ ball (0 : Space d) R) v 0 := by
    intro R hR
    have hSub : Ioo (-(R ^ (2 * s))) 0 ×ˢ (univ : Set (Space d)) ⊆ A :=
      fun _ hz => ⟨hz.1.2, hz.2⟩
    exact IsWeakSolution.congr_ae s (fun _ => K₀) _ _ u v 0 0 (hu R hR)
      (ae_restrict_of_ae_restrict_of_subset hSub hv.2) EventuallyEq.rfl
  have hvZeroAE : v =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ E)] 0 := by
    filter_upwards [ae_restrict_mem (isOpen_Iio.measurableSet.prod hE.measurableSet)]
      with z hz
    exact hvZero z ⟨hz.1, mem_univ _⟩ hz.2
  let β := max 0 (γ - s)
  have hβ : 0 ≤ β := le_max_left _ _
  have hβ₂ : β < 2 * s := (max_lt hs (by linarith only [hγ₂])).trans (by linarith only [hs])
  obtain ⟨D, hD, hLocal'⟩ := ancient_flat_halfspace_holder_representative_exists hd hs hs₁
    hlower hupper hβ hβ₂
  obtain ⟨M', hM', hIncrGrowth⟩ :=
    ancient_halfspace_time_increment_growth_exists hs hC.le hM v hvPair
  have hIncrEstimate : ∀ τ ∈ Ioo (-1 : ℝ) 0, ∃ L : ℝ, ∀ R : ℝ, 1 ≤ R →
      ∀ t ∈ Ioo (-(R ^ (2 * s))) 0,
      ∀ x ∈ H ∩ ball (0 : Space d) R, ∀ y ∈ H ∩ ball (0 : Space d) R,
        |(v (t + τ, x) - v (t, x)) / |τ| ^ (1 / 2 : ℝ) -
          (v (t + τ, y) - v (t, y)) / |τ| ^ (1 / 2 : ℝ)| ≤
          L * (R ^ (γ - 2 * s) + R ^ (-s)) * ‖x - y‖ ^ s := by
    intro τ hτ
    let T : SpaceTime d → SpaceTime d := fun z => (z.1 + τ, z.2)
    let w : SpaceTime d → ℝ := fun z => (v (T z) - v z) / |τ| ^ (1 / 2 : ℝ)
    obtain ⟨hwWeak, hwZero⟩ := ancient_halfspace_time_increment_weak hd hs K₀ ν v
      hvWeak hvZeroAE τ hτ
    have hwZero' : w =ᵐ[(volume : Measure (SpaceTime d)).restrict (Iio 0 ×ˢ Hᶜ)] 0 := by
      rw [hHE]
      exact hwZero
    have hwGrowth := hIncrGrowth τ hτ (fun R hR => (hwWeak R hR).2.2.2.1)
    obtain ⟨q, hq, _, hqPair⟩ := hLocal' K₀ hK htrans ν hν w hwWeak hwZero' M' hM' hwGrowth
    have hT : Continuous T := (continuous_fst.add continuous_const).prodMk continuous_snd
    have hTA : MapsTo T A A := fun z hz => ⟨add_neg hz.1 hτ.2, hz.2⟩
    have hw : ContinuousOn w A :=
      ((hv.1.comp hT.continuousOn hTA).sub hv.1).div_const _
    have hwq := continuousRepresentative_unique hA ⟨hw, EventuallyEq.rfl⟩ hq
    have hwPair : ∀ R : ℝ, 1 ≤ R →
        let Q := Ioo (-(R ^ (2 * s) / 8)) 0 ×ˢ ball (0 : Space d) (R / 32)
        ∀ z ∈ Q, ∀ z' ∈ Q, |w z - w z'| ≤ D * M' * R ^ (β - s) *
          (‖z.2 - z'.2‖ ^ s + |z.1 - z'.1| ^ (1 / 2 : ℝ)) := by
      intro R hR Q z hz z' hz'
      rw [hwq (show z ∈ A from ⟨hz.1.2, mem_univ _⟩),
        hwq (show z' ∈ A from ⟨hz'.1.2, mem_univ _⟩)]
      exact hqPair R hR z hz z' hz'
    obtain ⟨L, hL⟩ := ancient_halfspace_spatial_pair_decay_exists hs hD.le hM' w hwPair
    exact ⟨L, fun R hR t ht x hx y hy => hL R hR t ht x hx.2 y hy.2⟩
  obtain ⟨profile, hProfile, hEq⟩ := ancient_eq_stationary_of_time_increment_pair_decay
    hs hγ₂ ν hν v hv.1 (fun t ht x hx => hvZero (t, x) ⟨ht, mem_univ _⟩ hx) hIncrEstimate
  exact ⟨profile, hProfile, hv.2.trans (hEq.aeEq_restrict hA.measurableSet)⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
