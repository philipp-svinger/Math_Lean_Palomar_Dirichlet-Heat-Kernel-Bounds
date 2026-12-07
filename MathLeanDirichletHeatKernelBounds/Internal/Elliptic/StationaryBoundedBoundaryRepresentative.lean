/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCurvedPhysicalHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Topology.Order.Lattice

/-! A bounded stationary representative for a small-slope boundary problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- Keep the original stationary weak equation while choosing a globally
pointwise bounded representative continuous in the small boundary ball. -/
theorem stationary_bounded_boundary_representative_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∀ (K : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      (∀ x y a, K (x + a) (y + a) = K x y) →
    ∀ (Ω : Set (Space d)), IsOpen Ω →
    ∀ x₀ ∈ frontier Ω, ∀ (R : ℝ), 0 < R →
    ∀ (ν : Space d), ‖ν‖ = 1 →
    ∀ (g : Space d → ℝ), g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 1) →
      (∀ x ∈ ball (0 : Space d) 1, x₀ + R • x ∈ Ω ↔ g x < inner ℝ x ν) →
    ∀ (w f : Space d → ℝ),
      let I := Ioo (-(R ^ (2 * s))) (0 : ℝ)
      let D := Ω ∩ ball x₀ R
      let S := ball x₀ (R / 32)
      IsWeakSolution s (fun _ => K) I D (fun z => w z.2) (fun z => f z.2) →
      w =ᵐ[volume.restrict (ball x₀ R \ Ω)] 0 →
      ∀ (M T F : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ F →
      (∀ᵐ y ∂volume, |w y| ≤ M) →
      weightedTailNorm s w ≤ ENNReal.ofReal T →
      (∀ᵐ y ∂(volume.restrict D), |f y| ≤ F) →
      ∃ W : Space d → ℝ, w =ᵐ[volume] W ∧ ContinuousOn W S ∧
        (∀ x, |W x| ≤ M) ∧ (∀ x ∈ S, x ∉ Ω → W x = 0) ∧
        IsWeakSolution s (fun _ => K) I D (fun z => W z.2) (fun z => f z.2) := by
  obtain ⟨κ, C, hκ, hκs, hC, hHolder⟩ :=
    stationary_boundary_holder_on_physical_graph_exists (d := d) hs hs₁ hds hlower hupper
  intro K hK hTrans Ω hΩ x₀ hx₀ R hR ν hν g hg₀ hgLip hgSide w f I D S
    hw hZero M T F hM hT hF hBound hTail hf
  have hLocal : ∀ᵐ x ∂(volume.restrict (ball x₀ (R * (3 / 4)))), |w x| ≤ M :=
    ae_restrict_of_ae hBound
  obtain ⟨v, hvCont, hvAE, hvZero, _, _⟩ :=
    hHolder K hK hTrans Ω hΩ x₀ hx₀ R hR ν hν g hg₀ hgLip hgSide w f
      hw hZero M T F hM hT hF hLocal hTail hf
  let clip (y : ℝ) := max (-M) (min M y)
  have hClip (y : ℝ) (hy : |y| ≤ M) : clip y = y := by
    obtain ⟨hLo, hUp⟩ := abs_le.mp hy
    dsimp only [clip]
    rw [min_eq_right hUp, max_eq_right hLo]
  classical
  let W (x : Space d) := clip (if x ∈ S then v x else w x)
  have hW (x : Space d) (hx : x ∈ S) : W x = clip (v x) := by
    dsimp only [W]
    rw [ite_eq_left hx]
  have hCont : ContinuousOn W S := by
    have hClipV : ContinuousOn (fun x => clip (v x)) S :=
      continuousOn_const.sup (continuousOn_const.inf hvCont)
    exact hClipV.congr (fun x hx => hW x hx)
  have hWAE : w =ᵐ[volume] W := by
    have hvAE' : ∀ᵐ x ∂volume, x ∈ S → w x = v x :=
      (ae_restrict_iff' (isOpen_ball.measurableSet : MeasurableSet S)).mp hvAE
    filter_upwards [hvAE', hBound] with x hx hb
    change w x = clip (if x ∈ S then v x else w x)
    by_cases hxS : x ∈ S
    · rw [ite_eq_left hxS, ← hx hxS, hClip _ hb]
    · rw [ite_eq_right hxS, hClip _ hb]
  have hWBound (x : Space d) : |W x| ≤ M :=
    abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_left _ _)⟩
  have hWZero (x : Space d) (hx : x ∈ S) (hxΩ : x ∉ Ω) : W x = 0 := by
    rw [hW x hx, hvZero x hx hxΩ, hClip 0 (by rwa [abs_zero])]
  have hWeakEq : (fun z : SpaceTime d => w z.2) =ᵐ[volume.restrict (I ×ˢ univ)]
      (fun z : SpaceTime d => W z.2) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact Measure.quasiMeasurePreserving_snd.ae hWAE
  exact ⟨W, hWAE, hCont, hWBound, hWZero,
    IsWeakSolution.congr_ae s (fun _ => K) I D (fun z => w z.2) (fun z => W z.2)
      (fun z => f z.2) (fun z => f z.2) hw hWeakEq EventuallyEq.rfl⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
