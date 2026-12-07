/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceSubcriticalLiouville
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicMovingDomainWeakLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryAncientHalfspaceData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MovingHalfspaceExterior
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ProperLocalHolderCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicModulusContinuity

/-! The subcritical stationary blow-up contradiction on moving domains. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-- A stationary sequence with uniform growth below order `2s` has a
nonzero natural-energy half-space limit if its unit-ball height persists. -/
theorem exists_stationary_moving_halfspace_limit
    {d : ℕ} (hd : 0 < d) {s lower upper β α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s) (hα : 0 < α)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (Ω : ℕ → Set (Space d)) (hΩ : ∀ n, IsOpen (Ω n))
    (hCapture : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
      ∀ᶠ n in atTop, A ⊆ Ω n)
    (hExcl : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (w f : ℕ → Space d → ℝ)
    {G a : ℝ} (hG : 0 ≤ G) (ha : 0 < a)
    (hGrowth : ∀ n x, |w n x| ≤ G * (1 + ‖x‖ ^ β))
    (hHolder : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |w n x - w n y| ≤ C * ‖x - y‖ ^ α)
    (hLower : ∀ᶠ n in atTop, ∃ x ∈ closedBall (0 : Space d) 1, a ≤ |w n x|)
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (heLim : Tendsto e atTop (𝓝 0)) :
    let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
    let B (R : ℝ) := ball (0 : Space d) R
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R)
        (fun z => w n z.2) (fun z => f n z.2)) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      (fun z : SpaceTime d => w n z.2) =ᵐ[volume.restrict (I R ×ˢ (B R \ Ω n))] 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (Ω n ∩ B R)),
        |f n z.2| ≤ e n) → ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞) (v : Space d → ℝ),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a, Kinf (x + a) (y + a) = Kinf x y) ∧
      Continuous v ∧ v ≠ 0 ∧
      (∀ A : Set (Space d), IsCompact A → TendstoUniformlyOn (fun n => w (σ n)) v atTop A) ∧
      (∀ x, |v x| ≤ G * (1 + ‖x‖ ^ β)) ∧
      (∀ x, inner ℝ x ν ≤ 0 → v x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      ∀ R : ℝ, 0 < R → ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro I B hWeak hZero heBound
  have hBounds (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ closedBall (0 : Space d) R, |w n x| ≤ C) ∧
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |w n x - w n y| ≤ C * ‖x - y‖ ^ α := by
    obtain ⟨L, hL, hMod⟩ := hHolder R hR
    let C := max L (G * (1 + R ^ β))
    refine ⟨C, hL.trans (le_max_left _ _), hMod.mono fun n hn => ⟨?_, ?_⟩⟩
    · intro x hx
      have hx' := mem_closedBall_zero_iff.mp hx
      exact (hGrowth n x).trans ((mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (Real.rpow_le_rpow (norm_nonneg _) hx' hβ₀)) hG).trans
        (le_max_right _ _))
    · intro x hx y hy
      exact (hn x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨wInf, hwInf, σ, hσ, _, hUniform⟩ :=
    exists_proper_locally_uniform_subsequence_of_eventual_holder_bounds hα w hBounds
  have hσT : Tendsto σ atTop atTop := hσ.tendsto_atTop
  let U (n : ℕ) (z : SpaceTime d) := w (σ n) z.2
  let F (n : ℕ) (z : SpaceTime d) := f (σ n) z.2
  let V (z : SpaceTime d) := wInf z.2
  have hV : Continuous V := hwInf.comp continuous_snd
  have hPoint (x : Space d) : Tendsto (fun n => w (σ n) x) atTop (𝓝 (wInf x)) :=
    (hUniform {x} isCompact_singleton).tendsto_at (by simp)
  have hConv (R : ℝ) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        Tendsto (fun n => U n z) atTop (𝓝 (V z)) :=
    Eventually.of_forall fun z => hPoint z.2
  obtain ⟨_, KInf, _, hKInf, hTransInf, hStability⟩ :=
    Variational.exists_parabolic_moving_domain_weak_halfspace_limit hd hs hs₁ hds hlower hupper
      (Kn ∘ σ) (fun n => hK (σ n)) (fun n => htrans (σ n))
  have hWeakInf := hStability ν hν (Ω ∘ σ) (fun n => hΩ (σ n))
    (fun A hA hAH => hσT.eventually (hCapture A hA hAH)) U F V
    (fun R hR => hσT.eventually (hWeak R hR))
    (fun R hR => hσT.eventually (hZero R hR))
    (fun _ _ => hV.aestronglyMeasurable) (fun R _ => hConv R)
    β hβ₀ hβ₂ (fun _ => G) (fun _ _ => hG)
    (fun _ _ => Eventually.of_forall fun n => Eventually.of_forall fun z => hGrowth (σ n) z.2)
    (e ∘ σ) (fun n => he (σ n)) (heLim.comp hσT)
    (fun R hR => hσT.eventually (heBound R hR))
  have hUCont (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ContinuousOn (U n) (I R ×ˢ B R) := by
    obtain ⟨C, hC, hMod⟩ := hHolder R (zero_lt_one.trans_le hR)
    filter_upwards [hσT.eventually hMod] with n hn
    refine continuousOn_of_parabolic_modulus hα (by norm_num : (0 : ℝ) < 1) (C := C) ?_
    intro z hz z' hz'
    exact (hn z.2 (ball_subset_closedBall hz.2) z'.2 (ball_subset_closedBall hz'.2)).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) hC)
  have hZeroInf := Variational.ancient_moving_halfspace_exterior_ae_zero hs ν hν (Ω ∘ σ) U V
    (fun A hA hAH => hσT.eventually (hExcl A hA hAH)) hUCont
    (fun R hR => hσT.eventually (hZero R hR)) hV.continuousOn (fun z _ => hPoint z.2)
  obtain ⟨hZeroV, hEnergyV, _, hFormV⟩ :=
    Variational.stationary_ancient_caps_natural_halfspace_data
      hs KInf ν hν wInf hwInf hWeakInf hZeroInf
  have hNonzero : wInf ≠ 0 := by
    intro hVanishing
    have hSmall := Metric.tendstoUniformlyOn_iff.mp
      (hUniform (closedBall (0 : Space d) 1) (isCompact_closedBall _ _)) a ha
    have hLarge := hσT.eventually hLower
    obtain ⟨n, hn, x, hx, hax⟩ := (hSmall.and hLarge).exists
    have hdx := hn x hx
    rw [hVanishing, Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg] at hdx
    exact (not_lt_of_ge hax) hdx
  refine ⟨σ, KInf, wInf, hσ, hKInf, hTransInf, hwInf, hNonzero, hUniform, ?_,
    hZeroV, hEnergyV, hFormV⟩
  intro x
  exact le_of_tendsto (hPoint x).abs (Eventually.of_forall fun n => hGrowth (σ n) x)

/-- With common growth strictly below order (s), a stationary sequence
flattening to a half-space cannot retain a positive unit-ball size.
The limiting kernel and the complete weak equation are extracted together. -/
theorem stationary_subcritical_moving_sequence_false
    {d : ℕ} (hd : 0 < d) {s lower upper β α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 ≤ β) (hβ : β < s) (hα : 0 < α)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (Ω : ℕ → Set (Space d)) (hΩ : ∀ n, IsOpen (Ω n))
    (hCapture : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
      ∀ᶠ n in atTop, A ⊆ Ω n)
    (hExcl : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (w f : ℕ → Space d → ℝ)
    {G a : ℝ} (hG : 0 ≤ G) (ha : 0 < a)
    (hGrowth : ∀ n x, |w n x| ≤ G * (1 + ‖x‖ ^ β))
    (hHolder : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |w n x - w n y| ≤ C * ‖x - y‖ ^ α)
    (hLower : ∀ᶠ n in atTop, ∃ x ∈ closedBall (0 : Space d) 1, a ≤ |w n x|)
    (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (heLim : Tendsto e atTop (𝓝 0)) :
    let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
    let B (R : ℝ) := ball (0 : Space d) R
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R)
        (fun z => w n z.2) (fun z => f n z.2)) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      (fun z : SpaceTime d => w n z.2) =ᵐ[volume.restrict (I R ×ˢ (B R \ Ω n))] 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (Ω n ∩ B R)),
        |f n z.2| ≤ e n) → False := by
  intro I B hWeak hZero heBound
  have hβ₂ : β < 2 * s := hβ.trans (by linarith only [hs])
  obtain ⟨_, Kinf, v, -, hKinf, hTransInf, hv, hNonzero, -, hGrowthV, hExteriorV, hEnergyV,
    hFormV⟩ :=
    exists_stationary_moving_halfspace_limit hd hs hs₁ hds hlower hupper hβ₀ hβ₂ hα
      ν hν Ω hΩ hCapture hExcl Kn hK htrans w f hG ha hGrowth hHolder hLower e he heLim
      hWeak hZero heBound
  exact hNonzero (flat_halfspace_subcritical_liouville hd hs hs₁ hlower hupper hβ₀ hβ
    Kinf hKinf hTransInf ν hν v hv hEnergyV hExteriorV hFormV G hG hGrowthV)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
