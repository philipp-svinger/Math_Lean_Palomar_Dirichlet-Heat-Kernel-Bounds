/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionLimitContradiction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionProfileCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RescaledBarrierGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicExpansionTerminalLimit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicModulusContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MovingHalfspaceExterior
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicLimitGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicMovingDomainWeakLimit
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryAncientHalfspaceData
import Mathlib.Tactic.Linarith

/-! The common profile and kernel limits in the parabolic projection argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private theorem barrier_dilation_pointwise_le
    {d : ℕ} {s P r : ℝ} (hr : 0 < r) (ψ : Space d → ℝ) (hψ₀ : ψ 0 = 0)
    (hψ : ∀ x y : Space d, |ψ x - ψ y| ≤ P * ‖x - y‖ ^ s)
    (x : Space d) : |ψ (r • x) / r ^ s| ≤ P * ‖x‖ ^ s := by
  have hPow := Real.rpow_pos_of_pos hr s
  rw [abs_div, abs_of_pos hPow, div_le_iff₀ hPow]
  have h := hψ (r • x) 0
  rw [hψ₀, sub_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
    Real.mul_rpow hr.le (norm_nonneg _), mul_left_comm P, mul_comm (r ^ s)] at h
  exact h

private theorem barrier_limit_essential_growth
    {d : ℕ} {s P : ℝ} (hs : 0 < s) (hP : 0 ≤ P)
    (φ : Space d → ℝ) (hφ : Continuous φ) (hBound : ∀ x, |φ x| ≤ P * ‖x‖ ^ s)
    (R : ℝ) :
    eLpNorm φ ∞ (volume.restrict (ball (0 : Space d) R)) ≤ ENNReal.ofReal (P * R ^ s) := by
  rw [eLpNorm_exponent_top hφ.aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space d))) measurableSet_ball] with x hx
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal ((hBound x).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hx).le
      hs.le) hP))

/-- The normalized residual and the actual dilated barrier lead to a
contradiction when both have the cap equations, the profiles have the
local compactness bounds, and the projection has its exact invariants. -/
theorem parabolic_expansion_profile_sequence_false_of_exponents
    {d : ℕ} (hd : 0 < d) {s lower upper ε κ μ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hε : 0 < ε) (hεs : ε < s)
    (hκ : 0 < κ) (hμ : 0 < μ)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (Ω : ℕ → Set (Space d)) (hΩ : ∀ n, IsOpen (Ω n))
    (hCapture : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
      ∀ᶠ n in atTop, A ⊆ Ω n)
    (hExcl : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ψ : ℕ → Space d → ℝ) (v f : ℕ → SpaceTime d → ℝ)
    {P M a m b : ℝ} (hP : 0 ≤ P) (hM : 0 < M) (ha : 0 < a) (hm : 0 < m) (hb : 0 < b)
    (hψ₀ : ∀ n, ψ n 0 = 0)
    (hψ : ∀ n, ∀ x y : Space d, |ψ n x - ψ n y| ≤ P * ‖x - y‖ ^ s)
    (hMass : ∀ᶠ n in atTop, ∃ A : Set (Space d),
      MeasurableSet A ∧ A ⊆ ball (0 : Space d) (r n) ∧
      b * r n ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r n ^ s ≤ ψ n x)
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ μ)) :
    let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
    let B (R : ℝ) := ball (0 : Space d) R
    let p (n : ℕ) (x : Space d) := ψ n (r n • x) / r n ^ s
    let U (n : ℕ) (z : SpaceTime d) := p n z.2
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R) (v n) (f n) ∧
      IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R) (U n) 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      v n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (B R \ Ω n))] 0 ∧
      U n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (B R \ Ω n))] 0) →
    ∀ G : ℝ → ℝ, (∀ R : ℝ, 1 ≤ R → 0 ≤ G R) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        |v n z| ≤ G R * (1 + ‖z.2‖ ^ (s + ε))) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ B R),
        |v n z| ≤ M * R ^ (s + ε)) →
    ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (Ω n ∩ B R)),
        |f n z| ≤ e n) →
    (∀ᶠ n in atTop, (∫ t in Ioo (-1 : ℝ) 0, ∫ x in B 1, v n (t, x) * p n x) = 0) →
    (∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (v n) ∞
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ B 1))) → False := by
  intro I B p U hWeak hZero G hG hHeight hSharp e he heLim heBound hOrth hLower
  obtain ⟨σ, V, φ, hσ, hV, hφ, hVlim, hφlim⟩ :=
    exists_parabolic_expansion_common_profile_subsequence_of_exponents
      hs hκ hμ hP v hLocal r hr ψ hψ₀ hψ
  have hσT : Tendsto σ atTop atTop := hσ.tendsto_atTop
  let Φ (z : SpaceTime d) := φ z.2
  have hΦ : Continuous Φ := hφ.comp continuous_snd
  have hVPoint (z : SpaceTime d) (hz : z.1 < 0) :
      Tendsto (fun n => v (σ n) z) atTop (𝓝 (V z)) :=
    (hVlim {z} isCompact_singleton (singleton_subset_iff.mpr ⟨hz.le, trivial⟩)).tendsto_at (by simp)
  have hφPoint (x : Space d) :
      Tendsto (fun n => p (σ n) x) atTop (𝓝 (φ x)) :=
    (hφlim {x} isCompact_singleton).tendsto_at (by simp)
  have hΦPoint (z : SpaceTime d) :
      Tendsto (fun n => U (σ n) z) atTop (𝓝 (Φ z)) := hφPoint z.2
  have hVConv (R : ℝ) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        Tendsto (fun n => v (σ n) z) atTop (𝓝 (V z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    exact hVPoint z hz.1.2
  have hΦConv (R : ℝ) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        Tendsto (fun n => U (σ n) z) atTop (𝓝 (Φ z)) :=
    Eventually.of_forall hΦPoint
  have hPHeight (n : ℕ) (x : Space d) : |p (σ n) x| ≤ P * ‖x‖ ^ s :=
    barrier_dilation_pointwise_le (hr (σ n)) (ψ (σ n)) (hψ₀ (σ n)) (hψ (σ n)) x
  have hUHeight (R : ℝ) : ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        |U (σ n) z| ≤ P * (1 + ‖z.2‖ ^ s) :=
    Eventually.of_forall fun n => Eventually.of_forall fun z => (hPHeight n z.2).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hP)
  have hVCont (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ContinuousOn (v (σ n)) (Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R) := by
    obtain ⟨C, _, hC⟩ := hLocal R hR
    exact (hσT.eventually hC).mono fun _ hn =>
      continuousOn_of_parabolic_modulus hκ hμ hn.2
  have hPCont (n : ℕ) : Continuous (p (σ n)) := by
    have hψC : Continuous (ψ (σ n)) := by
      have h : ContinuousOn (fun z : SpaceTime d => ψ (σ n) z.2) univ :=
        continuousOn_of_parabolic_modulus hs (by norm_num : (0 : ℝ) < 1 / 2) (C := P)
          (fun z _ w _ => (hψ (σ n) z.2 w.2).trans (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) hP))
      have hEmbed : Continuous (fun x : Space d => ((0 : ℝ), x)) :=
        (continuous_const : Continuous fun _ : Space d => (0 : ℝ)).prodMk continuous_id
      exact (continuousOn_univ.mp h).comp hEmbed
    have hDilation : Continuous (fun x : Space d => r (σ n) • x) :=
      (continuous_id : Continuous (fun x : Space d => x)).const_smul (r (σ n))
    exact (hψC.comp hDilation).div_const (r (σ n) ^ s)
  have hUCont (n : ℕ) : Continuous (U (σ n)) := (hPCont n).comp continuous_snd
  obtain ⟨_, K, _, hKlim, htransLim, hStability⟩ :=
    Variational.exists_parabolic_moving_domain_weak_halfspace_limit hd hs hs₁ hds hlower hupper
      (Kn ∘ σ) (fun n => hK (σ n)) (fun n => htrans (σ n))
  have hShared := hStability ν hν (Ω ∘ σ) (fun n => hΩ (σ n))
    (fun A hA hAH => hσT.eventually (hCapture A hA hAH))
  have hExclσ (A : Set (Space d)) (hA : IsCompact A)
      (hAH : A ⊆ {x | inner ℝ x ν < 0}) : ∀ᶠ n in atTop, A ⊆ (Ω (σ n))ᶜ :=
    hσT.eventually (hExcl A hA hAH)
  have hγ : s + ε < 2 * s := by linarith only [hεs]
  have hγφ : s < 2 * s := by linarith only [hs]
  have hVWeak := hShared (v ∘ σ) (f ∘ σ) V
    (fun R hR => (hσT.eventually (hWeak R hR)).mono fun _ hn => hn.1)
    (fun R hR => (hσT.eventually (hZero R hR)).mono fun _ hn => hn.1)
    (fun _ _ => hV.aestronglyMeasurable) (fun R _ => hVConv R)
    (s + ε) (add_nonneg hs.le hε.le) hγ G hG
    (fun R hR => hσT.eventually (hHeight R hR)) (e ∘ σ) (fun n => he (σ n))
    (heLim.comp hσT) (fun R hR => hσT.eventually (heBound R hR))
  have hΦWeak := hShared (U ∘ σ) (fun _ _ => 0) Φ
    (fun R hR => (hσT.eventually (hWeak R hR)).mono fun _ hn => hn.2)
    (fun R hR => (hσT.eventually (hZero R hR)).mono fun _ hn => hn.2)
    (fun _ _ => hΦ.aestronglyMeasurable) (fun R _ => hΦConv R)
    s hs.le hγφ (fun _ => P) (fun _ _ => hP) (fun R _ => hUHeight R)
    (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
    (fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => abs_zero.le)
  have hVZero := Variational.ancient_moving_halfspace_exterior_ae_zero hs ν hν (Ω ∘ σ)
    (v ∘ σ) V hExclσ
    (fun R hR => (hVCont R hR).mono fun _ hn => hn.mono
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall))
    (fun R hR => (hσT.eventually (hZero R hR)).mono fun _ hn => hn.1)
    hV.continuousOn hVPoint
  have hΦZero := Variational.ancient_moving_halfspace_exterior_ae_zero hs ν hν (Ω ∘ σ)
    (U ∘ σ) Φ hExclσ (fun _ _ => Eventually.of_forall fun n => (hUCont n).continuousOn)
    (fun R hR => (hσT.eventually (hZero R hR)).mono fun _ hn => hn.2)
    hΦ.continuousOn (fun z _ => hΦPoint z)
  obtain ⟨hφZero, hφLocal, _, hφForm⟩ :=
    Variational.stationary_ancient_caps_natural_halfspace_data hs K ν hν φ hφ hΦWeak hΦZero
  have hVGrowth (R : ℝ) (hR : 1 ≤ R) :
      eLpNorm V ∞
      (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤ ENNReal.ofReal (M *
        R ^ (s + ε)) := by
    have hConv : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (cylinder s univ R),
        Tendsto (fun n => v (σ n) z) atTop (𝓝 (V z)) := by
      simpa only [cylinder, univ_inter] using
        ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ (B R))) (hVConv R)
    have hSharpσ := hσT.eventually (hSharp R hR)
    exact Variational.parabolic_cylinder_growth_le_of_eventual_ae_limit s (s + ε) M
      (v ∘ σ) V R hV.aestronglyMeasurable hConv
      (by simpa only [cylinder, univ_inter, I, B, Function.comp_apply] using hSharpσ)
  have hφBound (x : Space d) : |φ x| ≤ P * ‖x‖ ^ s :=
    le_of_tendsto (hφPoint x).abs (Eventually.of_forall fun n => hPHeight n x)
  have hφUnit := hφlim (closedBall (0 : Space d) 1) (isCompact_closedBall _ _)
  obtain ⟨x, _, hx⟩ := barrier_dilation_limit_has_positive_value hm hb
    (r ∘ σ) (fun n => hr (σ n)) (ψ ∘ σ) φ (hσT.eventually hMass) hφUnit
  let Q := Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space d) 1
  have hQ : Q ⊆ Iic (0 : ℝ) ×ˢ univ := fun z hz => ⟨hz.1.2, trivial⟩
  have hVUnit := hVlim Q (isCompact_Icc.prod (isCompact_closedBall _ _)) hQ
  have hVContUnit : ∀ᶠ n in atTop, ContinuousOn (v (σ n)) Q := by
    simpa only [Q, Real.one_rpow, neg_one_mul] using hVCont 1 le_rfl
  obtain ⟨hOrthLim, hLowerLim⟩ :=
    parabolic_expansion_terminal_invariants_of_uniform ha (v ∘ σ) V (p ∘ σ) φ hφ
      hVContUnit hV.continuousOn (Eventually.of_forall fun n => (hPCont n).continuousOn)
      hVUnit hφUnit (hσT.eventually hOrth) (hσT.eventually hLower)
  exact parabolic_expansion_halfspace_limit_contradiction hd hs hs₁ hlower hupper hε hεs
    K hKlim htransLim ν hν V hV.continuousOn hVWeak hVZero M hM hVGrowth φ hφ
    hφLocal hφZero hφForm P hP (fun R _ => barrier_limit_essential_growth hs hP φ hφ hφBound R)
    ⟨x, hx⟩ hOrthLim a ha hLowerLim

/-- The profile contradiction at the standard residual exponents. -/
theorem parabolic_expansion_profile_sequence_false
    {d : ℕ} (hd : 0 < d) {s lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hε : 0 < ε) (hεs : ε < s)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (Ω : ℕ → Set (Space d)) (hΩ : ∀ n, IsOpen (Ω n))
    (hCapture : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
      ∀ᶠ n in atTop, A ⊆ Ω n)
    (hExcl : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (ψ : ℕ → Space d → ℝ) (v f : ℕ → SpaceTime d → ℝ)
    {P M a m b : ℝ} (hP : 0 ≤ P) (hM : 0 < M) (ha : 0 < a) (hm : 0 < m) (hb : 0 < b)
    (hψ₀ : ∀ n, ψ n 0 = 0)
    (hψ : ∀ n, ∀ x y : Space d, |ψ n x - ψ n y| ≤ P * ‖x - y‖ ^ s)
    (hMass : ∀ᶠ n in atTop, ∃ A : Set (Space d),
      MeasurableSet A ∧ A ⊆ ball (0 : Space d) (r n) ∧
      b * r n ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r n ^ s ≤ ψ n x)
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ))) :
    let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
    let B (R : ℝ) := ball (0 : Space d) R
    let p (n : ℕ) (x : Space d) := ψ n (r n • x) / r n ^ s
    let U (n : ℕ) (z : SpaceTime d) := p n z.2
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R) (v n) (f n) ∧
      IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R) (U n) 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      v n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (B R \ Ω n))] 0 ∧
      U n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (B R \ Ω n))] 0) →
    ∀ G : ℝ → ℝ, (∀ R : ℝ, 1 ≤ R → 0 ≤ G R) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        |v n z| ≤ G R * (1 + ‖z.2‖ ^ (s + ε))) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ B R),
        |v n z| ≤ M * R ^ (s + ε)) →
    ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (Ω n ∩ B R)),
        |f n z| ≤ e n) →
    (∀ᶠ n in atTop, (∫ t in Ioo (-1 : ℝ) 0, ∫ x in B 1, v n (t, x) * p n x) = 0) →
    (∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (v n) ∞
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ B 1))) → False := by
  exact parabolic_expansion_profile_sequence_false_of_exponents hd hs hs₁ hds hlower hupper
    hε hεs hs (by norm_num : (0 : ℝ) < 1 / 2) ν hν Ω hΩ hCapture hExcl Kn hK htrans
    r hr ψ v f hP hM ha hm hb hψ₀ hψ hMass hLocal

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
