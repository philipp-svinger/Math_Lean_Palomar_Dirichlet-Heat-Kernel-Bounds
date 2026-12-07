/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionLimitContradiction
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ProperLocalHolderCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicExpansionTerminalLimit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicModulusContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MovingHalfspaceExterior
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicLimitGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicMovingDomainWeakLimit
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.StationaryAncientHalfspaceData

/-! Common-kernel contradiction for stationary projected profiles. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-- The corrected residual and the actual rescaled tangent barrier have
one limiting kernel. The original residual keeps its projection and
unit size because its difference from the corrected profile vanishes
uniformly on fixed balls. -/
theorem stationary_corrected_projected_profiles_false
    {d : ℕ} (hd : 0 < d) {s lower upper ε κ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hε : 0 < ε) (hεs : ε < s) (hκ : 0 < κ)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (Ω H : ℕ → Set (Space d)) (hΩ : ∀ n, IsOpen (Ω n)) (hH : ∀ n, IsOpen (H n))
    (hCapture : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
      ∀ᶠ n in atTop, A ⊆ Ω n ∧ A ⊆ H n)
    (hExclude : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ ∧ A ⊆ (H n)ᶜ)
    (K : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (hTrans : ∀ n x y a, K n (x + a) (y + a) = K n x y)
    (v w b f : ℕ → Space d → ℝ) (hv : ∀ n, Continuous (v n)) (hb : ∀ n, Continuous (b n))
    {G P a : ℝ} (hG : 0 < G) (hP : 0 ≤ P) (ha : 0 < a)
    (hVBound : ∀ n x, |v n x| ≤ G * (1 + ‖x‖ ^ (s + ε)))
    (hWBound : ∀ n, ∀ᵐ x ∂volume, |w n x| ≤ G * (1 + ‖x‖ ^ (s + ε)))
    (hBAbs : ∀ n x, |b n x| ≤ P * ‖x‖ ^ s)
    (hBHolder : ∀ n x y, |b n x - b n y| ≤ P * ‖x - y‖ ^ s)
    (hBPos : ∃ x : Space d, ∃ p > 0, ∀ᶠ n in atTop, p ≤ b n x)
    (hWHolder : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |w n x - w n y| ≤ C * ‖x - y‖ ^ κ)
    (m e : ℕ → ℝ) (_hm : ∀ n, 0 ≤ m n) (hmLim : Tendsto m atTop (𝓝 0))
    (he : ∀ n, 0 ≤ e n) (heLim : Tendsto e atTop (𝓝 0))
    (hClose : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop,
      ∀ x ∈ closedBall (0 : Space d) R, |v n x - w n x| ≤ m n) :
    let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
    let B (R : ℝ) := ball (0 : Space d) R
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => K n) (I R) (Ω n ∩ B R) (fun z => w n z.2) (fun z => f n z.2) ∧
      IsWeakSolution s (fun _ => K n) (I R) (H n ∩ B R) (fun z => b n z.2) 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      (fun z : SpaceTime d => w n z.2) =ᵐ[volume.restrict (I R ×ˢ (B R \ Ω n))] 0 ∧
      (fun z : SpaceTime d => b n z.2) =ᵐ[volume.restrict (I R ×ˢ (B R \ H n))] 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (Ω n ∩ B R)),
        |f n z.2| ≤ e n) →
    (∀ᶠ n in atTop, (∫ _t in Ioo (-1 : ℝ) 0, ∫ x in B 1, v n x * b n x) = 0) →
    (∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (fun z : SpaceTime d => v n z.2)
      ∞ (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ B 1))) → False := by
  intro I B hWeak hZero hForce hOrth hLower
  let γ := s + ε
  have hγ : 0 < γ := add_pos hs hε
  have hγ₂ : γ < 2 * s := by dsimp only [γ]; linarith only [hεs]
  have hLocal (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ closedBall (0 : Space d) R, |w n x| ≤ C) ∧
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |w n x - w n y| ≤ C * ‖x - y‖ ^ κ := by
    obtain ⟨D, hD, hMod⟩ := hWHolder R hR
    let C := max D (1 + G * (1 + R ^ γ))
    refine ⟨C, hD.trans (le_max_left _ _), ?_⟩
    filter_upwards [hMod, hClose R hR, hmLim.eventually_lt_const one_pos] with n hn hh hm₁
    refine ⟨?_, ?_⟩
    · intro x hx
      have hi : |w n x| ≤ |v n x - w n x| + |v n x| := by
        simpa only [sub_zero, abs_sub_comm (w n x)] using abs_sub_le (w n x) (v n x) 0
      have hGrowth := (hVBound n x).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_zero_iff.mp hx) hγ.le)) hG.le)
      exact (hi.trans (add_le_add ((hh x hx).trans hm₁.le) hGrowth)).trans (le_max_right _ _)
    · intro x hx y hy
      exact (hn x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  have hBLocal (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      (∀ x ∈ closedBall (0 : Space d) R, |b n x| ≤ C) ∧
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |b n x - b n y| ≤ C * ‖x - y‖ ^ s := by
    let C := max P (P * R ^ s)
    refine ⟨C, hP.trans (le_max_left _ _), Eventually.of_forall fun n => ⟨?_, ?_⟩⟩
    · intro x hx
      exact (hBAbs n x).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
        (mem_closedBall_zero_iff.mp hx) hs.le) hP).trans (le_max_right _ _))
    · intro x _ y _
      exact (hBHolder n x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨W, hW, τ, hτ, _, hWτ⟩ :=
    exists_proper_locally_uniform_subsequence_of_eventual_holder_bounds hκ w hLocal
  obtain ⟨φ, hφ, ι, hι, _, hBarrierUniform⟩ :=
    exists_proper_locally_uniform_subsequence_of_eventual_holder_bounds hs (b ∘ τ)
      (fun R hR => by
        obtain ⟨C, hC, h⟩ := hBLocal R hR
        exact ⟨C, hC, hτ.tendsto_atTop.eventually h⟩)
  let σ := τ ∘ ι
  have hσ : Tendsto σ atTop atTop := (hτ.comp hι).tendsto_atTop
  have hWUniform (A : Set (Space d)) (hA : IsCompact A) :
      TendstoUniformlyOn (fun n => w (σ n)) W atTop A := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro e' he'
    exact hι.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hWτ A hA) e' he')
  let V (z : SpaceTime d) := W z.2
  let Φ (z : SpaceTime d) := φ z.2
  let U (n : ℕ) (z : SpaceTime d) := w (σ n) z.2
  let Q (n : ℕ) (z : SpaceTime d) := b (σ n) z.2
  let F (n : ℕ) (z : SpaceTime d) := f (σ n) z.2
  have hV : Continuous V := hW.comp continuous_snd
  have hΦ : Continuous Φ := hφ.comp continuous_snd
  have hWPoint (x : Space d) : Tendsto (fun n => w (σ n) x) atTop (𝓝 (W x)) :=
    (hWUniform {x} isCompact_singleton).tendsto_at (by simp)
  have hBPoint (x : Space d) : Tendsto (fun n => b (σ n) x) atTop (𝓝 (φ x)) :=
    (hBarrierUniform {x} isCompact_singleton).tendsto_at (by simp)
  obtain ⟨_, KInf, _, hKInf, hTransInf, hStability⟩ :=
    Variational.exists_parabolic_moving_domain_weak_halfspace_limit hd hs hs₁ hds hlower hupper
      (K ∘ σ) (fun n => hK (σ n)) (fun n => hTrans (σ n))
  have hWAE (R : ℝ) (n : ℕ) : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
      |U n z| ≤ G * (1 + ‖z.2‖ ^ γ) := by
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact Measure.quasiMeasurePreserving_snd.ae (hWBound (σ n))
  have hVWeak := hStability ν hν (Ω ∘ σ) (fun n => hΩ (σ n))
    (fun A hA hAH => (hσ.eventually (hCapture A hA hAH)).mono fun _ h => h.1) U F V
    (fun R hR => (hσ.eventually (hWeak R hR)).mono fun _ h => h.1)
    (fun R hR => (hσ.eventually (hZero R hR)).mono fun _ h => h.1)
    (fun _ _ => hV.aestronglyMeasurable) (fun _ _ => Eventually.of_forall fun z => hWPoint z.2)
    γ hγ.le hγ₂ (fun _ => G) (fun _ _ => hG.le) (fun R _ => Eventually.of_forall (hWAE R))
    (e ∘ σ) (fun n => he (σ n)) (heLim.comp hσ) (fun R hR => hσ.eventually (hForce R hR))
  have hΦWeak := hStability ν hν (H ∘ σ) (fun n => hH (σ n))
    (fun A hA hAH => (hσ.eventually (hCapture A hA hAH)).mono fun _ h => h.2) Q (fun _ => 0) Φ
    (fun R hR => (hσ.eventually (hWeak R hR)).mono fun _ h => h.2)
    (fun R hR => (hσ.eventually (hZero R hR)).mono fun _ h => h.2)
    (fun _ _ => hΦ.aestronglyMeasurable) (fun _ _ => Eventually.of_forall fun z => hBPoint z.2)
    s hs.le (by linarith only [hs]) (fun _ => P) (fun _ _ => hP)
    (fun _ _ => Eventually.of_forall fun n => Eventually.of_forall fun z =>
      (hBAbs (σ n) z.2).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left zero_le_one) hP))
    (fun _ => 0) (fun _ => le_rfl) tendsto_const_nhds
    (fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => abs_zero.le)
  have hUCont (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop, ContinuousOn (U n) (I R ×ˢ B R) := by
    obtain ⟨D, hD, hMod⟩ := hWHolder R (zero_lt_one.trans_le hR)
    filter_upwards [hσ.eventually hMod] with n hn
    refine continuousOn_of_parabolic_modulus hκ (by norm_num : (0 : ℝ) < 1) (C := D) ?_
    intro z hz z' hz'
    exact (hn z.2 (ball_subset_closedBall hz.2) z'.2 (ball_subset_closedBall hz'.2)).trans
      (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)) hD)
  have hVZero := Variational.ancient_moving_halfspace_exterior_ae_zero hs ν hν (Ω ∘ σ) U V
    (fun A hA hAH => (hσ.eventually (hExclude A hA hAH)).mono fun _ h => h.1) hUCont
    (fun R hR => (hσ.eventually (hZero R hR)).mono fun _ h => h.1)
    hV.continuousOn (fun z _ => hWPoint z.2)
  have hΦZero := Variational.ancient_moving_halfspace_exterior_ae_zero hs ν hν (H ∘ σ) Q Φ
    (fun A hA hAH => (hσ.eventually (hExclude A hA hAH)).mono fun _ h => h.2)
    (fun _ _ => Eventually.of_forall fun n => ((hb (σ n)).comp continuous_snd).continuousOn)
    (fun R hR => (hσ.eventually (hZero R hR)).mono fun _ h => h.2)
    hΦ.continuousOn (fun z _ => hBPoint z.2)
  obtain ⟨hφZero, hφLocal, _, hφForm⟩ :=
    Variational.stationary_ancient_caps_natural_halfspace_data
      hs KInf ν hν φ hφ hΦWeak hΦZero
  have hGrowth (R : ℝ) (hR : 1 ≤ R) :
      eLpNorm V ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal ((2 * G) * R ^ γ) := by
    apply Variational.parabolic_cylinder_growth_le_of_eventual_ae_limit s γ (2 * G) U V R
      hV.aestronglyMeasurable (Eventually.of_forall fun z => hWPoint z.2)
    apply Eventually.of_forall
    intro n
    rw [cylinder, univ_inter]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ (B R)))
      (hWAE R n), ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with z hz hzR
    have hRpos := zero_lt_one.trans_le hR
    have hXR := (mem_ball_zero_iff.mp hzR.2).le
    have he := add_le_add (Real.one_le_rpow hR hγ.le)
      (Real.rpow_le_rpow (norm_nonneg _) hXR hγ.le)
    exact (hz.trans (mul_le_mul_of_nonneg_left he hG.le)).trans_eq (by ring)
  have hφGrowth (R : ℝ) (hR : 1 ≤ R) :
      eLpNorm φ ∞ (volume.restrict (B R)) ≤ ENNReal.ofReal (P * R ^ s) := by
    rw [eLpNorm_exponent_top hφ.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (B R))] with x hx
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((le_of_tendsto (hBPoint x).abs
      (Eventually.of_forall fun n => hBAbs (σ n) x)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _)
          (mem_ball_zero_iff.mp hx).le hs.le) hP))
  have hφPos : ∃ x, 0 < φ x := by
    obtain ⟨x, p, hp, h⟩ := hBPos
    exact ⟨x, hp.trans_le (ge_of_tendsto (hBPoint x) (hσ.eventually h))⟩
  let A := closedBall (0 : Space d) 1
  let C := Icc (-1 : ℝ) 0 ×ˢ A
  let Vraw (n : ℕ) (z : SpaceTime d) := v (σ n) z.2
  have hRaw : TendstoUniformlyOn Vraw V atTop C := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hWUniform A (isCompact_closedBall _ _))
      (δ / 2) (half_pos hδ), hσ.eventually (hClose 1 one_pos),
      (hmLim.comp hσ).eventually_lt_const (half_pos hδ)] with n hn hc hm' z hz
    change m (σ n) < δ / 2 at hm'
    have hNear : dist (W z.2) (w (σ n) z.2) < δ / 2 := hn _ hz.2
    have hClose' : dist (w (σ n) z.2) (v (σ n) z.2) ≤ m (σ n) := by
      simpa only [dist_comm (w (σ n) z.2), Real.dist_eq] using hc _ hz.2
    exact (dist_triangle (W z.2) (w (σ n) z.2) (v (σ n) z.2)).trans_lt
      (by linarith only [hNear, hClose', hm'])
  obtain ⟨hOrthInf, hLowerInf⟩ := parabolic_expansion_terminal_invariants_of_uniform ha Vraw V
    (b ∘ σ) φ hφ
    (Eventually.of_forall fun n => ((hv (σ n)).comp continuous_snd).continuousOn)
    hV.continuousOn (Eventually.of_forall fun n => (hb (σ n)).continuousOn)
    hRaw (hBarrierUniform A (isCompact_closedBall _ _)) (hσ.eventually hOrth) (hσ.eventually hLower)
  exact parabolic_expansion_halfspace_limit_contradiction hd hs hs₁ hlower hupper hε hεs
    KInf hKInf hTransInf ν hν V hV.continuousOn hVWeak hVZero (2 * G) (by positivity)
    hGrowth φ hφ hφLocal hφZero hφForm P hP hφGrowth hφPos hOrthInf a ha hLowerInf

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
