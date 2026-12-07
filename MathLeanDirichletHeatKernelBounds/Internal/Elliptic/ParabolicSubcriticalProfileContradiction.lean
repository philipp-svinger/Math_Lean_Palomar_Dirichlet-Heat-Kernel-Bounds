/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AncientHalfspaceSubcriticalLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicClosedCapCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicMovingDomainWeakLimit
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MovingHalfspaceExterior
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicModulusContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicLimitGrowth

/-! A normalized boundary-height blow-up with growth below (s) cannot
survive the moving-domain parabolic limit. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace Topology

/-- Compactness and the zero subcritical limit contradict a positive
height on the original open unit cylinder. The approximating solutions
only need to live on eventually available physical cylinders. -/
theorem parabolic_subcritical_profile_sequence_false
    {d : ℕ} (hd : 0 < d) {s lower upper β κ μ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 ≤ β) (hβ : β < s) (hκ : 0 < κ) (hμ : 0 < μ)
    (ν : Space d) (hν : ‖ν‖ = 1)
    (Ω : ℕ → Set (Space d)) (hΩ : ∀ n, IsOpen (Ω n))
    (hCapture : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
      ∀ᶠ n in atTop, A ⊆ Ω n)
    (hExcl : ∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
      ∀ᶠ n in atTop, A ⊆ (Ω n)ᶜ)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (v f : ℕ → SpaceTime d → ℝ)
    {M a : ℝ} (hM : 0 ≤ M) (ha : 0 < a)
    (hLocal : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ μ)) :
    let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
    let B (R : ℝ) := ball (0 : Space d) R
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => Kn n) (I R) (Ω n ∩ B R) (v n) (f n)) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      v n =ᵐ[(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (B R \ Ω n))] 0) →
    ∀ G : ℝ → ℝ, (∀ R : ℝ, 1 ≤ R → 0 ≤ G R) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        |v n z| ≤ G R * (1 + ‖z.2‖ ^ β)) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ B R),
        |v n z| ≤ M * R ^ β) →
    ∀ e : ℕ → ℝ, (∀ n, 0 ≤ e n) → Tendsto e atTop (𝓝 0) →
    (∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (Ω n ∩ B R)),
        |f n z| ≤ e n) →
    (∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (v n) ∞
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ B 1))) → False := by
  intro I B hWeak hZero G hG hHeight hSharp e he heLim heBound hLower
  obtain ⟨V, σ, hV, hσ, hVlim⟩ := exists_parabolic_closed_cap_uniform_subsequence_of_exponents
    hs hκ hμ v hLocal
  have hσT : Tendsto σ atTop atTop := hσ.tendsto_atTop
  have hVPoint (z : SpaceTime d) (hz : z.1 < 0) :
      Tendsto (fun n => v (σ n) z) atTop (𝓝 (V z)) :=
    (hVlim {z} isCompact_singleton (singleton_subset_iff.mpr ⟨hz.le, trivial⟩)).tendsto_at (by simp)
  have hVConv (R : ℝ) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ univ),
        Tendsto (fun n => v (σ n) z) atTop (𝓝 (V z)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    exact hVPoint z hz.1.2
  have hVCont (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ContinuousOn (v (σ n)) (Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R) := by
    obtain ⟨C, _, hC⟩ := hLocal R hR
    exact (hσT.eventually hC).mono fun _ hn =>
      continuousOn_of_parabolic_modulus hκ hμ hn.2
  obtain ⟨_, K, _, hKlim, hTransLim, hStability⟩ :=
    exists_parabolic_moving_domain_weak_halfspace_limit hd hs hs₁ hds hlower hupper
      (Kn ∘ σ) (fun n => hK (σ n)) (fun n => htrans (σ n))
  have hShared := hStability ν hν (Ω ∘ σ) (fun n => hΩ (σ n))
    (fun A hA hAH => hσT.eventually (hCapture A hA hAH))
  have hβ₂ : β < 2 * s := by linarith only [hβ, hs]
  have hVWeak := hShared (v ∘ σ) (f ∘ σ) V
    (fun R hR => hσT.eventually (hWeak R hR))
    (fun R hR => hσT.eventually (hZero R hR))
    (fun _ _ => hV.aestronglyMeasurable) (fun R _ => hVConv R)
    β hβ₀ hβ₂ G hG
    (fun R hR => hσT.eventually (hHeight R hR)) (e ∘ σ) (fun n => he (σ n))
    (heLim.comp hσT) (fun R hR => hσT.eventually (heBound R hR))
  have hVZero := ancient_moving_halfspace_exterior_ae_zero hs ν hν (Ω ∘ σ)
    (v ∘ σ) V (fun A hA hAH => hσT.eventually (hExcl A hA hAH))
    (fun R hR => (hVCont R hR).mono fun _ hn => hn.mono
      (prod_mono Ioo_subset_Icc_self ball_subset_closedBall))
    (fun R hR => hσT.eventually (hZero R hR)) hV.continuousOn hVPoint
  have hVGrowth (R : ℝ) (hR : 1 ≤ R) :
      eLpNorm V ∞ (volume.restrict (cylinder s (univ : Set (Space d)) R)) ≤
        ENNReal.ofReal (M * R ^ β) := by
    have hConv : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (cylinder s univ R),
        Tendsto (fun n => v (σ n) z) atTop (𝓝 (V z)) := by
      simpa only [cylinder, univ_inter] using
        ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ (B R))) (hVConv R)
    exact parabolic_cylinder_growth_le_of_eventual_ae_limit s β M
      (v ∘ σ) V R hV.aestronglyMeasurable hConv
      (by simpa only [cylinder, univ_inter, I, B, Function.comp_apply] using
        hσT.eventually (hSharp R hR))
  have hLimitZero := ancient_weak_halfspace_subcritical_liouville hd hs hs₁ hlower hupper
    hβ₀ hβ K hKlim hTransLim ν hν V hVWeak hVZero M hM hVGrowth
  let Q := Ioo (-1 : ℝ) 0 ×ˢ B 1
  let S := Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space d) 1
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_ball
  have hQS : Q ⊆ S := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hLimitZeroQ : V =ᵐ[volume.restrict Q] 0 :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono (fun _ ht => ht.2) (subset_univ _)) hLimitZero
  have hUniform := (hVlim S (isCompact_Icc.prod (isCompact_closedBall _ _))
    (fun _ hz => ⟨hz.1.2, trivial⟩)).mono hQS
  have hStrong : ∀ᶠ n in atTop, AEStronglyMeasurable (v (σ n)) (volume.restrict Q) := by
    have hcont : ∀ᶠ n in atTop, ContinuousOn (v (σ n)) S := by
      simpa only [S, Real.one_rpow, neg_one_mul] using hVCont 1 le_rfl
    exact hcont.mono fun _ hn => (hn.mono hQS).aestronglyMeasurable hQ
  obtain ⟨n, hDist, hnMeas, hnLow⟩ := ((Metric.tendstoUniformlyOn_iff.mp hUniform
    (a / 2) (half_pos ha)).and (hStrong.and (hσT.eventually hLower))).exists
  have hSmall : eLpNorm (v (σ n)) ∞ (volume.restrict Q) ≤ ENNReal.ofReal (a / 2) := by
    rw [eLpNorm_exponent_top hnMeas]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem hQ, hLimitZeroQ] with z hz hzV
    have h := hDist z hz
    have hvz : V z = 0 := hzV
    rw [dist_comm, hvz, dist_zero_right] at h
    exact h.le
  exact (not_le_of_gt ((ENNReal.ofReal_lt_ofReal_iff ha).2 (by linarith))) (hnLow.trans hSmall)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
