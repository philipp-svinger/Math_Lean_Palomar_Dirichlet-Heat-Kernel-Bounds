/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionResidualScore
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionProfileContradiction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionRescale
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionResidualEquation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicProjectionProfileBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicProjectionUnitInvariants
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicProjectionGlobalGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FixedDomainTangentCaps
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicOriginalTimeValidity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import Mathlib.Tactic.Linarith

import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicDilatedResidualHolder

/-! The physical projection arrays that give the common-kernel contradiction. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-- The original projected residual at the parabolic dilation and its
literal normalizing amplitude. -/
def parabolicNormalizedProjection {d : ℕ} (s ε r T : ℝ)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (z : SpaceTime d) : ℝ :=
  parabolicProjectionResidual s r u ψ (r ^ (2 * s) * z.1, r • z.2) /
    (r ^ (s + ε) * T)

private theorem parabolic_unit_projection_memLp
    {d : ℕ} (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)))
    (hU : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (Ioo (-1 : ℝ) 0 ×ˢ univ)),
      |u z| ≤ 1) :
    MemLp u 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)) := by
  let I := Ioo (-1 : ℝ) 0
  let B := ball (0 : Space d) 1
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B)) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hSub : I ×ˢ B ⊆ I ×ˢ (univ : Set (Space d)) := prod_mono_right (subset_univ B)
  exact MemLp.of_bound (hu.mono_measure (Measure.restrict_mono_set _ hSub)) 1
    (by simpa only [Real.norm_eq_abs] using ae_restrict_of_ae_restrict_of_subset hSub hU)

private theorem parabolic_projection_memLp_restrict
    {d : ℕ} {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (u : SpaceTime d → ℝ)
    (hu : MemLp u 2 (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1))) :
    MemLp u 2 (volume.restrict (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)) := by
  have hTime : ρ ^ (2 * s) ≤ 1 := Real.rpow_le_one hρ.le hρ₁ (by positivity)
  exact hu.mono_measure (Measure.restrict_mono_set _ (prod_mono
    (Ioo_subset_Ioo_left (neg_le_neg hTime)) (ball_subset_ball hρ₁)))

/-- The normalized residual is either supplied with a positive joint
modulus or is the original continuous representative on the fitted caps.
In the latter case the physical graph estimate produces the modulus. -/
def ParabolicExpansionProfileRegularity {d : ℕ} (s α : ℝ)
    (v : ℕ → SpaceTime d → ℝ) : Prop :=
  (∃ κ μ : ℝ, 0 < κ ∧ 0 < μ ∧
    ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ μ)) ∨
  (0 < α ∧ ∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
    ContinuousOn (v n) (Ioc (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R))

/-- The actual physical projection sequences cannot meet both selection
inequalities and the local Hölder compactness bounds. The cap equations,
the full-space strip bounds, and the terminal normalization are produced
from the original equations and the literal projection. -/
theorem parabolic_expansion_moving_projection_sequence_false_of_local_regularity
    {d : ℕ} (hd : 0 < d) {s α lower upper ε P m b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hε : 0 < ε) (hεs : ε < s)
    (hP : 0 < P) (hm : 0 < m) (hb : 0 < b) (hH : 0 ≤ H)
    (Ω : ℕ → Set (Space d)) (hΩ : ∀ n, IsOpen (Ω n))
    (h₀ : ∀ n, (0 : Space d) ∈ frontier (Ω n))
    (K : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (htrans : ∀ n, ∀ x y a : Space d, K n (x + a) (y + a) = K n x y)
    (u f : ℕ → SpaceTime d → ℝ) (ψ : ℕ → Space d → ℝ)
    (hψC : ∀ n, Continuous (ψ n))
    (hψ : ∀ n, ∀ x y : Space d, |ψ n x - ψ n y| ≤ H * ‖x - y‖ ^ s)
    (hGeom : ∀ n ρ, 0 < ρ → ρ < 1 →
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)),
        |ψ n x| ≤ P * ρ ^ s) ∧
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
        b * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ ψ n x)
    (r T : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₈ : ∀ n, r n ≤ 1 / 8)
    (hrLim : Tendsto r atTop (𝓝 0)) (hT : ∀ n, 1 ≤ T n) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    (∀ n, IsWeakSolution s (fun _ => K n) J (Ω n ∩ B) (u n) (f n)) →
    (∀ n, u n =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω n))] 0) →
    (∀ n, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ univ)), |u n z| ≤ 1) →
    (∀ n, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ (Ω n ∩ B))), |f n z| ≤ 1) →
    (∀ n, IsWeakSolution s (fun _ => K n) J (Ω n ∩ B) (fun z => ψ n z.2) 0) →
    (∀ n x, x ∈ B \ Ω n → ψ n x = 0) →
    (∀ n ρ, r n < ρ → ρ < 1 → parabolicProjectionResidualScore s (s + ε) ρ (u n) (ψ n) ≤ T n) →
    (∀ n, T n / 2 ≤ parabolicProjectionResidualScore s (s + ε) (r n) (u n) (ψ n)) →
    let Ωr (n : ℕ) : Set (Space d) := {x | r n • x ∈ Ω n}
    (∃ ν : Space d, ‖ν‖ = 1 ∧
      (∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
        ∀ᶠ n in atTop, A ⊆ Ωr n) ∧
      (∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
        ∀ᶠ n in atTop, A ⊆ (Ωr n)ᶜ)) →
    (0 < α → ∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
      ∃ (ν : Space d) (g : Space d → ℝ), ‖ν‖ = 1 ∧ g 0 = 0 ∧
        LipschitzOnWith (1 / 32) g (ball 0 1) ∧
        ∀ x ∈ ball (0 : Space d) 1, (0 : Space d) + R • x ∈ Ωr n ↔ g x < inner ℝ x ν) →
    let v (n : ℕ) := parabolicNormalizedProjection s ε (r n) (T n) (u n) (ψ n)
    ParabolicExpansionProfileRegularity s α v → False := by
  intro J B hu huz hU hF hψWeak hψZero hUpper hLower Ωr hTangent hCharts v hLocal
  have hT₀ (n : ℕ) : 0 < T n := zero_lt_one.trans_le (hT n)
  have hr₁ (n : ℕ) : r n < 1 := (hr₈ n).trans_lt (by norm_num)
  have huLp (n : ℕ) : MemLp (u n) 2 (volume.restrict (J ×ˢ B)) :=
    parabolic_unit_projection_memLp (u n) (hu n).2.2.2.1 (hU n)
  have hBarrierOrigin (n : ℕ) : ψ n 0 = 0 := by
    have hFront := h₀ n
    rw [(hΩ n).frontier_eq] at hFront
    exact hψZero n 0 ⟨mem_ball_self one_pos, hFront.2⟩
  have hRadial (n : ℕ) (x : Space d) : |ψ n x| ≤ H * ‖x‖ ^ s := by
    simpa only [hBarrierOrigin n, sub_zero] using hψ n x 0
  have hΨ (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Space d)), |ψ n x| ≤ H * (1 + ‖x‖ ^ s) :=
    Eventually.of_forall fun x => (hRadial n x).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hH)
  have hψLp (n : ℕ) : MemLp (ψ n) 2 (volume.restrict B) := by
    have : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    apply MemLp.of_bound (hψC n).aestronglyMeasurable H
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet B)] with x hx
    rw [Real.norm_eq_abs]
    exact (hRadial n x).trans
      (mul_le_of_le_one_right hH (Real.rpow_le_one (norm_nonneg _)
        (mem_ball_zero_iff.mp hx).le hs.le))
  obtain ⟨N, _, hRawBound⟩ := parabolic_projection_uniform_residual_bound_exists hd hs hP hm hb
  have hULocal (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
      MemLp (u n) 2 (volume.restrict (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)) :=
    parabolic_projection_memLp_restrict hs hρ hρ₁.le (u n) (huLp n)
  have hNormFin (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
      eLpNorm (parabolicProjectionResidual s ρ (u n) (ψ n)) ∞
        (volume.restrict (cylinder s univ ρ)) < ⊤ := by
    have hULp : MemLp (u n) 2 (volume.restrict (cylinder s univ 1)) := by
      simpa only [cylinder, univ_inter, Real.one_rpow] using huLp n
    have hu₁ : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        (cylinder s univ 1)), |u n z| ≤ 1 := by
      simp only [cylinder, univ_inter, Real.one_rpow]
      exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ B)) (hU n)
    exact (hRawBound (u n) hULp hu₁ (ψ n) (hψLp n) ρ hρ hρ₁
      (hGeom n ρ hρ hρ₁).1 (hGeom n ρ hρ hρ₁).2).trans_lt ENNReal.ofReal_lt_top
  have hScoreUpper (n : ℕ) (ρ : ℝ) (hρ : r n < ρ) (hρ₁ : ρ < 1) :
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        (Ioo (-(ρ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) ρ)),
        |parabolicProjectionResidual s ρ (u n) (ψ n) z| ≤ T n * ρ ^ (s + ε) := by
    have hρ₀ := (hr n).trans hρ
    have hMeas : AEStronglyMeasurable (parabolicProjectionResidual s ρ (u n) (ψ n))
        (volume.restrict (cylinder s univ ρ)) := by
      simp only [cylinder, univ_inter]
      exact (hULocal n ρ hρ₀ hρ₁).aestronglyMeasurable.sub
        (((hψC n).comp continuous_snd).aestronglyMeasurable.const_mul _)
    simpa only [cylinder, univ_inter] using ae_parabolic_projection_residual_le_of_score_le
      hρ₀ (u n) (ψ n) hMeas (hNormFin n ρ hρ₀ hρ₁) (hUpper n ρ hρ hρ₁)
  obtain ⟨C, hC, hGrowth⟩ :=
    parabolic_projection_normalized_full_space_growth_of_barrier_growth_exists hd hs hε hP hm hb hH
  have hActualGrowth (n : ℕ) :=
    hGrowth (u n) (huLp n) (hU n) (ψ n) (hψLp n) (hΨ n) (hGeom n)
      (r n) (hr n) (hr₈ n) (T n) (hT n) (hScoreUpper n)
  let Kn (n : ℕ) (x y : Space d) :=
    ENNReal.ofReal (r n ^ ((d : ℝ) + 2 * s)) * K n (r n • x) (r n • y)
  let e (n : ℕ) := r n ^ (s - ε) / T n
  let g (n : ℕ) (z : SpaceTime d) := e n * f n (r n ^ (2 * s) * z.1, r n • z.2)
  let p (n : ℕ) (x : Space d) := ψ n (r n • x) / r n ^ s
  let U (n : ℕ) (z : SpaceTime d) := p n z.2
  let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
  let A (R : ℝ) := ball (0 : Space d) R
  have hKernel (n : ℕ) := centered_scaled_density_elliptic (hr n) (K n) (hK n) (htrans n)
  have hOpen (n : ℕ) : IsOpen (Ωr n) :=
    (hΩ n).preimage ((continuous_id : Continuous (fun x : Space d => x)).const_smul (r n))
  have hRFront (n : ℕ) : (0 : Space d) ∈ frontier (Ωr n) := by
    let F : Space d ≃ₜ Space d := Homeomorph.smulOfNeZero (r n) (hr n).ne'
    change (0 : Space d) ∈ frontier (F ⁻¹' Ω n)
    rw [← F.preimage_frontier]
    simpa [F] using h₀ n
  obtain ⟨ν, hν, hCapture, hExclude⟩ := hTangent
  have hRadii (R : ℝ) (hR : 1 ≤ R) :=
    eventually_old_time_horizon_contains hs r (.of_forall hr) hrLim R (zero_lt_one.trans_le hR)
  have hCaps (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => Kn n) (I R) (Ωr n ∩ A R) (v n) (g n) ∧
      IsWeakSolution s (fun _ => Kn n) (I R) (Ωr n ∩ A R) (U n) 0 ∧
      (v n =ᵐ[volume.restrict (I R ×ˢ (A R \ Ωr n))] 0) ∧
      (U n =ᵐ[volume.restrict (I R ×ˢ (A R \ Ωr n))] 0) ∧
      ∀ᵐ z ∂(volume.restrict (I R ×ˢ (Ωr n ∩ A R))), |g n z| ≤ e n := by
    filter_upwards [hRadii R hR] with n hn
    have hCap := parabolic_expansion_residual_and_barrier_on_cap (ε := ε) hd hs (hr n)
      (zero_lt_one.trans_le hR) hn.2.1 (hT₀ n) (Ω n) (hΩ n) (K n) (hK n) (htrans n)
      (u n) (f n) (ψ n) (parabolicProjectionCoefficient s (r n) (u n) (ψ n))
      (hu n) (huz n) (hF n) (hψWeak n) (hψZero n)
    exact hCap.2.2
  let G (R : ℝ) := C * (2 * R) ^ (s + ε)
  have hG (R : ℝ) (hR : 1 ≤ R) : 0 ≤ G R := by
    change 0 ≤ C * (2 * R) ^ (s + ε)
    positivity
  have hFull (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume.restrict (I R ×ˢ (univ : Set (Space d)))),
        |v n z| ≤ G R * (1 + ‖z.2‖ ^ (s + ε)) := by
    filter_upwards [hRadii R hR] with n hn
    exact ae_restrict_of_ae_restrict_of_subset (prod_mono_left (subset_inter Subset.rfl hn.2.2))
      ((hActualGrowth n).2 R hR)
  have hSharp (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ∀ᵐ z ∂(volume.restrict (I R ×ˢ A R)), |v n z| ≤ C * R ^ (s + ε) := by
    filter_upwards [hRadii R hR] with n hn
    exact ae_restrict_of_ae_restrict_of_subset (prod_mono_left (subset_inter Subset.rfl hn.2.2))
      ((hActualGrowth n).1 R hR)
  have hUnit (n : ℕ) :
      (∫ t in J, ∫ x in B, v n (t, x) * p n x) = 0 ∧
      ENNReal.ofReal (1 / 2) ≤ eLpNorm (v n) ∞ (volume.restrict (J ×ˢ B)) := by
    obtain ⟨S, hS, hSB, hVol, hLow⟩ := (hGeom n (r n) (hr n) (hr₁ n)).2
    have hVolPos : 0 < (volume : Measure (Space d)) S := by
      have hReal : 0 < (volume : Measure (Space d)).real S :=
        (mul_pos hb (Real.rpow_pos_of_pos (hr n) _)).trans_le hVol
      by_contra! h
      have hSZero : (volume : Measure (Space d)) S = 0 := le_antisymm h bot_le
      rw [measureReal_def, hSZero, ENNReal.toReal_zero] at hReal
      exact (lt_irrefl 0) hReal
    have hLowerNorm : ENNReal.ofReal ((r n ^ (s + ε) * T n) / 2) ≤
        eLpNorm (parabolicProjectionResidual s (r n) (u n) (ψ n)) ∞
          (volume.restrict (I (r n) ×ˢ A (r n))) := by
      have h := parabolic_projection_residual_norm_ge_of_score_ge (hr n) (u n) (ψ n)
        (hNormFin n (r n) (hr n) (hr₁ n)) (hLower n)
      have hScale : r n ^ (s + ε) * T n / 2 = (T n / 2) * r n ^ (s + ε) := by ring
      simpa only [cylinder, univ_inter, hScale] using h
    exact parabolic_normalized_projection_unit_invariants hs (hr n)
      (mul_pos (Real.rpow_pos_of_pos (hr n) _) (hT₀ n)) (u n) (ψ n) S hS hSB hVolPos
      (m * r n ^ s) (mul_pos hm (Real.rpow_pos_of_pos (hr n) _)) hLow
      (hULocal n (r n) (hr n) (hr₁ n))
      ((hψLp n).mono_measure (Measure.restrict_mono_set _ (ball_subset_ball (hr₁ n).le)))
      hLowerNorm
  have hForcing := parabolic_expansion_rescaled_forcing_envelope_tendsto_zero hεs r T hr hT hrLim
  have hModulus : ∃ κ μ : ℝ, 0 < κ ∧ 0 < μ ∧
    ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ μ) := by
    rcases hLocal with h | ⟨hα, hCont⟩
    · exact h
    have hβ₂ : s + ε < 2 * s := by linarith only [hεs]
    obtain ⟨κ, hκ, hMod⟩ :=
      exists_parabolic_dilated_profile_holder_of_charts hd hs hs₁ hds hlower hupper
        (add_nonneg hs.le hε.le) hβ₂
    refine ⟨κ, κ / (2 * s), hκ, by positivity, ?_⟩
    exact hMod Ωr hOpen hRFront (hCharts hα) Kn (fun n => (hKernel n).1) (fun n => (hKernel n).2)
      v g (fun R => C * R ^ (s + ε)) G
      (fun R hR => mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hR) _))
      hG e hForcing.2 hCont
      (fun R hR => (hCaps R hR).mono fun _ hn => ⟨hn.1, hn.2.2.1, hn.2.2.2.2⟩)
      hSharp hFull
  obtain ⟨κ, μ, hκ, hμ, hLocalMod⟩ := hModulus
  apply parabolic_expansion_profile_sequence_false_of_exponents
    hd hs hs₁ hds hlower hupper hε hεs hκ hμ ν hν
    Ωr hOpen hCapture hExclude Kn (fun n => (hKernel n).1) (fun n => (hKernel n).2)
    r hr ψ v g hH hC (by norm_num : (0 : ℝ) < 1 / 2) hm hb hBarrierOrigin hψ
    (Eventually.of_forall fun n => (hGeom n (r n) (hr n) (hr₁ n)).2) hLocalMod
    (fun R hR => (hCaps R hR).mono fun _ hn => ⟨hn.1, hn.2.1⟩)
    (fun R hR => (hCaps R hR).mono fun _ hn => ⟨hn.2.2.1, hn.2.2.2.1⟩)
    G hG hFull hSharp e hForcing.1 hForcing.2
    (fun R hR => (hCaps R hR).mono fun _ hn => hn.2.2.2.2)
    (Eventually.of_forall fun n => (hUnit n).1) (Eventually.of_forall fun n => (hUnit n).2)

/-- The original physical projection contradiction for a single domain. -/
theorem parabolic_expansion_physical_projection_sequence_false_of_local_regularity
    {d : ℕ} (hd : 0 < d) {s α lower upper ε P m b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hε : 0 < ε) (hεs : ε < s)
    (hP : 0 < P) (hm : 0 < m) (hb : 0 < b) (hH : 0 ≤ H)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω)
    (K : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (htrans : ∀ n, ∀ x y a : Space d, K n (x + a) (y + a) = K n x y)
    (u f : ℕ → SpaceTime d → ℝ) (ψ : ℕ → Space d → ℝ)
    (hψC : ∀ n, Continuous (ψ n))
    (hψ : ∀ n, ∀ x y : Space d, |ψ n x - ψ n y| ≤ H * ‖x - y‖ ^ s)
    (_hΨ : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)), |ψ n x| ≤ 1)
    (hGeom : ∀ n ρ, 0 < ρ → ρ < 1 →
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)),
        |ψ n x| ≤ P * ρ ^ s) ∧
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
        b * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ ψ n x)
    (r T : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₈ : ∀ n, r n ≤ 1 / 8)
    (hrLim : Tendsto r atTop (𝓝 0)) (hT : ∀ n, 1 ≤ T n) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    (∀ n, IsWeakSolution s (fun _ => K n) J (Ω ∩ B) (u n) (f n)) →
    (∀ n, u n =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0) →
    (∀ n, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ univ)), |u n z| ≤ 1) →
    (∀ n, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ (Ω ∩ B))), |f n z| ≤ 1) →
    (∀ n, IsWeakSolution s (fun _ => K n) J (Ω ∩ B) (fun z => ψ n z.2) 0) →
    (∀ n x, x ∈ B \ Ω → ψ n x = 0) →
    (∀ n ρ, r n < ρ → ρ < 1 → parabolicProjectionResidualScore s (s + ε) ρ (u n) (ψ n) ≤ T n) →
    (∀ n, T n / 2 ≤ parabolicProjectionResidualScore s (s + ε) (r n) (u n) (ψ n)) →
    let v (n : ℕ) := parabolicNormalizedProjection s ε (r n) (T n) (u n) (ψ n)
    ParabolicExpansionProfileRegularity s α v → False := by
  intro J B hu huz hU hF hψWeak hψZero hUpper hLower v hLocal
  obtain ⟨ν, hν, hGeometry⟩ := exists_fixed_domain_tangent_compact_capture hΩ h₀
  obtain ⟨hCapture, hExclude⟩ := hGeometry r hr hrLim
  refine parabolic_expansion_moving_projection_sequence_false_of_local_regularity
    hd hs hs₁ hds hlower hupper hε hεs hP hm hb hH (fun _ => Ω) (fun _ => hΩ.1)
    (fun _ => h₀) K hK htrans u f ψ hψC hψ hGeom r T hr hr₈ hrLim hT
    hu huz hU hF hψWeak hψZero hUpper hLower ⟨ν, hν, hCapture, hExclude⟩ ?_ hLocal
  intro hα R hR
  obtain ⟨R₀, hR₀, _, hCharts⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation (K := {(0 : Space d)}) hΩ hα
      isCompact_singleton (singleton_subset_iff.mpr h₀)
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  have hFit : ∀ᶠ n in atTop, r n * R ≤ R₀ :=
    (hrLim.eventually_lt_const (div_pos hR₀ hRpos)).mono fun n hn =>
      ((lt_div_iff₀ hRpos).mp hn).le
  filter_upwards [hFit] with n hn
  obtain ⟨_, _, ν', hν', g, hg₀, hgLip, hMem⟩ :=
    hCharts 0 (mem_singleton _) (r n * R) (mul_pos (hr n) hRpos) hn
  refine ⟨ν', g, hν', hg₀, hgLip, ?_⟩
  intro x hx
  simpa only [zero_add, smul_smul, mem_preimage] using hMem x hx

/-- The physical projection contradiction with the standard supplied modulus. -/
theorem parabolic_expansion_physical_projection_sequence_false
    {d : ℕ} (hd : 0 < d) {s α lower upper ε P m b H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hε : 0 < ε) (hεs : ε < s)
    (hP : 0 < P) (hm : 0 < m) (hb : 0 < b) (hH : 0 ≤ H)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω)
    (K : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (htrans : ∀ n, ∀ x y a : Space d, K n (x + a) (y + a) = K n x y)
    (u f : ℕ → SpaceTime d → ℝ) (ψ : ℕ → Space d → ℝ)
    (hψC : ∀ n, Continuous (ψ n))
    (hψ : ∀ n, ∀ x y : Space d, |ψ n x - ψ n y| ≤ H * ‖x - y‖ ^ s)
    (hΨ : ∀ n, ∀ᵐ x ∂(volume : Measure (Space d)), |ψ n x| ≤ 1)
    (hGeom : ∀ n ρ, 0 < ρ → ρ < 1 →
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)),
        |ψ n x| ≤ P * ρ ^ s) ∧
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
        b * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ ψ n x)
    (r T : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₈ : ∀ n, r n ≤ 1 / 8)
    (hrLim : Tendsto r atTop (𝓝 0)) (hT : ∀ n, 1 ≤ T n) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    (∀ n, IsWeakSolution s (fun _ => K n) J (Ω ∩ B) (u n) (f n)) →
    (∀ n, u n =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0) →
    (∀ n, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ univ)), |u n z| ≤ 1) →
    (∀ n, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ (Ω ∩ B))), |f n z| ≤ 1) →
    (∀ n, IsWeakSolution s (fun _ => K n) J (Ω ∩ B) (fun z => ψ n z.2) 0) →
    (∀ n x, x ∈ B \ Ω → ψ n x = 0) →
    (∀ n ρ, r n < ρ → ρ < 1 → parabolicProjectionResidualScore s (s + ε) ρ (u n) (ψ n) ≤ T n) →
    (∀ n, T n / 2 ≤ parabolicProjectionResidualScore s (s + ε) (r n) (u n) (ψ n)) →
    let v (n : ℕ) := parabolicNormalizedProjection s ε (r n) (T n) (u n) (ψ n)
    (∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
      ∀ᶠ n in atTop,
        (∀ z ∈ Q, |v n z| ≤ C) ∧
        ∀ z ∈ Q, ∀ w ∈ Q,
          |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ))) →
    False := by
  intro J B hu huz hU hF hψWeak hψZero hUpper hLower v hLocal
  exact parabolic_expansion_physical_projection_sequence_false_of_local_regularity
    hd hs hs₁ hds hlower hupper hε hεs hP hm hb hH Ω hΩ h₀ K hK htrans
    u f ψ hψC hψ hΨ hGeom r T hr hr₈ hrLim hT hu huz hU hF hψWeak hψZero hUpper hLower
    (Or.inl ⟨s, 1 / 2, hs, by norm_num, hLocal⟩)

/-- In a fixed domain, local Hölder compactness for the normalized arrays
rules out an unbounded projection envelope. The barrier height and mass
in the contradiction come from the actual distance comparison. -/
theorem parabolic_projection_residual_bound_of_sequence_contradiction
    {d : ℕ} {ι : Type*} (hd : 0 < d) {s ε P m b : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (hb : 0 < b)
    (u : ι → SpaceTime d → ℝ) (ψ : ι → Space d → ℝ)
    (hψC : ∀ i, Continuous (ψ i))
    (hψLp : ∀ i, MemLp (ψ i) 2 (volume.restrict (ball (0 : Space d) 1)))
    (hGeom : ∀ i ρ, 0 < ρ → ρ < 1 →
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)),
        |ψ i x| ≤ P * ρ ^ s) ∧
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
        b * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ ψ i x) :
    let J := Ioo (-1 : ℝ) 0
    (∀ i, AEStronglyMeasurable (u i) (volume.restrict (J ×ˢ (univ : Set (Space d))))) →
    (∀ i, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ univ)), |u i z| ≤ 1) →
    (∀ (k : ℕ → ι) (r T : ℕ → ℝ), (∀ n, 0 < r n) → (∀ n, r n ≤ 1 / 8) →
      Tendsto r atTop (𝓝 0) → (∀ n, 1 ≤ T n) →
      (∀ n ρ, r n < ρ → ρ < 1 →
        parabolicProjectionResidualScore s (s + ε) ρ (u (k n)) (ψ (k n)) ≤ T n) →
      (∀ n, T n / 2 ≤ parabolicProjectionResidualScore s (s + ε) (r n) (u (k n)) (ψ (k n))) →
      False) →
    ∃ M : ℝ, 0 < M ∧ ∀ i ρ, 0 < ρ → ρ < 1 →
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (cylinder s univ ρ)),
        |parabolicProjectionResidual s ρ (u i) (ψ i) z| ≤ M * ρ ^ (s + ε) := by
  intro J hMeasU hU hContradiction
  let B := ball (0 : Space d) 1
  have huLp (i : ι) : MemLp (u i) 2 (volume.restrict (J ×ˢ B)) :=
    parabolic_unit_projection_memLp (u i) (hMeasU i) (hU i)
  obtain ⟨N, hN, hRaw⟩ := parabolic_projection_uniform_residual_bound_exists hd hs hP hm hb
  have hGlobal (i : ι) (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
      eLpNorm (parabolicProjectionResidual s ρ (u i) (ψ i)) ∞
        (volume.restrict (cylinder s univ ρ)) ≤ ENNReal.ofReal N := by
    have hUnitMem : MemLp (u i) 2 (volume.restrict (cylinder s univ 1)) := by
      simpa only [cylinder, univ_inter, Real.one_rpow] using huLp i
    have hUnitBound : ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict
        (cylinder s univ 1)), |u i z| ≤ 1 := by
      simp only [cylinder, univ_inter, Real.one_rpow]
      exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ B)) (hU i)
    exact hRaw (u i) hUnitMem hUnitBound (ψ i) (hψLp i) ρ hρ hρ₁
      (hGeom i ρ hρ hρ₁).1 (hGeom i ρ hρ hρ₁).2
  let score (i : ι) (ρ : ℝ) := parabolicProjectionResidualScore s (s + ε) ρ (u i) (ψ i)
  have hScore : ∃ M : ℝ, 0 < M ∧ ∀ i ρ, 0 < ρ → ρ < 1 → score i ρ ≤ M := by
    by_contra! hFail
    have hUnbounded (L : ℝ) : ∃ i ρ, 0 < ρ ∧ ρ < 1 ∧ L < score i ρ := by
      obtain ⟨i, ρ, hρ, hρ₁, hi⟩ :=
        hFail (max 1 L) (one_pos.trans_le (le_max_left _ _))
      exact ⟨i, ρ, hρ, hρ₁, (le_max_right _ _).trans_lt hi⟩
    have hBdd := bddAbove_parabolic_projection_scores_of_uniform_bound
      (add_nonneg hs.le hε.le) hN.le u ψ hGlobal
    obtain ⟨k, r, hr, hr₈, hLim, hT, _, hLow, hHigh⟩ :=
      exists_parabolic_projection_envelope_sequence score hBdd hUnbounded
    let T (n : ℕ) := sSup (parabolicProjectionScoresAbove score (r n))
    have hEnvelope (n : ℕ) (ρ : ℝ) (hρ : r n < ρ) (hρ₁ : ρ < 1) :
        parabolicProjectionResidualScore s (s + ε) ρ (u (k n)) (ψ (k n)) ≤ T n :=
      hHigh n (k n) ρ hρ hρ₁
    exact hContradiction k r T hr hr₈ hLim hT hEnvelope hLow
  obtain ⟨M, hM, hUpper⟩ := hScore
  refine ⟨M, hM, fun i ρ hρ hρ₁ => ?_⟩
  have hMeas : AEStronglyMeasurable (parabolicProjectionResidual s ρ (u i) (ψ i))
      (volume.restrict (cylinder s univ ρ)) := by
    simp only [cylinder, univ_inter]
    have hULp := parabolic_projection_memLp_restrict hs hρ hρ₁.le (u i) (huLp i)
    exact hULp.aestronglyMeasurable.sub
      (((hψC i).comp continuous_snd).aestronglyMeasurable.const_mul _)
  exact ae_parabolic_projection_residual_le_of_score_le hρ (u i) (ψ i) hMeas
    ((hGlobal i ρ hρ hρ₁).trans_lt ENNReal.ofReal_lt_top) (hUpper i ρ hρ hρ₁)

/-- The fixed-domain specialization uses the original profile geometry and
local regularity to contradict the selected projection sequence. -/
theorem parabolic_projection_residual_bound_of_profile_regularity
    {d : ℕ} {ι : Type*} (hd : 0 < d) {s α lower upper ε H b₁ b₂ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hε : 0 < ε) (hεs : ε < s)
    (hH : 0 ≤ H) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω)
    (K : ι → Space d → Space d → ℝ≥0∞)
    (hK : ∀ i, IsEllipticKernel s lower upper (fun _ : ℝ => K i))
    (htrans : ∀ i, ∀ x y a : Space d, K i (x + a) (y + a) = K i x y)
    (u f : ι → SpaceTime d → ℝ) (ψ : ι → Space d → ℝ)
    (hψC : ∀ i, Continuous (ψ i))
    (hψ : ∀ i, ∀ x y : Space d, |ψ i x - ψ i y| ≤ H * ‖x - y‖ ^ s)
    (hΨ : ∀ i, ∀ᵐ x ∂(volume : Measure (Space d)), |ψ i x| ≤ 1)
    (hCompare : ∀ i x, x ∈ Ω ∩ ball (0 : Space d) (1 / 2) →
      b₁ * boundaryDistance Ω x ^ s ≤ ψ i x ∧ ψ i x ≤ b₂ * boundaryDistance Ω x ^ s) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    (∀ i, IsWeakSolution s (fun _ => K i) J (Ω ∩ B) (u i) (f i)) →
    (∀ i, u i =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0) →
    (∀ i, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ univ)), |u i z| ≤ 1) →
    (∀ i, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ (Ω ∩ B))), |f i z| ≤ 1) →
    (∀ i, IsWeakSolution s (fun _ => K i) J (Ω ∩ B) (fun z => ψ i z.2) 0) →
    (∀ i x, x ∈ B \ Ω → ψ i x = 0) →
    (∀ (k : ℕ → ι) (r T : ℕ → ℝ), (∀ n, 0 < r n) → (∀ n, r n ≤ 1 / 8) →
      Tendsto r atTop (𝓝 0) → (∀ n, 1 ≤ T n) →
      (∀ n ρ, r n < ρ → ρ < 1 →
        parabolicProjectionResidualScore s (s + ε) ρ (u (k n)) (ψ (k n)) ≤ T n) →
      let v (n : ℕ) := parabolicNormalizedProjection s ε (r n) (T n) (u (k n)) (ψ (k n))
      ParabolicExpansionProfileRegularity s α v) →
    ∃ M : ℝ, 0 < M ∧ ∀ i ρ, 0 < ρ → ρ < 1 →
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (cylinder s univ ρ)),
        |parabolicProjectionResidual s ρ (u i) (ψ i) z| ≤ M * ρ ^ (s + ε) := by
  intro J B hu huz hU hF hψWeak hψZero hLocal
  obtain ⟨P, m, b, hP, hm, hb, hGeometry⟩ :=
    parabolic_projection_profile_budgets_exists hd hs hb₁ hb₂ Ω hΩ h₀
  have hGeom (i : ι) := hGeometry (ψ i) (hΨ i) (fun x hx hxo => hψZero i x ⟨hx, hxo⟩)
    (hCompare i)
  have hψLp (i : ι) : MemLp (ψ i) 2 (volume.restrict B) := by
    have : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    exact MemLp.of_bound (hψC i).aestronglyMeasurable 1
      (by simpa only [Real.norm_eq_abs] using ae_restrict_of_ae (hΨ i))
  apply parabolic_projection_residual_bound_of_sequence_contradiction
    hd hs hε hP hm hb u ψ hψC hψLp hGeom (fun i => (hu i).2.2.2.1) hU
  intro k r T hr hr₈ hLim hT hEnvelope hLow
  exact parabolic_expansion_physical_projection_sequence_false_of_local_regularity hd hs hs₁ hds
    hlower hupper hε hεs hP hm hb hH Ω hΩ h₀ (K ∘ k) (fun n => hK (k n))
    (fun n => htrans (k n)) (u ∘ k) (f ∘ k) (ψ ∘ k) (fun n => hψC (k n))
    (fun n => hψ (k n)) (fun n => hΨ (k n)) (fun n => hGeom (k n))
    r T hr hr₈ hLim hT (fun n => hu (k n)) (fun n => huz (k n)) (fun n => hU (k n))
    (fun n => hF (k n)) (fun n => hψWeak (k n)) (fun n => hψZero (k n))
    hEnvelope hLow (hLocal k r T hr hr₈ hLim hT hEnvelope)

/-- The uniform residual statement with the standard supplied modulus. -/
theorem parabolic_projection_residual_bound_of_profile_compactness
    {d : ℕ} {ι : Type*} (hd : 0 < d) {s α lower upper ε H b₁ b₂ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hε : 0 < ε) (hεs : ε < s)
    (hH : 0 ≤ H) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω)
    (K : ι → Space d → Space d → ℝ≥0∞)
    (hK : ∀ i, IsEllipticKernel s lower upper (fun _ : ℝ => K i))
    (htrans : ∀ i, ∀ x y a : Space d, K i (x + a) (y + a) = K i x y)
    (u f : ι → SpaceTime d → ℝ) (ψ : ι → Space d → ℝ)
    (hψC : ∀ i, Continuous (ψ i))
    (hψ : ∀ i, ∀ x y : Space d, |ψ i x - ψ i y| ≤ H * ‖x - y‖ ^ s)
    (hΨ : ∀ i, ∀ᵐ x ∂(volume : Measure (Space d)), |ψ i x| ≤ 1)
    (hCompare : ∀ i x, x ∈ Ω ∩ ball (0 : Space d) (1 / 2) →
      b₁ * boundaryDistance Ω x ^ s ≤ ψ i x ∧ ψ i x ≤ b₂ * boundaryDistance Ω x ^ s) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    (∀ i, IsWeakSolution s (fun _ => K i) J (Ω ∩ B) (u i) (f i)) →
    (∀ i, u i =ᵐ[(volume : Measure (SpaceTime d)).restrict (J ×ˢ (B \ Ω))] 0) →
    (∀ i, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ univ)), |u i z| ≤ 1) →
    (∀ i, ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (J ×ˢ (Ω ∩ B))), |f i z| ≤ 1) →
    (∀ i, IsWeakSolution s (fun _ => K i) J (Ω ∩ B) (fun z => ψ i z.2) 0) →
    (∀ i x, x ∈ B \ Ω → ψ i x = 0) →
    (∀ (k : ℕ → ι) (r T : ℕ → ℝ), (∀ n, 0 < r n) → (∀ n, r n ≤ 1 / 8) →
      Tendsto r atTop (𝓝 0) → (∀ n, 1 ≤ T n) →
      (∀ n ρ, r n < ρ → ρ < 1 →
        parabolicProjectionResidualScore s (s + ε) ρ (u (k n)) (ψ (k n)) ≤ T n) →
      let v (n : ℕ) := parabolicNormalizedProjection s ε (r n) (T n) (u (k n)) (ψ (k n))
      ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
        let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
        ∀ᶠ n in atTop,
          (∀ z ∈ Q, |v n z| ≤ C) ∧
          ∀ z ∈ Q, ∀ w ∈ Q,
            |v n z - v n w| ≤ C * (‖z.2 - w.2‖ ^ s + |z.1 - w.1| ^ (1 / 2 : ℝ))) →
    ∃ M : ℝ, 0 < M ∧ ∀ i ρ, 0 < ρ → ρ < 1 →
      ∀ᵐ z ∂((volume : Measure (SpaceTime d)).restrict (cylinder s univ ρ)),
        |parabolicProjectionResidual s ρ (u i) (ψ i) z| ≤ M * ρ ^ (s + ε) := by
  intro J B hu huz hU hF hψWeak hψZero hLocal
  exact parabolic_projection_residual_bound_of_profile_regularity
    hd hs hs₁ hds hlower hupper hε hεs hH hb₁ hb₂ Ω hΩ h₀ K hK htrans u f ψ
    hψC hψ hΨ hCompare hu huz hU hF hψWeak hψZero
    (fun k r T hr hr₈ hLim hT hEnv =>
      Or.inl ⟨s, 1 / 2, hs, by norm_num, hLocal k r T hr hr₈ hLim hT hEnv⟩)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
