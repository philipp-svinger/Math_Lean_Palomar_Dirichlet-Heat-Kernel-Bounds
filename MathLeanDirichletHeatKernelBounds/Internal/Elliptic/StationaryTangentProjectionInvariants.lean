/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentProjectionGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicProjectionUnitInvariants

/-! Exact stationary projection data, before passing to the corrected sequence. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The original stationary least-squares score supplies the exact
normalized residual, global growth and the two projection invariants. -/
theorem stationary_tangent_projection_invariants_exists
    {d : ℕ} (hd : 0 < d) {s ε P m a : ℝ}
    (hs : 0 < s) (hε : 0 < ε) (hP : 0 < P) (hm : 0 < m) (ha : 0 < a) :
    ∃ N G Q : ℝ, 0 < N ∧ 0 < G ∧ 0 < Q ∧
      ∀ (u B : Space d → ℝ), Continuous u → Continuous B →
        (∀ x, |u x| ≤ 1) → (∀ x, |B x| ≤ P * ‖x‖ ^ s) →
        (∀ ρ : ℝ, 0 < ρ →
          ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
            a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
            ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ B x) →
        let U (z : SpaceTime d) := u z.2
        let q (ρ : ℝ) := parabolicProjectionCoefficient s ρ U B
        let score (ρ : ℝ) := parabolicProjectionResidualScore s (s + ε) ρ U B
        (∀ ρ : ℝ, 0 < ρ → ρ < 1 → score ρ ≤ N / ρ ^ (s + ε)) ∧
        ∀ r : ℝ, 0 < r → r ≤ 1 / 8 → ∀ T : ℝ, 1 ≤ T →
          (∀ ρ : ℝ, r < ρ → ρ < 1 → score ρ ≤ T) → T / 2 ≤ score r →
          let v (x : Space d) := (u (r • x) - q r * B (r • x)) / (r ^ (s + ε) * T)
          let p (x : Space d) := B (r • x) / r ^ s
          |q r| ≤ Q * T ∧
          (∀ x, |v x| ≤ G * (1 + ‖x‖ ^ (s + ε))) ∧
          (∫ _t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1, v x * p x) = 0 ∧
          ENNReal.ofReal (1 / 2) ≤ eLpNorm (fun z : SpaceTime d => v z.2) ∞
            (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1)) := by
  obtain ⟨N, hN, hBound⟩ := parabolic_projection_uniform_residual_bound_exists hd hs hP hm ha
  obtain ⟨G, Q, hG, hQ, hGrowth⟩ := stationary_tangent_projection_growth_exists hd hs hε hP hm ha
  refine ⟨N, G, Q, hN, hG, hQ, ?_⟩
  intro u B hu hB hU hBAbs hMass U q score
  let J := Ioo (-1 : ℝ) 0
  let E := ball (0 : Space d) 1
  let V (r : ℝ) := Ioo (-(r ^ (2 * s))) 0 ×ˢ ball (0 : Space d) r
  have hUCont : Continuous U := hu.comp continuous_snd
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict E) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (J ×ˢ E)) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have huLp : MemLp U 2 (volume.restrict (J ×ˢ E)) :=
    MemLp.of_bound hUCont.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hU z.2)
  have hBUpper (r : ℝ) :
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 r), |B x| ≤ P * r ^ s := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet (ball (0 : Space d) r))]
      with x hx
    exact (hBAbs x).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (mem_ball_zero_iff.mp hx).le hs.le) hP.le)
  have hBLp : MemLp B 2 (volume.restrict E) := MemLp.of_bound hB.aestronglyMeasurable P
    (by simpa only [E, Real.one_rpow, mul_one, Real.norm_eq_abs] using hBUpper 1)
  have hGeom (ρ : ℝ) (hρ : 0 < ρ) (_hρ₁ : ρ < 1) :
      (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 ρ), |B x| ≤ P * ρ ^ s) ∧
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball 0 ρ ∧
        a * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ B x :=
    ⟨hBUpper ρ, hMass ρ hρ⟩
  have hResBound (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
      eLpNorm (parabolicProjectionResidual s ρ U B) ∞ (volume.restrict (cylinder s univ ρ)) ≤
        ENNReal.ofReal N :=
    hBound U (by simpa only [cylinder, univ_inter, Real.one_rpow, J, E] using huLp)
      (Eventually.of_forall fun z => hU z.2) B hBLp ρ hρ hρ₁ (hBUpper ρ) (hMass ρ hρ)
  have hScore (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) : score ρ ≤ N / ρ ^ (s + ε) := by
    change (eLpNorm _ ∞ (volume.restrict (cylinder s univ ρ))).toReal / ρ ^ (s + ε) ≤ _
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hρ.le _)
    rw [← ENNReal.toReal_ofReal hN.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hResBound ρ hρ hρ₁)
  refine ⟨hScore, ?_⟩
  intro r hr hr₈ T hT hEnvelope hLower v p
  have hr₁ : r < 1 := hr₈.trans_lt (by norm_num)
  have hFinite (ρ : ℝ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
      eLpNorm (parabolicProjectionResidual s ρ U B) ∞
        (volume.restrict (cylinder s univ ρ)) < ⊤ :=
    (hResBound ρ hρ hρ₁).trans_lt ENNReal.ofReal_lt_top
  have hEnvelopeAE (ρ : ℝ) (hρ : r < ρ) (hρ₁ : ρ < 1) :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (V ρ),
        |u z.2 - q ρ * B z.2| ≤ T * ρ ^ (s + ε) := by
    have hCont : Continuous (parabolicProjectionResidual s ρ U B) :=
      hUCont.sub (continuous_const.mul (hB.comp continuous_snd))
    have hρ₀ : 0 < ρ := hr.trans hρ
    simpa only [V, q, cylinder, univ_inter, parabolicProjectionResidual, U] using
      ae_parabolic_projection_residual_le_of_score_le hρ₀ U B hCont.aestronglyMeasurable
        (hFinite ρ hρ₀ hρ₁) (hEnvelope ρ hρ hρ₁)
  have hData := hGrowth u B hu hB hU hBAbs huLp hBLp hGeom r hr hr₈ T hT hEnvelopeAE
  refine ⟨hData.1, hData.2, ?_⟩
  obtain ⟨A, hA, hAE, hVol, hPositive⟩ := hMass r hr
  have hVolPos : 0 < (volume : Measure (Space d)) A := by
    have hReal : 0 < (volume : Measure (Space d)).real A :=
      (mul_pos ha (Real.rpow_pos_of_pos hr _)).trans_le hVol
    by_contra! h
    have hZero : (volume : Measure (Space d)) A = 0 := le_antisymm h bot_le
    rw [measureReal_def, hZero, ENNReal.toReal_zero] at hReal
    exact (lt_irrefl _ hReal)
  have hTime : r ^ (2 * s) ≤ 1 := Real.rpow_le_one hr.le hr₁.le (by positivity)
  have hSub : V r ⊆ J ×ˢ E :=
    prod_mono (Ioo_subset_Ioo_left (neg_le_neg hTime)) (ball_subset_ball hr₁.le)
  have hULocal := huLp.mono_measure (Measure.restrict_mono_set _ hSub)
  have hBLocal := hBLp.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hr₁.le))
  have hLowerNorm : ENNReal.ofReal ((r ^ (s + ε) * T) / 2) ≤
      eLpNorm (parabolicProjectionResidual s r U B) ∞ (volume.restrict (V r)) := by
    have h := parabolic_projection_residual_norm_ge_of_score_ge hr U B (hFinite r hr hr₁) hLower
    have hScale : r ^ (s + ε) * T / 2 = (T / 2) * r ^ (s + ε) := by ring
    simpa only [V, cylinder, univ_inter, hScale] using h
  have hAmp := mul_pos (Real.rpow_pos_of_pos hr (s + ε)) (zero_lt_one.trans_le hT)
  exact parabolic_normalized_projection_unit_invariants hs hr hAmp U B A hA hAE hVolPos
    (m * r ^ s) (mul_pos hm (Real.rpow_pos_of_pos hr _)) hPositive hULocal hBLocal hLowerNorm

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
