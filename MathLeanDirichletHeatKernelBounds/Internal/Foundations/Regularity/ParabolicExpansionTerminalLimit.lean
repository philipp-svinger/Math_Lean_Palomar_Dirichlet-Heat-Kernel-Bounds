/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicTerminalConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Orthogonality and the essential-supremum lower bound pass through the
terminal cylinder in the parabolic expansion argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem eLpNorm_top_lower_of_tendstoUniformlyOn
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {Q : Set α}
    (hQ : MeasurableSet Q)
    (f : ℕ → α → ℝ) (v : α → ℝ)
    (hv : AEStronglyMeasurable v (μ.restrict Q))
    (hf : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (μ.restrict Q))
    (hUniform : TendstoUniformlyOn f v atTop Q)
    {a : ℝ} (ha : 0 < a)
    (hLower : ∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (f n) ∞ (μ.restrict Q)) :
    ENNReal.ofReal a ≤ eLpNorm v ∞ (μ.restrict Q) := by
  by_contra! h
  let e := eLpNorm v ∞ (μ.restrict Q)
  have hTop : e ≠ ∞ := (lt_trans h ENNReal.ofReal_lt_top).ne
  have hLt : e.toReal < a := by
    simpa only [ENNReal.toReal_ofReal ha.le] using
      (ENNReal.toReal_lt_toReal hTop ENNReal.ofReal_ne_top).2 h
  let ε := (a - e.toReal) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith only [hLt]
  obtain ⟨n, hDistance, hnMeas, hnLower⟩ :=
    ((Metric.tendstoUniformlyOn_iff.mp hUniform ε hε).and (hf.and hLower)).exists
  have hDiff : eLpNorm (f n - v) ∞ (μ.restrict Q) ≤ ENNReal.ofReal ε := by
    rw [eLpNorm_exponent_top (hnMeas.sub hv)]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [ae_restrict_mem hQ] with x hx
    change |f n x - v x| ≤ ε
    exact ((Real.dist_eq _ _).symm.trans (dist_comm _ _)).le.trans (hDistance x hx).le
  have hAdd : eLpNorm (f n) ∞ (μ.restrict Q) ≤ e + ENNReal.ofReal ε := by
    calc
      _ = eLpNorm (v + (f n - v)) ∞ (μ.restrict Q) := by
        congr 1
        exact (add_sub_cancel _ _).symm
      _ ≤ e + eLpNorm (f n - v) ∞ (μ.restrict Q) := eLpNorm_add_le le_top
      _ ≤ _ := add_le_add_right hDiff e
  have hSmall : e + ENNReal.ofReal ε < ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_toReal hTop, ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le]
    exact (ENNReal.ofReal_lt_ofReal_iff ha).2 (by dsimp only [ε]; linarith only [hLt])
  exact (not_le_of_gt hSmall) (hnLower.trans hAdd)

/-- Local uniform convergence through terminal time preserves both
normalized projection invariants on the open unit cylinder. -/
theorem parabolic_expansion_terminal_invariants_of_uniform
    {d : ℕ} {a : ℝ} (ha : 0 < a)
    (F : ℕ → SpaceTime d → ℝ) (V : SpaceTime d → ℝ)
    (ψ : ℕ → Space d → ℝ) (φ : Space d → ℝ) (hφ : Continuous φ) :
    let Q := Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1
    let K := Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space d) 1
    (∀ᶠ n in atTop, ContinuousOn (F n) K) →
    ContinuousOn V K →
    (∀ᶠ n in atTop, ContinuousOn (ψ n) (closedBall (0 : Space d) 1)) →
    TendstoUniformlyOn F V atTop K →
    TendstoUniformlyOn ψ φ atTop (closedBall (0 : Space d) 1) →
    (∀ᶠ n in atTop, (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1,
      F n (t, x) * ψ n x) = 0) →
    (∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (F n) ∞ (volume.restrict Q)) →
    (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1, V (t, x) * φ x) = 0 ∧
      ENNReal.ofReal a ≤ eLpNorm V ∞ (volume.restrict Q) := by
  intro Q K hF hV hψ hUniform hBUniform hOrth hLower
  let I := Ioo (-1 : ℝ) 0
  let B := ball (0 : Space d) 1
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_ball
  have hQK : Q ⊆ K := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hStrong : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ :=
    hF.mono fun _ hn => (hn.mono hQK).aestronglyMeasurable hQ
  have hMeas : AEStronglyMeasurable V μ := (hV.mono hQK).aestronglyMeasurable hQ
  refine ⟨?_, eLpNorm_top_lower_of_tendstoUniformlyOn hQ F V hMeas hStrong
    (hUniform.mono hQK) ha hLower⟩
  have hCompact : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hBCompact : IsCompact (closedBall (0 : Space d) 1) := isCompact_closedBall _ _
  obtain ⟨S, hS⟩ := hCompact.exists_bound_of_continuousOn hV
  obtain ⟨P, hP⟩ := hBCompact.exists_bound_of_continuousOn hφ.continuousOn
  let G (n : ℕ) (z : SpaceTime d) := F n z * ψ n z.2
  let g (z : SpaceTime d) := V z * φ z.2
  have hGCont : ∀ᶠ n in atTop, ContinuousOn (G n) K :=
    (hF.and hψ).mono fun _ ⟨hf, hn⟩ => hf.mul (hn.comp continuous_snd.continuousOn fun _ hz => hz.2)
  have hgCont : ContinuousOn g K := hV.mul (hφ.comp continuous_snd).continuousOn
  have hGMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) μ :=
    hGCont.mono fun _ hn => (hn.mono hQK).aestronglyMeasurable hQ
  have hGBound : ∀ᶠ n in atTop, ∀ᵐ z ∂μ, ‖G n z‖ ≤ (max S 0 + 1) * (max P 0 + 1) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hUniform 1 zero_lt_one,
      Metric.tendstoUniformlyOn_iff.mp hBUniform 1 zero_lt_one] with n hn hnB
    filter_upwards [ae_restrict_mem hQ] with z hz
    have hzK := hQK hz
    have hFirst : ‖F n z‖ ≤ max S 0 + 1 := by
      have hDiff : ‖F n z - V z‖ < 1 := by
        simpa only [dist_comm (V z), dist_eq_norm] using hn z hzK
      calc
        ‖F n z‖ ≤ ‖F n z - V z‖ + ‖V z‖ := norm_le_norm_sub_add _ _
        _ ≤ _ := add_le_add hDiff.le ((hS z hzK).trans (le_max_left _ _)) |>.trans_eq (add_comm _ _)
    have hSecond : ‖ψ n z.2‖ ≤ max P 0 + 1 := by
      have hDiff : ‖ψ n z.2 - φ z.2‖ < 1 := by
        simpa only [dist_comm (φ z.2), dist_eq_norm] using hnB z.2 hzK.2
      calc
        ‖ψ n z.2‖ ≤ ‖ψ n z.2 - φ z.2‖ + ‖φ z.2‖ := norm_le_norm_sub_add _ _
        _ ≤ _ :=
          (add_le_add hDiff.le ((hP z.2 hzK.2).trans (le_max_left _ _))).trans_eq (add_comm _ _)
    change ‖F n z * ψ n z.2‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul hFirst hSecond (norm_nonneg _) (by positivity)
  have hGTendsto : ∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (g z)) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    exact (hUniform.tendsto_at (hQK hz)).mul (hBUniform.tendsto_at (hQK hz).2)
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (I ×ˢ B))
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hT : Tendsto (fun n => ∫ z, G n z ∂μ) atTop (𝓝 (∫ z, g z ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence _ hGMeas hGBound (integrable_const _) hGTendsto
  have hGZero : (fun n => ∫ z, G n z ∂μ) =ᶠ[atTop] fun _ => (0 : ℝ) := by
    filter_upwards [hGCont, hOrth] with n hn hnOrth
    have hInt : Integrable (G n) (volume.restrict (I ×ˢ B)) :=
      (hn.integrableOn_compact hCompact).mono_set hQK
    rw [spacetime_restrict_eq_prod] at hInt
    change (∫ z in I ×ˢ B, G n z) = 0
    rw [spacetime_restrict_eq_prod, integral_prod _ hInt]
    exact hnOrth
  have hZero : (∫ z, g z ∂μ) = 0 :=
    tendsto_nhds_unique hT (tendsto_const_nhds.congr' hGZero.symm)
  have hgInt : Integrable g (volume.restrict (I ×ˢ B)) :=
    (hgCont.integrableOn_compact hCompact).mono_set hQK
  rw [spacetime_restrict_eq_prod] at hgInt
  change (∫ z in I ×ˢ B, g z) = 0 at hZero
  rwa [spacetime_restrict_eq_prod, integral_prod _ hgInt] at hZero

/-- The original orthogonality and lower essential-supremum bound persist
on the unit cylinder. The local convergence on the ancient strip is
used together with the eventual uniform up-to-terminal Hölder bound. -/
theorem parabolic_expansion_terminal_limit
    {d : ℕ} {s β C a : ℝ} (hs : 0 < s) (hβ : 0 < β) (hC : 0 ≤ C) (ha : 0 < a)
    (f : ℕ → SpaceTime d → ℝ) (v : SpaceTime d → ℝ)
    (ψ : ℕ → Space d → ℝ) (φ : Space d → ℝ) (hφ : Continuous φ)
    (hLocal : TendstoLocallyUniformlyOn f v atTop (Iio (0 : ℝ) ×ˢ (univ : Set (Space d))))
    (hBarrier : TendstoLocallyUniformly ψ φ atTop)
    (hψ : ∀ᶠ n in atTop, ContinuousOn (ψ n) (closedBall (0 : Space d) 1))
    (hNorm : ∀ᶠ n in atTop, parabolicHolderNorm s β
      (Ioo (-2 : ℝ) 0 ×ˢ ball (0 : Space d) 2) (f n) ≤ ENNReal.ofReal C) :
    let Q := Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1
    (∀ᶠ n in atTop, (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1,
      f n (t, x) * ψ n x) = 0) →
    (∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (f n) ∞ (volume.restrict Q)) →
      (∫ t in Ioo (-1 : ℝ) 0, ∫ x in ball (0 : Space d) 1, v (t, x) * φ x) = 0 ∧
      ENNReal.ofReal a ≤ eLpNorm v ∞ (volume.restrict Q) := by
  intro Q hOrth hLower
  let I := Ioo (-1 : ℝ) 0
  let B := ball (0 : Space d) 1
  let U := Ioo (-2 : ℝ) 0 ×ˢ ball (0 : Space d) 2
  let K := Icc (-1 : ℝ) 0 ×ˢ closedBall (0 : Space d) 1
  let μ := (volume : Measure (SpaceTime d)).restrict Q
  have hQ : MeasurableSet Q := (isOpen_Ioo.prod isOpen_ball).measurableSet
  have hQK : Q ⊆ K := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hQU : Q ⊆ U := prod_mono (Ioo_subset_Ioo_left (by norm_num)) (ball_subset_ball (by norm_num))
  obtain ⟨F, V, hF, hV, hFeq, hVeq, hUniform⟩ :=
    parabolic_tendstoUniformlyOn_closed_unit_of_local hs hβ hC f v hLocal hNorm
  have hVA : V =ᵐ[μ] v := (hVeq.mono hQU).aeEq_restrict hQ
  have hFA : ∀ᶠ n in atTop, F n =ᵐ[μ] f n :=
    hFeq.mono fun _ hn => (hn.mono hQU).aeEq_restrict hQ
  have hFOrth : ∀ᶠ n in atTop,
      (∫ t in I, ∫ x in B, F n (t, x) * ψ n x) = 0 := by
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    filter_upwards [hFeq, hψ, hOrth] with n hnEq hnΨ hnOrth
    let G (z : SpaceTime d) := F n z * ψ n z.2
    have hGCont : ContinuousOn G K :=
      (hF n).mul (hnΨ.comp continuous_snd.continuousOn fun _ hz => hz.2)
    have hInt : Integrable G μ := (hGCont.integrableOn_compact hK).mono_set hQK
    have hEq : G =ᵐ[μ] fun z => f n z * ψ n z.2 :=
      ((hnEq.mono hQU).aeEq_restrict hQ).mul EventuallyEq.rfl
    have hInt' := hInt.congr hEq
    change Integrable G (volume.restrict (I ×ˢ B)) at hInt
    change Integrable _ (volume.restrict (I ×ˢ B)) at hInt'
    have he := integral_congr_ae hEq
    change (∫ z in I ×ˢ B, G z) = (∫ z in I ×ˢ B, f n z * ψ n z.2) at he
    rw [spacetime_restrict_eq_prod] at hInt hInt' he
    rw [integral_prod _ hInt, integral_prod _ hInt'] at he
    exact he.trans hnOrth
  have hFLower : ∀ᶠ n in atTop, ENNReal.ofReal a ≤ eLpNorm (F n) ∞ μ := by
    filter_upwards [hFA, hLower] with n hn h
    rw [eLpNorm_congr_ae hn]
    exact h
  have hBCompact : IsCompact (closedBall (0 : Space d) 1) := isCompact_closedBall _ _
  have hBUniform : TendstoUniformlyOn ψ φ atTop (closedBall (0 : Space d) 1) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hBCompact).mp
      hBarrier.tendstoLocallyUniformlyOn
  have hInv := parabolic_expansion_terminal_invariants_of_uniform ha F V ψ φ hφ
    (Eventually.of_forall hF) hV hψ hUniform hBUniform hFOrth hFLower
  refine ⟨?_, hInv.2.trans_eq (eLpNorm_congr_ae hVA)⟩
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let G (z : SpaceTime d) := V z * φ z.2
  have hGInt : Integrable G μ :=
    ((hV.mul (hφ.comp continuous_snd).continuousOn).integrableOn_compact hK).mono_set hQK
  have hEq : G =ᵐ[μ] fun z => v z * φ z.2 := hVA.mul EventuallyEq.rfl
  have hVInt := hGInt.congr hEq
  have he := integral_congr_ae hEq
  change Integrable G (volume.restrict (I ×ˢ B)) at hGInt
  change Integrable _ (volume.restrict (I ×ˢ B)) at hVInt
  change (∫ z in I ×ˢ B, G z) = (∫ z in I ×ˢ B, v z * φ z.2) at he
  rw [spacetime_restrict_eq_prod] at hGInt hVInt he
  rw [integral_prod _ hGInt, integral_prod _ hVInt] at he
  exact he.symm.trans hInv.1

end MathLeanDirichletHeatKernelBounds.Internal
