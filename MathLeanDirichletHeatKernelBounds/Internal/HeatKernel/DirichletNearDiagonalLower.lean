/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedOpenEvaluations

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughTransitionDiagonal

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughBallSurvivalStep

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEndpointDiagonal
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBallSurvivalStep
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletColumnLoading
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletColumnPropagation
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionLowerChain
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.NearDiagonalMesh

/-! The near-diagonal branch of Proposition 9.2 on the actual transition family. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal InnerProductSpace

-- The two meshes are transported between dependent canonical endpoint operators.
/-- Interior near-diagonal lower bound on arbitrary bounded open sets. -/
theorem dirichlet_shifted_near_diagonal_lower_bounded_open_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          dist x.val y.val ≤ κ * (b - a) ^ (1 / (2 * s)) →
          c / ((b - a) ^ (1 / (2 * s))) ^ d ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨N, hN, κ, hκ, hκsmall, hFitScale⟩ := near_diagonal_mesh_parameters_exists hs hDepth
  obtain ⟨c₁, hc₁, hIndicatorStepUniform⟩ :=
    dirichlet_rough_fitted_ball_indicator_survival_step_exists hd hs hs₁ hds hlower hupper
  obtain ⟨D, hD, hDiagonalUniform⟩ :=
    rough_transition_diagonal_bound_of_evaluations hd hs hs₁ hds hlower hupper
  let m₀ := c₁ ^ N
  have hm₀ : 0 < m₀ := pow_pos hc₁ N
  obtain ⟨c₂, hc₂, hCutoffStepUniform⟩ :=
    dirichlet_rough_fitted_cutoff_survival_step_exists hd hs hs₁ hds hlower hupper hm₀ hD.le
  let n := N - 1
  have hn : n + 1 = N := Nat.sub_add_cancel hN
  let c := c₂ * c₁ ^ n
  have hc : 0 < c := mul_pos hc₂ (pow_pos hc₁ n)
  refine ⟨κ, c, hκ, hc, ?_⟩
  intro Ω hΩ hBounded K hK S P Q k hComp a b ha hab hb x y hDepthXY hNear
  have hEvaluations := bounded_open_dirichlet_evaluations_exist hd hs hs₁ hds hlower hupper Ω hΩ
    hBounded
  let m := (a + b) / 2
  let L := (b - a) ^ (1 / (2 * s))
  let R := ((b - a) / (3 * (N : ℝ))) ^ (1 / (2 * s))
  let r := R / 8
  let Δ := (3 / 2 : ℝ) * R ^ (2 * s)
  let τ := nearDiagonalMeshFirstTime a Δ
  let υ := nearDiagonalMeshSecondTime m Δ
  have hDepthX := hDepthXY.trans (min_le_left _ _)
  obtain ⟨hτ, hυ, hτ0, hτN, hυ0, hυN, hτinc, hυinc, hRange, _, hΔ, hr, hFit, hyBall,
      _, _, hrMiddle⟩ :=
    near_diagonal_mesh_geometry hd hs hN hκ hκsmall hFitScale a b ha hab hb Ω hΩ hBounded
      x.val y.val x.property hDepthX hNear
  change StrictMono τ at hτ
  change StrictMono υ at hυ
  change τ 0 = a at hτ0
  change τ N = m at hτN
  change υ 0 = m at hυ0
  change υ N = b at hυN
  change ∀ i, τ (i + 1) - τ i = Δ at hτinc
  change ∀ i, υ (i + 1) - υ i = Δ at hυinc
  change ∀ i ≤ N, 0 ≤ τ i ∧ a ≤ τ i ∧ τ i ≤ m ∧ m ≤ υ i ∧ υ i ≤ b ∧ υ i ≤ 1 at hRange
  change 0 < r at hr
  change ball x.val (16 * R / 7) ⊆ Ω at hFit
  change y.val ∈ ball x.val r at hyBall
  change r ≤ (m - a) ^ (1 / (2 * s)) at hrMiddle
  have hR : 0 < R := by
    have h := hr
    change 0 < R / 8 at h
    linarith only [h]
  have ham : a < m := by dsimp only [m]; linarith only [hab]
  have hmb : m < b := by dsimp only [m]; linarith only [hab]
  have hm1 : m ≤ 1 := hmb.le.trans hb
  let am : S := ⟨(a, m), ⟨ha, ham, hm1⟩⟩
  let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
  let ab : S := ⟨(a, b), ⟨ha, hab, hb⟩⟩
  have hSmall : ball x.val (2 * r) ⊆ Ω :=
    (ball_subset_ball (by dsimp only [r]; linarith only [hR])).trans hFit
  have hBall : ball x.val r ⊆ Ω :=
    (ball_subset_ball (by linarith only [hr] : r ≤ 2 * r)).trans hSmall
  have hCore : ball x.val r ⊆ ball x.val (3 * R / 8) :=
    ball_subset_ball (by dsimp only [r]; linarith only [hR])
  let μ := (volume : Measure (Space d)).restrict Ω
  let φ := dirichletBallIndicatorLoading Ω x.val r hr
  have hφ := dirichletBallIndicatorLoading_ae_eq Ω x.val r hr
  let Kᵣ := reverseKernel a m K
  let hKᵣ := IsEllipticKernel.reverse hK a m
  let E (t u : ℝ) (htu : t ≤ u) :=
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper t u htu
  let Eᵣ (t u : ℝ) (htu : t ≤ u) :=
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hKᵣ hlower hupper t u htu
  have hτStep (j : ℕ) (hj : j < N) :
      ∀ᵐ z ∂μ, c₁ * φ z ≤ Eᵣ (τ j) (τ (j + 1)) (hτ (Nat.lt_succ_self j)).le φ z := by
    have hTime : τ (j + 1) = τ j + (3 / 2) * R ^ (2 * s) := by
      change τ (j + 1) = τ j + Δ
      linarith only [hτinc j]
    have hJ := hRange j hj.le
    have hJ' := hRange (j + 1) (Nat.succ_le_of_lt hj)
    have hRev1 : τ (j + 1) ≤ a + m := by linarith only [hJ'.2.2.1, ha]
    have hRev2 : a + m - τ j ≤ 1 := by linarith only [hJ.2.1, hm1]
    have h := hIndicatorStepUniform (τ j) (τ (j + 1)) R hR hTime hJ.1 (hJ'.2.2.1.trans hm1)
      a m hRev1 hRev2 Ω hΩ hBounded hEvaluations x.val hFit K hK
    exact h.mono fun z hz => hz.2
  have hSeed : ∀ᵐ z ∂μ, 1 * φ z ≤ φ z := ae_of_all _ (by intro z; rw [one_mul])
  have hFirst := dirichlet_evolution_lower_chain hd hs hs₁ Ω hΩ hBounded hKᵣ hlower hupper
    τ hτ φ φ hc₁.le zero_le_one hSeed N hτStep
  have hReflEq : Eᵣ (τ 0) (τ N) (hτ.monotone (Nat.zero_le N)) = Q am :=
    dirichlet_evolution_operator_eq_of_times hd hs hs₁ Ω hΩ hBounded hKᵣ
      hlower hupper _ ham.le hτ0 hτN
  have hFirstLocal : ∀ᵐ z ∂μ, z ∈ ball x.val r → m₀ ≤ Q am φ z := by
    filter_upwards [hFirst, hφ] with z hz hzφ hzBall
    change (1 * c₁ ^ N) * φ z ≤ Eᵣ (τ 0) (τ N) (hτ.monotone (Nat.zero_le N)) φ z at hz
    rw [hReflEq, hzφ, indicator_of_mem hzBall, one_mul, mul_one] at hz
    exact hz
  have hBackward : m₀ ≤ (k am).backward y φ :=
    continuous_endpoint_ge_of_ae_lower hΩ isOpen_ball hBall (fun z => (k am).backward z φ)
      ((k am).continuous_backward.clm_apply continuous_const) (Q am φ) m₀
      ((k am).backward_ae φ) hFirstLocal y hyBall
  have hMass : m₀ ≤ ∫ z in ball x.val r, (k am).column y z :=
    hBackward.trans_eq ((k am).backward_ball_indicator_eq_column_mass y x.val hr hBall)
  have hDCols (z : Ω) : (k am).density (z, y) ≤ D / ((m - a) ^ (1 / (2 * s))) ^ d :=
    hDiagonalUniform Ω hΩ hBounded hEvaluations K hK k hComp a m ha ham (hmb.le.trans hb) z y
  obtain ⟨f, hfLoad, hf, hfNorm, hfMom⟩ := (k am).scaled_column_cutoff_data y hd hs hs₁
    hΩ hBounded x.val hr (Real.rpow_pos_of_pos (sub_pos.mpr ham) _) hrMiddle hSmall
    hD.le hDCols hMass
  have hυFirstTime : υ 1 = υ 0 + (3 / 2) * R ^ (2 * s) := by
    change υ 1 = υ 0 + Δ
    linarith only [hυinc 0]
  have hυ0nonneg : 0 ≤ υ 0 := by rw [hυ0]; exact ha.trans ham.le
  have hυ1Le : υ 1 ≤ 1 := (hRange 1 hN).2.2.2.2.2
  have hEndCalc : υ 0 + (3 / 2) * R ^ (2 * s) ≤ 1 := hυFirstTime ▸ hυ1Le
  have hCut := hCutoffStepUniform (υ 0) R hR hυ0nonneg hEndCalc 0 1
    (by simpa only [zero_add] using hEndCalc) (by linarith only [hυ0nonneg])
    Ω hΩ hBounded hEvaluations x.val hFit hSmall K hK f hf hfNorm hfMom
  have hTimeFirst : υ 0 < υ 1 := hυ Nat.zero_lt_one
  have hTimeCalc : υ 0 ≤ υ 0 + (3 / 2) * R ^ (2 * s) := hυFirstTime ▸ hTimeFirst.le
  have hFirstEq :
      E (υ 0) (υ 0 + (3 / 2) * R ^ (2 * s)) hTimeCalc = E (υ 0) (υ 1) hTimeFirst.le :=
    dirichlet_evolution_operator_eq_of_times hd hs hs₁ Ω hΩ hBounded hK
      hlower hupper hTimeCalc hTimeFirst.le rfl hυFirstTime.symm
  have hPos := dirichlet_evolution_nonnegative hd hs hs₁ hTimeFirst Ω hΩ hBounded hK
    hlower hupper f hf (υ 1) ⟨hTimeFirst.le, le_rfl⟩
  have hSecondSeed : ∀ᵐ z ∂μ, c₂ * φ z ≤ E (υ 0) (υ 1) hTimeFirst.le f z := by
    filter_upwards [hCut, hφ, hPos] with z hz hzφ hzPos
    change φ z = _ at hzφ
    rw [hzφ]
    by_cases hzBall : z ∈ ball x.val r
    · rw [indicator_of_mem hzBall, mul_one]
      have h := (hz (hCore hzBall)).1
      change c₂ ≤ E (υ 0) (υ 0 + (3 / 2) * R ^ (2 * s)) hTimeCalc f z at h
      rwa [hFirstEq] at h
    · rw [indicator_of_notMem hzBall, mul_zero]
      exact hzPos
  have hRest (j : ℕ) (hj : j < n) : ∀ᵐ z ∂μ,
      c₁ * φ z ≤ E (υ (j + 1)) (υ (j + 1 + 1)) (hυ (Nat.lt_succ_self _)).le φ z := by
    have hj' : j + 1 < N := by omega
    have hTime : υ (j + 1 + 1) = υ (j + 1) + (3 / 2) * R ^ (2 * s) := by
      change υ (j + 1 + 1) = υ (j + 1) + Δ
      linarith only [hυinc (j + 1)]
    have hJ := hRange (j + 1) hj'.le
    have hJ' := hRange (j + 1 + 1) (Nat.succ_le_of_lt hj')
    have hStart : 0 ≤ υ (j + 1) := (ha.trans ham.le).trans hJ.2.2.2.1
    have hEnd := hJ'.2.2.2.2.2
    have h := hIndicatorStepUniform (υ (j + 1)) (υ (j + 1 + 1)) R hR hTime hStart hEnd
      0 1 (by simpa only [zero_add] using hEnd) (by linarith only [hStart])
      Ω hΩ hBounded hEvaluations x.val hFit K hK
    exact h.mono fun z hz => hz.1
  have hAfter := dirichlet_evolution_lower_chain_after_first hd hs hs₁ Ω hΩ hBounded hK
    hlower hupper υ hυ φ f hc₁.le hc₂.le n hSecondSeed hRest
  have hEnd : υ (n + 1) = b := (congrArg υ hn).trans hυN
  have hEndEq : E (υ 0) (υ (n + 1)) (hυ.monotone (Nat.zero_le _)) = P mb :=
    dirichlet_evolution_operator_eq_of_times hd hs hs₁ Ω hΩ hBounded hK hlower hupper
      _ hmb.le hυ0 hEnd
  have hSecondLocal : ∀ᵐ z ∂μ, z ∈ ball x.val r → c ≤ P mb f z := by
    filter_upwards [hAfter, hφ] with z hz hzφ hzBall
    change c * φ z ≤ E (υ 0) (υ (n + 1)) (hυ.monotone (Nat.zero_le _)) f z at hz
    rwa [hEndEq, hzφ, indicator_of_mem hzBall, mul_one] at hz
  have hRep := (k am).forward_scaled_column_ae hΩ (k mb) (k ab) y (r ^ d)
    (fun z => hComp a m b ha ham hmb hb z y) f hfLoad
  have hDens : c ≤ r ^ d * (k ab).density (x, y) :=
    continuous_endpoint_ge_of_ae_lower hΩ isOpen_ball hBall
      (fun z => r ^ d * (k ab).density (z, y))
      (continuous_const.mul ((k ab).continuous_density.comp (continuous_id.prodMk
        continuous_const)))
      (P mb f) c hRep hSecondLocal x (mem_ball_self hr)
  have hrL : r ≤ L := hrMiddle.trans (Real.rpow_le_rpow (sub_nonneg.mpr ham.le)
    (sub_le_sub_right hmb.le a) (by positivity))
  have hRpow : r ^ d ≤ L ^ d := pow_le_pow_left₀ hr.le hrL _
  calc
    c / L ^ d ≤ c / r ^ d := div_le_div_of_nonneg_left hc.le (pow_pos hr _) hRpow
    _ ≤ (k ab).density (x, y) :=
      (div_le_iff₀ (show 0 < r ^ d from pow_pos hr _)).mpr (hDens.trans_eq (mul_comm _ _))

/-- The structural positive constant is fixed before the boundary and kernel
Hölder exponents; the original domain-specific conclusion is uniform in them. -/
theorem dirichlet_shifted_near_diagonal_lower_uniform_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧
      ∀ (α σ : ℝ) (_hα : 0 < α) (_hαs : α < s)
        (_hσ : 0 < σ) (_hσs : σ < s),
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          dist x.val y.val ≤ κ * (b - a) ^ (1 / (2 * s)) →
          c / ((b - a) ^ (1 / (2 * s))) ^ d ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨κ, c, hκ, hc, h⟩ := dirichlet_shifted_near_diagonal_lower_bounded_open_exists hd hs hs₁
    hds hlower hupper hDepth
  refine ⟨κ, c, hκ, hc, ?_⟩
  intro α σ hα hαs hσ hσs Ω Ω' hΩ hBounded hΩ' hSub K hK hKH
  exact h Ω hΩ.1 hBounded K hK

/-- Two applications of the cutoff Harnack argument, followed by finite
positive evolution chains, give the near-diagonal lower bound. The first
chain starts from an indicator for the actual adjoint. The second starts
from the scaled actual forward column at the positive split. -/
theorem dirichlet_shifted_near_diagonal_lower_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) {depth : ℝ} (hDepth : 0 < depth) :
    ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧
      ∀ (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω),
      IsOpen Ω' → Ω ⊆ Ω' →
      ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K),
      IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K →
      let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
      let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
      let Q (ab : S) :=
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
          ab.val.1 ab.val.2 ab.property.2.1.le
      ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
        (∀ (a m b : ℝ) (ha : 0 ≤ a) (ham : a < m) (hmb : m < b) (hb : b ≤ 1) (x y : Ω),
          let am : S := ⟨(a, m), ⟨ha, ham, hmb.le.trans hb⟩⟩
          let mb : S := ⟨(m, b), ⟨ha.trans ham.le, hmb, hb⟩⟩
          let ab : S := ⟨(a, b), ⟨ha, ham.trans hmb, hb⟩⟩
          (k ab).density (x, y) = ∫ z in Ω, (k mb).row x z * (k am).column y z) →
        ∀ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (x y : Ω),
          depth * (b - a) ^ (1 / (2 * s)) ≤
            min (boundaryDistance Ω x.val) (boundaryDistance Ω y.val) →
          dist x.val y.val ≤ κ * (b - a) ^ (1 / (2 * s)) →
          c / ((b - a) ^ (1 / (2 * s))) ^ d ≤
            (k ⟨(a, b), ⟨ha, hab, hb⟩⟩).density (x, y) := by
  obtain ⟨κ, c, hκ, hc, hUniform⟩ :=
    dirichlet_shifted_near_diagonal_lower_uniform_exists hd hs hs₁ hds hlower hupper hDepth
  exact ⟨κ, c, hκ, hc, hUniform α σ hα hαs hσ hσs⟩

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel
