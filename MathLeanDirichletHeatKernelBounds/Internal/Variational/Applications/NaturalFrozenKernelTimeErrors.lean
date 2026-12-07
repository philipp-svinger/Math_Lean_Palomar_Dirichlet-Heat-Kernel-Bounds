/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelTimeErrors
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.LocalCenteredModifiedTail
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernelExteriorTailTimeError
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp

/-! Natural-data time-integrated freezing errors. The indicator is used only
for the first three analytic errors; no equation is asserted for it. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational

variable {d : ℕ}

private def naturalFrozenGap (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (z : ℝ × (Space d × Space d)) : ℝ :=
  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal - (K z.1 z.2.1 z.2.2).toReal|

private def naturalFrozenNear (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (u w : SpaceTime d → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - u (z.1, z.2.2)| *
    |w (z.1, z.2.1) - w (z.1, z.2.2)| * naturalFrozenGap K t₀ x₀ z

private def naturalFrozenMean (K : Kernel d) (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (u w : SpaceTime d → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - ⨍ y in ball x₀ R, u (z.1, y) ∂volume| *
    |w (z.1, z.2.1)| * naturalFrozenGap K t₀ x₀ z

private def naturalFrozenTail (K : Kernel d) (t₀ : ℝ) (x₀ : Space d) (R : ℝ)
    (u w : SpaceTime d → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.2) - ⨍ y in ball x₀ R, u (z.1, y) ∂volume| *
    |w (z.1, z.2.1)| * naturalFrozenGap K t₀ x₀ z

private def naturalFrozenExterior (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (u w : SpaceTime d → ℝ) (z : ℝ × (Space d × Space d)) : ℝ :=
  |u (z.1, z.2.1) - u (z.1, z.2.2)| * |w (z.1, z.2.1)| * naturalFrozenGap K t₀ x₀ z

private theorem naturalFrozen_ball_two_subset_one {x₀ : Space d} {R : ℝ}
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2)) (hRsmall : R ≤ 1 / 8) :
    ball x₀ (2 * R) ⊆ ball (0 : Space d) 1 :=
  ball_subset_ball' (by linarith only [mem_ball.mp hx₀, hRsmall])

private theorem naturalFrozen_truncation_data
    (hd : 0 < d) {s alpha R U : ℝ} (hs : 0 < s) (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s)
    (t₀ : ℝ) (x₀ : Space d) (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 2))
    (hR : 0 < R) (hRsmall : R ≤ 1 / 8) (hU : 0 ≤ U) (u : SpaceTime d → ℝ) :
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let B₁ := ball (0 : Space d) 1
    let B := ball x₀ R
    let B₂ := ball x₀ (2 * R)
    let v := (univ ×ˢ B₁).indicator u
    let m (f : SpaceTime d → ℝ) (t : ℝ) := ⨍ y in B, f (t, y) ∂volume
    let T (f : SpaceTime d → ℝ) (t : ℝ) := modifiedTail s alpha B₁ R x₀ (fun z => f z - m f t) t
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ t ∂volume.restrict I, MemLocalEnergy s B₂ B₂ (fun x => u (t, x))) →
    (∀ᵐ z ∂volume.restrict (I ×ˢ B₁), |u z| ≤ U) →
    B₂ ⊆ B₁ ∧ B ⊆ B₁ ∧ (∀ t x, x ∈ B₁ → v (t, x) = u (t, x)) ∧
    AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) ∧
    (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |v z| ≤ U) ∧
    (∀ᵐ t ∂volume.restrict I, MemLocalEnergy s B₂ B₂ (fun x => v (t, x))) ∧
    (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => v (t, x))) =
      (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) ∧
    (∀ t, m v t = m u t) ∧
    (∫ t in I, (T v t).toReal ^ 2) = (∫ t in I, (T u t).toReal ^ 2) ∧
    MemLp (fun t => (T v t).toReal) 2 (volume.restrict I) := by
  intro I B₁ B B₂ v m T hu huLocal hUbound
  classical
  obtain ⟨Ct, _, hLocalTail⟩ := local_centeredModifiedTail_time_memLp_two hd hs halpha halpha2s
  let μt : Measure ℝ := volume.restrict I
  let S : Set (SpaceTime d) := univ ×ˢ B₁
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_ball
  have hv : AEStronglyMeasurable v
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) :=
    hu.indicator hS
  have hB₂ : B₂ ⊆ B₁ := naturalFrozen_ball_two_subset_one hx₀ hRsmall
  have hBB₂ : B ⊆ B₂ := ball_subset_ball (by linarith only [hR])
  have hB : B ⊆ B₁ := hBB₂.trans hB₂
  have hvEq : ∀ t x, x ∈ B₁ → v (t, x) = u (t, x) := by
    intro t x hx
    exact Set.indicator_of_mem (show (t, x) ∈ S from ⟨mem_univ _, hx⟩) u
  have hvBound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d))), |v z| ≤ U := by
    have hlocalCond : ∀ᵐ z ∂(volume : Measure (SpaceTime d)),
        z ∈ I ×ˢ B₁ → |u z| ≤ U :=
      (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_ball)).mp hUbound
    apply (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).2
    filter_upwards [hlocalCond] with z hz
    intro hzI
    by_cases hx : z.2 ∈ B₁
    · simpa [v, S, hx] using hz ⟨hzI.1, hx⟩
    · simp [v, hx, hU]
  have hvEqB₂ : ∀ t, (fun x => v (t, x)) =ᵐ[
      (volume : Measure (Space d)).restrict B₂] (fun x => u (t, x)) := by
    intro t
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hvEq t x (hB₂ hx)
  have hEnergy : ∀ t,
      fractionalEnergy s B₂ B₂ (fun x => v (t, x)) =
        fractionalEnergy s B₂ B₂ (fun x => u (t, x)) := by
    intro t
    exact fractionalEnergy_congr_ae_restrict s B₂ B₂ (hvEqB₂ t)
  have hvLocal : ∀ᵐ t ∂μt,
      MemLocalEnergy s B₂ B₂ (fun x => v (t, x)) := by
    filter_upwards [huLocal] with t ht
    refine ⟨ht.1.congr (hvEqB₂ t).symm, ?_, ?_⟩
    · exact (memLp_congr_ae (hvEqB₂ t).symm).mp ht.2.1
    · rw [hEnergy t]
      exact ht.2.2
  have hEnergyTime :
      (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => v (t, x))) =
        ∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => u (t, x)) := by
    apply lintegral_congr
    exact hEnergy
  have hMean : ∀ t, m v t = m u t := by
    intro t
    dsimp [m]
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact hvEq t y (hB hy)
  have hTail : ∀ t, T v t = T u t := by
    intro t
    dsimp [T]
    rw [hMean t]
    unfold modifiedTail
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem
      (measurableSet_ball.diff measurableSet_ball)] with y hy
    rw [hvEq t y hy.1]
  have hTailTime :
      (∫ t in I, (T v t).toReal ^ 2) =
        ∫ t in I, (T u t).toReal ^ 2 := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun t =>
      congrArg (fun z : ℝ≥0∞ => z.toReal ^ 2) (hTail t))
  have htime : t₀ - R ^ (2 * s) < t₀ :=
    sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have huTailLp : MemLp (fun t => (T u t).toReal) 2 μt := by
    exact (hLocalTail (t₀ - R ^ (2 * s)) t₀ htime
      x₀ R U hR hU hB u hu hUbound).2.2
  have hvTailLp : MemLp (fun t => (T v t).toReal) 2 μt := by
    have heq : (fun t => (T v t).toReal) = (fun t => (T u t).toReal) := by
      funext t
      rw [hTail t]
    rw [heq]
    exact huTailLp
  exact ⟨hB₂, hB, hvEq, hv, hvBound, hvLocal, hEnergyTime, hMean, hTailTime, hvTailLp⟩

private theorem naturalFrozen_three_integrable_bound_exists
    (hd : 0 < d) {s alpha : ℝ} (hs : 0 < s) (hsone : s < 1)
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {lambda Lambda : ℝ} {K : Kernel d}, 0 < lambda → lambda ≤ Lambda →
        IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (t₀ : ℝ) (x₀ : Space d) {R U epsilon : ℝ}, t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ ball (0 : Space d) (1 / 2) → 0 < R → R ≤ 1 / 8 → 0 ≤ U → 0 < epsilon →
        ∀ u w : SpaceTime d → ℝ,
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let B₁ := ball (0 : Space d) 1
    let B := ball x₀ R
    let B₂ := ball x₀ (2 * R)
    let μt := volume.restrict I
    let μ₁ := (volume : Measure (Space d × Space d)).restrict (B₂ ×ˢ B₂)
    let μ₂ := (volume : Measure (Space d × Space d)).restrict (B ×ˢ (B₁ \ B₂))
    let F₁ := naturalFrozenNear K t₀ x₀ u w
    let F₂ := naturalFrozenMean K t₀ x₀ R u w
    let F₃ := naturalFrozenTail K t₀ x₀ R u w
    AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
    (∀ᵐ t ∂μt, MemLocalEnergy s B₂ B₂ (fun x => u (t, x))) →
    (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => u (t, x))) < ∞ →
    (∀ᵐ t ∂μt, MemHs s (fun x => w (t, x))) →
    (∀ᵐ t ∂μt, (fun x => w (t, x)) =ᵐ[volume.restrict Bᶜ] 0) →
    (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
    (∀ᵐ z ∂volume.restrict (I ×ˢ B₁), |u z| ≤ U) →
    let A := R ^ (2 * alpha) *
      (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => u (t, x))).toReal +
      R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
        (∫ t in I, (modifiedTail s alpha B₁ R x₀
          (fun z => u z - ⨍ y in B, u (t, y) ∂volume) t).toReal ^ 2)
    Integrable F₁ (μt.prod μ₁) ∧ Integrable F₂ (μt.prod μ₂) ∧ Integrable F₃ (μt.prod μ₂) ∧
      (∫ z, F₁ z ∂μt.prod μ₁) + 2 * (∫ z, F₂ z ∂μt.prod μ₂) +
        2 * (∫ z, F₃ z ∂μt.prod μ₂) ≤
      epsilon * (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal +
        (C₀ * Lambda ^ 2 / epsilon) * (A + R ^ ((d : ℝ) + 4 * s) * U ^ 2) := by
  obtain ⟨C₀, hC₀, hOld⟩ :=
    frozenKernel_fourErrors_time_integrable_young hd hs hsone halpha halpha2s
  refine ⟨C₀, hC₀, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK hHolder t₀ x₀ R U epsilon ht₀ hx₀ hR hRsmall
    hU hepsilon u w I B₁ B B₂ μt μ₁ μ₂ F₁ F₂ F₃ hu hw huLocal huEnergy hwHs hwzero hwEnergy
    hUbound A
  classical
  let Y := B₁ \ B₂
  let μ₄ := (volume : Measure (Space d × Space d)).restrict (B ×ˢ B₁ᶜ)
  let v := (univ ×ˢ B₁).indicator u
  let m (f : SpaceTime d → ℝ) (t : ℝ) := ⨍ y in B, f (t, y) ∂volume
  let T (f : SpaceTime d → ℝ) (t : ℝ) := modifiedTail s alpha B₁ R x₀ (fun z => f z - m f t) t
  let G₁ := naturalFrozenNear K t₀ x₀ v w
  let G₂ := naturalFrozenMean K t₀ x₀ R v w
  let G₃ := naturalFrozenTail K t₀ x₀ R v w
  let G₄ := naturalFrozenExterior K t₀ x₀ v w
  obtain ⟨hB₂, hB, hvEq, hv, hvBound, hvLocal, hEnergyTime, hMean, hTailTime, hvTailLp⟩ :=
    naturalFrozen_truncation_data hd hs halpha halpha2s t₀ x₀ hx₀ hR hRsmall hU u hu huLocal hUbound
  obtain ⟨h₁, h₂, h₃, _, hOldBound⟩ :=
    hOld lambda Lambda K hlambda hlambdaLambda hK hHolder
      t₀ x₀ R U epsilon ht₀ hx₀ hR hRsmall hU hepsilon
      v w hv hw hvLocal (hEnergyTime.trans_lt huEnergy) hwHs hwzero hwEnergy hvBound hvTailLp
  have hPair₁ : ∀ᵐ z ∂μt.prod μ₁, z.2 ∈ B₂ ×ˢ B₂ :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (measurableSet_ball.prod measurableSet_ball))
  have hPair₂ : ∀ᵐ z ∂μt.prod μ₂, z.2 ∈ B ×ˢ Y :=
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem
        (measurableSet_ball.prod (measurableSet_ball.diff measurableSet_ball)))
  have hvEqOn (t : ℝ) (x : Space d) (hx : x ∈ B₁) : v (t, x) = u (t, x) :=
    hvEq t x hx
  have hF₁ : G₁ =ᵐ[μt.prod μ₁] F₁ := by
    filter_upwards [hPair₁] with z hz
    dsimp only [F₁, G₁, naturalFrozenNear]
    rw [hvEqOn z.1 z.2.1 (hB₂ hz.1), hvEqOn z.1 z.2.2 (hB₂ hz.2)]
  have hF₂ : G₂ =ᵐ[μt.prod μ₂] F₂ := by
    filter_upwards [hPair₂] with z hz
    dsimp only [F₂, G₂, naturalFrozenMean]
    rw [hvEqOn z.1 z.2.1 (hB hz.1)]
    exact congrArg (fun y => |u (z.1, z.2.1) - y| * |w (z.1, z.2.1)| *
      naturalFrozenGap K t₀ x₀ z) (hMean z.1)
  have hF₃ : G₃ =ᵐ[μt.prod μ₂] F₃ := by
    filter_upwards [hPair₂] with z hz
    dsimp only [F₃, G₃, naturalFrozenTail]
    rw [hvEqOn z.1 z.2.2 hz.2.1]
    exact congrArg (fun y => |u (z.1, z.2.2) - y| * |w (z.1, z.2.1)| *
      naturalFrozenGap K t₀ x₀ z) (hMean z.1)
  change Integrable G₁ (μt.prod μ₁) at h₁
  change Integrable G₂ (μt.prod μ₂) at h₂
  change Integrable G₃ (μt.prod μ₂) at h₃
  let Ew := (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal
  let P := R ^ ((d : ℝ) + 4 * s)
  change (∫ z, G₁ z ∂μt.prod μ₁) + 2 * (∫ z, G₂ z ∂μt.prod μ₂) +
      2 * (∫ z, G₃ z ∂μt.prod μ₂) + 2 * (∫ z, G₄ z ∂μt.prod μ₄) ≤
    epsilon * Ew + (C₀ * Lambda ^ 2 / epsilon) *
      (R ^ (2 * alpha) *
          (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => v (t, x))).toReal +
        R ^ ((d : ℝ) - 2 * s + 2 * alpha) * (∫ t in I, (T v t).toReal ^ 2) + P * U ^ 2)
    at hOldBound
  rw [integral_congr_ae hF₁, integral_congr_ae hF₂, integral_congr_ae hF₃,
    hEnergyTime, hTailTime] at hOldBound
  have hDrop : 0 ≤ ∫ z, G₄ z ∂μt.prod μ₄ := by
    apply integral_nonneg
    intro z
    dsimp [G₄, naturalFrozenExterior, naturalFrozenGap]
    positivity
  exact ⟨h₁.congr hF₁, h₂.congr hF₂, h₃.congr hF₃,
    (le_add_of_nonneg_right (mul_nonneg (by norm_num) hDrop)).trans hOldBound⟩

private theorem naturalFrozen_combined_budget {A P U Sorig epsilon Ew C₀ Cf Lambda lhs rhs : ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hU : 0 ≤ U) (hSorig : 0 ≤ Sorig) (hepsilon : 0 < epsilon)
    (hC₀ : 0 < C₀) (hCf : 0 < Cf)
    (hFirstThree : lhs ≤ (epsilon / 2) * Ew +
      (C₀ * Lambda ^ 2 / (epsilon / 2)) * (A + P * U ^ 2))
    (hFarBound : rhs ≤ (epsilon / 2) * Ew +
      (Cf * Lambda ^ 2 / (epsilon / 2)) * P * (U + Sorig) ^ 2) :
    lhs + rhs ≤ epsilon * Ew +
      (2 * (C₀ + Cf) * Lambda ^ 2 / epsilon) * (A + P * (U + Sorig) ^ 2) := by
  let budget := A + P * (U + Sorig) ^ 2
  have heps := half_pos hepsilon
  have hUsquare : U ^ 2 ≤ (U + Sorig) ^ 2 := by
    nlinarith only [hU, hSorig, sq_nonneg Sorig, mul_nonneg hU hSorig]
  have hBudget₀ : A + P * U ^ 2 ≤ budget :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hUsquare hP)
  have hBudgetFar : P * (U + Sorig) ^ 2 ≤ budget :=
    le_add_of_nonneg_left hA
  have hk₀ : 0 ≤ C₀ * Lambda ^ 2 / (epsilon / 2) :=
    div_nonneg (mul_nonneg hC₀.le (sq_nonneg _)) heps.le
  have hkf : 0 ≤ Cf * Lambda ^ 2 / (epsilon / 2) :=
    div_nonneg (mul_nonneg hCf.le (sq_nonneg _)) heps.le
  calc
    _ ≤ ((epsilon / 2) * Ew +
          (C₀ * Lambda ^ 2 / (epsilon / 2)) * (A + P * U ^ 2)) +
        ((epsilon / 2) * Ew +
          (Cf * Lambda ^ 2 / (epsilon / 2)) * P * (U + Sorig) ^ 2) :=
      add_le_add hFirstThree hFarBound
    _ ≤ ((epsilon / 2) * Ew +
          (C₀ * Lambda ^ 2 / (epsilon / 2)) * budget) +
        ((epsilon / 2) * Ew +
          (Cf * Lambda ^ 2 / (epsilon / 2)) * budget) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBudget₀ hk₀)
      · rw [mul_assoc]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hBudgetFar hkf)
    _ = _ := by
      field_simp [ne_of_gt hepsilon]
      ring

/-- The four actual product integrals with a bound only on B₁ and the original
extended time-infinity ordinary tail. The centered modified tail in the budget
is the actual tail of the original function, with its actual moving mean. -/
theorem frozenKernel_fourErrors_time_integrable_young_of_tail
    (hd : 0 < d) {s alpha : ℝ}
    (hs : 0 < s) (hsone : s < 1)
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lambda Lambda : ℝ) (K : Kernel d),
        0 < lambda → lambda ≤ Lambda →
        IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R U epsilon : ℝ),
          t₀ ∈ Ioo (-1 : ℝ) 0 →
          x₀ ∈ ball (0 : Space d) (1 / 2) →
          0 < R → R ≤ 1 / 8 → 0 ≤ U → 0 < epsilon →
          ∀ (u w : SpaceTime d → ℝ),
            AEStronglyMeasurable u
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d)))) →
            AEStronglyMeasurable w
              ((volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Set.univ : Set (Space d)))) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              MemLocalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                (fun x => u (t, x))) →
            (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
              fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                (fun x => u (t, x))) < ∞ →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀), MemHs s (fun x => w (t, x))) →
            (∀ᵐ t ∂(volume : Measure ℝ).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀),
              (fun x => w (t, x)) =ᵐ[
                (volume : Measure (Space d)).restrict (ball x₀ R)ᶜ]
                  (fun _ => 0)) →
            (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
              fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))) < ∞ →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ ball (0 : Space d) 1),
              |u z| ≤ U) →
            tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀)
              s 1 (0 : Space d) u < ∞ →
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.1) - w (z.1, z.2.2)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ (2 * R) ×ˢ ball x₀ (2 * R)))) ∧
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.1) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ
                    (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) ∧
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.2) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ
                    (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) ∧
            Integrable
              (fun z : ℝ × (Space d × Space d) =>
                |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|)
              (((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ))) ∧
            (∫ z : ℝ × (Space d × Space d),
              |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                |w (z.1, z.2.1) - w (z.1, z.2.2)| *
                |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                  (K z.1 z.2.1 z.2.2).toReal|
              ∂((volume : Measure ℝ).restrict
                  (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                ((volume : Measure (Space d × Space d)).restrict
                  (ball x₀ (2 * R) ×ˢ ball x₀ (2 * R)))) +
              2 * (∫ z : ℝ × (Space d × Space d),
                |u (z.1, z.2.1) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|
                ∂((volume : Measure ℝ).restrict
                    (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                  ((volume : Measure (Space d × Space d)).restrict
                    (ball x₀ R ×ˢ
                      (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) +
              2 * (∫ z : ℝ × (Space d × Space d),
                |u (z.1, z.2.2) -
                    (⨍ y in ball x₀ R, u (z.1, y) ∂volume)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|
                ∂((volume : Measure ℝ).restrict
                    (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                  ((volume : Measure (Space d × Space d)).restrict
                    (ball x₀ R ×ˢ
                      (ball (0 : Space d) 1 \ ball x₀ (2 * R))))) +
              2 * (∫ z : ℝ × (Space d × Space d),
                |u (z.1, z.2.1) - u (z.1, z.2.2)| *
                  |w (z.1, z.2.1)| *
                  |(frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2).toReal -
                    (K z.1 z.2.1 z.2.2).toReal|
                ∂((volume : Measure ℝ).restrict
                    (Ioo (t₀ - R ^ (2 * s)) t₀)).prod
                  ((volume : Measure (Space d × Space d)).restrict
                    (ball x₀ R ×ˢ (ball (0 : Space d) 1)ᶜ))) ≤
              epsilon *
                  (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                    fractionalEnergy s Set.univ Set.univ (fun x => w (t, x))).toReal +
                (C * Lambda ^ 2 / epsilon) *
                  (R ^ (2 * alpha) *
                      (∫⁻ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                        fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
                          (fun x => u (t, x))).toReal +
                    R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
                      (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                        (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
                          (fun z => u z -
                            (⨍ y in ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
                    R ^ ((d : ℝ) + 4 * s) *
                      (U + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀)
                        s 1 (0 : Space d) u).toReal) ^ 2) := by
  obtain ⟨C₀, hC₀, hInner⟩ :=
    naturalFrozen_three_integrable_bound_exists hd hs hsone halpha halpha2s
  obtain ⟨Cf, hCf, hFar⟩ := frozenKernel_exteriorError_time_integrable_young_of_tail hd hs
  refine ⟨2 * (C₀ + Cf), by positivity, ?_⟩
  intro lambda Lambda K hlambda hlambdaLambda hK hHolder t₀ x₀ R U epsilon ht₀ hx₀ hR hRsmall hU
    hepsilon u w hu hw huLocal huEnergy hwHs hwzero hwEnergy hUbound hOrigTail
  have hB : ball x₀ R ⊆ ball (0 : Space d) 1 :=
    (ball_subset_ball (by linarith only [hR] : R ≤ 2 * R)).trans
      (naturalFrozen_ball_two_subset_one hx₀ hRsmall)
  have hUboundB := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono Subset.rfl hB) hUbound
  obtain ⟨h₁, h₂, h₃, hInnerBound⟩ := hInner hlambda hlambdaLambda hK hHolder t₀ x₀ ht₀ hx₀
    hR hRsmall hU (half_pos hepsilon) u w hu hw huLocal huEnergy hwHs hwzero hwEnergy hUbound
  obtain ⟨h₄, hFarBound⟩ := hFar lambda Lambda K hlambda hlambdaLambda hK t₀ x₀ R U
    (epsilon / 2) hx₀ hR hRsmall hU (half_pos hepsilon) u w hu hw hUboundB
    hOrigTail hwHs hwzero hwEnergy
  refine ⟨h₁, h₂, h₃, h₄, ?_⟩
  let I := Ioo (t₀ - R ^ (2 * s)) t₀
  let A := R ^ (2 * alpha) *
    (∫⁻ t in I, fractionalEnergy s (ball x₀ (2 * R)) (ball x₀ (2 * R))
      (fun x => u (t, x))).toReal +
    R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
      (∫ t in I, (modifiedTail s alpha (ball (0 : Space d) 1) R x₀
        (fun z => u z - ⨍ y in ball x₀ R, u (t, y) ∂volume) t).toReal ^ 2)
  have hA : 0 ≤ A := by
    dsimp only [A]
    exact add_nonneg
      (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
      (mul_nonneg (Real.rpow_nonneg hR.le _) (integral_nonneg fun _ => sq_nonneg _))
  exact naturalFrozen_combined_budget hA (Real.rpow_nonneg hR.le _) hU
    ENNReal.toReal_nonneg hepsilon hC₀ hCf hInnerBound hFarBound

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

end
