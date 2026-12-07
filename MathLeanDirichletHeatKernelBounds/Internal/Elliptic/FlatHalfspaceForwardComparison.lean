/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceNormalMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Comparison of signed forward increments with a monotone harmonic barrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private theorem forwardComparison_signed_le_abs {σ : ℝ} (hσ : |σ| ≤ 1) (v : ℝ) :
    σ * v ≤ |v| := by
  calc
    σ * v ≤ |σ * v| := le_abs_self _
    _ = |σ| * |v| := abs_mul _ _
    _ ≤ 1 * |v| := mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
    _ = |v| := one_mul _

private theorem forwardComparison_growth_eventually_le
    {γ s : ℝ} (hγ : 0 ≤ γ) (hγs : γ < s) (L : ℝ) (hL : 0 ≤ L) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ t : ℝ in atTop, L * (1 + t ^ γ) ≤ q * t ^ s := by
  have hpow : Tendsto (fun t : ℝ => t ^ (γ - s)) atTop (𝓝 0) := by
    have he : γ - s = -(s - γ) := by ring
    rw [he]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hγs)
  have hsmall : 0 < q / (2 * L + 1) := div_pos hq (by positivity)
  have hEvent := (tendsto_order.mp hpow).2 (q / (2 * L + 1)) hsmall
  filter_upwards [eventually_ge_atTop (1 : ℝ), hEvent] with t ht htSmall
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hts : 0 < t ^ s := Real.rpow_pos_of_pos ht₀ _
  rw [Real.rpow_sub ht₀] at htSmall
  have hBound := (div_lt_div_iff₀ hts (by positivity : 0 < 2 * L + 1)).mp htSmall
  have hOne : 1 ≤ t ^ γ := Real.one_le_rpow ht hγ
  calc
    L * (1 + t ^ γ) ≤ L * (t ^ γ + t ^ γ) :=
      mul_le_mul_of_nonneg_left (add_le_add hOne le_rfl) hL
    _ ≤ t ^ γ * (2 * L + 1) := by linarith only [(Real.rpow_nonneg ht₀.le γ)]
    _ ≤ _ := hBound.le

private theorem forwardComparison_cap_linear_combination
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (ν : Space d) (u v : Space d → ℝ) (hu : Continuous u) (hv : Continuous v)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hvLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) v)
    (huTail : weightedTailNorm s u < ∞) (hvTail : weightedTailNorm s v < ∞)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν}),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (hvForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν}),
        energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) = 0)
    (a b : ℝ) :
    let w : Space d → ℝ := fun x => a * u x + b * v x
    Continuous w ∧
      (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) w) ∧
      weightedTailNorm s w < ∞ ∧
      ∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν}),
          energyForm (fun _ : ℝ => K₀) 0 w (Hs.toL2 s (p : Hs d s)) = 0 := by
  obtain ⟨hw, hwLocal, hwTail⟩ := natural_local_energy_linear_combination u v
    hu hv huLocal hvLocal huTail hvTail a b
  refine ⟨hw, hwLocal, hwTail, ?_⟩
  intro R hR p
  have hH : IsOpen {x : Space d | 0 < inner ℝ x ν} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have he := natural_energyForm_linear_combination hd hs hK hlower hupper 0
    u v hu hv huLocal hvLocal huTail hvTail _
    (isBounded_ball.subset inter_subset_left) (measurableSet_ball.inter hH.measurableSet) p a b
  simpa only [huForm R hR p, hvForm R hR p, mul_zero, add_zero] using he

/-- If a normal profile is bounded relative to a monotone harmonic barrier
near the plane, each sufficiently small forward increment is bounded by the
same multiple of the barrier increment, provided the increment grows slower
than the barrier at large positive heights. -/
theorem flat_halfspace_abs_forward_increment_le
    {d : ℕ} (hd : 0 < d) {s lower upper γ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hγ : 0 ≤ γ) (hγs : γ < s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u B : Space d → ℝ)
    (hu : Continuous u) (hB : Continuous B)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (hBLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) B)
    (huTail : weightedTailNorm s u < ∞) (hBTail : weightedTailNorm s B < ∞)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν}),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (hBForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν}),
        energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0)
    (huNormal : ∀ x, u x = u ((inner ℝ x ν) • ν))
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (hBZero : ∀ x, inner ℝ x ν ≤ 0 → B x = 0)
    (hBMono : ∀ x y, inner ℝ x ν ≤ inner ℝ y ν → B x ≤ B y)
    (c : ℝ) (hc : 0 < c) (hBPow : ∀ x, 0 < inner ℝ x ν → c * (inner ℝ x ν) ^ s ≤ B x)
    (M : ℝ) (hM : 0 ≤ M) {r h : ℝ} (hstep : 0 < h) (hhr : h ≤ r)
    (huNear : ∀ x, 0 < inner ℝ x ν → inner ℝ x ν ≤ r → |u x| ≤ M * B x)
    (L : ℝ) (hL : 0 ≤ L)
    (huInc : ∀ x, |u (x + h • ν) - u x| ≤ L * (1 + ‖x‖ ^ γ)) :
    ∀ x, |u (x + h • ν) - u x| ≤ M * (B (x + h • ν) - B x) := by
  have hHeight (t : ℝ) : inner ℝ (t • ν) ν = t := by
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  have hBNormal (x : Space d) : B x = B ((inner ℝ x ν) • ν) := by
    exact le_antisymm (hBMono _ _ (hHeight _).ge) (hBMono _ _ (hHeight _).le)
  let a := h • ν
  have ha : inner ℝ a ν = h := hHeight h
  let z : Space d → ℝ := fun x => 1 * (B (x + a) - B x)
  obtain ⟨hz, hzLocal, hzTail, hzForm⟩ :=
    natural_halfspace_forward_increment_data hd hs hlower hupper K₀ hK htrans ν
      B hB hBLocal hBTail hBForm a (ha.symm ▸ hstep.le) 1
  have hzNonneg (x : Space d) : 0 ≤ z x := by
    have hx : inner ℝ x ν ≤ inner ℝ (x + a) ν := by
      rw [inner_add_left, ha]
      exact le_add_of_nonneg_right hstep.le
    exact mul_nonneg zero_le_one (sub_nonneg.mpr (hBMono x (x + a) hx))
  have hSign (σ : ℝ) (hσ : |σ| ≤ 1) (x : Space d) :
      σ * (u (x + a) - u x) ≤ M * z x := by
    let w : Space d → ℝ := fun y => σ * (u (y + a) - u y)
    obtain ⟨hw, hwLocal, hwTail, hwForm⟩ :=
      natural_halfspace_forward_increment_data hd hs hlower hupper K₀ hK htrans ν
        u hu huLocal huTail huForm a (ha.symm ▸ hstep.le) σ
    let g : Space d → ℝ := fun y => 1 * w y + (-M) * z y
    obtain ⟨hg, hgLocal, hgTail, hgForm⟩ :=
      forwardComparison_cap_linear_combination hd hs hlower hupper K₀ hK ν w z hw hz
        hwLocal hzLocal hwTail hzTail hwForm hzForm 1 (-M)
    have hG (y : Space d) : g y = w y - M * z y := by
      dsimp only [g]
      ring
    have hBNonneg (y : Space d) : 0 ≤ B y := by
      by_cases hy : 0 < inner ℝ y ν
      · exact (mul_nonneg hc.le (Real.rpow_nonneg hy.le _)).trans (hBPow y hy)
      · exact (hBZero y (le_of_not_gt hy)).ge
    have hCompare (δ : ℝ) (hδ : 0 < δ) : g x ≤ δ * B x := by
      let F : Space d → ℝ := fun y => 1 * g y + (-δ) * B y
      obtain ⟨hF, hFLocal, hFTail, hFForm⟩ :=
        forwardComparison_cap_linear_combination hd hs hlower hupper K₀ hK ν g B hg hB
          hgLocal hBLocal hgTail hBTail hgForm hBForm 1 (-δ)
      have hFValue (y : Space d) : F y = w y - M * z y - δ * B y := by
        dsimp only [F]
        rw [hG]
        ring
      have hProShift (y : Space d) :
          (inner ℝ (y + a) ν) • ν = (inner ℝ y ν) • ν + a := by
        rw [inner_add_left, ha, add_smul]
      have hFNormal (y : Space d) : F y = F ((inner ℝ y ν) • ν) := by
        rw [hFValue, hFValue]
        dsimp only [w, z]
        have hU₁ : u (y + a) = u ((inner ℝ y ν) • ν + a) := by
          rw [← hProShift]
          exact huNormal (y + a)
        have hB₁ : B (y + a) = B ((inner ℝ y ν) • ν + a) := by
          rw [← hProShift]
          exact hBNormal (y + a)
        rw [hU₁, hB₁, ← huNormal y, ← hBNormal y]
      have hFExt (y : Space d) (hy : inner ℝ y ν ≤ 0) : F y ≤ 0 := by
        rw [hFValue, hBZero y hy, mul_zero, sub_zero]
        have hyₐ : inner ℝ (y + a) ν ≤ r := by
          rw [inner_add_left, ha]
          exact (add_le_of_nonpos_left hy).trans hhr
        have hwz : w y ≤ M * z y := by
          dsimp only [w, z]
          rw [huZero y hy, hBZero y hy, sub_zero, sub_zero, one_mul]
          by_cases hyPos : 0 < inner ℝ (y + a) ν
          · exact (forwardComparison_signed_le_abs hσ _).trans (huNear _ hyPos hyₐ)
          · rw [huZero _ (le_of_not_gt hyPos), hBZero _ (le_of_not_gt hyPos), mul_zero, mul_zero]
        exact sub_nonpos.mpr hwz
      have hFFar : ∀ᶠ t : ℝ in atTop, F (t • ν) ≤ 0 := by
        filter_upwards [eventually_ge_atTop (1 : ℝ),
          forwardComparison_growth_eventually_le hγ hγs L hL (mul_pos hδ hc)] with t ht hgrowth
        let y := t • ν
        have ht₀ : 0 < t := zero_lt_one.trans_le ht
        have hy : inner ℝ y ν = t := hHeight t
        have hNorm : ‖y‖ = t := by
          simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos ht₀, hν, mul_one]
        have hwLe : w y ≤ L * (1 + t ^ γ) := by
          rw [← hNorm]
          exact (forwardComparison_signed_le_abs hσ _).trans (huInc y)
        have hBLe := hBPow y (hy.symm ▸ ht₀)
        rw [hy] at hBLe
        have hBudget : w y ≤ δ * B y := by
          exact (hwLe.trans hgrowth).trans (by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hBLe hδ.le)
        rw [hFValue]
        linarith only [hBudget, mul_nonneg hM (hzNonneg y)]
      have hxF := flat_halfspace_normal_nonpos_of_large_height_nonpos hd hs hs₁ hlower hupper
        K₀ hK htrans ν hν F hF hFLocal hFTail hFForm hFNormal hFExt hFFar x
      rw [hFValue] at hxF
      rw [hG]
      exact sub_nonpos.mp hxF
    change w x ≤ M * z x
    by_contra! hgt
    have hgpos : 0 < g x := by rw [hG]; exact sub_pos.mpr hgt
    let δ := g x / (B x + 1)
    have hden : 0 < B x + 1 := by linarith only [hBNonneg x]
    have hδ : 0 < δ := div_pos hgpos hden
    have hlt : δ * B x < g x := by
      calc
        δ * B x < δ * (B x + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
        _ = g x := div_mul_cancel₀ _ hden.ne'
    exact (not_lt_of_ge (hCompare δ hδ)) hlt
  intro x
  have hp := hSign 1 (by norm_num) x
  have hn := hSign (-1) (by norm_num) x
  have hzVal : z x = B (x + a) - B x := one_mul _
  rw [hzVal, one_mul] at hp
  rw [hzVal, neg_one_mul] at hn
  exact abs_le'.mpr ⟨hp, hn⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
