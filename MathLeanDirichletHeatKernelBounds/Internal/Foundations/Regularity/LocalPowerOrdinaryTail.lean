/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split

/-! Separate the local power remainder and the original outer ordinary tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A subcritical power on the intervening annulus controls the inner
ordinary tail, with the exact scaled contribution of the original outer tail. -/
theorem tail_le_of_local_power_and_outer_tail_exists
    {d : ℕ} (hd : 0 < d) {s γ : ℝ} (hγ : γ < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ) (x₀ : Space d) (t r R A : ℝ),
        0 < r → 0 < R → r ≤ R → 0 ≤ A →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict ((ball x₀ r)ᶜ ∩ ball x₀ R),
          |u (t, x)| ≤ A * ‖x - x₀‖ ^ γ) →
        tail s r x₀ u t ≤ ENNReal.ofReal (C * A * r ^ γ) +
          ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t := by
  obtain ⟨C, hC, hRadial⟩ := tail_le_of_exterior_power_exists hd hγ
  refine ⟨C, hC, ?_⟩
  intro u x₀ t r R A hr hR hrR hA hPower
  let S := (ball x₀ r)ᶜ ∩ ball x₀ R
  let p := (d : ℝ) + 2 * s
  let F (x : Space d) := ENNReal.ofReal (|u (t, x)| / ‖x - x₀‖ ^ p)
  let v (x : Space d) := A * ‖x - x₀‖ ^ γ
  let G (x : Space d) := ENNReal.ofReal (|v x| / ‖x - x₀‖ ^ p)
  have hOuter : (ball x₀ r)ᶜ \ ball x₀ R = (ball x₀ R)ᶜ := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_compl_iff]
    exact ⟨fun hx => hx.2, fun hx => ⟨fun hrx => hx (ball_subset_ball hrR hrx), hx⟩⟩
  have hSplit := lintegral_inter_add_sdiff (μ := (volume : Measure (Space d)))
    (B := ball x₀ R) F (ball x₀ r)ᶜ measurableSet_ball
  rw [hOuter] at hSplit
  have hAnnulus : (∫⁻ x in S, F x) ≤ ∫⁻ x in (ball x₀ r)ᶜ, G x := by
    refine (lintegral_mono_ae ?_).trans
      (lintegral_mono_set (show S ⊆ (ball x₀ r)ᶜ from inter_subset_left))
    filter_upwards [hPower] with x hx
    have hv : 0 ≤ v x := mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _)
    change F x ≤ G x
    dsimp only [F, G]
    rw [abs_of_nonneg hv]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      hx (Real.rpow_nonneg (norm_nonneg _) _))
  have hNear : ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ x in S, F x) ≤
      ENNReal.ofReal (C * A * r ^ γ) := by
    have hBound : tail s r x₀ (fun z => v z.2) 0 ≤ ENNReal.ofReal (C * A * r ^ γ) :=
      hRadial v x₀ r A hr hA (by
        intro x _
        exact (abs_of_nonneg (mul_nonneg hA (Real.rpow_nonneg (norm_nonneg _) _))).le)
    exact (mul_le_mul_of_nonneg_left hAnnulus bot_le).trans hBound
  have hFar : ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ x in (ball x₀ R)ᶜ, F x) =
      ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t := by
    have hScale : (r / R) ^ (2 * s) * R ^ (2 * s) = r ^ (2 * s) := by
      rw [Real.div_rpow hr.le hR.le]
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'
    rw [tail, ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hr.le hR.le) _),
      hScale]
  change ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ x in (ball x₀ r)ᶜ, F x) ≤ _
  rw [← hSplit, mul_add, hFar]
  exact add_le_add_left hNear _

/-- If the exterior ordinary tail and the local height share a budget,
that budget bounds the ordinary tail at every smaller radius. -/
theorem tail_le_of_local_height_and_outer_tail_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : SpaceTime d → ℝ) (x₀ : Space d) (t r R M : ℝ),
        0 < r → 0 < R → r ≤ R → 0 ≤ M →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ R), |u (t, x)| ≤ M) →
        tail s R x₀ u t ≤ ENNReal.ofReal M →
        tail s r x₀ u t ≤ ENNReal.ofReal (C * M) := by
  obtain ⟨C, hC, hZero⟩ := tail_le_of_local_power_and_outer_tail_exists hd
    (show (0 : ℝ) < 2 * s by positivity)
  refine ⟨C + 1, add_pos hC one_pos, ?_⟩
  intro u x₀ t r R M hr hR hrR hM hLocal hOuter
  have hLocal' : ∀ᵐ x ∂volume.restrict ((ball x₀ r)ᶜ ∩ ball x₀ R),
      |u (t, x)| ≤ M * ‖x - x₀‖ ^ (0 : ℝ) := by
    simpa only [Real.rpow_zero, mul_one] using
      ae_restrict_of_ae_restrict_of_subset inter_subset_right hLocal
  have h := hZero u x₀ t r R M hr hR hrR hM hLocal'
  rw [Real.rpow_zero, mul_one] at h
  have hRatio : (r / R) ^ (2 * s) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr.le hR.le) ((div_le_one hR).mpr hrR) (by positivity)
  have hLE := ENNReal.ofReal_le_ofReal hRatio
  rw [ENNReal.ofReal_one] at hLE
  calc
    _ ≤ ENNReal.ofReal (C * M) + ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t := h
    _ ≤ ENNReal.ofReal (C * M) + 1 * ENNReal.ofReal M :=
      add_le_add le_rfl (mul_le_mul' hLE hOuter)
    _ = _ := by
      rw [one_mul, ← ENNReal.ofReal_add (mul_nonneg hC.le hM) hM, add_mul, one_mul]

/-- A sharp spatial (C^s) bound and one actual zero control the ordinary
barrier tail at any center whose distance to that zero is at most `L * r`. -/
theorem tail_le_of_holder_barrier_zero_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : Space d → ℝ) (H L : ℝ), 0 ≤ H → 0 ≤ L →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        ∀ c : Space d, ψ c = 0 → ∀ (x₀ : Space d) (r : ℝ), 0 < r →
        dist x₀ c ≤ L * r →
        ∀ t : ℝ, tail s r x₀ (fun z => ψ z.2) t ≤
          ENNReal.ofReal (C * (H * (1 + L) ^ s) * r ^ s) := by
  obtain ⟨C, hC, hBound⟩ := tail_le_of_exterior_power_exists hd (show s < 2 * s by linarith)
  refine ⟨C, hC, ?_⟩
  intro ψ H L hH hL hHold c hc x₀ r hr hCenter t
  have hL₁ : 0 ≤ 1 + L := add_nonneg zero_le_one hL
  have hPower : ∀ y ∉ ball x₀ r, |ψ y| ≤ (H * (1 + L) ^ s) * ‖y - x₀‖ ^ s := by
    intro y hy
    have hy₁ : r ≤ ‖y - x₀‖ := by
      simpa only [mem_ball, dist_eq_norm, not_lt] using hy
    have hDist : ‖y - c‖ ≤ (1 + L) * ‖y - x₀‖ := by
      have hh := dist_triangle y x₀ c
      rw [dist_eq_norm y c, dist_eq_norm y x₀] at hh
      have hLine := hCenter.trans (mul_le_mul_of_nonneg_left hy₁ hL)
      have he : (1 + L) * ‖y - x₀‖ = ‖y - x₀‖ + L * ‖y - x₀‖ := by ring
      rw [he]
      linarith only [hh, hLine]
    have hh := hHold y c
    rw [hc, sub_zero] at hh
    refine hh.trans ?_
    have hPow := Real.rpow_le_rpow (norm_nonneg _) hDist hs.le
    rw [Real.mul_rpow hL₁ (norm_nonneg _)] at hPow
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hPow hH
  exact hBound ψ x₀ r (H * (1 + L) ^ s) hr (by positivity) hPower

/-- At radii up to the positive length `ℓ`, the ordinary barrier tail
costs `ℓ ^ s` if the barrier value at the center has that same bound. -/
theorem tail_le_of_holder_barrier_value_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ψ : Space d → ℝ) (H : ℝ), 0 ≤ H →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        ∀ (x₀ : Space d) (ℓ a : ℝ), 0 < a → a ≤ ℓ → |ψ x₀| ≤ H * ℓ ^ s →
        ∀ t : ℝ, tail s a x₀ (fun z => ψ z.2) t ≤ ENNReal.ofReal (C * H * ℓ ^ s) := by
  obtain ⟨C, hC, hPower⟩ := tail_le_of_exterior_power_exists hd (show s < 2 * s by linarith)
  refine ⟨2 * C, by positivity, ?_⟩
  intro ψ H hH hHold x₀ ℓ a ha haℓ hψ t
  have hℓ : 0 < ℓ := ha.trans_le haℓ
  have hRatio : 1 ≤ ℓ / a := (le_div_iff₀ ha).mpr (by simpa only [one_mul] using haℓ)
  have hRatio₀ := zero_le_one.trans hRatio
  have hRatioP : 1 ≤ (ℓ / a) ^ s := Real.one_le_rpow hRatio hs.le
  have hExt (y : Space d) (hy : y ∉ ball x₀ a) :
      |ψ y| ≤ (2 * H * (ℓ / a) ^ s) * ‖y - x₀‖ ^ s := by
    have hdist : a ≤ ‖y - x₀‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hy
    have hLen : ℓ ≤ (ℓ / a) * ‖y - x₀‖ := by
      calc
        ℓ = (ℓ / a) * a := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hdist hRatio₀
    have hh := Real.rpow_le_rpow hℓ.le hLen hs.le
    rw [Real.mul_rpow hRatio₀ (norm_nonneg _)] at hh
    have hUnit : ‖y - x₀‖ ^ s ≤ (ℓ / a) ^ s * ‖y - x₀‖ ^ s :=
      le_mul_of_one_le_left (Real.rpow_nonneg (norm_nonneg _) _) hRatioP
    calc
      |ψ y| = |(ψ y - ψ x₀) + ψ x₀| := by rw [sub_add_cancel]
      _ ≤ |ψ y - ψ x₀| + |ψ x₀| := abs_add_le _ _
      _ ≤ H * ‖y - x₀‖ ^ s + H * ℓ ^ s := add_le_add (hHold y x₀) hψ
      _ ≤ H * ((ℓ / a) ^ s * ‖y - x₀‖ ^ s) + H * ((ℓ / a) ^ s * ‖y - x₀‖ ^ s) :=
        add_le_add (mul_le_mul_of_nonneg_left hUnit hH) (mul_le_mul_of_nonneg_left hh hH)
      _ = _ := by ring
  have hBound := hPower ψ x₀ a (2 * H * (ℓ / a) ^ s) ha (by positivity) hExt
  change tail s a x₀ (fun z => ψ z.2) t ≤ _ at hBound
  refine hBound.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.div_rpow hℓ.le ha.le]
  field_simp [(Real.rpow_pos_of_pos ha s).ne']

/-- The stationary barrier shift adds its own ordinary tail times the
absolute value of the coefficient. -/
theorem tail_sub_stationary_le_of_real_bounds
    {d : ℕ} (s r t : ℝ) (x₀ : Space d) (u : SpaceTime d → ℝ)
    (ψ : Space d → ℝ) (hψ : Measurable ψ) (c U P Q : ℝ)
    (hU : 0 ≤ U) (hP : 0 ≤ P)
    (hu : tail s r x₀ u t ≤ ENNReal.ofReal U)
    (hTail : tail s r x₀ (fun z => ψ z.2) t ≤ ENNReal.ofReal P)
    (hc : |c| ≤ Q) :
    tail s r x₀ (fun z => u z - c * ψ z.2) t ≤ ENNReal.ofReal (U + Q * P) := by
  let v (z : SpaceTime d) := (-c) * ψ z.2
  have hv : Measurable (fun x : Space d => v (t, x)) := hψ.const_mul _
  have he : (fun z => u z - c * ψ z.2) = fun z => v z + u z := by
    funext z
    dsimp only [v]
    ring
  have hQ : 0 ≤ Q := (abs_nonneg c).trans hc
  have hV : tail s r x₀ v t ≤ ENNReal.ofReal (Q * P) := by
    dsimp only [v]
    rw [tail_smul, abs_neg, ENNReal.ofReal_mul hQ]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hc) hTail
  rw [he, ENNReal.ofReal_add hU (mul_nonneg hQ hP), add_comm (ENNReal.ofReal U)]
  exact (tail_add_le s r x₀ t hv).trans (add_le_add hV hu)

end MathLeanDirichletHeatKernelBounds.Internal

end
