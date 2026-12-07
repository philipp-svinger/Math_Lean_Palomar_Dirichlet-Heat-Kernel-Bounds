/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPhysicalTailBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Quantitative interior positivity supplied by a fixed separated exterior
plateau and stationary positive-tail weak Harnack. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

private theorem separated_plateau_tail_lower_exists {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ (q : Space d), ‖q‖ = 9 / 2 → ∀ (u : Space d → ℝ),
      (∀ y ∈ ball q (1 / 4), u y = 1) → ∀ x ∈ ball (0 : Space d) 2,
      ∀ r : ℝ, 0 < r → r ≤ 1 → ENNReal.ofReal (A * r ^ (2 * s)) ≤
        tail s r x (fun z => u z.2) 0 := by
  let N := (d : ℝ) + 2 * s
  let k := 1 / (7 : ℝ) ^ N
  let V := (volume : Measure (Space d)).real (ball 0 (1 / 4))
  have hN : 0 ≤ N := add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hs.le)
  have hk : 0 < k := div_pos zero_lt_one (Real.rpow_pos_of_pos (by norm_num) _)
  have hrad : 0 < (1 / 4 : ℝ) := by norm_num
  have hV : 0 < V := by
    dsimp only [V]
    rw [ball_volume_real_eq_radius_pow hd 0 hrad]
    exact mul_pos (pow_pos hrad _) (unit_ball_volume_real_pos hd)
  refine ⟨k * V, mul_pos hk hV, ?_⟩
  intro q hq u hplateau x hx r hr hr₁
  have hx' : ‖x‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hx
  have hDist (y : Space d) (hy : y ∈ ball q (1 / 4)) : 1 < dist y x ∧ dist y x ≤ 7 := by
    have hy' : dist y q < 1 / 4 := mem_ball.mp hy
    have h₁ := dist_triangle q y x
    have h₂ := dist_triangle q x 0
    have h₃ := dist_triangle y q 0
    have h₄ := dist_triangle y 0 x
    simp only [dist_zero_right, dist_zero_left, hq, dist_comm q y] at h₁ h₂ h₃ h₄
    exact ⟨by linarith only [h₁, h₂, hx', hy'], by linarith only [h₃, h₄, hx', hy']⟩
  have hsub : ball q (1 / 4) ⊆ (ball x r)ᶜ := fun y hy hyR =>
    (not_lt_of_ge (hr₁.trans (hDist y hy).1.le)) (mem_ball.mp hyR)
  let F : Space d → ℝ≥0∞ := fun y => ENNReal.ofReal (|u y| / ‖y - x‖ ^ N)
  have hInt : ENNReal.ofReal k * volume (ball q (1 / 4)) ≤ ∫⁻ y in (ball x r)ᶜ, F y := by
    calc
      _ = ∫⁻ _ in ball q (1 / 4), ENNReal.ofReal k := by
        rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in ball q (1 / 4), F y := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        obtain ⟨hpos, hle⟩ := hDist y hy
        rw [dist_eq_norm] at hpos hle
        dsimp only [F, k]
        rw [hplateau y hy, abs_one]
        exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le
          (Real.rpow_pos_of_pos (zero_lt_one.trans hpos) _)
          (Real.rpow_le_rpow (norm_nonneg _) hle hN))
      _ ≤ _ := lintegral_mono_set hsub
  have hVolume : ENNReal.ofReal V = (volume : Measure (Space d)) (ball q (1 / 4)) := by
    have he : V = (volume : Measure (Space d)).real (ball q (1 / 4)) := by
      dsimp only [V]
      rw [ball_volume_real_eq_radius_pow hd 0 hrad, ball_volume_real_eq_radius_pow hd q hrad]
    rw [he, Measure.real_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  change ENNReal.ofReal (k * V * r ^ (2 * s)) ≤
    ENNReal.ofReal (r ^ (2 * s)) * (∫⁻ y in (ball x r)ᶜ, F y)
  rw [ENNReal.ofReal_mul (mul_nonneg hk.le hV.le), ENNReal.ofReal_mul hk.le, hVolume, mul_comm]
  exact mul_le_mul_of_nonneg_left hInt bot_le

/-- A nonnegative finite-energy harmonic profile with a unit plateau in
its separated exterior has a quantitative lower bound on every interior
ball. In particular, a fixed distance from the boundary gives a uniform
positive lower bound. -/
theorem separated_exterior_harmonic_interior_lower_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c : ℝ, 0 < c ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      ∀ (D : Set (Space d)) (u : Space d → ℝ),
        MemHs s u → ContinuousOn u D → (∀ y, 0 ≤ u y) →
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
      ∀ (q : Space d), ‖q‖ = 9 / 2 → (∀ y ∈ ball q (1 / 4), u y = 1) →
      ∀ x ∈ ball (0 : Space d) 2, ∀ R : ℝ, 0 < R → R ≤ 1 →
        ball x (16 * R / 7) ⊆ D → c * R ^ (2 * s) ≤ u x := by
  obtain ⟨C, hC, hHarnack⟩ := elliptic_stationary_physical_positive_tail_bound_exists hd hs hs₁
    hlower hupper
  obtain ⟨A, hA, hLower⟩ := separated_plateau_tail_lower_exists hd hs
  obtain ⟨_, _, hWeighted⟩ := weightedTailNorm_le_of_memLp_two hd hs
  let c := A * (1 / 8 : ℝ) ^ (2 * s) / C
  have hc : 0 < c := div_pos (mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)) hC
  refine ⟨c, hc, ?_⟩
  intro K₀ hK D u hu huCont huNonneg huForm q hq hplateau x hx R hR hR₁ hSub
  let B := ball x (16 * R / 7)
  have hv : MemLocalEnergy s B univ u := by
    refine ⟨?_, hu.1.mono_measure Measure.restrict_le_self, ?_⟩
    · simpa only [Measure.restrict_univ] using hu.1.aemeasurable
    · exact (fractionalEnergy_mono s u (subset_univ B) (Subset.rfl)).trans_lt hu.2
  have huTail : weightedTailNorm s u < ⊤ := (hWeighted u hu.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)
  let U : InteractionLift d s B := ⟨u, hv, huTail⟩
  have hFormB (p : HsZero d s B) :
      energyForm (fun _ : ℝ => K₀) 0 U (Hs.toL2 s (p : Hs d s)) = 0 := by
    have he : (HsZero.mono s hSub p : Hs d s) = (p : Hs d s) := by
      unfold HsZero.mono
      exact Submodule.coe_inclusion _ p
    have h := huForm (HsZero.mono s hSub p)
    rwa [he] at h
  obtain ⟨htailFinite, htailAE⟩ := hHarnack x R hR K₀ hK U hFormB (ae_of_all _ huNonneg)
  let T := (tail s (R / 8) x (fun z => u z.2) 0).toReal
  have hEq : (fun y => max T (C * u y)) =ᵐ[volume.restrict (ball x (R / 8))]
      (fun y => C * u y) := by
    filter_upwards [htailAE] with y hy
    exact max_eq_right hy
  have hball : ball x (R / 8) ⊆ D := (ball_subset_ball (by linarith only [hR])).trans hSub
  have hCont : ContinuousOn (fun y => C * u y) (ball x (R / 8)) :=
    continuousOn_const.mul (huCont.mono hball)
  have hAt : T ≤ C * u x := max_eq_right_iff.mp
    (Measure.eqOn_open_of_ae_eq hEq isOpen_ball (continuousOn_const.sup hCont) hCont
      (mem_ball_self (by linarith only [hR])))
  have hbound := hLower q hq u hplateau x hx (R / 8) (by linarith only [hR])
    (by linarith only [hR₁])
  have hReal := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top htailFinite.ne).mpr hbound
  have hNonneg : 0 ≤ A * (R / 8) ^ (2 * s) :=
    mul_nonneg hA.le (Real.rpow_nonneg (by linarith only [hR]) _)
  rw [ENNReal.toReal_ofReal hNonneg] at hReal
  apply le_of_mul_le_mul_left _ hC
  calc
    C * (c * R ^ (2 * s)) = A * (R / 8) ^ (2 * s) := by
      have hcc : c * C = A * (1 / 8 : ℝ) ^ (2 * s) := div_mul_cancel₀ _ hC.ne'
      rw [← mul_assoc, mul_comm C c, hcc, show R / 8 = R * (1 / 8) by ring,
        Real.mul_rpow hR.le (by norm_num : (0 : ℝ) ≤ 1 / 8)]
      ring
    _ ≤ T := hReal
    _ ≤ C * u x := hAt

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
