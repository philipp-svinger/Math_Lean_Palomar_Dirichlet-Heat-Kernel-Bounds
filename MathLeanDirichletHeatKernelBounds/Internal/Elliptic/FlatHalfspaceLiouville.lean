/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceCriticalLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceForwardComparison
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FlatHalfspaceNormalDependence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicReplacementKernelError
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.DilatedSubcriticalTail

/-! Two-case signed Liouville classification on the natural-energy carrier. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

private theorem halfspace_telescope_forward_increments (f b : ℝ → ℝ)
    (hf₀ : f 0 = 0) (hb₀ : b 0 = 0) (M r : ℝ) (hr : 0 < r)
    (hstep : ∀ h : ℝ, 0 < h → h ≤ r → ∀ t : ℝ,
      |f (t + h) - f t| ≤ M * (b (t + h) - b t)) :
    ∀ t : ℝ, 0 < t → |f t| ≤ M * b t := by
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / r)
  have hn₀ : 0 < (n : ℝ) := (div_pos ht hr).trans hn
  let h := t / (n : ℝ)
  have hh : 0 < h := div_pos ht hn₀
  have hhr : h ≤ r := (div_le_iff₀ hn₀).mpr (by
    have h := (div_lt_iff₀ hr).mp hn
    linarith only [h])
  have hcount (k : ℕ) : |f ((k : ℝ) * h)| ≤ M * b ((k : ℝ) * h) := by
    induction k with
    | zero => simp only [Nat.cast_zero, zero_mul, hf₀, abs_zero, hb₀, mul_zero, le_rfl]
    | succ k hk =>
      rw [Nat.cast_succ, add_mul, one_mul]
      calc
        |f ((k : ℝ) * h + h)| =
            |f ((k : ℝ) * h) + (f ((k : ℝ) * h + h) - f ((k : ℝ) * h))| := by
          rw [add_sub_cancel]
        _ ≤ |f ((k : ℝ) * h)| + |f ((k : ℝ) * h + h) - f ((k : ℝ) * h)| := abs_add_le _ _
        _ ≤ M * b ((k : ℝ) * h) + M * (b ((k : ℝ) * h + h) - b ((k : ℝ) * h)) :=
          add_le_add hk (hstep h hh hhr _)
        _ = _ := by ring
  have hnEq : (n : ℝ) * h = t := by
    dsimp only [h]
    rw [mul_comm, div_mul_cancel₀ _ hn₀.ne']
  simpa only [hnEq] using hcount n

/-- In the case s ≤ β < 2s, the small-height estimate bounds each forward
increment by the same multiple of the positive barrier increment. Summing
these estimates transports the bound to any height. -/
theorem flat_halfspace_improved_growth_exists {d : ℕ} (hd : 0 < d)
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβs : s ≤ β) (hβ₂ : β < 2 * s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (hGrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x, |u x| ≤ N * (1 + ‖x‖ ^ s) := by
  have hβ₀ := hs.le.trans hβs
  have hγ₀ : 0 ≤ β - s := sub_nonneg.mpr hβs
  have hγs : β - s < s := by linarith only [hβ₂]
  obtain ⟨T, _, hTail⟩ := weightedTailNorm_dilation_le_of_subcritical_growth_exists hd hs hβ₀ hβ₂
  have hTail₁ := hTail u A hA hGrowth 1 le_rfl
  simp only [one_smul] at hTail₁
  have huTail := hTail₁.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨C, hC, hPower⟩ :=
    flat_halfspace_growth_boundary_power_exists hd hs hs₁ hlower hupper hβ₀ hβ₂
  have huNormal := flat_halfspace_normal_dependence hd hs hs₁ hlower hupper hβs hβ₂
    K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth
  refine Exists.elim (exists_normalized_unique_natural_normal_barrier_uniform_dimension
    hs hs₁ hlower hupper) ?_
  intro c hcData
  rcases hcData with ⟨W, hc, hW, hBarrier⟩
  refine Exists.elim (hBarrier d hd K₀ hK htrans ν hν) ?_
  intro b hbData
  rcases hbData with ⟨hB, _, hBZero, hBMono, hBPow, _, hBTail, hBLocal, hBForm, _, _⟩
  let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  let M := C * A / c
  have hM : 0 ≤ M := div_nonneg (mul_nonneg hC.le hA) hc.le
  have hHeight (t : ℝ) : inner ℝ (t • ν) ν = t := by
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
  let r : ℝ := 1 / 16
  have hr : 0 < r := by norm_num [r]
  have huNear (x : Space d) (hx : 0 < inner ℝ x ν) (hxr : inner ℝ x ν ≤ r) :
      |u x| ≤ M * B x := by
    let t := inner ℝ x ν
    let y := t • ν
    have ht : 0 < t := hx
    have hyt : inner ℝ y ν = t := hHeight t
    have hyNorm : ‖y‖ = t := by
      simp only [y, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hν, mul_one]
    have hyBall : 8 * ‖y‖ < 1 := by
      rw [hyNorm]
      change t ≤ 1 / 16 at hxr
      linarith only [hxr]
    have hy := hPower K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth 1 le_rfl
      y hyBall (hyt.symm ▸ hx)
    rw [hyt, Real.one_rpow, mul_one] at hy
    have hBLower : c * t ^ s ≤ B x := (hBPow x hx).1
    calc
      |u x| = |u y| := congrArg abs (huNormal x)
      _ ≤ C * A * t ^ s := hy
      _ = M * (c * t ^ s) := by dsimp only [M]; field_simp [hc.ne']
      _ ≤ M * B x := mul_le_mul_of_nonneg_left hBLower hM
  have huCap (R : ℝ) (hR : 0 < R) (p : HsZero d s (ball (0 : Space d) R ∩
      {x | 0 < inner ℝ x ν})) :
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
    have hSub : ball (0 : Space d) R ∩ {x | 0 < inner ℝ x ν} ⊆
        {x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R := fun _ h => ⟨h.2, h.1⟩
    exact energyForm_harmonic_on_subdomain hSub (huForm R hR) p
  let f : ℝ → ℝ := fun t => u (t • ν)
  let g : ℝ → ℝ := fun t => B (t • ν)
  have hf₀ : f 0 = 0 := by
    have hz : inner ℝ ((0 : ℝ) • ν) ν = 0 := hHeight 0
    exact huZero _ hz.le
  have hg₀ : g 0 = 0 := by
    have hz : inner ℝ ((0 : ℝ) • ν) ν = 0 := hHeight 0
    exact hBZero _ hz.le
  have hStep (h : ℝ) (hh : 0 < h) (hhr : h ≤ r) (t : ℝ) :
      |f (t + h) - f t| ≤ M * (g (t + h) - g t) := by
    obtain ⟨L, hL, hInc⟩ := flat_halfspace_increment_growth_exists hd hs hs₁ hlower hupper
      hβs hβ₂ K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth (h • ν)
    have hMain := flat_halfspace_abs_forward_increment_le hd hs hs₁ hlower hupper
      hγ₀ hγs K₀ hK htrans ν hν u B hu hB huLocal hBLocal huTail hBTail huCap hBForm
      huNormal huZero hBZero hBMono c hc (fun x hx => (hBPow x hx).1)
      M hM hh hhr huNear L hL hInc (t • ν)
    simpa only [f, g, add_smul] using hMain
  have hAllHeights := halfspace_telescope_forward_increments f g hf₀ hg₀ M r hr hStep
  refine ⟨M * W, mul_nonneg hM hW.le, ?_⟩
  intro x
  by_cases hx : 0 < inner ℝ x ν
  · let y := (inner ℝ x ν) • ν
    have hBy : B y = B x := by
      change b (PiLp.single 2 (0 : Fin 1) (inner ℝ y ν)) =
        b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
      rw [hHeight]
    have hCtrl : |u x| ≤ M * B x := by
      have he := hAllHeights (inner ℝ x ν) hx
      change |u y| ≤ M * B y at he
      rw [← huNormal x, hBy] at he
      exact he
    have hNorm := abs_real_inner_le_norm x ν
    rw [hν, mul_one, abs_of_pos hx] at hNorm
    calc
      _ ≤ M * B x := hCtrl
      _ ≤ M * (W * (inner ℝ x ν) ^ s) := mul_le_mul_of_nonneg_left (hBPow x hx).2 hM
      _ ≤ M * (W * ‖x‖ ^ s) := by gcongr
      _ = (M * W) * ‖x‖ ^ s := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (mul_nonneg hM hW.le)
  · rw [huZero x (le_of_not_gt hx), abs_zero]
    positivity

/-- The homogeneous elliptic half-space Liouville classification in the
continuous natural-energy class for the full growth range 0 < β < 2s. -/
theorem flat_halfspace_liouville {d : ℕ} (hd : 0 < d)
    {s lower upper β : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 < β) (hβ₂ : β < 2 * s)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (htrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (ν : Space d) (hν : ‖ν‖ = 1) (u : Space d → ℝ) (hu : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huZero : ∀ x, inner ℝ x ν ≤ 0 → u x = 0)
    (huForm : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) = 0)
    (A : ℝ) (hA : 0 ≤ A) (hGrowth : ∀ x, |u x| ≤ A * (1 + ‖x‖ ^ β)) :
    (β < s → u = 0) ∧ (s ≤ β → ∃ (b : Space 1 → ℝ) (k : ℝ),
      let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
      Continuous B ∧ (∀ x, 0 ≤ B x) ∧ B ν = 1 ∧ (∀ x, inner ℝ x ν ≤ 0 → B x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B) ∧
      weightedTailNorm s B < ⊤ ∧
      (∀ R : ℝ, 0 < R →
        ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
          energyForm (fun _ : ℝ => K₀) 0 B (Hs.toL2 s (p : Hs d s)) = 0) ∧ u = k • B) := by
  constructor
  · intro hβ
    exact flat_halfspace_subcritical_liouville hd hs hs₁ hlower hupper hβ₀.le hβ
      K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth
  · intro hβ
    obtain ⟨N, hN, hNBound⟩ := flat_halfspace_improved_growth_exists hd hs hs₁ hlower hupper
      hβ hβ₂ K₀ hK htrans ν hν u hu huLocal huZero huForm A hA hGrowth
    exact flat_halfspace_critical_liouville hd hs hs₁ hlower hupper
      K₀ hK htrans ν hν u hu huLocal huZero huForm N hN hNBound

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
