/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.UniformDimensionNormalKernelHalfspaceHsBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalHalfspaceRigidity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Point normalization and natural weak uniqueness of an actual normal-profile
barrier. This is an existence theorem, not a canonical barrier definition. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Filter
open Variational Elliptic
open scoped ENNReal InnerProductSpace

private theorem normalizedBarrier_divide_identity (a N : ℝ) :
    (1 / N) * a + 0 * a = a / N := by
  simp only [zero_mul, add_zero]
  ring

private theorem normalizedBarrier_zero_value (c a : ℝ) (ha : a = 0) :
    c * a + 0 * a = 0 := by simp only [ha, mul_zero, add_zero]

private theorem normalizedBarrier_divide_carrier
    {d : ℕ} {s : ℝ} (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) f)
    (ht : weightedTailNorm s f < ⊤) (N : ℝ) :
    Continuous (fun x => f x / N) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R)
        (fun x => f x / N)) ∧ weightedTailNorm s (fun x => f x / N) < ⊤ := by
  let g : Space d → ℝ := fun x => f x / N
  change Continuous g ∧
    (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) g) ∧
    weightedTailNorm s g < ⊤
  have hfun : (fun x => (1 / N) * f x + 0 * f x) = g := by
    funext x; exact normalizedBarrier_divide_identity (f x) N
  clear_value g
  obtain ⟨hcS, hlS, htS⟩ := natural_local_energy_linear_combination f f hc hc hl hl ht ht (1 / N) 0
  refine ⟨Eq.mp (congrArg (fun w : Space d → ℝ => Continuous w) hfun) hcS, ?_, ?_⟩
  · intro R hR
    exact Eq.mp (congrArg (fun w : Space d → ℝ =>
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) w) hfun) (hlS R hR)
  · exact Eq.mp (congrArg (fun w : Space d → ℝ => weightedTailNorm s w < ⊤) hfun) htS

private theorem normalizedBarrier_divide_form
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (f : Space d → ℝ) (hc : Continuous f)
    (hl : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) f)
    (ht : weightedTailNorm s f < ⊤)
    (D : Set (Space d)) (hbD : Bornology.IsBounded D) (hmD : MeasurableSet D)
    (p : HsZero d s D)
    (he : energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0) (N : ℝ) :
    energyForm K 0 (fun x => f x / N) (Hs.toL2 s (p : Hs d s)) = 0 := by
  let E : (Space d → ℝ) → ℝ := fun w => energyForm K 0 w (Hs.toL2 s (p : Hs d s))
  change E (fun x => f x / N) = 0
  have hfun : (fun x => (1 / N) * f x + 0 * f x) = (fun x => f x / N) := by
    funext x; exact normalizedBarrier_divide_identity (f x) N
  have hlinear : E (fun x => (1 / N) * f x + 0 * f x) = (1 / N) * E f + 0 * E f :=
    natural_energyForm_linear_combination hd hs0 hK hlower hupper 0 f f
      hc hc hl hl ht ht D hbD hmD p (1 / N) 0
  have hzero : E f = 0 := he
  have hvalue := congrArg E hfun
  clear_value E
  exact hvalue.symm.trans (hlinear.trans (normalizedBarrier_zero_value (1 / N) (E f) hzero))

private theorem normalizedBarrier_lower_division
    (c0 C0 alpha P z : ℝ) (hc0 : 0 ≤ c0) (ha : 0 < alpha)
    (haC : alpha ≤ C0) (hP : 0 ≤ P) (hz : c0 * P ≤ z) :
    (c0 / C0) * P ≤ z / alpha := by
  calc
    (c0 / C0) * P = (c0 * P) / C0 := by ring
    _ ≤ (c0 * P) / alpha := div_le_div_of_nonneg_left (mul_nonneg hc0 hP) ha haC
    _ ≤ z / alpha := div_le_div_of_nonneg_right hz ha.le

private theorem normalizedBarrier_upper_division
    (c0 C0 alpha P z : ℝ) (hc0 : 0 < c0) (hC0 : 0 ≤ C0)
    (ha : 0 < alpha) (hca : c0 ≤ alpha) (hP : 0 ≤ P) (hz : z ≤ C0 * P) :
    z / alpha ≤ (C0 / c0) * P := by
  calc
    z / alpha ≤ (C0 * P) / alpha := div_le_div_of_nonneg_right hz ha.le
    _ ≤ (C0 * P) / c0 := div_le_div_of_nonneg_left (mul_nonneg hC0 hP) hc0 hca
    _ = (C0 / c0) * P := by ring

private theorem normalizedBarrier_swap_halfball_equation
    {d : ℕ} {s : ℝ} (K : Kernel d) (f : Space d → ℝ)
    (H : Set (Space d)) (R : ℝ)
    (he : ∀ p : HsZero d s (ball (0 : Space d) R ∩ H),
      energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ p : HsZero d s (H ∩ ball (0 : Space d) R),
      energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  have hsub : H ∩ ball (0 : Space d) R ⊆ ball (0 : Space d) R ∩ H :=
    fun _ hx => ⟨hx.2, hx.1⟩
  have hcoe : (HsZero.mono s hsub p : Hs d s) = (p : Hs d s) := by
    unfold HsZero.mono
    exact Submodule.coe_inclusion _ p
  have hh := he (HsZero.mono s hsub p)
  rw [hcoe] at hh
  exact hh

/-- A dimension-uniform normal-profile barrier can be normalized at the unit
normal and is then unique among continuous nonnegative natural-carrier weak
solutions with zero exterior data and the same point normalization. -/
theorem exists_normalized_unique_natural_normal_barrier_uniform_dimension
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (d : ℕ), 0 < d →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (nu : Space d), ‖nu‖ = 1 →
        ∃ b : Space 1 → ℝ,
          let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
          Continuous B ∧
            (∀ x, 0 ≤ B x) ∧
            (∀ x, inner ℝ x nu ≤ 0 → B x = 0) ∧
            (∀ x y, inner ℝ x nu ≤ inner ℝ y nu → B x ≤ B y) ∧
            (∀ x, 0 < inner ℝ x nu →
              c * (inner ℝ x nu) ^ s ≤ B x ∧ B x ≤ C * (inner ℝ x nu) ^ s) ∧
            (∀ x y, |B x - B y| ≤ C * (dist x y) ^ s) ∧
            weightedTailNorm s B < ⊤ ∧
            (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B) ∧
            (∀ R : ℝ, 0 < R →
              ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
                energyForm (fun _ : ℝ => K0) 0 B (Hs.toL2 s (p : Hs d s)) = 0) ∧
            B nu = 1 ∧
            ∀ u : Space d → ℝ, Continuous u → (∀ x, 0 ≤ u x) →
              (∀ x, inner ℝ x nu ≤ 0 → u x = 0) →
              (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u) →
              weightedTailNorm s u < ⊤ →
              (∀ R : ℝ, 0 < R →
                ∀ p : HsZero d s ({x | 0 < inner ℝ x nu} ∩ ball (0 : Space d) R),
                  energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
              u nu = 1 → u = B := by
  obtain ⟨c0, C0, hc0, hC0, hfactory⟩ :=
    exists_elliptic_kernel_normal_profile_hs_weak_barrier_uniform_dimension hs0 hs1 hlower hupper
  refine ⟨c0 / C0, C0 / c0, div_pos hc0 hC0, div_pos hC0 hc0, ?_⟩
  intro d hd K0 hK htrans nu hnu
  obtain ⟨b0, h0c, h0n, h0z, h0m, h0p, h0h, h0t, h0l, h0e⟩ :=
    hfactory d hd K0 hK htrans nu hnu
  let B0 : Space d → ℝ := fun x => b0 (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
  change Continuous B0 at h0c
  change (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B0) at h0l
  change weightedTailNorm s B0 < ⊤ at h0t
  have hinner : inner ℝ nu nu = 1 := by rw [real_inner_self_eq_norm_sq, hnu, one_pow]
  let alpha : ℝ := B0 nu
  have halphaEq : B0 nu = alpha := rfl
  have halphaBounds : c0 ≤ alpha ∧ alpha ≤ C0 := by
    have hh := h0p nu (by rw [hinner]; exact zero_lt_one)
    change c0 * (inner ℝ nu nu) ^ s ≤ alpha ∧ alpha ≤ C0 * (inner ℝ nu nu) ^ s at hh
    have hunitPower : (inner ℝ nu nu) ^ s = 1 := by rw [hinner, Real.one_rpow]
    simpa only [hunitPower, mul_one] using hh
  have halpha : 0 < alpha := hc0.trans_le halphaBounds.1
  clear_value alpha
  let b : Space 1 → ℝ := fun z => b0 z / alpha
  let B : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
  have hBfun : B = (fun x => B0 x / alpha) := rfl
  have hBvalue (x : Space d) : B x = B0 x / alpha := congrFun hBfun x
  obtain ⟨hDivC, hDivL, hDivT⟩ := normalizedBarrier_divide_carrier B0 h0c h0l h0t alpha
  have hBc : Continuous B := Eq.mpr (congrArg (fun f : Space d → ℝ => Continuous f) hBfun) hDivC
  have hBl : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) B := by
    intro R hR
    exact Eq.mpr (congrArg (fun f : Space d → ℝ =>
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) f) hBfun) (hDivL R hR)
  have hBt : weightedTailNorm s B < ⊤ :=
    Eq.mpr (congrArg (fun f : Space d → ℝ => weightedTailNorm s f < ⊤) hBfun) hDivT
  have hBn (x : Space d) : 0 ≤ B x := by rw [hBvalue]; exact div_nonneg (h0n x) halpha.le
  have hBz (x : Space d) (hx : inner ℝ x nu ≤ 0) : B x = 0 := by
    have hz : B0 x = 0 := h0z x hx
    rw [hBvalue, hz, zero_div]
  have hBm (x y : Space d) (hxy : inner ℝ x nu ≤ inner ℝ y nu) : B x ≤ B y := by
    rw [hBvalue, hBvalue]
    exact div_le_div_of_nonneg_right (h0m x y hxy) halpha.le
  have hBp : ∀ x, 0 < inner ℝ x nu →
      (c0 / C0) * (inner ℝ x nu) ^ s ≤ B x ∧ B x ≤ (C0 / c0) * (inner ℝ x nu) ^ s := by
    intro x hx
    obtain ⟨hl, hu⟩ := h0p x hx
    rw [hBvalue]
    exact ⟨normalizedBarrier_lower_division c0 C0 alpha _ _ hc0.le halpha
        halphaBounds.2 (Real.rpow_pos_of_pos hx _).le hl,
      normalizedBarrier_upper_division c0 C0 alpha _ _ hc0 hC0.le halpha
        halphaBounds.1 (Real.rpow_pos_of_pos hx _).le hu⟩
  have hBh : ∀ x y, |B x - B y| ≤ (C0 / c0) * (dist x y) ^ s := by
    intro x y
    rw [hBvalue, hBvalue, ← sub_div, abs_div, abs_of_pos halpha]
    exact normalizedBarrier_upper_division c0 C0 alpha _ _ hc0 hC0.le halpha
      halphaBounds.1 (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) s) (h0h x y)
  have hHopen : IsOpen {x : Space d | 0 < inner ℝ x nu} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hBe : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
        energyForm (fun _ : ℝ => K0) 0 B (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro R hR p
    have hDb : Bornology.IsBounded (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}) :=
      isBounded_ball.subset inter_subset_left
    have hDm : MeasurableSet (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}) :=
      measurableSet_ball.inter hHopen.measurableSet
    have he := normalizedBarrier_divide_form hd hs0 hK hlower hupper B0 h0c h0l h0t
      _ hDb hDm p (h0e R hR p) alpha
    exact (congrArg (fun f : Space d → ℝ =>
      energyForm (fun _ : ℝ => K0) 0 f (Hs.toL2 s (p : Hs d s))) hBfun).trans he
  have hBeSwap : ∀ R : ℝ, 0 < R →
      ∀ p : HsZero d s ({x | 0 < inner ℝ x nu} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => K0) 0 B (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro R hR
    exact normalizedBarrier_swap_halfball_equation (fun _ : ℝ => K0) B
      {x | 0 < inner ℝ x nu} R (hBe R hR)
  have hBnu : B nu = 1 := by rw [hBvalue, halphaEq, div_self halpha.ne']
  refine ⟨b, hBc, hBn, hBz, hBm, hBp, hBh, hBt, hBl, hBe, hBnu, ?_⟩
  change ∀ u : Space d → ℝ, Continuous u → (∀ x, 0 ≤ u x) →
    (∀ x, inner ℝ x nu ≤ 0 → u x = 0) →
    (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u) →
    weightedTailNorm s u < ⊤ →
    (∀ R : ℝ, 0 < R → ∀ p : HsZero d s ({x | 0 < inner ℝ x nu} ∩ ball (0 : Space d) R),
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0) →
    u nu = 1 → u = B
  clear_value B
  intro u huc hun huz hul hut hue huNu
  obtain ⟨kappa, _hkappa, hproportional⟩ := natural_halfspace_nonnegative_profiles_proportional
    hd hs0 hs1 hlower hupper nu hnu K0 hK htrans u B huc hBc hun hBn hul hBl hut hBt
    huz hBz hue hBeSwap (by rw [hBnu]; exact zero_lt_one)
  have hvalue := congrFun hproportional nu
  have hkappaOne : kappa = 1 := by
    have hh : 1 = kappa := by
      simpa only [huNu, Pi.smul_apply, smul_eq_mul, hBnu, mul_one] using hvalue
    exact hh.symm
  simpa only [hkappaOne, one_smul] using hproportional

end MathLeanDirichletHeatKernelBounds.Internal
