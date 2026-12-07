/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelFormDifference
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Energy control and kernel stability for the same exterior datum. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set

private theorem energyForm_eq_zero_of_zero_exterior {d : ℕ} {s : ℝ} {D : Set (Space d)}
    {K : Kernel d} {t : ℝ} {u w : Space d → ℝ} (hw : MemHs s w)
    (hwExt : w =ᵐ[volume.restrict Dᶜ] 0)
    (hForm : ∀ p : HsZero d s D, energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0) :
    energyForm K t u w = 0 := by
  let p := HsZero.ofMemHs s D w hw hwExt
  exact (energyForm_congr_ae K t (Filter.EventuallyEq.rfl)
    (Hs.ofMemHs_ae s w hw).symm).trans (hForm p)

private theorem le_div_of_quadratic_energy {a b lower : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hlower : 0 < lower)
    (h : lower / 2 * (a * a) ≤ b / 2 * a) : a ≤ b / lower := by
  rcases ha.eq_or_lt with he | hp
  · rw [← he]
    exact div_nonneg hb hlower.le
  · apply (le_div_iff₀ hlower).mpr
    apply (mul_le_mul_iff_right₀ hp).mp
    linarith only [h, show a * lower * a = lower * (a * a) by ring]

/-- Testing the harmonic equation with the zero-exterior correction bounds
the full-space fractional seminorm in terms of the fixed datum. -/
theorem harmonic_exterior_fractionalEnergy_sqrt_le
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (D : Set (Space d)) (u g : Space d → ℝ) (hu : MemHs s u) (hg : MemHs s g)
    (hExt : u =ᵐ[volume.restrict Dᶜ] g)
    (hForm : ∀ p : HsZero d s D, energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0) :
    Real.sqrt (fractionalEnergy s univ univ u).toReal ≤
      (upper / lower) * Real.sqrt (fractionalEnergy s univ univ g).toReal := by
  have hzero : u - g =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [hExt] with x hx
    simp only [Pi.sub_apply, hx, sub_self, Pi.zero_apply]
  have hTest := energyForm_eq_zero_of_zero_exterior (hu.sub s hg) hzero hForm
  have hAdd := energyForm_add_right hd hK hlower hupper t u (u - g) g hu (hu.sub s hg) hg
  rw [sub_add_cancel, hTest, zero_add] at hAdd
  let a := Real.sqrt (fractionalEnergy s univ univ u).toReal
  let b := Real.sqrt (fractionalEnergy s univ univ g).toReal
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq : a * a = (fractionalEnergy s univ univ u).toReal :=
    Real.mul_self_sqrt ENNReal.toReal_nonneg
  have hLow := energyForm_lower_bound hd hK hlower hupper t u hu
  have hHigh := energyForm_abs_le hd hK hlower hupper t u g hu hg
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hHigh
  rw [← hsq, hAdd] at hLow
  have h := hLow.trans ((le_abs_self _).trans hHigh)
  calc
    a ≤ (upper * b) / lower := by
      apply le_div_of_quadratic_energy ha (mul_nonneg (hlower.le.trans hupper) hb) hlower
      linarith only [h, show upper / 2 * a * b = upper * b / 2 * a by ring]
    _ = (upper / lower) * b := by rw [mul_comm upper b, mul_div_assoc, mul_comm]

/-- Testing a zero-exterior equation driven by a signed kernel difference
gives an energy bound in terms of the driving profile's interaction energy. -/
theorem zero_exterior_kernel_difference_fractionalEnergy_sqrt_le
    {d : ℕ} (hd : 0 < d) {s lower upper γ : ℝ} {K₁ K₂ : Kernel d}
    (hK₁ : IsEllipticKernel s lower upper K₁) (hK₂ : IsEllipticKernel s lower upper K₂)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hγ : 0 ≤ γ) (t : ℝ)
    (hclose : ∀ x y : Space d, x ≠ y →
      |(K₁ t x y).toReal - (K₂ t x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
    (D : Set (Space d)) (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w)
    (hwExt : w =ᵐ[volume.restrict Dᶜ] 0)
    (hForm : ∀ p : HsZero d s D,
      energyForm K₂ t w (Hs.toL2 s (p : Hs d s)) =
        energyForm K₂ t v (Hs.toL2 s (p : Hs d s)) -
          energyForm K₁ t v (Hs.toL2 s (p : Hs d s))) :
    Real.sqrt (fractionalEnergy s univ univ w).toReal ≤
      (γ / lower) * Real.sqrt (fractionalEnergy s D univ v).toReal := by
  let p := HsZero.ofMemHs s D w hw hwExt
  have hp : (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume] w := Hs.ofMemHs_ae s w hw
  have hEq := hForm p
  rw [energyForm_congr_ae K₂ t Filter.EventuallyEq.rfl hp,
    energyForm_congr_ae K₂ t Filter.EventuallyEq.rfl hp,
    energyForm_congr_ae K₁ t Filter.EventuallyEq.rfl hp] at hEq
  let a := Real.sqrt (fractionalEnergy s univ univ w).toReal
  let b := Real.sqrt (fractionalEnergy s D univ v).toReal
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hsq : a * a = (fractionalEnergy s univ univ w).toReal :=
    Real.mul_self_sqrt ENNReal.toReal_nonneg
  have hLow := energyForm_lower_bound hd hK₂ hlower hupper t w hw
  have hHigh := energyForm_kernel_difference_abs_le_on_interaction
    hd hK₁ hK₂ hlower hupper hγ t hclose D v w hv hw hwExt
  rw [abs_sub_comm (energyForm K₁ t v w), ← hEq, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hHigh
  rw [← hsq] at hLow
  have h := hLow.trans ((le_abs_self _).trans hHigh)
  calc
    a ≤ (γ * b) / lower := by
      apply le_div_of_quadratic_energy ha (mul_nonneg hγ hb) hlower
      linarith only [h, show γ / 2 * b * a = γ * b / 2 * a by ring]
    _ = (γ / lower) * b := by rw [mul_comm γ b, mul_div_assoc, mul_comm]

/-- With the same exterior data, the difference of two energy harmonic
solutions has fractional seminorm bounded linearly by the kernel difference.
The first solution supplies the only solution seminorm on the right. -/
theorem harmonic_exterior_kernel_difference_fractionalEnergy_sqrt_le
    {d : ℕ} (hd : 0 < d) {s lower upper γ : ℝ} {K₁ K₂ : Kernel d}
    (hK₁ : IsEllipticKernel s lower upper K₁) (hK₂ : IsEllipticKernel s lower upper K₂)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hγ : 0 ≤ γ) (t : ℝ)
    (hclose : ∀ x y : Space d, x ≠ y →
      |(K₁ t x y).toReal - (K₂ t x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
    (D : Set (Space d)) (u₁ u₂ : Space d → ℝ) (hu₁ : MemHs s u₁) (hu₂ : MemHs s u₂)
    (hExt : u₁ =ᵐ[volume.restrict Dᶜ] u₂)
    (hForm₁ : ∀ p : HsZero d s D, energyForm K₁ t u₁ (Hs.toL2 s (p : Hs d s)) = 0)
    (hForm₂ : ∀ p : HsZero d s D, energyForm K₂ t u₂ (Hs.toL2 s (p : Hs d s)) = 0) :
    Real.sqrt (fractionalEnergy s univ univ (u₁ - u₂)).toReal ≤
      (γ / lower) * Real.sqrt (fractionalEnergy s D univ u₁).toReal := by
  let w := u₁ - u₂
  have hw : MemHs s w := hu₁.sub s hu₂
  have hwExt : w =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [hExt] with x hx
    simp only [w, Pi.sub_apply, hx, sub_self, Pi.zero_apply]
  apply zero_exterior_kernel_difference_fractionalEnergy_sqrt_le hd hK₁ hK₂ hlower hupper hγ t
    hclose D u₁ w hu₁ hw hwExt
  intro p
  let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hv : MemHs s v := Hs.memHs_rep s (p : Hs d s)
  have hAdd := energyForm_add_left hd hK₂ hlower hupper t w u₂ v hw hu₂ hv
  change energyForm K₂ t (u₁ - u₂ + u₂) v = _ at hAdd
  rw [sub_add_cancel, hForm₂ p, add_zero] at hAdd
  rw [hForm₁ p, sub_zero]
  exact hAdd.symm

/-- In the same-exterior estimate the right-hand side can be chosen from the
common datum and the ellipticity constants before either kernel is given. -/
theorem harmonic_exterior_kernel_difference_fractionalEnergy_sqrt_le_of_data
    {d : ℕ} (hd : 0 < d) {s lower upper γ : ℝ} {K₁ K₂ : Kernel d}
    (hK₁ : IsEllipticKernel s lower upper K₁) (hK₂ : IsEllipticKernel s lower upper K₂)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hγ : 0 ≤ γ) (t : ℝ)
    (hclose : ∀ x y : Space d, x ≠ y →
      |(K₁ t x y).toReal - (K₂ t x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
    (D : Set (Space d)) (g u₁ u₂ : Space d → ℝ) (hg : MemHs s g)
    (hu₁ : MemHs s u₁) (hu₂ : MemHs s u₂)
    (hExt₁ : u₁ =ᵐ[volume.restrict Dᶜ] g) (hExt₂ : u₂ =ᵐ[volume.restrict Dᶜ] g)
    (hForm₁ : ∀ p : HsZero d s D, energyForm K₁ t u₁ (Hs.toL2 s (p : Hs d s)) = 0)
    (hForm₂ : ∀ p : HsZero d s D, energyForm K₂ t u₂ (Hs.toL2 s (p : Hs d s)) = 0) :
    Real.sqrt (fractionalEnergy s univ univ (u₁ - u₂)).toReal ≤
      ((upper / lower ^ 2) * Real.sqrt (fractionalEnergy s univ univ g).toReal) * γ := by
  have h := harmonic_exterior_kernel_difference_fractionalEnergy_sqrt_le hd hK₁ hK₂
    hlower hupper hγ t hclose D u₁ u₂ hu₁ hu₂ (hExt₁.trans hExt₂.symm) hForm₁ hForm₂
  have hMono := ENNReal.toReal_mono hu₁.2.ne
    (fractionalEnergy_mono s u₁ (subset_univ D) (Subset.rfl (s := (univ : Set (Space d)))))
  have hData := harmonic_exterior_fractionalEnergy_sqrt_le hd hK₁ hlower hupper
    t D u₁ g hu₁ hg hExt₁ hForm₁
  have hbound := (Real.sqrt_le_sqrt hMono).trans hData
  calc
    _ ≤ (γ / lower) * ((upper / lower) * Real.sqrt (fractionalEnergy s univ univ g).toReal) :=
      h.trans (mul_le_mul_of_nonneg_left hbound (div_nonneg hγ hlower.le))
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
