/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelLocalSmoothness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff

/-! Pointwise symmetric kernel formulas and the buffered cutoff source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set
open scoped ENNReal

/-- The unhalved symmetric integral written in the physical integration variable. -/
def symmetricKernelOperator {d : ℕ} (K : Kernel d) (t : ℝ)
    (u : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ y, symmetricKernelIncrement u x y * (K t x y).toReal

/-- The physical and displacement-variable integrals agree for a
translation-invariant kernel. -/
theorem symmetricKernelOperator_eq_displacement
    {d : ℕ} (K₀ : Space d → Space d → ℝ≥0∞)
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (u : Space d → ℝ) (x : Space d) :
    symmetricKernelOperator (fun _ => K₀) 0 u x =
      ∫ h, (2 * u x - u (x + h) - u (x - h)) * (K₀ 0 h).toReal := by
  unfold symmetricKernelOperator
  rw [← integral_add_left_eq_self
    (fun y => symmetricKernelIncrement u x y * (K₀ x y).toReal) x]
  apply integral_congr_ae
  filter_upwards [] with h
  have hk : K₀ x (x + h) = K₀ 0 h := by
    simpa only [zero_add, add_comm h x] using hTrans 0 h x
  rw [hk, symmetricKernelIncrement, add_sub_cancel_left]
  ring

/-- At a point of the buffer, multiplying by a cutoff adds twice the
literal separated source to the unhalved symmetric integral. -/
theorem symmetricKernelOperator_cutoff_eq_add_source
    {d : ℕ} {s lower upper : ℝ} (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (U : Set (Space d)) (hU : MeasurableSet U)
    (η W : Space d → ℝ) (hη : ∀ y ∈ U, η y = 1)
    (x : Space d) (hx : x ∈ U)
    (hW : Integrable (fun y => symmetricKernelIncrement W x y * (K₀ x y).toReal))
    (hP : Integrable (fun y => symmetricKernelIncrement (fun z => η z * W z) x y *
      (K₀ x y).toReal))
    (hSource : IntegrableOn (fun y => (1 - η y) * W y * (K₀ x y).toReal) Uᶜ) :
    symmetricKernelOperator (fun _ => K₀) 0 (fun y => η y * W y) x =
      symmetricKernelOperator (fun _ => K₀) 0 W x +
        2 * exteriorCutoffSource (fun _ => K₀) U η (fun z => W z.2) 0 x := by
  let S (y : Space d) := (1 - η y) * W y * (K₀ x y).toReal
  let R (y : Space d) := (x + x) - y
  have hS : Integrable S :=
    exteriorCutoffSource_integrable_full (fun _ => K₀) U η hU hη (fun z => W z.2) 0 x hSource
  have hR : MeasurePreserving R (volume : Measure (Space d)) volume :=
    (volume : Measure (Space d)).measurePreserving_sub_left (x + x)
  have hSR : Integrable (fun y => S (R y)) := hR.integrable_comp_of_integrable hS
  have hRS : (∫ y, S (R y)) = ∫ y, S y :=
    integral_sub_left_eq_self S volume (x + x)
  have hKernelR (y : Space d) : K₀ x (R y) = K₀ x y := by
    let h := y - x
    have hy : x + h = y := add_sub_cancel x y
    have hRy : x + -h = R y := by dsimp only [h, R]; abel
    have hPlus : K₀ x (x + h) = K₀ 0 h := by
      simpa only [zero_add, add_comm h x] using hTrans 0 h x
    have hMinus : K₀ x (x + -h) = K₀ 0 (-h) := by
      simpa only [zero_add, add_comm (-h) x] using hTrans 0 (-h) x
    have hEven : K₀ 0 (-h) = K₀ 0 h := by
      have he := (hTrans 0 (-h) h).symm
      rw [zero_add, neg_add_cancel] at he
      exact he.trans (hK.2.1 0 h 0)
    calc
      K₀ x (R y) = K₀ x (x + -h) := congrArg (K₀ x) hRy.symm
      _ = K₀ 0 (-h) := hMinus
      _ = K₀ 0 h := hEven
      _ = K₀ x (x + h) := hPlus.symm
      _ = K₀ x y := congrArg (K₀ x) hy
  have hSourceEq := exteriorCutoffSource_eq_integral (fun _ => K₀) U η hη
    (fun z => W z.2) 0 x
  simp only [symmetricKernelOperator]
  have hEqual : (∫ y, symmetricKernelIncrement (fun z => η z * W z) x y *
        (K₀ x y).toReal) -
      (∫ y, symmetricKernelIncrement W x y * (K₀ x y).toReal) =
        (∫ y, S y) + (∫ y, S (R y)) := by
    rw [← integral_sub hP hW, ← integral_add hS hSR]
    apply integral_congr_ae
    filter_upwards [] with y
    have hRef : x - (y - x) = R y := by dsimp only [R]; abel
    dsimp only [symmetricKernelIncrement, S]
    rw [hη x hx, one_mul, hRef, hKernelR]
    ring
  change exteriorCutoffSource (fun _ => K₀) U η (fun z => W z.2) 0 x =
    ∫ y, S y at hSourceEq
  rw [hRS, ← hSourceEq] at hEqual
  linarith only [hEqual]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
