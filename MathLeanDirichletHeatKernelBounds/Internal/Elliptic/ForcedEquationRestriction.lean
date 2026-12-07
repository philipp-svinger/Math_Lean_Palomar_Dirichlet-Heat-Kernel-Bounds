/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace

/-! Restriction of the forced weak equation to smaller test domains. -/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set
open scoped ENNReal

private theorem integral_mul_restrict_of_exterior_zero
    {d : ℕ} {U D : Set (Space d)} (hU : MeasurableSet U) (hD : MeasurableSet D)
    (hDU : D ⊆ U) (f w : Space d → ℝ)
    (hw : w =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0) :
    (∫ z in U, f z * w z) = ∫ z in D, f z * w z := by
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.nullMeasurableSet hDU
  filter_upwards [(ae_restrict_iff' hD.compl).1 hw] with z hz hzU
  rw [hz hzU.2, Pi.zero_apply, mul_zero]

private theorem mono_coe_eq {d : ℕ} {s : ℝ} {D U : Set (Space d)}
    (hDU : D ⊆ U) (p : HsZero d s D) :
    (HsZero.mono s hDU p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

/-- The stationary forced energy equation restricts to tests on a smaller measurable set. -/
theorem forced_energyForm_eq_source_on_subset
    {d : ℕ} {s : ℝ} {U D : Set (Space d)}
    (hU : MeasurableSet U) (hD : MeasurableSet D) (hDU : D ⊆ U)
    (K₀ : Space d → Space d → ℝ≥0∞) (u f : Space d → ℝ)
    (hForm : ∀ p : HsZero d s U,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ z in U, f z * (Hs.toL2 s (p : Hs d s)) z)
    (p : HsZero d s D) :
    energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
      ∫ z in D, f z * (Hs.toL2 s (p : Hs d s)) z := by
  let P (v : Hs d s) := energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s v) =
    ∫ z in U, f z * (Hs.toL2 s v) z
  have he : P (HsZero.mono s hDU p : Hs d s) := hForm (HsZero.mono s hDU p)
  have hEq : P (p : Hs d s) := (congrArg P (mono_coe_eq hDU p)).mp he
  exact hEq.trans (integral_mul_restrict_of_exterior_zero hU hD hDU f _
    (HsZero.exterior_ae_zero s D p))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
