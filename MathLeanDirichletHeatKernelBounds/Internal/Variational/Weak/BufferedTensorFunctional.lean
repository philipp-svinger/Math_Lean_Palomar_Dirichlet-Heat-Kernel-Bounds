/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Triple
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrder
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! For each time factor, the buffered tensor equation acts continuously on the spatial test. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

/-- The actual interior slice pairs with the whole-space energy representative on the cap. -/
theorem pivot_eq_raw_spatial_pairing
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    {D : Set (Space d)} (hD : IsOpen D)
    (w : Lp ℝ 2 (volume.restrict D)) (u : Space d → ℝ)
    (hw : (w : Space d → ℝ) =ᵐ[volume.restrict D] u)
    (p : HsZero d s D) :
    (energyTriple hd s hs hs₁ D hD).pivot w p =
      ∫ x in D, u x * Hs.toL2 s (p : Hs d s) x := by
  rw [energyTest_pivot_eq_integral_of_ae hd hs hs₁ hD w u hw p]
  exact integral_congr_ae ((energyTestRep_spec hD.measurableSet p).1.restrict.mono
    fun x hx => congrArg (u x * ·) hx)

private theorem buffered_integrable_weighted_dual
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : Measure ℝ} (η : ℝ → ℝ) (f : ℝ → V →L[ℝ] ℝ)
    (hη : MemLp η 2 μ) (hf : MemLp f 2 μ) :
    Integrable (fun t => η t • f t) μ := by
  have h : MemLp (η • f) 1 μ := hη.smul hf
  exact memLp_one_iff_integrable.mp h

/-- Integrate the two (L^2) dual actions against the time factor and its derivative. -/
theorem buffered_tensor_functional_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (I : Set ℝ) (D : Set (Space d)) (hD : IsOpen D)
    (K : Kernel d) (u : SpaceTime d → ℝ)
    (P : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I))
    (B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (hP : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (P t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x))
    (hB : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, ∀ p : HsZero d s D,
      B t p = energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)))
    (η ζ : ℝ → ℝ) (hη : MemLp η 2 (volume.restrict I)) (hζ : MemLp ζ 2 (volume.restrict I)) :
    ∃ F : HsZero d s D →L[ℝ] ℝ, ∀ p : HsZero d s D,
      F p = -(∫ t in I, ζ t * ∫ x in D, u (t, x) * Hs.toL2 s (p : Hs d s) x) +
        ∫ t in I, η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : NormedSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs hs₁ D hD
  let μ := (volume : Measure ℝ).restrict I
  let b : ℝ → (HsZero d s D →L[ℝ] ℝ) := fun t => η t • B t
  let q : ℝ → (HsZero d s D →L[ℝ] ℝ) := fun t => ζ t • T.pivotCLM (P t)
  have hPB : MemLp (fun t => T.pivotCLM (P t)) 2 μ :=
    T.pivotCLM.comp_memLp' (Lp.memLp P)
  have hb : Integrable b μ := buffered_integrable_weighted_dual η (fun t => B t) hη (Lp.memLp B)
  have hq : Integrable q μ := buffered_integrable_weighted_dual ζ _ hζ hPB
  refine ⟨-(∫ t, q t ∂μ) + (∫ t, b t ∂μ), fun p => ?_⟩
  change -(∫ t, q t ∂μ) p + (∫ t, b t ∂μ) p = _
  have hTime : (∫ t, q t p ∂μ) =
      ∫ t in I, ζ t * ∫ x in D, u (t, x) * Hs.toL2 s (p : Hs d s) x := by
    apply integral_congr_ae
    filter_upwards [hP] with t ht
    change ζ t * T.pivotCLM (P t) p = _
    exact congrArg (ζ t * ·)
      (pivot_eq_raw_spatial_pairing hd hs hs₁ hD (P t) (fun x => u (t, x)) ht p)
  have hForm : (∫ t, b t p ∂μ) = ∫ t in I,
    η t * energyForm K t (fun x => u (t, x)) (Hs.toL2 s (p : Hs d s)) := by
    apply integral_congr_ae
    filter_upwards [hB] with t ht
    change η t * B t p = _
    rw [ht p]
  exact congrArg₂ (fun x y : ℝ => -x + y)
    ((ContinuousLinearMap.integral_apply hq p).trans hTime)
    ((ContinuousLinearMap.integral_apply hb p).trans hForm)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
