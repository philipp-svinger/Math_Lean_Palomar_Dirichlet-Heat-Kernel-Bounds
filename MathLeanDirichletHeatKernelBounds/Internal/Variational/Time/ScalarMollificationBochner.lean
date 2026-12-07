/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ScalarMollificationL2Sections
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! The literal scalar time average is the spatial representative of the
Bochner time average at every evaluation time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace

variable {X : Type*} [MeasurableSpace X]

/-- At every time, the Bochner mollification of an actual product-L² path
agrees almost everywhere in space with the literal scalar product average.
The input path is fixed only almost everywhere in time, as required for an
`Lp` representative. -/
theorem timeMollify_l2_eq_scalarTimeMollifyProduct
    (ν : Measure X) [SFinite ν] (n : ℕ) (v : ℝ × X → ℝ)
    (hv : MemLp v 2 ((volume : Measure ℝ).prod ν))
    (U : Lp (Lp ℝ 2 ν) 2 (volume : Measure ℝ))
    (hU : ∀ᵐ τ ∂(volume : Measure ℝ),
      (U τ : X → ℝ) =ᵐ[ν] (fun x => v (τ, x))) (t : ℝ) :
    ((timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
      (U : ℝ → Lp ℝ 2 ν) t : Lp ℝ 2 ν) : X → ℝ) =ᵐ[ν]
        (fun x => scalarTimeMollifyProduct n v (t, x)) := by
  let hm := hv.aestronglyMeasurable
  let v₀ := hm.mk v
  have hv₀ : MemLp v₀ 2 ((volume : Measure ℝ).prod ν) :=
    hv.ae_eq hm.ae_eq_mk
  have hsectionEq : ∀ᵐ τ ∂(volume : Measure ℝ),
      (fun x => v (τ, x)) =ᵐ[ν] (fun x => v₀ (τ, x)) :=
    Measure.ae_ae_of_ae_prod hm.ae_eq_mk
  have hU₀ : ∀ᵐ τ ∂(volume : Measure ℝ),
      (U τ : X → ℝ) =ᵐ[ν] (fun x => v₀ (τ, x)) := by
    filter_upwards [hU, hsectionEq] with τ hτ hτ₀
    exact hτ.trans hτ₀
  let ε := timeMollifyRadius n
  have hε : 0 < ε := timeMollifyRadius_pos n
  let κ : ℝ → ℝ := timeMollifier ε hε
  let hW : MemLp (fun x => scalarTimeMollifyProduct n v₀ (t, x)) 2 ν :=
    scalarTimeMollifyProduct_memLp_section ν n v₀ hv₀ t
  let W : Lp ℝ 2 ν := hW.toLp (fun x => scalarTimeMollifyProduct n v₀ (t, x))
  let B : Lp ℝ 2 ν := timeMollify ε hε (U : ℝ → Lp ℝ 2 ν) t
  have hWae : (W : X → ℝ) =ᵐ[ν]
      (fun x => scalarTimeMollifyProduct n v₀ (t, x)) := hW.coeFn_toLp
  have hκ : MemLp κ 2 (volume : Measure ℝ) := timeMollifier_memLp ε hε
  have hψfactor (ψ : Lp ℝ 2 ν) :
      MemLp (fun z : ℝ × X => κ z.1 * ψ z.2) 2
        ((volume : Measure ℝ).prod ν) := by
    have hψ : MemLp (ψ : X → ℝ) 2 ν := Lp.memLp ψ
    have hκsq : Integrable (fun r : ℝ => κ r ^ 2) (volume : Measure ℝ) :=
      hκ.integrable_sq
    have hψsq : Integrable (fun x : X => ψ x ^ 2) ν := hψ.integrable_sq
    have hsq : Integrable
        (fun z : ℝ × X => κ z.1 ^ 2 * ψ z.2 ^ 2)
        ((volume : Measure ℝ).prod ν) := hκsq.mul_prod hψsq
    have hmeas : AEStronglyMeasurable
        (fun z : ℝ × X => κ z.1 * ψ z.2)
        ((volume : Measure ℝ).prod ν) := by
      exact hκ.aestronglyMeasurable.comp_fst.mul
        (hψ.aestronglyMeasurable.comp_snd)
    have hnorm : Integrable
        (fun z : ℝ × X => ‖κ z.1 * ψ z.2‖ ^ 2)
        ((volume : Measure ℝ).prod ν) := by
      apply hsq.congr
      filter_upwards with z
      simp only [Real.norm_eq_abs, sq_abs, mul_pow]
    exact (memLp_two_iff_integrable_sq_norm hmeas).2 hnorm
  have hmp : MeasurePreserving
      (fun z : ℝ × X => (t - z.1, z.2))
      ((volume : Measure ℝ).prod ν) ((volume : Measure ℝ).prod ν) :=
    (volume.measurePreserving_sub_left t).prod (MeasurePreserving.id ν)
  have hshift : MemLp (fun z : ℝ × X => v₀ (t - z.1, z.2)) 2
      ((volume : Measure ℝ).prod ν) := by
    simpa only [Function.comp_def] using hv₀.comp_measurePreserving hmp
  have hFmem (ψ : Lp ℝ 2 ν) :
      MemLp (fun z : ℝ × X => v₀ (t - z.1, z.2) * (κ z.1 * ψ z.2)) 1
        ((volume : Measure ℝ).prod ν) := by
    exact hshift.mul (hψfactor ψ)
  have hF (ψ : Lp ℝ 2 ν) :
      Integrable (fun z : ℝ × X => v₀ (t - z.1, z.2) * (κ z.1 * ψ z.2))
        ((volume : Measure ℝ).prod ν) :=
    memLp_one_iff_integrable.mp (hFmem ψ)
  have hUshift : ∀ᵐ r ∂(volume : Measure ℝ),
      (U (t - r) : X → ℝ) =ᵐ[ν] (fun x => v₀ (t - r, x)) := by
    exact (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hU₀
  have hpair (ψ : Lp ℝ 2 ν) :
      (innerSL ℝ ψ) W = (innerSL ℝ ψ) B := by
    let F : ℝ × X → ℝ := fun z => v₀ (t - z.1, z.2) * (κ z.1 * ψ z.2)
    have hFint : Integrable F ((volume : Measure ℝ).prod ν) := by
      exact hF ψ
    have hWpair : (innerSL ℝ ψ) W =
        ∫ x, scalarTimeMollifyProduct n v₀ (t, x) * ψ x ∂ν := by
      rw [innerSL_apply_apply, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hWae] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    have hInnerAE : ∀ᵐ r ∂(volume : Measure ℝ),
        (innerSL ℝ ψ) (U (t - r)) =
          ∫ x, v₀ (t - r, x) * ψ x ∂ν := by
      filter_upwards [hUshift] with r hr
      rw [innerSL_apply_apply, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hr] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
    have hscalarPair :
        (∫ x, scalarTimeMollifyProduct n v₀ (t, x) * ψ x ∂ν) =
          ∫ z, F z ∂((volume : Measure ℝ).prod ν) := by
      calc
        (∫ x, scalarTimeMollifyProduct n v₀ (t, x) * ψ x ∂ν) =
            ∫ x, ∫ r, F (r, x) ∂(volume : Measure ℝ) ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with x
          have havg : scalarTimeMollifyProduct n v₀ (t, x) =
              ∫ r, κ r * v₀ (t - r, x) ∂(volume : Measure ℝ) := by
            simp only [scalarTimeMollifyProduct, timeMollify, κ, ε, convolution_def,
              ContinuousLinearMap.lsmul_apply, smul_eq_mul]
          rw [havg]
          calc
            (∫ r, κ r * v₀ (t - r, x) ∂(volume : Measure ℝ)) * ψ x =
                ∫ r, (κ r * v₀ (t - r, x)) * ψ x ∂(volume : Measure ℝ) :=
              (integral_mul_const (ψ x) _).symm
            _ = ∫ r, F (r, x) ∂(volume : Measure ℝ) := by
              apply integral_congr_ae
              filter_upwards [] with r
              dsimp [F]
              ring
        _ = ∫ z, F z ∂((volume : Measure ℝ).prod ν) :=
          (integral_prod_symm F hFint).symm
    have hBochnerPair : (innerSL ℝ ψ) B =
        ∫ z, F z ∂((volume : Measure ℝ).prod ν) := by
      calc
        (innerSL ℝ ψ) B =
            timeMollify ε hε (fun r => (innerSL ℝ ψ) (U r)) t :=
          (timeMollify_map_L2 ε hε (innerSL ℝ ψ) U t).symm
        _ = ∫ r, κ r * (innerSL ℝ ψ) (U (t - r)) ∂(volume : Measure ℝ) := by
          simp only [timeMollify, κ, convolution_def,
            ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        _ = ∫ r, ∫ x, F (r, x) ∂ν ∂(volume : Measure ℝ) := by
          apply integral_congr_ae
          filter_upwards [hInnerAE] with r hr
          rw [hr]
          calc
            κ r * (∫ x, v₀ (t - r, x) * ψ x ∂ν) =
                ∫ x, κ r * (v₀ (t - r, x) * ψ x) ∂ν :=
              (integral_const_mul (κ r) _).symm
            _ = ∫ x, F (r, x) ∂ν := by
              apply integral_congr_ae
              filter_upwards [] with x
              dsimp [F]
              ring
        _ = ∫ z, F z ∂((volume : Measure ℝ).prod ν) :=
          (integral_prod F hFint).symm
    calc
      (innerSL ℝ ψ) W = ∫ x, scalarTimeMollifyProduct n v₀ (t, x) * ψ x ∂ν :=
        hWpair
      _ = ∫ z, F z ∂((volume : Measure ℝ).prod ν) := hscalarPair
      _ = (innerSL ℝ ψ) B := hBochnerPair.symm
  have hWB : W = B := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      ⟪W - B, W - B⟫_ℝ = ⟪W - B, W⟫_ℝ - ⟪W - B, B⟫_ℝ := by
        rw [inner_sub_right]
      _ = 0 := by
        have h := hpair (W - B)
        simpa only [innerSL_apply_apply] using sub_eq_zero.mpr h
  have hBW : (B : X → ℝ) = (W : X → ℝ) :=
    congrArg (fun q : Lp ℝ 2 ν => (q : X → ℝ)) hWB.symm
  have hBWae : (B : X → ℝ) =ᵐ[ν] (W : X → ℝ) :=
    Filter.Eventually.of_forall fun x => congrFun hBW x
  have hBae : (B : X → ℝ) =ᵐ[ν]
      (fun x => scalarTimeMollifyProduct n v₀ (t, x)) := hBWae.trans hWae
  exact hBae.trans
    (scalarTimeMollifyProduct_congr_ae_at_time ν hm.ae_eq_mk n t).symm

/-- Construct an actual L² path with both its original spatial sections and
its literal scalar mollification representatives at every time. -/
theorem exists_l2SlicePath_with_timeMollify
    (ν : Measure X) [SFinite ν] [SecondCountableTopology (Lp ℝ 2 ν)]
    (v : ℝ × X → ℝ) (hv : MemLp v 2 ((volume : Measure ℝ).prod ν)) :
    ∃ U : Lp (Lp ℝ 2 ν) 2 (volume : Measure ℝ),
      (∀ᵐ τ ∂(volume : Measure ℝ),
        (U τ : X → ℝ) =ᵐ[ν] (fun x => v (τ, x))) ∧
      ∀ n t,
        ((timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (U : ℝ → Lp ℝ 2 ν) t : Lp ℝ 2 ν) : X → ℝ) =ᵐ[ν]
            (fun x => scalarTimeMollifyProduct n v (t, x)) := by
  obtain ⟨U, hU⟩ := exists_l2SlicePath_of_memLp volume ν v hv
  exact ⟨U, hU, fun n t => timeMollify_l2_eq_scalarTimeMollifyProduct ν n v hv U hU t⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
