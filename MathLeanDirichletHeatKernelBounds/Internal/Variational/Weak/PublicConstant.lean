/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicSolutions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConstantPhysicalData

/-!
# Literal constant weak solutions

This module constructs the public weak-solution predicate for bounded spatial
constants, including its requirements for every admissible public test.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal

private theorem zeroDual_integral {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (μ : Measure ℝ) (g : ℝ → V →L[ℝ] ℝ)
    (hg : g =ᵐ[μ] (fun _ => 0)) (w : ℝ → V) (q : ℝ → ℝ) :
    (∫ t, q t * g t (w t) ∂μ) = 0 := by
  calc
    _ = ∫ _t, (0 : ℝ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg] with t ht
      have he : g t (w t) = 0 :=
        (congrArg (fun A : V →L[ℝ] ℝ => A (w t)) ht).trans
          (by rfl)
      exact (congrArg (fun x : ℝ => q t * x) he).trans (mul_zero _)
    _ = 0 := integral_zero _ _

private theorem balance_without_zero_form {p e : ℝ}
    (h : p + e = 0) (he : e = 0) : p = 0 := by
  exact (add_zero p).symm.trans ((congrArg (fun x : ℝ => p + x) he).symm.trans h)

private theorem balance_change_zero_form {p e₀ e r : ℝ}
    (h : p + e₀ = r) (h₀ : e₀ = 0) (he : e = 0) : p + e = r := by
  exact (congrArg (fun x : ℝ => p + x) (he.trans h₀.symm)).trans h

/-- The public test equation for a literal constant is independent of the
kernel, since every spatial form and interaction term vanishes. -/
private theorem isWeakSolution_const_kernel_independent
    {d : ℕ} {s a b : ℝ} (D : Set (Space d)) (c : ℝ)
    (K₀ K : Kernel d)
    (hzero : IsWeakSolution s K₀ (Ioo a b) D
      (fun _ : SpaceTime d => c) (fun _ => 0)) :
    IsWeakSolution s K (Ioo a b) D
      (fun _ : SpaceTime d => c) (fun _ => 0) := by
  let u : SpaceTime d → ℝ := fun _ => c
  rcases hzero with
    ⟨hI, hDopen, hDbounded, humPublic, hfPublic, hInfBound, hL2Bound, hLocal,
      hTailPublic, hTests⟩
  refine ⟨hI, hDopen, hDbounded, humPublic, hfPublic, hInfBound, hL2Bound,
    hLocal, hTailPublic, ?_⟩
  intro φ φt hφ
  rcases hTests φ φt hφ with ⟨huφ, hfφ, _, heq₀⟩
  refine ⟨huφ, hfφ, ?_, ?_⟩
  · have hIntegrand :
        (fun z : ℝ × Space d × Space d =>
          (u (z.1, z.2.1) - u (z.1, z.2.2)) *
            (φ (z.1, z.2.1) - φ (z.1, z.2.2)) *
              (K z.1 z.2.1 z.2.2).toReal) = fun _ => (0 : ℝ) := by
      funext z
      simp [u]
    rw [hIntegrand]
    exact integrable_zero _ _ _
  · have hForm₀ :
        (∫ t in Ioo a b, energyForm K₀ t (fun _ : Space d => c)
          (fun x => φ (t, x))) = 0 := by
      simp only [energyForm_const_left_eq_zero, integral_zero]
    have hFormK :
        (∫ t in Ioo a b, energyForm K t (fun _ : Space d => c)
          (fun x => φ (t, x))) = 0 := by
      simp only [energyForm_const_left_eq_zero, integral_zero]
    exact balance_change_zero_form heq₀ hForm₀ hFormK

/-- Every spatial constant is a literal public weak solution with zero source.
No assumptions on the kernel are needed: the constant has zero differences. -/
theorem boundedConstant_isWeakSolution {d : ℕ} (hd : 0 < d)
    {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (c : ℝ) (K : Kernel d) :
    IsWeakSolution s K (Ioo a b) D (fun _ : SpaceTime d => c)
      (fun _ : SpaceTime d => 0) := by
  let u : SpaceTime d → ℝ := fun _ => c
  let f : SpaceTime d → ℝ := fun _ => 0
  let I : Set ℝ := Ioo a b
  let hconst : Lp ℝ 2 (volume.restrict D) :=
    boundedDomainConstantL2 D hbD c
  let K₀ : Kernel d := fun _ _ _ => 0
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hdata := boundedConstant_physicalData hd s a b hs0 D hbD c
  have humData := hdata.1
  have hL2 := hdata.2.1
  have hEnergyFinite := hdata.2.2.2.1
  have hTailFinite := hdata.2.2.2.2
  have hMixedTwo : mixedLpNorm 2 2 I D u < (∞ : ℝ≥0∞) := by
    rw [mixedLpNorm_two_two_eq_prod I D u (by fun_prop)]
    exact hL2.eLpNorm_lt_top
  let m : ℝ≥0∞ := eLpNorm (fun _ : Space d => c) 2 (volume.restrict D)
  have hm : m < (∞ : ℝ≥0∞) := by
    dsimp [m]
    exact (memLp_const c).eLpNorm_lt_top
  have hMixedInf :
      mixedLpNorm (∞ : ℝ≥0∞) 2 I D u < (∞ : ℝ≥0∞) := by
    change eLpNorm (fun _ : ℝ => m) (∞ : ℝ≥0∞)
      (volume.restrict I) < (∞ : ℝ≥0∞)
    have hmNorm : ‖m‖ₑ ≠ (∞ : ℝ≥0∞) := by
      simpa [eNorm_eq_self] using hm.ne
    exact (memLp_top_const_eNorm hmNorm).eLpNorm_lt_top
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let hUmem : MemLp (fun _ : ℝ => hconst) 2 (volume.restrict I) :=
    memLp_const hconst
  let U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I) :=
    hUmem.toLp (fun _ => hconst)
  have hUpath : U =ᵐ[volume.restrict I] (fun _ : ℝ => hconst) :=
    hUmem.coeFn_toLp
  have hUrepr : ∀ᵐ t ∂volume.restrict I,
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun _ => c) := by
    filter_upwards [hUpath] with t ht
    exact (congrArg (fun z : Lp ℝ 2 (volume.restrict D) =>
      (z : Space d → ℝ)) ht).eventuallyEq.trans
        (boundedDomainConstantL2_ae D hbD c)
  have hUclass : ∀ᵐ t ∂volume.restrict I, U t = hconst := hUpath
  let B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := 0
  let F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := 0
  let k : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  let F : ParabolicEnergy d s D I →L[ℝ] ℝ := 0
  have hk : Integrable k (volume.restrict I) := by simp [k]
  have hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K₀ z.1 z.2.1 z.2.2) := by
    change Measurable (fun _ : ℝ × Space d × Space d => (0 : ℝ≥0∞))
    exact measurable_const
  have hK₀ : ∀ t x y, x ≠ y →
      K₀ t x y ≤ ENNReal.ofReal
        ((0 : ℝ) / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
    intro t x y hxy
    simp [K₀]
  have hU : ∀ᵐ t ∂volume.restrict I,
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)) := by
    filter_upwards [hUrepr] with t ht
    simpa [u] using ht
  have hZero :
      (fun t : ℝ => B t) =ᵐ[volume.restrict I]
        (fun _ : ℝ => (0 : HsZero d s D →L[ℝ] ℝ)) :=
    Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)
  have hF₀Zero :
      (fun t : ℝ => F₀ t) =ᵐ[volume.restrict I]
        (fun _ : ℝ => (0 : HsZero d s D →L[ℝ] ℝ)) := hZero
  have hB : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      B t v = energyForm K₀ t (fun _ : Space d => c)
        (Hs.toL2 s (v : Hs d s)) := by
    filter_upwards [hZero] with t ht
    intro v
    have he : B t v = 0 :=
      (congrArg (fun A : HsZero d s D →L[ℝ] ℝ => A v) ht).trans
        (by rfl)
    exact he.trans (energyForm_const_left_eq_zero K₀ t c
      (Hs.toL2 s (v : Hs d s))).symm
  have hF : ∀ (W : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      (∫ t in I, F₀ t (W.val.1 t)) +
        (∫ t in I, T.pivot (k t) (W.val.1 t)) + F W =
          ∫ z in I ×ˢ D, f z * φ z := by
    intro W φ _
    constructor
    · simp [f]
    · have hActionZero : (∫ t in I, F₀ t (W.val.1 t)) = 0 := by
        have hz := zeroDual_integral (volume.restrict I)
          (fun t => F₀ t) hF₀Zero (fun t => W.val.1 t) (fun _ => 1)
        simpa only [one_mul] using hz
      have hPivotZero : (∫ t in I, T.pivot (k t) (W.val.1 t)) = 0 := by
        simp only [k, HilbertTriple.pivot_apply, inner_zero_left, integral_zero]
      have hFW : F W = 0 := rfl
      have hSource : (∫ z in I ×ˢ D, f z * φ z) = 0 := by
        simp only [f, zero_mul, integral_zero]
      exact (congrArg₂ (fun x y : ℝ => x + y)
        (congrArg₂ (fun x y : ℝ => x + y) hActionZero hPivotZero) hFW).trans
          ((by simp only [add_zero] : (0 : ℝ) + 0 + 0 = 0).trans hSource.symm)
  have heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : HsZero d s D,
      -(∫ t in I, deriv η t * T.pivot (U t) v) =
        (∫ t in I, η t * (F₀ - B) t v) +
        (∫ t in I, η t * T.pivot (k t) v) +
        F (EnergyIntersection.smoothTensor (V := HsZero d s D)
          (parabolicEnergyInclusion d s D) I η hη.continuous hc v) := by
    intro η hη hc hηI v
    have hTensor := boundedConstant_tensorEquation hd s a b hs0 hs1 hab
      D hD hbD c K₀ η hη hc hηI v
    have hForm :
        (∫ t in I, η t * energyForm K₀ t
          (fun _ : Space d => c) (energyTestRep v)) = 0 := by
      simp only [energyForm_const_left_eq_zero, mul_zero, integral_zero]
    have hConstBalance :
        -(∫ t in I, deriv η t * T.pivot hconst v) = 0 :=
      balance_without_zero_form hTensor hForm
    have hPivotIntegral :
        (∫ t in I, deriv η t * T.pivot (U t) v) =
          (∫ t in I, deriv η t * T.pivot hconst v) := by
      apply integral_congr_ae
      filter_upwards [hUclass] with t ht
      exact congrArg
        (fun z : Lp ℝ 2 (volume.restrict D) => deriv η t * T.pivot z v) ht
    have hLeft : -(∫ t in I, deriv η t * T.pivot (U t) v) = 0 := by
      exact (congrArg (fun x : ℝ => -x) hPivotIntegral).trans hConstBalance
    have hFB : F₀ - B =
        (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)) := by
      simp [F₀, B]
    have hFBZero :
        (fun t : ℝ => (F₀ - B) t) =ᵐ[volume.restrict I]
          (fun _ : ℝ => (0 : HsZero d s D →L[ℝ] ℝ)) := by
      exact (congrArg (fun z : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict I) => (z : ℝ → HsZero d s D →L[ℝ] ℝ))
          hFB).eventuallyEq.trans
            (Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    have hFBIntegral :
        (∫ t in I, η t * (F₀ - B) t v) = 0 :=
      zeroDual_integral (volume.restrict I) (fun t => (F₀ - B) t)
        hFBZero (fun _ => v) η
    have hkIntegral :
        (∫ t in I, η t * T.pivot (k t) v) = 0 := by
      simp only [k, HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]
    have hFzero : F
        (EnergyIntersection.smoothTensor (V := HsZero d s D)
          (parabolicEnergyInclusion d s D) I η hη.continuous hc v) = 0 := by
      rfl
    exact hLeft.trans ((congrArg₂ (fun x y : ℝ => x + y)
      (congrArg₂ (fun x y : ℝ => x + y) hFBIntegral hkIntegral) hFzero).trans
        (by simp only [add_zero] : (0 : ℝ) + 0 + 0 = 0)).symm
  have hzero : IsWeakSolution s K₀ I D u f :=
    pivotTensor_isWeakSolution_of_represented_source hd (s := s) (Λ := (0 : ℝ))
      (a := a) (b := b) hs0 hs1 hab D hD hbD T hT K₀ (by norm_num) hKm hK₀
      U B F₀ k hk F u f humData (aestronglyMeasurable_const) hMixedInf hMixedTwo
      hEnergyFinite hTailFinite hU hB hF heq
  exact isWeakSolution_const_kernel_independent D c K₀ K hzero

end MathLeanDirichletHeatKernelBounds.Internal.Variational
