/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! Transfer actual public-test pair integrability to an elliptic comparison kernel. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem comparisonKernel_norm_mul {a b c C : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : b ≤ C * c) :
    ‖a * b‖ ≤ C * ‖a * c‖ := by
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb, abs_of_nonneg hc]
  calc
    |a| * b ≤ |a| * (C * c) := mul_le_mul_of_nonneg_left h (abs_nonneg a)
    _ = C * (|a| * c) := by ring

/-- Off the diagonal, the upper bound for a comparison kernel is controlled
by the positive lower bound for the original kernel. No regularity of either
kernel or of a function being tested is used. -/
theorem kernel_toReal_le_mul_of_elliptic
    {d : ℕ} {s lambda Lambda lambda' Lambda' : ℝ} {K K' : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK' : IsEllipticKernel s lambda' Lambda' K')
    (hlambda' : 0 < lambda') (hLambda' : lambda' ≤ Lambda')
    (t : ℝ) (x y : Space d) (hxy : x ≠ y) :
    (K' t x y).toReal ≤ (Lambda' / lambda) * (K t x y).toReal := by
  have hden : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
  have hcoeff : 0 ≤ Lambda' / lambda :=
    div_nonneg (hlambda'.le.trans hLambda') hlambda.le
  calc
    (K' t x y).toReal ≤ Lambda' / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
      (kernel_toReal_bounds hK' hlambda' hLambda' t hxy).2
    _ = (Lambda' / lambda) * (lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
      field_simp [hlambda.ne', hden.ne']
    _ ≤ (Lambda' / lambda) * (K t x y).toReal :=
      mul_le_mul_of_nonneg_left
        (kernel_toReal_bounds hK hlambda hLambda t hxy).1 hcoeff

/-- Original public weak data gives absolute spacetime pair integrability for
any elliptic comparison kernel and every public test on a smaller open domain.
In particular, no full-space energy assumption on the original solution is
needed for this change of kernel. -/
theorem publicWeak_comparisonKernel_test_integrable
    {d : ℕ} {s lambda Lambda lambda' Lambda' : ℝ} {K K' : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK' : IsEllipticKernel s lambda' Lambda' K')
    (hlambda' : 0 < lambda') (hLambda' : lambda' ≤ Lambda')
    (I : Set ℝ) (D E : Set (Space d)) (hE : IsOpen E) (hED : E ⊆ D)
    (u f : SpaceTime d → ℝ) (hu : IsWeakSolution s K I D u f)
    (φ φt : SpaceTime d → ℝ) (hφ : IsWeakTestFunction s I E φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K' z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) := by
  have huE := IsWeakSolution.restrict_space s K I D E u f hu hE hED
  rcases huE with ⟨_, _, _, hum, _, _, _, _, _, hweak⟩
  have hpair := (hweak φ φt hφ).2.2.1
  let C : ℝ := Lambda' / lambda
  have hproj :
      QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
        (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) ∧
      QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
        (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
    have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ univ) = (volume.restrict I).prod
          (volume : Measure (Space d × Space d)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    rw [htriple, spacetime_restrict_eq_prod, Measure.restrict_univ,
      space_pair_volume_eq_prod]
    exact ⟨QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
        quasiMeasurePreserving_fst,
      QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
        quasiMeasurePreserving_snd⟩
  have hφm := hφ.1.1.aestronglyMeasurable
  have hm : AEStronglyMeasurable
      (fun z : ℝ × Space d × Space d =>
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K' z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) :=
    (((hum.comp_quasiMeasurePreserving hproj.1).sub
      (hum.comp_quasiMeasurePreserving hproj.2)).mul
      ((hφm.comp_quasiMeasurePreserving hproj.1).sub
        (hφm.comp_quasiMeasurePreserving hproj.2))).mul
          hK'.1.ennreal_toReal.aestronglyMeasurable
  apply (hpair.norm.const_mul C).mono' hm
  exact Filter.Eventually.of_forall fun z => by
    by_cases hxy : z.2.1 = z.2.2
    · simp only [hxy, sub_self, zero_mul, norm_zero, mul_zero]
      exact le_rfl
    have hk := kernel_toReal_le_mul_of_elliptic hK hlambda hLambda
      hK' hlambda' hLambda' z.1 z.2.1 z.2.2 hxy
    let A : ℝ := (u (z.1, z.2.1) - u (z.1, z.2.2)) *
      (φ (z.1, z.2.1) - φ (z.1, z.2.2))
    change ‖A * (K' z.1 z.2.1 z.2.2).toReal‖ ≤
      C * ‖A * (K z.1 z.2.1 z.2.2).toReal‖
    exact comparisonKernel_norm_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg hk

/-- The actual time-integrated comparison form is integrable and is one half
of the absolutely integrable spacetime pairing. This is a consequence of
original public data, rather than a supplied residual or form-integrability
premise. -/
theorem publicWeak_comparisonKernel_test_form_integrable
    {d : ℕ} {s lambda Lambda lambda' Lambda' : ℝ} {K K' : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK' : IsEllipticKernel s lambda' Lambda' K')
    (hlambda' : 0 < lambda') (hLambda' : lambda' ≤ Lambda')
    (I : Set ℝ) (D E : Set (Space d)) (hE : IsOpen E) (hED : E ⊆ D)
    (u f : SpaceTime d → ℝ) (hu : IsWeakSolution s K I D u f)
    (φ φt : SpaceTime d → ℝ) (hφ : IsWeakTestFunction s I E φ φt) :
    Integrable (fun t => energyForm K' t (fun x => u (t, x))
      (fun x => φ (t, x))) (volume.restrict I) ∧
    (∫ t in I, energyForm K' t (fun x => u (t, x)) (fun x => φ (t, x))) =
      (1 / 2 : ℝ) * ∫ z : ℝ × Space d × Space d,
        (u (z.1, z.2.1) - u (z.1, z.2.2)) *
          (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K' z.1 z.2.1 z.2.2).toReal
          ∂volume.restrict (I ×ˢ univ) :=
  energyForm_integrable_of_fullPair
    (publicWeak_comparisonKernel_test_integrable hK hlambda hLambda hK'
      hlambda' hLambda' I D E hE hED u f hu φ φt hφ)

/-- Given an actual raw-dual characterization on one common time event, its
pairing with a represented energy path equals the physical form on that path.
This is a conditional dual/path identity; it does not construct a dual or
assume that a scalar function represents the residual. -/
theorem kernelDual_pairing_eq_energyForm_ae
    {d : ℕ} {s : ℝ} (I : Set ℝ) (E : Set (Space d)) (hE : MeasurableSet E)
    (K : Kernel d) (u : SpaceTime d → ℝ)
    (G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I))
    (hG : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
      G t v = energyForm K t (fun x => u (t, x)) (energyTestRep v))
    (U : ParabolicEnergy d s E I) (φ : SpaceTime d → ℝ)
    (hU : ParabolicEnergy.Represents U φ) :
    (fun t => G t (U.val.1 t)) =ᵐ[volume.restrict I]
      (fun t => energyForm K t (fun x => u (t, x)) (fun x => φ (t, x))) := by
  filter_upwards [hG, hU.2] with t hGt hUt
  have hpath :
      (Hs.toL2 s ((U.val.1 t) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => φ (t, x)) := hUt
  have htest := (energyTestRep_spec hE (U.val.1 t)).1.trans hpath
  exact (hGt (U.val.1 t)).trans
    (energyForm_congr_ae K t Filter.EventuallyEq.rfl htest)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
