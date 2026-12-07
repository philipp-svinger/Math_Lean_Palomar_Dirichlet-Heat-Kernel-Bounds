/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests

/-! Variational order against every nonnegative public admissible test.
The buffered physical class and actual integrability requirements are explicit.
No continuous trace or equivalence with tensor-only inequalities is asserted. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- A weak subsolution in the buffered public energy class. All nonnegative
admissible tests have actual time/source/pair integrability and the displayed
variational inequality. This imposes no global energy on the original function. -/
def IsWeakSubsolution (s : ℝ) (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) : Prop :=
  IsOpen I ∧ IsOpen D ∧ Bornology.IsBounded D ∧
  AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) ∧
  AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) ∧
  mixedLpNorm ∞ 2 I D u < (∞ : ℝ≥0∞) ∧ mixedLpNorm 2 2 I D u < (∞ : ℝ≥0∞) ∧
  (∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
    (∫⁻ t in I, fractionalEnergy s D U (fun x ↦ u (t, x))) < (∞ : ℝ≥0∞)) ∧
  (∫⁻ t in I, weightedTailNorm s (fun x ↦ u (t, x))) < (∞ : ℝ≥0∞) ∧
  ∀ φ φt, IsWeakTestFunction s I D φ φt →
    (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ univ)] φ →
    Integrable (fun z ↦ u z * φt z) (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z ↦ f z * φ z) (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z : ℝ × Space d × Space d ↦
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) ∧
    -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
        (∫ t in I, energyForm K t (fun x ↦ u (t, x)) (fun x ↦ φ (t, x))) ≤
      ∫ t in I, ∫ x in D, f (t, x) * φ (t, x)

/-- A weak supersolution in the buffered public energy class. All nonnegative
admissible tests have actual time/source/pair integrability and the displayed
variational inequality. This imposes no global energy on the original function. -/
def IsWeakSupersolution (s : ℝ) (K : Kernel d) (I : Set ℝ) (D : Set (Space d))
    (u f : SpaceTime d → ℝ) : Prop :=
  IsOpen I ∧ IsOpen D ∧ Bornology.IsBounded D ∧
  AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) ∧
  AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) ∧
  mixedLpNorm ∞ 2 I D u < (∞ : ℝ≥0∞) ∧ mixedLpNorm 2 2 I D u < (∞ : ℝ≥0∞) ∧
  (∃ U : Set (Space d), IsOpen U ∧ closure D ⊆ U ∧
    (∫⁻ t in I, fractionalEnergy s D U (fun x ↦ u (t, x))) < (∞ : ℝ≥0∞)) ∧
  (∫⁻ t in I, weightedTailNorm s (fun x ↦ u (t, x))) < (∞ : ℝ≥0∞) ∧
  ∀ φ φt, IsWeakTestFunction s I D φ φt →
    (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ univ)] φ →
    Integrable (fun z ↦ u z * φt z) (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z ↦ f z * φ z) (volume.restrict (I ×ˢ D)) ∧
    Integrable (fun z : ℝ × Space d × Space d ↦
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) ∧
    -(∫ t in I, ∫ x in D, u (t, x) * φt (t, x)) +
        (∫ t in I, energyForm K t (fun x ↦ u (t, x)) (fun x ↦ φ (t, x))) ≥
      ∫ t in I, ∫ x in D, f (t, x) * φ (t, x)

/-- A public equation solution satisfies every nonnegative-test subsolution inequality. -/
theorem weakSolution_isWeakSubsolution {s : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) : IsWeakSubsolution s K I D u f := by
  rcases hu with ⟨hI, hD, hbD, hum, hfm, hLinfty, h22, hlocal, htail, hweak⟩
  refine ⟨hI, hD, hbD, hum, hfm, hLinfty, h22, hlocal, htail, ?_⟩
  intro φ φt hφ _
  have he := hweak φ φt hφ
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.le⟩

/-- A public equation solution satisfies every nonnegative-test supersolution inequality. -/
theorem weakSolution_isWeakSupersolution {s : ℝ} {K : Kernel d}
    {I : Set ℝ} {D : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K I D u f) : IsWeakSupersolution s K I D u f := by
  rcases hu with ⟨hI, hD, hbD, hum, hfm, hLinfty, h22, hlocal, htail, hweak⟩
  refine ⟨hI, hD, hbD, hum, hfm, hLinfty, h22, hlocal, htail, ?_⟩
  intro φ φt hφ _
  have he := hweak φ φt hφ
  exact ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.ge⟩

/-- Nonnegative time and actual spatial representatives give a nonnegative
public tensor test on the full space-time measure. -/
theorem energyTensor_nonneg_ae {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (I : Set ℝ) (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume] Hs.toL2 s (v : Hs d s))
    (η : ℝ → ℝ) (hη : ∀ t, 0 ≤ η t) :
    (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ univ)]
      (fun z => η z.1 * energyTestRep v z.2) := by
  have hw : (0 : Space d → ℝ) ≤ᵐ[volume] energyTestRep v := by
    filter_upwards [hv, (energyTestRep_spec hD v).1] with x hx heq
    exact heq.symm ▸ hx
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict I) (ν := (volume : Measure (Space d)))).tendsto_ae.eventually hw
  filter_upwards [hp] with z hz
  exact mul_nonneg (hη z.1) hz

/-- The full admissible-test inequality implies the actual nonnegative tensor inequality. -/
theorem weakSubsolution_tensor_inequality {d : ℕ} {s : ℝ} {D : Set (Space d)}
    {I : Set ℝ} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSubsolution s K I D u f) (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume] Hs.toL2 s (v : Hs d s))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hI : tsupport η ⊆ I) (hηnonneg : ∀ t, 0 ≤ η t) :
    -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x) +
      (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) ≤
      ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  have ht := energyTensor_isWeakTestFunction hu.2.1.measurableSet hu.2.2.1 I v η hη hc hI
  have hnonneg := energyTensor_nonneg_ae hu.2.1.measurableSet I v hv η hηnonneg
  have he := (hu.2.2.2.2.2.2.2.2.2 _ _ ht hnonneg).2.2.2
  convert he using 1
  · congr 1
    · congr 1
      apply setIntegral_congr_fun hu.1.measurableSet
      intro t _
      dsimp only
      rw [← integral_const_mul]
      congr 1
      ext x
      ring
    · apply setIntegral_congr_fun hu.1.measurableSet
      intro t _
      unfold energyForm
      simp_rw [← mul_sub, ← mul_assoc, mul_comm (u (t, _) - u (t, _)) (η t),
        mul_assoc, integral_const_mul]
      ring
  · apply setIntegral_congr_fun hu.1.measurableSet
    intro t _
    dsimp only
    rw [← integral_const_mul]
    congr 1
    ext x
    ring

/-- The full admissible-test inequality implies the actual nonnegative tensor inequality. -/
theorem weakSupersolution_tensor_inequality {d : ℕ} {s : ℝ} {D : Set (Space d)}
    {I : Set ℝ} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSupersolution s K I D u f) (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume] Hs.toL2 s (v : Hs d s))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hI : tsupport η ⊆ I) (hηnonneg : ∀ t, 0 ≤ η t) :
    -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x) +
      (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) ≥
      ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  have ht := energyTensor_isWeakTestFunction hu.2.1.measurableSet hu.2.2.1 I v η hη hc hI
  have hnonneg := energyTensor_nonneg_ae hu.2.1.measurableSet I v hv η hηnonneg
  have he := (hu.2.2.2.2.2.2.2.2.2 _ _ ht hnonneg).2.2.2
  convert he using 1
  · congr 1
    · congr 1
      apply setIntegral_congr_fun hu.1.measurableSet
      intro t _
      dsimp only
      rw [← integral_const_mul]
      congr 1
      ext x
      ring
    · apply setIntegral_congr_fun hu.1.measurableSet
      intro t _
      unfold energyForm
      simp_rw [← mul_sub, ← mul_assoc, mul_comm (u (t, _) - u (t, _)) (η t),
        mul_assoc, integral_const_mul]
      ring
  · apply setIntegral_congr_fun hu.1.measurableSet
    intro t _
    dsimp only
    rw [← integral_const_mul]
    congr 1
    ext x
    ring

/-- A nonnegative interior representative of a zero-exterior energy vector
has a nonnegative full-space representative. -/
theorem hsZero_nonneg_of_domain {s : ℝ} {D : Set (Space d)} (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume.restrict D] HsZero.toL2Domain s D v) :
    (0 : Space d → ℝ) ≤ᵐ[volume] Hs.toL2 s (v : Hs d s) := by
  apply ae_of_ae_restrict_of_ae_restrict_compl D
  · have hr : (HsZero.toL2Domain s D v : Space d → ℝ) =ᵐ[volume.restrict D]
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
      LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
    filter_upwards [hv, hr] with x hx hrx
    exact hrx ▸ hx
  · filter_upwards [HsZero.exterior_ae_zero s D v] with x hx
    exact hx.ge

/-- The genuine interior trace pairs with a test through the actual physical
representative. Only equality at this time is used. -/
theorem energyTest_pivot_eq_integral_of_ae (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {D : Set (Space d)} (hD : IsOpen D)
    (h : Lp ℝ 2 (volume.restrict D)) (u : Space d → ℝ)
    (hu : (h : Space d → ℝ) =ᵐ[volume.restrict D] u) (v : HsZero d s D) :
    (energyTriple hd s hs0 hs1 D hD).pivot h v = ∫ x in D, u x * energyTestRep v x := by
  rw [HilbertTriple.pivot_apply, energyTriple_inclusion_apply, L2.inner_def]
  have hr : (HsZero.toL2Domain s D v : Space d → ℝ) =ᵐ[volume.restrict D]
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have he : energyTestRep v =ᵐ[volume.restrict D]
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    ((energyTestRep_spec hD.measurableSet v).1).filter_mono
      (ae_mono Measure.restrict_le_self)
  apply integral_congr_ae
  filter_upwards [hu, hr, he] with x hux hrx hex
  simp only [RCLike.inner_apply, conj_trivial, hux, hrx, hex, mul_comm]

/-- The all-admissible-test subsolution inequality acts on the original
interior trace and the same nonnegative cone used by physical time testing. -/
theorem weakSubsolution_tensor_pivot_inequality (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {D : Set (Space d)}
    {I : Set ℝ} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSubsolution s K I D u f)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume.restrict D] HsZero.toL2Domain s D v)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hI : tsupport η ⊆ I) (hηnonneg : ∀ t, 0 ≤ η t) :
    -(∫ t in I, deriv η t * (energyTriple hd s hs0 hs1 D hu.2.1).pivot (h t) v) +
      (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) ≤
      ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  have heq : (∫ t in I, deriv η t *
      (energyTriple hd s hs0 hs1 D hu.2.1).pivot (h t) v) =
      ∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [htrace] with t ht
    exact congrArg (fun x : ℝ => deriv η t * x)
      (energyTest_pivot_eq_integral_of_ae hd hs0 hs1 hu.2.1 (h t)
        (fun x => u (t, x)) ht v)
  rw [heq]
  exact weakSubsolution_tensor_inequality hu v (hsZero_nonneg_of_domain v hv)
    η hη hc hI hηnonneg

/-- The all-admissible-test supersolution inequality acts on the original
interior trace and the same nonnegative cone used by physical time testing. -/
theorem weakSupersolution_tensor_pivot_inequality (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) {D : Set (Space d)}
    {I : Set ℝ} {K : Kernel d} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSupersolution s K I D u f)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (v : HsZero d s D)
    (hv : (0 : Space d → ℝ) ≤ᵐ[volume.restrict D] HsZero.toL2Domain s D v)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hc : HasCompactSupport η)
    (hI : tsupport η ⊆ I) (hηnonneg : ∀ t, 0 ≤ η t) :
    -(∫ t in I, deriv η t * (energyTriple hd s hs0 hs1 D hu.2.1).pivot (h t) v) +
      (∫ t in I, η t * energyForm K t (fun x => u (t, x)) (energyTestRep v)) ≥
      ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep v x := by
  have heq : (∫ t in I, deriv η t *
      (energyTriple hd s hs0 hs1 D hu.2.1).pivot (h t) v) =
      ∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep v x := by
    apply integral_congr_ae
    filter_upwards [htrace] with t ht
    exact congrArg (fun x : ℝ => deriv η t * x)
      (energyTest_pivot_eq_integral_of_ae hd hs0 hs1 hu.2.1 (h t)
        (fun x => u (t, x)) ht v)
  rw [heq]
  exact weakSupersolution_tensor_inequality hu v (hsZero_nonneg_of_domain v hv)
    η hη hc hI hηnonneg

end MathLeanDirichletHeatKernelBounds.Internal.Variational
