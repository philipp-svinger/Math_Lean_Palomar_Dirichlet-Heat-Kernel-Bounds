/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BufferedSmoothSpatialData
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelCutoffSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! The pointwise operator gives the weak energy form on a buffered domain. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ContDiff ENNReal

private theorem compact_smooth_energyForm_eq_operator_pairing
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (P φ : Space d → ℝ) (hP : ContDiff ℝ ∞ P) (hPcomp : HasCompactSupport P)
    (hφ : MemHs s φ) (D : Set (Space d)) (hD : MeasurableSet D)
    (hφZero : φ =ᵐ[volume.restrict Dᶜ] 0) :
    let K : Kernel d := fun _ => K₀
    IntegrableOn (fun x => φ x * symmetricKernelOperator K 0 P x) D ∧
      2 * energyForm K 0 P φ = ∫ x in D, φ x * symmetricKernelOperator K 0 P x := by
  intro K
  obtain ⟨R, hR, hSupport⟩ := hPcomp.isBounded.subset_ball_lt (0 : ℝ) (0 : Space d)
  let B := ball (0 : Space d) R
  let U := ball (0 : Space d) (R + 1)
  have hBU : closure B ⊆ U :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (lt_add_one _))
  have hSep : ∀ x ∈ B, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hy' : R + 1 ≤ ‖y‖ := le_of_not_gt fun h => hy (mem_ball_zero_iff.mpr h)
    have htri := norm_sub_norm_le y x
    rw [norm_sub_rev y x] at htri
    linarith only [hx', hy', htri]
  have hφL : MemLocalEnergy s B U φ := ⟨hφ.1.aestronglyMeasurable.aemeasurable.restrict,
    hφ.1.restrict B, (fractionalEnergy_mono s φ (subset_univ _) (subset_univ _)).trans_lt hφ.2⟩
  obtain ⟨A, _, hTail⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hφTail : weightedTailNorm s φ < ⊤ := (hTail φ hφ.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.1.eLpNorm_lt_top)
  obtain ⟨hInt, hForm⟩ := local_energy_smooth_kernel_identity hd hs hs₁ hlower hupper
    B U isBounded_ball measurableSet_ball measurableSet_ball hBU 1 zero_lt_one hSep
    K₀ hK hTrans φ P hφL hφ.1.aestronglyMeasurable.aemeasurable.restrict hφTail
    hP hPcomp ((subset_tsupport P).trans hSupport)
  simp_rw [← symmetricKernelOperator_eq_displacement K₀ hTrans P] at hInt hForm
  rw [energyForm_symm] at hForm
  have hIntD :
      (∫ x in D, φ x * symmetricKernelOperator K 0 P x) =
        ∫ x, φ x * symmetricKernelOperator K 0 P x := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [(ae_restrict_iff' hD.compl).mp hφZero] with x hx hxD
    have hz : φ x = 0 := hx hxD
    rw [hz, zero_mul]
  exact ⟨hInt.integrableOn, hForm.trans hIntD.symm⟩

/-- On a domain whose closure lies in the smooth region, testing the
actual bounded profile gives precisely half its unhalved pointwise
symmetric operator. The full interaction and test pairing are integrable. -/
theorem buffered_energyForm_eq_symmetricKernelOperator_pairing
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (D Ω : Set (Space d)) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hΩ : IsOpen Ω) (hDΩ : closure D ⊆ Ω)
    (W : Space d → ℝ) (hW : Continuous W) (hSmooth : ContDiffOn ℝ ∞ W Ω)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, |W x| ≤ M) :
    let K : Kernel d := fun _ => K₀
    MemLocalEnergy s D univ W ∧ weightedTailNorm s W < ⊤ ∧
      ∀ (φ : Space d → ℝ), MemHs s φ → φ =ᵐ[volume.restrict Dᶜ] 0 →
        IntegrableOn (fun x => φ x * symmetricKernelOperator K 0 W x) D ∧
          2 * energyForm K 0 W φ = ∫ x in D, φ x * symmetricKernelOperator K 0 W x := by
  intro K
  obtain ⟨r, U, η, hr, hU, hClU, hSep, hηSmooth, hηRange, hηOne, hP, hPcomp, hWE, hTail⟩ :=
    exists_buffered_smooth_spatial_data hd hs hs₁ D Ω hD hDb hΩ hDΩ W hW hSmooth M hM hBound
  let P (x : Space d) := η x * W x
  let f (x : Space d) := exteriorCutoffSource K U η (fun z => W z.2) 0 x
  have hDU : D ⊆ U := subset_closure.trans hClU
  have hDinside : D ⊆ Ω := subset_closure.trans hDΩ
  have hW₂ : ContDiffOn ℝ 2 W Ω := hSmooth.of_le (by simp)
  have hP₂ : ContDiffOn ℝ 2 P univ := (hP.of_le (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn
  have hPBound (x : Space d) : |P x| ≤ M := by
    rw [show P x = η x * W x from rfl, abs_mul, abs_of_nonneg (hηRange x).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hηRange x).2).trans (hBound x)
  have hPoint (x : Space d) (hx : x ∈ D) :
      symmetricKernelOperator K 0 P x = symmetricKernelOperator K 0 W x + 2 * f x := by
    have hWi := integrable_symmetricKernelIncrement_of_locally_contDiff hd hs hs₁ hlower hupper
      K hK 0 Ω hΩ W hW hW₂ M hBound x (hDinside hx)
    have hPi := integrable_symmetricKernelIncrement_of_locally_contDiff hd hs hs₁ hlower hupper
      K hK 0 univ isOpen_univ P hP.continuous hP₂ M hPBound x (mem_univ _)
    have hSource := exteriorCutoffSource_integrable hd hs hK hlower hupper D U hDb hU.measurableSet
      r hr hSep η hηSmooth.continuous.measurable hηRange (fun z => W z.2) 0
      hW.measurable.aemeasurable.restrict hTail x hx
    exact symmetricKernelOperator_cutoff_eq_add_source K₀ hK hTrans U hU.measurableSet
      η W hηOne x (hDU hx) hWi hPi hSource
  refine ⟨hWE, hTail, ?_⟩
  intro φ hφ hφZero
  have hPhs : MemHs s P := memHs_of_contDiff_compact hd hs hs₁ P hP hPcomp
  have hPE : MemLocalEnergy s D univ P := ⟨hPhs.1.aestronglyMeasurable.aemeasurable.restrict,
    hPhs.1.restrict D, (fractionalEnergy_mono s P (subset_univ _) (subset_univ _)).trans_lt hPhs.2⟩
  have hI (v : Space d → ℝ) (hv : MemLocalEnergy s D univ v) :
      Integrable (energyIntegrand K 0 v φ) :=
    localEnergy_supported_pair_integrable_upper D hD (hlower.le.trans hupper) 0
      (kernel_measurable_fixedTime hK 0) (fun x y hxy => (hK.2.2 0 x y hxy).2) v φ hv hφ hφZero
  have hWφ := hI W hWE
  have hPφ := hI P hPE
  obtain ⟨hPInt, hFormP⟩ := compact_smooth_energyForm_eq_operator_pairing hd hs hs₁ hlower hupper
    K₀ hK hTrans P φ hP hPcomp hφ D hD hφZero
  let e (z : Space d × Space d) := energyIntegrand K 0 P φ z - energyIntegrand K 0 W φ z
  have he : Integrable e ((volume.restrict D).prod (volume.restrict Uᶜ)) := by
    rw [← space_pair_restrict_eq_prod]
    exact (hPφ.sub hWφ).integrableOn
  have heSource (x : Space d) (hx : x ∈ D) : (∫ y in Uᶜ, e (x, y)) = f x * φ x :=
    exteriorCutoff_cross_integral_eq_source K 0 D U η W φ hU.measurableSet
      (fun y hy => hηOne y (hDU hy))
      (ae_restrict_of_ae_restrict_of_subset (compl_subset_compl.mpr hDU) hφZero) x hx
  have hfφ : IntegrableOn (fun x => f x * φ x) D := by
    refine he.integral_prod_left.congr ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    exact heSource x hx
  have hEq : (fun x => φ x * symmetricKernelOperator K 0 P x - 2 * (f x * φ x)) =ᵐ[
      volume.restrict D] fun x => φ x * symmetricKernelOperator K 0 W x := by
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [hPoint x hx]
    ring
  have hWInt := (hPInt.sub (hfφ.const_mul 2)).congr hEq
  have hSourceForm := exteriorCutoff_energyForm_eq_add_source hK 0 D U hD hU.measurableSet
    hDU η W φ hηOne hφZero hWφ hPφ
  have hIntegral :
      (∫ x in D, φ x * symmetricKernelOperator K 0 W x) =
        (∫ x in D, φ x * symmetricKernelOperator K 0 P x) - 2 * ∫ x in D, f x * φ x := by
    rw [← integral_congr_ae hEq, integral_sub hPInt (hfφ.const_mul 2), integral_const_mul]
  change energyForm K 0 P φ = energyForm K 0 W φ + ∫ x in D, f x * φ x at hSourceForm
  exact ⟨hWInt, by linarith only [hIntegral, hSourceForm, hFormP]⟩

/-- A pointwise supersolution on a buffered domain supplies the
stationary supersolution inequality for every nonnegative energy test. -/
theorem buffered_symmetricKernelOperator_supersolution
    {d : ℕ} (hd : 0 < d) {s lower upper B : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (D Ω : Set (Space d)) (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hΩ : IsOpen Ω) (hDΩ : closure D ⊆ Ω)
    (W : Space d → ℝ) (hW : Continuous W) (hSmooth : ContDiffOn ℝ ∞ W Ω)
    (M : ℝ) (hM : 0 ≤ M) (hBound : ∀ x, |W x| ≤ M)
    (hPoint : ∀ x ∈ D, 2 * B ≤ symmetricKernelOperator (fun _ => K₀) 0 W x) :
    MemLocalEnergy s D univ W ∧ weightedTailNorm s W < ⊤ ∧
      ∀ p : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D, 0 ≤ HsZero.toL2Domain s D p x) →
        B * (∫ x in D, energyTestRep p x) ≤
          energyForm (fun _ => K₀) 0 W (energyTestRep p) := by
  obtain ⟨hLocal, hTail, hForm⟩ := buffered_energyForm_eq_symmetricKernelOperator_pairing
    hd hs hs₁ hlower hupper K₀ hK hTrans D Ω hD hDb hΩ hDΩ W hW hSmooth M hM hBound
  refine ⟨hLocal, hTail, ?_⟩
  intro p hp
  let φ := energyTestRep p
  have hφ := energyTestRep_spec hD p
  have hφZero : φ =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [ae_restrict_mem hD.compl] with x hx
    exact hφ.2.2 x hx
  have hφNonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ φ x := by
    have he : (HsZero.toL2Domain s D p : Space d → ℝ) =ᵐ[volume.restrict D] φ :=
      (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (p : Hs d s))).trans
        (ae_restrict_of_ae hφ.1.symm)
    filter_upwards [hp, he] with x hx heq
    rwa [← heq]
  obtain ⟨hI, hEq⟩ := hForm φ hφ.2.1 hφZero
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hφInt : IntegrableOn φ D :=
    memLp_one_iff_integrable.mp ((hφ.2.1.1.restrict D).mono_exponent (by norm_num))
  have hInequality : (∫ x in D, (2 * B) * φ x) ≤
      ∫ x in D, φ x * symmetricKernelOperator (fun _ => K₀) 0 W x := by
    apply integral_mono_ae (hφInt.const_mul (2 * B)) hI
    filter_upwards [hφNonneg, ae_restrict_mem hD] with x hx hxD
    rw [mul_comm (φ x)]
    exact mul_le_mul_of_nonneg_right (hPoint x hxD) hx
  rw [integral_const_mul, ← hEq] at hInequality
  linarith only [hInequality]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
