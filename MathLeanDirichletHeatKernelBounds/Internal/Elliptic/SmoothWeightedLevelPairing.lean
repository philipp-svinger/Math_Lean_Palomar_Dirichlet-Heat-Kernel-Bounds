/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BufferedSymmetricKernelEnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local pointwise strong equation for a smooth profile with finite weighted
tail gives the actual full energy equation on compactly supported Hˢ tests.
Only the compact cutoff of the profile is used as bounded smooth data; the
original profile is allowed to grow at infinity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Topology

/-- Local form of the smooth weighted strong-to-weak bridge. The set `D` is a
bounded inset whose closure lies in the open equation region. The strong
operator data includes absolute integrability of its defining symmetric
increment at every point of that region. No global boundedness or global Hˢ
energy of `f` is assumed. -/
theorem smooth_weighted_strong_operator_to_energyForm_on_inset
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (H D : Set (Space d)) (hH : IsOpen H)
    (hD : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (hDH : closure D ⊆ H)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hTail : weightedTailNorm s f < ⊤)
    (hStrong : ∀ x ∈ H,
      Integrable (fun y => symmetricKernelIncrement f x y * (K₀ x y).toReal) volume ∧
        symmetricKernelOperator (fun _ => K₀) 0 f x = 0)
    (w : Space d → ℝ) (hw : MemHs s w)
    (hwZero : w =ᵐ[volume.restrict Dᶜ] 0) :
    energyForm (fun _ => K₀) 0 f w = 0 := by
  obtain ⟨ε, hε, hThick⟩ := hDb.isCompact_closure.exists_cthickening_subset_open hH hDH
  let r := ε / 4
  let U := thickening r (closure D)
  let V := thickening ε (closure D)
  let A := cthickening (ε / 2) (closure D)
  have hr : 0 < r := by dsimp [r]; linarith
  have hU : IsOpen U := isOpen_thickening
  have hClU : closure D ⊆ U := self_subset_thickening hr _
  have hDsubsetU : D ⊆ U := subset_closure.trans hClU
  have hSep : ∀ x ∈ D, ∀ y ∉ U, r ≤ ‖x - y‖ := by
    intro x hx y hy
    apply le_of_not_gt
    intro hxy
    exact hy (mem_thickening_iff.mpr
      ⟨x, subset_closure hx, by rwa [dist_comm, dist_eq_norm]⟩)
  have hUV : U ⊆ A :=
    thickening_subset_cthickening_of_le (by dsimp [r]; linarith) _
  have hAV : A ⊆ V := cthickening_subset_thickening' hε (by linarith) _
  obtain ⟨η, hη, hηRange, hηSupport, hηOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_thickening
      isClosed_cthickening hAV
  have hηOneU : ∀ x ∈ U, η x = 1 := fun x hx => (hηOne x).mp (hUV hx)
  have hηCompact : HasCompactSupport η := by
    change IsCompact (closure (Function.support η))
    rw [hηSupport]
    exact (hDb.isCompact_closure.cthickening (r := ε)).of_isClosed_subset
      isClosed_closure (closure_thickening_subset_cthickening _ _)
  have hηRange' : ∀ x, η x ∈ Icc (0 : ℝ) 1 :=
    fun x => hηRange (mem_range_self x)
  let P : Space d → ℝ := fun x => η x * f x
  have hP : ContDiff ℝ ∞ P := by
    dsimp [P]
    exact hη.mul hf
  have hPCompact : HasCompactSupport P := hηCompact.mul_right
  have hPhs : MemHs s P := memHs_of_contDiff_compact hd hs hs₁ P hP hPCompact
  have hEqOn : EqOn P f U := by
    intro x hx
    change η x * f x = f x
    rw [hηOneU x hx, one_mul]
  have hFLocal : MemLocalEnergy s D U f := by
    refine ⟨hf.continuous.measurable.aemeasurable.restrict,
      (memLp_congr_ae ((hEqOn.mono hDsubsetU).aeEq_restrict hD)).mp
        (hPhs.1.restrict D), ?_⟩
    rw [← fractionalEnergy_congr_ae_restrict s D U
      (hEqOn.aeEq_restrict hU.measurableSet)]
    exact (fractionalEnergy_mono s P (subset_univ _) (subset_univ _)).trans_lt hPhs.2
  have hPBoundExists : BddAbove ((fun x => |P x|) '' tsupport P) :=
    (hPCompact.image (continuous_abs.comp hP.continuous)).bddAbove
  obtain ⟨M₀, hM₀⟩ := hPBoundExists
  let M := max M₀ 0
  have hM : 0 ≤ M := le_max_right _ _
  have hPBound : ∀ x, |P x| ≤ M := by
    intro x
    by_cases hx : x ∈ tsupport P
    · have hxImage : |P x| ∈ (fun y => |P y|) '' tsupport P := ⟨x, hx, rfl⟩
      exact (hM₀ hxImage).trans (le_max_left _ _)
    · have hxSupport : x ∉ Function.support P := fun h => hx (subset_tsupport P h)
      rw [Function.notMem_support.mp hxSupport]
      simpa using hM
  have hP₂ : ContDiffOn ℝ 2 P univ := (hP.of_le (by simp)).contDiffOn
  have hPIncrement (x : Space d) :
      Integrable (fun y => symmetricKernelIncrement P x y * (K₀ x y).toReal) volume :=
    integrable_symmetricKernelIncrement_of_locally_contDiff hd hs hs₁ hlower hupper
      (fun _ => K₀) hK 0 univ isOpen_univ P hP.continuous hP₂ M hPBound x (mem_univ x)
  obtain ⟨_, hPTail, hBufferedPair⟩ :=
    buffered_energyForm_eq_symmetricKernelOperator_pairing
      hd hs hs₁ hlower hupper K₀ hK hTrans D H hD hDb hH hDH
      P hP.continuous hP.contDiffOn M hM hPBound
  have hPExt : AEMeasurable P (volume.restrict Uᶜ) :=
    hP.continuous.measurable.aemeasurable.restrict
  have hFExt : AEMeasurable f (volume.restrict Uᶜ) :=
    hf.continuous.measurable.aemeasurable.restrict
  have hPLocal : MemLocalEnergy s D U P := by
    exact ⟨hPhs.1.aestronglyMeasurable.aemeasurable.restrict,
      hPhs.1.restrict D,
      (fractionalEnergy_mono s P (subset_univ _) (subset_univ _)).trans_lt hPhs.2⟩
  have hFPair := localEnergy_testPair_integrable
    hd hs hK hlower hupper 0 D U hDb hD hU.measurableSet hClU
    r hr hSep f w hFLocal hFExt hTail hw hwZero
  have hPPair := localEnergy_testPair_integrable
    hd hs hK hlower hupper 0 D U hDb hD hU.measurableSet hClU
    r hr hSep P w hPLocal hPExt hPTail hw hwZero
  let S : Space d → ℝ :=
    exteriorCutoffSource (fun _ => K₀) U η (fun z => f z.2) 0
  have hCutPoint (x : Space d) (hx : x ∈ D) :
      symmetricKernelOperator (fun _ => K₀) 0 P x =
        symmetricKernelOperator (fun _ => K₀) 0 f x + 2 * S x := by
    have hxU : x ∈ U := hDsubsetU hx
    have hxH : x ∈ H := hDH (subset_closure hx)
    have hSource := exteriorCutoffSource_integrable hd hs hK hlower hupper
      D U hDb hU.measurableSet r hr hSep η hη.continuous.measurable hηRange'
      (fun z => f z.2) 0 hFExt hTail x hx
    simpa only [S] using symmetricKernelOperator_cutoff_eq_add_source
      K₀ hK hTrans U hU.measurableSet η f hηOneU x hxU
      (hStrong x hxH).1 (hPIncrement x) hSource
  have hStrongOnD (x : Space d) (hx : x ∈ D) :
      symmetricKernelOperator (fun _ => K₀) 0 P x = 2 * S x := by
    rw [hCutPoint x hx]
    have hStrongX := hStrong x (hDH (subset_closure hx))
    rw [hStrongX.2]
    ring
  obtain ⟨_, hOperatorPair⟩ := hBufferedPair w hw hwZero
  have hOperatorIntegrandEq :
      (fun x => w x * symmetricKernelOperator (fun _ => K₀) 0 P x) =ᵐ[
        volume.restrict D] fun x => 2 * (S x * w x) := by
    filter_upwards [ae_restrict_mem hD] with x hx
    rw [hStrongOnD x hx]
    ring
  have hOperatorIntegral :
      (∫ x in D, w x * symmetricKernelOperator (fun _ => K₀) 0 P x) =
        2 * ∫ x in D, S x * w x := by
    calc
      _ = ∫ x in D, 2 * (S x * w x) := integral_congr_ae hOperatorIntegrandEq
      _ = 2 * ∫ x in D, S x * w x := by rw [integral_const_mul]
  have hEnergyP : energyForm (fun _ => K₀) 0 P w = ∫ x in D, S x * w x := by
    have h := hOperatorPair.trans hOperatorIntegral
    linarith
  have hCutForm := exteriorCutoff_energyForm_eq_add_source hK 0 D U hD hU.measurableSet
    hDsubsetU η f w hηOneU hwZero hFPair hPPair
  have hCutForm' :
      energyForm (fun _ => K₀) 0 P w =
        energyForm (fun _ => K₀) 0 f w + ∫ x in D, S x * w x := by
    simpa only [S] using hCutForm
  linarith

/-- A finite weighted tail is enough for the local bridge, regardless of how
large the profile is outside the test buffer. This version directly accepts
any Hˢ function with compact support in the open equation region. -/
theorem smooth_weighted_strong_operator_to_energyForm
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (H : Set (Space d)) (hH : IsOpen H)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hTail : weightedTailNorm s f < ⊤)
    (hStrong : ∀ x ∈ H,
      Integrable (fun y => symmetricKernelIncrement f x y * (K₀ x y).toReal) volume ∧
        symmetricKernelOperator (fun _ => K₀) 0 f x = 0)
    (w : Space d → ℝ) (hw : MemHs s w)
    (hwCompact : HasCompactSupport w) (hwSupport : tsupport w ⊆ H) :
    energyForm (fun _ => K₀) 0 f w = 0 := by
  obtain ⟨ε, hε, hInset⟩ := hwCompact.exists_cthickening_subset_open hH hwSupport
  let D := thickening (ε / 2) (tsupport w)
  have hε' : 0 < ε / 2 := by linarith
  have hDOpen : IsOpen D := isOpen_thickening
  have hD : MeasurableSet D := hDOpen.measurableSet
  have hDb : Bornology.IsBounded D := hwCompact.isBounded.thickening
  have hDH : closure D ⊆ H := by
    exact (closure_thickening_subset_cthickening _ _).trans
      ((cthickening_mono (by linarith : ε / 2 ≤ ε) _).trans hInset)
  have hKtoD : tsupport w ⊆ D := self_subset_thickening hε' _
  have hwZero : w =ᵐ[volume.restrict Dᶜ] 0 := by
    apply ae_restrict_of_forall_mem hD.compl
    intro x hx
    have hxSupport : x ∉ Function.support w := fun h =>
      hx (hKtoD (subset_tsupport w h))
    exact Function.notMem_support.mp hxSupport
  exact smooth_weighted_strong_operator_to_energyForm_on_inset
    hd hs hs₁ hlower hupper K₀ hK hTrans H D hH hD hDb hDH
    f hf hTail hStrong w hw hwZero

/-- Subcritical polynomial growth supplies the weighted tail needed by the
strong-to-weak bridge. The equation remains pointwise and strong; only its
energy-form conclusion is tested against the compactly supported Hˢ profile. -/
theorem smooth_subcritical_strong_operator_to_energyForm
    {d : ℕ} (hd : 0 < d) {s lower upper β C : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (hβ₀ : 0 ≤ β) (hβ : β < 2 * s)
    (hC : 0 ≤ C)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (hTrans : ∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y)
    (H : Set (Space d)) (hH : IsOpen H)
    (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f)
    (hGrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |f x| ≤ C * (1 + ‖x‖) ^ β)
    (hStrong : ∀ x ∈ H,
      Integrable (fun y => symmetricKernelIncrement f x y * (K₀ x y).toReal) volume ∧
        symmetricKernelOperator (fun _ => K₀) 0 f x = 0)
    (w : Space d → ℝ) (hw : MemHs s w)
    (hwCompact : HasCompactSupport w) (hwSupport : tsupport w ⊆ H) :
    energyForm (fun _ => K₀) 0 f w = 0 := by
  have hTail := weightedTailNorm_lt_top_of_ae_subcritical_growth
    hd s β C hs hβ₀ hβ hC hf.continuous.measurable.aemeasurable hGrowth
  exact smooth_weighted_strong_operator_to_energyForm
    hd hs hs₁ hlower hupper K₀ hK hTrans H hH f hf hTail hStrong w hw
    hwCompact hwSupport

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
