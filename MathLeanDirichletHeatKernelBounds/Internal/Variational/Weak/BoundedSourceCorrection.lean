/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalStripBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicExistence
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroDataSourceBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceLinearity

/-! A bounded-source correction and the resulting homogeneous replacement. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ENNReal

/-- Construct the actual correction with zero exterior data and zero initial trace. -/
theorem exists_parabolic_bounded_source_correction
    {d : ℕ} {s lower upper a b L : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ)) (hab : a < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hL : 0 ≤ L)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hF : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D), |f z| ≤ L) :
    ∃ (w : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s (fun _ => K₀) (Ioo a b) D w f ∧
      (∀ t x, x ∉ D → w (t, x) = 0) ∧ ContinuousOn h (Icc a b) ∧ h a = 0 ∧
      (∀ t ∈ Icc a b, ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => w (t, x)) = h t) ∧
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ),
        |w z| ≤ L * (z.1 - a) := by
  let μ := (volume : Measure ℝ).restrict (Ioo a b)
  let ν := (volume : Measure (Space d)).restrict D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hbD.measure_lt_top.ne
  have hC : mixedLpNorm ⊤ ⊤ (Ioo a b) D (fun _ => L) < ⊤ := by
    change eLpNorm (fun _ : ℝ => eLpNorm (fun _ : Space d => L) ⊤ ν) ⊤ μ < ⊤
    exact (memLp_const_eNorm (by simpa only [eNorm_eq_self] using
      (memLp_const (μ := ν) (p := ⊤) L).eLpNorm_lt_top.ne)).eLpNorm_lt_top
  have hN := (mixedLpNorm_le_const_of_ae_bound ⊤ ⊤ (Ioo a b) D hf L hF).trans_lt hC
  have hgap : 2 * s * invExponent (⊤ : ℝ≥0∞) +
      (d : ℝ) * invExponent (⊤ : ℝ≥0∞) < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  obtain ⟨_, _, hSolver⟩ := mixedSource_bounded_publicSolution_exists_interval
    ⟨hs, hs₁⟩ hds ⊤ ⊤ le_top le_top hgap
  obtain ⟨_, _, _, _, hData⟩ := hSolver a b hab D hD hbD
  obtain ⟨_, _, hConstruct⟩ := hData lower upper (fun _ => K₀) hK hlower hupper
  have hZero : MemLp (fun _ : Space d => (0 : ℝ)) 2 ν := MemLp.zero
  obtain ⟨w, h, hw, hwZero, hh, hInit, hSections, _, _⟩ :=
    hConstruct f hf hN (fun _ => 0) hZero
  have hhZero : h a = 0 := hInit.trans hZero.toLp_zero
  have hTrace : ∀ᵐ t ∂μ, (h t : Space d → ℝ) =ᵐ[ν] (fun x => w (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    obtain ⟨hm, heq⟩ := hSections t (Ioo_subset_Icc_self ht)
    rw [← heq]
    exact hm.coeFn_toLp
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hExterior : w =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
    exact hwZero z.1 z.2 hz.2
  have hBound := (publicWeak_zeroData_source_bound hd hs hs₁ hab D hD hbD lower upper
    hlower hupper (fun _ => K₀) hK w f hw hExterior h hh hTrace hhZero
    (fun _ => L) (memLp_const L) (Eventually.of_forall fun _ => hL) hF).2.1
  have hInner : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D),
      |w z| ≤ L * (z.1 - a) := by
    filter_upwards [hBound] with z hz
    simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hz
  have hOuter : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Dᶜ),
      |w z| ≤ L * (z.1 - a) := by
    filter_upwards [hExterior, ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
      with z hz hzI
    change w z = 0 at hz
    rw [hz, abs_zero]
    exact mul_nonneg hL (sub_nonneg.mpr hzI.1.1.le)
  have hCover : (Ioo a b ×ˢ D) ∪ (Ioo a b ×ˢ Dᶜ) = Ioo a b ×ˢ univ := by
    rw [← prod_union, union_compl_self]
  refine ⟨w, h, hw, hwZero, hh, hhZero, hSections, ?_⟩
  rw [← hCover]
  exact (ae_restrict_union_iff _ _ _).2 ⟨hInner, hOuter⟩

/-- Subtract the actual correction to obtain a homogeneous weak solution
whose exterior values agree with the original solution pointwise. -/
theorem exists_parabolic_bounded_source_homogeneous_replacement
    {d : ℕ} {s lower upper a b L : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ)) (hab : a < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hL : 0 ≤ L)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (u f : SpaceTime d → ℝ)
    (hu : IsWeakSolution s (fun _ => K₀) (Ioo a b) D u f)
    (hF : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D), |f z| ≤ L) :
    ∃ v : SpaceTime d → ℝ,
      IsWeakSolution s (fun _ => K₀) (Ioo a b) D v (fun _ => 0) ∧
      (∀ t x, x ∉ D → v (t, x) = u (t, x)) ∧
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ),
        |u z - v z| ≤ L * (z.1 - a) := by
  obtain ⟨w, _, hw, hwZero, _, _, _, hSmall⟩ :=
    exists_parabolic_bounded_source_correction hs hs₁ hds hab hlower hupper hL
      D hD hbD K₀ hK f hu.2.2.2.2.1 hF
  refine ⟨fun z => u z - w z, ?_, ?_, ?_⟩
  · simpa only [one_mul, neg_mul, ← sub_eq_add_neg, sub_self] using
      publicWeakSolution_linear_sources hu hw 1 (-1)
  · intro t x hx
    change u (t, x) - w (t, x) = u (t, x)
    rw [hwZero t x hx, sub_zero]
  · exact hSmall.mono fun z hz => by simpa only [sub_sub_cancel] using hz

end MathLeanDirichletHeatKernelBounds.Internal.Variational
