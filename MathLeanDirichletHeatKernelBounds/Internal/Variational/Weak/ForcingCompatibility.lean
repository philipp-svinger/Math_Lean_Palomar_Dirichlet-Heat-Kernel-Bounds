/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L2DualPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge

/-! On finite cylinders, mixed forcing defines a time-L² energy-dual datum whose action agrees
with the forcing integral on weak tests. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- The strict source gap forces both mixed exponents strictly above two,
including the infinite-exponent cases. -/
theorem forcingExponents_gt_two {d : ℕ} (s : ℝ) (q r : ℝ≥0∞)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2) :
    2 < q ∧ 2 < r := by
  have hcoef : 1 < (d : ℝ) / (2 * s) := by
    have hden : 0 < 2 * s := mul_pos (by norm_num) hs.1
    have hdiv := (div_lt_div_iff_of_pos_right hden).2 hd
    simpa [hden.ne'] using hdiv
  have hrInvNonneg : 0 ≤ (r⁻¹).toReal := ENNReal.toReal_nonneg
  have hqInvLt : (q⁻¹).toReal < 1 / 2 := by
    have hrTerm : 0 ≤ (d : ℝ) / (2 * s) * (r⁻¹).toReal :=
      mul_nonneg (le_of_lt (lt_trans (by norm_num) hcoef)) hrInvNonneg
    linarith
  have hrTermLt : (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2 := by
    have hqTerm : 0 ≤ (q⁻¹).toReal := ENNReal.toReal_nonneg
    linarith
  have hrInvLt : (r⁻¹).toReal < 1 / 2 := by
    have hmul : (r⁻¹).toReal ≤ (d : ℝ) / (2 * s) * (r⁻¹).toReal := by
      exact le_mul_of_one_le_left hrInvNonneg hcoef.le
    exact lt_of_le_of_lt hmul hrTermLt
  have hqTwo : 2 < q := by
    by_cases hqtop : q = ∞
    · simp [hqtop]
    · have hqzero : q ≠ 0 := by
        intro hz
        rw [hz] at hq
        norm_num at hq
      have hqRealPos := ENNReal.toReal_pos hqzero hqtop
      have hqRealInv : 1 / q.toReal < 1 / (2 : ℝ) := by
        simpa [ENNReal.toReal_inv, one_div] using hqInvLt
      have hqReal : 2 < q.toReal :=
        (one_div_lt_one_div hqRealPos (by norm_num : (0 : ℝ) < 2)).mp hqRealInv
      exact (ENNReal.toReal_lt_toReal (a := 2) (b := q)
        (by norm_num) hqtop).mp (by simpa using hqReal)
  have hrTwo : 2 < r := by
    by_cases hrtop : r = ∞
    · simp [hrtop]
    · have hrzero : r ≠ 0 := by
        intro hz
        rw [hz] at hr
        norm_num at hr
      have hrRealPos := ENNReal.toReal_pos hrzero hrtop
      have hrRealInv : 1 / r.toReal < 1 / (2 : ℝ) := by
        simpa [ENNReal.toReal_inv, one_div] using hrInvLt
      have hrReal : 2 < r.toReal :=
        (one_div_lt_one_div hrRealPos (by norm_num : (0 : ℝ) < 2)).mp hrRealInv
      exact (ENNReal.toReal_lt_toReal (a := 2) (b := r)
        (by norm_num) hrtop).mp (by simpa using hrReal)
  exact ⟨hqTwo, hrTwo⟩

/-- Finite mixed forcing on a finite cylinder gives an actual spatial L²-dual
path by the Hilbert pivot. No product-L² or dual-path assumption is added. -/
theorem finiteMixed_forcing_pivot {d : ℕ} (s : ℝ) (q r : ℝ≥0∞)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d))
    (hD : volume D < ∞) (hDopen : IsOpen D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hmixed : mixedLpNorm q r I D f < ∞) :
    ∃ F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
        F t v = ∫ x in D, f (t, x) * (HsZero.toL2DomainCLM s D v) x := by
  have hdpos : 0 < d := by
    have hpos : 0 < (d : ℝ) := lt_trans (mul_pos (by norm_num) hs.1) hd
    exact_mod_cast hpos
  have hexp := forcingExponents_gt_two s q r hs hd hq hr hqr
  have hprod : MemLp f 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm q r
    (le_of_lt hexp.1) (le_of_lt hexp.2) I hI D hD f hf hmixed
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hdpos s hs.1 hs.2 D hDopen
  exact spacetimeL2_pivotForcing
    (V := HsZero d s D) (d := d) (I := I) (D := D) (f := f)
    T hDopen.measurableSet hprod

/-- A temporal L² path in the Hilbert-triple domain has product-L² concrete
representatives whenever its spatial inclusion is represented by an
almost-everywhere measurable spacetime field. -/
theorem representedL2Test_memLp {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (v : Lp V 2 (volume.restrict I)) (φ : SpaceTime d → ℝ)
    (hφ : AEStronglyMeasurable φ
      (volume.restrict (I ×ˢ D)))
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (T.inclusion (v t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x))) :
    MemLp φ 2 (volume.restrict (I ×ˢ D)) := by
  let μ : Measure ℝ := volume.restrict I
  let ν : Measure (Space d) := volume.restrict D
  let φm := hφ.mk φ
  have hφm : Measurable φm := hφ.measurable_mk
  have hφae : φ =ᵐ[volume.restrict (I ×ˢ D)] φm := hφ.ae_eq_mk
  have hslice : ∀ᵐ t ∂μ,
      (fun x => φ (t, x)) =ᵐ[ν] (fun x => φm (t, x)) := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hφae] with t ht
    exact ht
  let U : Lp (Lp ℝ 2 ν) 2 μ := T.inclusion.compLp v
  have hU : ∀ᵐ t ∂μ, U t = T.inclusion (v t) := by
    simpa only [U, μ, ν] using T.inclusion.coeFn_compLp v
  have hsection : ∀ᵐ t ∂μ,
      (U t : Space d → ℝ) =ᵐ[ν] (fun x => φm (t, x)) := by
    filter_upwards [hU, hrep, hslice] with t hUt hrt hst
    rw [hUt]
    exact hrt.trans hst
  have hnorm : (fun t => ‖U t‖ₑ) =ᵐ[μ]
      (fun t => eLpNorm (fun x => φm (t, x)) 2 ν) := by
    filter_upwards [hsection] with t ht
    rw [Lp.eNorm_def, eLpNorm_congr_ae ht]
  have hUnorm : MemLp (fun t => ‖U t‖ₑ) 2 μ := (Lp.memLp U).eNorm
  have hmix : mixedLpNorm 2 2 I D φm = eLpNorm (fun t => ‖U t‖ₑ) 2 μ := by
    unfold mixedLpNorm
    exact eLpNorm_congr_ae hnorm.symm
  have hmixfin : mixedLpNorm 2 2 I D φm < ∞ := by
    rw [hmix]
    exact hUnorm.eLpNorm_lt_top
  have hprod : eLpNorm φm 2
      (volume.restrict (I ×ˢ D)) < ∞ := by
    rw [← mixedLpNorm_two_two_eq_prod I D φm hφm]
    exact hmixfin
  have hprodφ : eLpNorm φ 2
      (volume.restrict (I ×ˢ D)) < ∞ :=
    (eLpNorm_congr_ae hφae).trans_lt hprod
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)]
  exact hprodφ

/-- The temporal dual action equals the concrete spacetime integral whenever
its test is represented by the Hilbert-triple inclusion. The test-product L²
fact supplies Cauchy–Schwarz and Fubini. -/
theorem dualPairFunctional_spacetime_pairing {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (f φ : SpaceTime d → ℝ)
    (hf : MemLp f 2 (volume.restrict (I ×ˢ D)))
    (hφ : AEStronglyMeasurable φ (volume.restrict (I ×ˢ D)))
    (v : Lp V 2 (volume.restrict I))
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (hF : ∀ᵐ t ∂volume.restrict I, ∀ w : V,
      F t w = ∫ x in D, f (t, x) * (T.inclusion w) x)
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (T.inclusion (v t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x))) :
    Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      dualPairFunctional F v = ∫ z, f z * φ z ∂volume.restrict (I ×ˢ D) ∧
      dualPairFunctional F v = ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
  have hφmem := representedL2Test_memLp T v φ hφ hrep
  have hproduct : MemLp (fun z => f z * φ z) 1
      (volume.restrict (I ×ˢ D)) := hf.smul hφmem
  have hint : Integrable (fun z => f z * φ z)
      (volume.restrict (I ×ˢ D)) := memLp_one_iff_integrable.mp hproduct
  have htime : (∫ t in I, F t (v t)) =
      ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
    apply integral_congr_ae
    filter_upwards [hF, hrep] with t hFt hrt
    rw [hFt (v t)]
    apply integral_congr_ae
    filter_upwards [hrt] with x hx
    rw [hx]
  have hproductMeasure : Integrable (fun z : ℝ × Space d => f z * φ z)
      (((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict D)) := by
    simpa only [spacetime_restrict_eq_prod I D] using hint
  have hactIter : dualPairFunctional F v =
      ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
    rw [dualPairFunctional_apply]
    exact htime
  have hiterProd : (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) =
      ∫ z, f z * φ z ∂volume.restrict (I ×ˢ D) := by
    calc
      (∫ t in I, ∫ x in D, f (t, x) * φ (t, x)) =
          ∫ z, f z * φ z ∂((volume : Measure ℝ).restrict I).prod
            ((volume : Measure (Space d)).restrict D) :=
        (integral_prod _ hproductMeasure).symm
      _ = ∫ z, f z * φ z ∂volume.restrict (I ×ˢ D) := by
        rw [spacetime_restrict_eq_prod I D]
  exact ⟨hint, hactIter.trans hiterProd, hactIter⟩

/-- Every public test has an L² energy representative whose dual action is
the actual spacetime pairing with the original source representative. -/
theorem publicTest_dualPairing {d : ℕ} (s : ℝ) (hs : 0 < s ∧ s < 1)
    (hd : 2 * s < (d : ℝ)) (I : Set ℝ) (D : Set (Space d)) (hDopen : IsOpen D)
    (f : SpaceTime d → ℝ)
    (hf : MemLp f 2 (volume.restrict (I ×ˢ D)))
    (F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
    (hF : ∀ᵐ t ∂volume.restrict I, ∀ w : HsZero d s D,
      F t w = ∫ x in D, f (t, x) * (HsZero.toL2DomainCLM s D w) x)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s I D φ φt) :
    ∃ v : Lp (HsZero d s D) 2 (volume.restrict I),
      (∀ᵐ t ∂volume.restrict I,
        (HsZero.toL2DomainCLM s D ((v : ℝ → HsZero d s D) t) : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => φ (t, x))) ∧
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      dualPairFunctional (V := HsZero d s D) F v = ∫ z, f z * φ z ∂volume.restrict (I ×ˢ D) ∧
      dualPairFunctional (V := HsZero d s D) F v = ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hdpos : 0 < d := by
    have hpos : 0 < (d : ℝ) := lt_trans (mul_pos (by norm_num) hs.1) hd
    exact_mod_cast hpos
  let T := energyTriple hdpos s hs.1 hs.2 D hDopen
  have hvex : ∃ v : Lp (HsZero d s D) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x)) := publicTest_energyPath hφ
  let v := Classical.choose hvex
  have hv := Classical.choose_spec hvex
  have hrep : ∀ᵐ t ∂volume.restrict I,
      (T.inclusion ((v : ℝ → HsZero d s D) t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x)) := by
    filter_upwards [hv] with t ht
    change (HsZero.toL2DomainCLM s D ((v : ℝ → HsZero d s D) t) : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => φ (t, x))
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v t : Hs d s))).trans
      (ht.filter_mono (ae_mono Measure.restrict_le_self))
  have hle : volume.restrict (I ×ˢ D) ≤ volume.restrict (I ×ˢ univ) :=
    Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl
  have hφsm : AEStronglyMeasurable φ (volume.restrict (I ×ˢ D)) :=
    hφ.1.1.aestronglyMeasurable.mono_measure hle
  refine ⟨v, hrep, ?_⟩
  exact dualPairFunctional_spacetime_pairing T f φ hf hφsm v F hF hrep

/-- Finite mixed forcing on a finite cylinder yields a time-L² dual datum with the stated concrete
pairing against every weak test. -/
theorem finiteMixed_publicTest_forcingBridge {d : ℕ} (s : ℝ) (q r : ℝ≥0∞)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d))
    (hD : volume D < ∞) (hDopen : IsOpen D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hmixed : mixedLpNorm q r I D f < ∞) :
    ∃ F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ φ φt, IsWeakTestFunction s I D φ φt →
        ∃ v : Lp (HsZero d s D) 2 (volume.restrict I),
          (∀ᵐ t ∂volume.restrict I,
            (HsZero.toL2DomainCLM s D ((v : ℝ → HsZero d s D) t) : Space d → ℝ) =ᵐ[
              volume.restrict D] (fun x => φ (t, x))) ∧
          Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
          dualPairFunctional (V := HsZero d s D) F v = ∫ z, f z * φ z ∂volume.restrict (I ×ˢ D) ∧
          dualPairFunctional (V := HsZero d s D) F v = ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
  have hfmem := memLp_two_of_finite_mixedLpNorm q r
    (le_of_lt (forcingExponents_gt_two s q r hs hd hq hr hqr).1)
    (le_of_lt (forcingExponents_gt_two s q r hs hd hq hr hqr).2)
    I hI D hD f hf hmixed
  have hFex : ∃ F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ w : HsZero d s D,
        F t w = ∫ x in D, f (t, x) * (HsZero.toL2DomainCLM s D w) x :=
    finiteMixed_forcing_pivot s q r hs hd hq hr hqr I hI D hD hDopen f hf hmixed
  let F := Classical.choose hFex
  have hF := Classical.choose_spec hFex
  refine ⟨F, ?_⟩
  intro φ φt hφ
  exact publicTest_dualPairing s hs hd I D hDopen f hfmem F hF hφ

/-- Finite mixed forcing acts by an actual spacetime integral on every
temporal L² Hilbert-triple test with an almost-everywhere represented spatial
inclusion. -/
theorem finiteMixed_representedL2Test_forcingBridge {d : ℕ}
    (s : ℝ) (q r : ℝ≥0∞) (hs : 0 < s ∧ s < 1)
    (hd : 2 * s < (d : ℝ)) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (I : Set ℝ) (hI : volume I < ∞) (D : Set (Space d))
    (hD : volume D < ∞) (hDopen : IsOpen D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
    (hmixed : mixedLpNorm q r I D f < ∞) :
    ∃ F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ (v : Lp (HsZero d s D) 2 (volume.restrict I))
        (φ : SpaceTime d → ℝ),
        AEStronglyMeasurable φ (volume.restrict (I ×ˢ D)) →
        (∀ᵐ t ∂volume.restrict I,
          (HsZero.toL2DomainCLM s D ((v : ℝ → HsZero d s D) t) : Space d → ℝ) =ᵐ[
            volume.restrict D] (fun x => φ (t, x))) →
        Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
          dualPairFunctional (V := HsZero d s D) F v =
            ∫ z, f z * φ z ∂volume.restrict (I ×ˢ D) ∧
          dualPairFunctional (V := HsZero d s D) F v =
            ∫ t in I, ∫ x in D, f (t, x) * φ (t, x) := by
  have hprod : MemLp f 2 (volume.restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm q r
      (le_of_lt (forcingExponents_gt_two s q r hs hd hq hr hqr).1)
      (le_of_lt (forcingExponents_gt_two s q r hs hd hq hr hqr).2)
      I hI D hD f hf hmixed
  have hdpos : 0 < d := by
    have hpos : 0 < (d : ℝ) := lt_trans (mul_pos (by norm_num) hs.1) hd
    exact_mod_cast hpos
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hdpos s hs.1 hs.2 D hDopen
  have hFex : ∃ F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, ∀ w : HsZero d s D,
        F t w = ∫ x in D, f (t, x) * (HsZero.toL2DomainCLM s D w) x :=
    finiteMixed_forcing_pivot s q r hs hd hq hr hqr I hI D hD hDopen f hf hmixed
  let F := Classical.choose hFex
  have hF := Classical.choose_spec hFex
  have hF' : ∀ᵐ t ∂volume.restrict I, ∀ w : HsZero d s D,
      F t w = ∫ x in D, f (t, x) * (T.inclusion w) x := by
    filter_upwards [hF] with t ht w
    simpa only [F, T, energyTriple_inclusion_apply, HsZero.toL2DomainCLM_apply] using ht w
  refine ⟨F, ?_⟩
  intro v φ hφ hrep
  apply dualPairFunctional_spacetime_pairing T f φ hprod hφ v F hF'
  filter_upwards [hrep] with t ht
  simpa only [T, energyTriple_inclusion_apply, HsZero.toL2DomainCLM_apply] using ht

/-- On the unit interval, the weak-solution and mixed-exponent hypotheses give time-L² dual
regularity of the forcing. -/
theorem unitInterval_weakSolution_forcingCompatibility {d : ℕ}
    (s : ℝ) (q r : ℝ≥0∞) (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (K : Kernel d) (D : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hweak : IsWeakSolution s K (Ioo (-1) 0) D u f)
    (hmixed : mixedLpNorm q r (Ioo (-1) 0) D f < ∞) :
    ∃ F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo (-1) 0)),
      ∀ φ φt, IsWeakTestFunction s (Ioo (-1) 0) D φ φt →
        ∃ v : Lp (HsZero d s D) 2 (volume.restrict (Ioo (-1) 0)),
          (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
            (HsZero.toL2DomainCLM s D ((v : ℝ → HsZero d s D) t) : Space d → ℝ) =ᵐ[
              volume.restrict D] (fun x => φ (t, x))) ∧
          Integrable (fun z => f z * φ z)
            (volume.restrict (Ioo (-1) 0 ×ˢ D)) ∧
          dualPairFunctional (V := HsZero d s D) F v =
            ∫ z, f z * φ z ∂volume.restrict (Ioo (-1) 0 ×ˢ D) ∧
          dualPairFunctional (V := HsZero d s D) F v =
            ∫ t in Ioo (-1) 0, ∫ x in D, f (t, x) * φ (t, x) := by
  have hDopen : IsOpen D := hweak.2.1
  have hDfinite : volume D < ∞ := hweak.2.2.1.measure_lt_top
  have hf : AEStronglyMeasurable f (volume.restrict (Ioo (-1) 0 ×ˢ D)) :=
    hweak.2.2.2.2.1
  have hI : volume (Ioo (-1 : ℝ) 0) < ∞ := measure_Ioo_lt_top
  exact finiteMixed_publicTest_forcingBridge s q r hs hd hq hr hqr
    (Ioo (-1) 0) hI D hDfinite hDopen f hf hmixed

/-- Zero forcing gives the zero full-space functional and its exact concrete
spacetime pairing on every public test. The construction is independent of
the kernel used by a solution or competitor role. -/
theorem zeroForcing_publicTest_pairing {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (I : Set ℝ) (D : Set (Space d)) (hDopen : IsOpen D)
    {φ φt : SpaceTime d → ℝ} (hφ : IsWeakTestFunction s I D φ φt) :
    ∃ v : Lp (HsZero d s D) 2 (volume.restrict I),
      (∀ᵐ t ∂volume.restrict I,
        (HsZero.toL2DomainCLM s D ((v : ℝ → HsZero d s D) t) : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => φ (t, x))) ∧
      Integrable (fun z => (0 : ℝ) * φ z) (volume.restrict (I ×ˢ D)) ∧
      dualPairFunctional (V := HsZero d s D) (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict I)) v =
        ∫ z, (0 : ℝ) * φ z ∂volume.restrict (I ×ˢ D) ∧
      dualPairFunctional (V := HsZero d s D) (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict I)) v =
        ∫ t in I, ∫ x in D, (0 : ℝ) * φ (t, x) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hF : ∀ᵐ t ∂volume.restrict I, ∀ w : HsZero d s D,
      (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)) t w =
        ∫ x in D, (0 : ℝ) * (HsZero.toL2DomainCLM s D w) x := by
    filter_upwards [Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ)
      (p := 2) (μ := volume.restrict I)] with t ht
    intro w
    rw [ht]
    simp
  have hzero : MemLp (fun _ : SpaceTime d => (0 : ℝ)) 2
      (volume.restrict (I ×ˢ D)) := MemLp.zero
  exact publicTest_dualPairing s hs hd I D hDopen
    (fun _ => 0) hzero 0 hF hφ

end MathLeanDirichletHeatKernelBounds.Internal.Variational
