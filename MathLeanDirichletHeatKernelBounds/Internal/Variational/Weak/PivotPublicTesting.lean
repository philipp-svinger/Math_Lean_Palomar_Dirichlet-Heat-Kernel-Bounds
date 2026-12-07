/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicTesting
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L2Convergence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L1UniformPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.L2DualPairing

/-! Every-public-test testing of a raw pivot-path tensor equation.

The solution path belongs only to L² in the pivot space. All zero-exterior
energy and H¹ time regularity used below concern the tests. This is the generic
testing adapter for the nonzero-exterior bridge, not exterior solvability. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem pivotTesting_restricted_l2
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (hI : MeasurableSet I) (f : ℕ → ℝ → V) (v : ℝ → V)
    (hf : ∀ n, MemLp (f n) 2 volume) (hv : MemLp v 2 (volume.restrict I))
    (hlim : Tendsto (fun n => ∫ t, ‖f n t - I.indicator v t‖ ^ 2)
      atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => (hf n).mono_measure Measure.restrict_le_self |>.toLp (f n))
      atTop (𝓝 (hv.toLp v)) := by
  have herror n : MemLp (fun t => f n t - I.indicator v t) 2 volume :=
    (hf n).sub ((memLp_indicator_iff_restrict hI.nullMeasurableSet).mpr hv)
  have hlocal : Tendsto (fun n => ∫ t in I, ‖f n t - v t‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
    intro n
    calc
      _ = ∫ t in I, ‖f n t - I.indicator v t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hI] with t ht
        rw [indicator_of_mem ht]
      _ ≤ ∫ t, ‖f n t - I.indicator v t‖ ^ 2 :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ => sq_nonneg _)
          ((memLp_two_iff_integrable_sq_norm (herror n).aestronglyMeasurable).mp (herror n))
  exact l2_tendsto_of_integral_norm_sub_sq (volume.restrict I) f v
    (fun n => (hf n).mono_measure Measure.restrict_le_self) hv hlocal

private theorem pivotTesting_sum_fst_ae
    {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (Q : V →L[ℝ] K) (I : Set ℝ) {N : ℕ}
    (v : Fin N → V) (η : Fin N → ℝ → ℝ)
    (hc : ∀ i, Continuous (η i)) (hs : ∀ i, HasCompactSupport (η i)) :
    (((∑ i, EnergyIntersection.smoothTensor Q I (η i) (hc i) (hs i) (v i)).val.1 :
      Lp V 2 (volume.restrict I)) : ℝ → V) =ᵐ[volume.restrict I]
        (fun t => ∑ i, η i t • v i) := by
  let L : EnergyIntersection Q I →L[ℝ] Lp V 2 (volume.restrict I) :=
    (ContinuousLinearMap.fst ℝ (Lp V 2 (volume.restrict I))
      (Lp K ⊤ (volume.restrict I))).comp (energyIntersection Q I).subtypeL
  have he : (∑ i, EnergyIntersection.smoothTensor Q I (η i) (hc i) (hs i) (v i)).val.1 =
      ∑ i, (EnergyIntersection.smoothTensor Q I (η i) (hc i) (hs i) (v i)).val.1 :=
    map_sum L _ Finset.univ
  rw [he]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => (EnergyIntersection.smoothTensor Q I (η i) (hc i) (hs i) (v i)).val.1),
    ae_all_iff.mpr (fun i => EnergyIntersection.smoothTensor_fst_ae Q I (η i)
      (hc i) (hs i) (v i))] with t ht hts
  simp only [ht, Finset.sum_apply]
  exact Finset.sum_congr rfl (fun i _ => hts i)

private theorem pivotTesting_rep_sub
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) {I : Set ℝ}
    {U W : EnergyIntersection Q I} {f g : SpaceTime d → ℝ}
    (hf : EnergyIntersection.Represents Q U f) (hg : EnergyIntersection.Represents Q W g) :
    EnergyIntersection.Represents Q (U - W) (fun z => f z - g z) := by
  have hn := EnergyIntersection.represents_smul Q hg (-1 : ℝ)
  have ha := EnergyIntersection.represents_add Q hf hn
  have hneg : (-1 : ℝ) • W = -W := neg_one_smul ℝ W
  rw [hneg] at ha
  simpa only [neg_one_mul, sub_eq_add_neg] using ha

private theorem pivotTesting_energy_tendsto
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d))) {I : Set ℝ}
    (U : ℕ → EnergyIntersection Q I) (W : EnergyIntersection Q I)
    (f : ℕ → SpaceTime d → ℝ) (g : SpaceTime d → ℝ)
    (hf : ∀ n, EnergyIntersection.Represents Q (U n) (f n))
    (hg : EnergyIntersection.Represents Q W g)
    (hv : Tendsto (fun n => (U n).val.1) atTop (𝓝 W.val.1))
    (hm : Tendsto (fun n => mixedLpNorm ⊤ 2 I univ (fun z => f n z - g z))
      atTop (𝓝 (0 : ℝ≥0∞))) : Tendsto U atTop (𝓝 W) := by
  let L₂ : EnergyIntersection Q I →L[ℝ]
      Lp (Lp ℝ 2 (volume : Measure (Space d))) ⊤ (volume.restrict I) :=
    (ContinuousLinearMap.snd ℝ (Lp V 2 (volume.restrict I))
      (Lp (Lp ℝ 2 (volume : Measure (Space d))) ⊤ (volume.restrict I))).comp
      (energyIntersection Q I).subtypeL
  have hsnd n : (U n - W).val.2 = (U n).val.2 - W.val.2 := map_sub L₂ (U n) W
  have he n := EnergyIntersection.mixedNorm_eq Q (U n - W)
    (pivotTesting_rep_sub Q (hf n) hg)
  have hsecond := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hm
  have hsecond' : Tendsto (fun n => ‖(U n - W).val.2‖)
      atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, he, toReal_eNorm, ENNReal.toReal_zero] using hsecond
  have hs : Tendsto (fun n => ‖(U n).val.2 - W.val.2‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hsnd] using hsecond'
  have hsLp : Tendsto (fun n => (U n).val.2) atTop (𝓝 W.val.2) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hs
  apply tendsto_subtype_rng.mpr
  exact hv.prodMk_nhds hsLp

private theorem pivotTesting_inclusion_rep
    {d : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (Q : V →L[ℝ] Lp ℝ 2 (volume : Measure (Space d)))
    (hT : T.inclusion = (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q)
    (w : V) (f : Space d → ℝ)
    (hf : (Q w : Space d → ℝ) =ᵐ[volume] f) :
    (T.inclusion w : Space d → ℝ) =ᵐ[volume.restrict D] f := by
  have he : T.inclusion w = LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D (Q w) :=
    congrArg (fun L : V →L[ℝ] Lp ℝ 2 (volume.restrict D) => L w) hT
  rw [he]
  exact (LpToLpRestrictCLM_coeFn ℝ D (Q w)).trans
    (hf.filter_mono (ae_mono Measure.restrict_le_self))

private theorem pivotTesting_scalar_dual_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (v : V) (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun t => η t * G t v) (volume.restrict I) := by
  have hηLp : MemLp η 2 (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let L : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hG : MemLp (fun t => G t v) 2 (volume.restrict I) :=
    L.comp_memLp' (Lp.memLp G)
  exact memLp_one_iff_integrable.mp (hηLp.mul hG)

private theorem pivotTesting_scalar_pivot_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} (T : HilbertTriple V H)
    (U : Lp H 2 (volume.restrict I)) (v : V)
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun t => η t * T.pivot (U t) v) (volume.restrict I) := by
  have hηLp : MemLp η 2 (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let L : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hU : MemLp (fun t => L (U t)) 2 (volume.restrict I) :=
    L.comp_memLp' (Lp.memLp U)
  exact memLp_one_iff_integrable.mp (hηLp.mul hU)

private theorem pivotTesting_scalar_H_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} (T : HilbertTriple V H) (k : ℝ → H)
    (hk : Integrable k (volume.restrict I)) (v : V)
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun t => η t * T.pivot (k t) v) (volume.restrict I) := by
  have hηLp : MemLp η (⊤ : ℝ≥0∞) (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let L : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hL : MemLp (fun t => L (k t)) 1 (volume.restrict I) :=
    memLp_one_iff_integrable.mpr (L.integrable_comp hk)
  exact memLp_one_iff_integrable.mp (hηLp.mul hL)

private theorem pivotTesting_finite_equation_of_representatives
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (Q : V →L[ℝ] K)
    (I : Set ℝ) (U : Lp H 2 (volume.restrict I))
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ w : V,
      -(∫ t in I, deriv η t * T.pivot (U t) w) =
        (∫ t in I, η t * F₀ t w) + (∫ t in I, η t * T.pivot (k t) w) +
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc w))
    {N : ℕ} (w : Fin N → V) (η : Fin N → ℝ → ℝ)
    (hη : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (η i) ∧ HasCompactSupport (η i) ∧
      tsupport (η i) ⊆ I)
    (v : Lp V 2 (volume.restrict I)) (z : Lp H 2 (volume.restrict I))
    (hv : (v : ℝ → V) =ᵐ[volume.restrict I] (fun t => ∑ i, η i t • w i))
    (hz : (z : ℝ → H) =ᵐ[volume.restrict I]
      (fun t => T.inclusion (∑ i, deriv (η i) t • w i))) :
    -(∫ t in I, ⟪U t, z t⟫_ℝ) =
      (∫ t in I, F₀ t (v t)) + (∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ) +
      F (∑ i, EnergyIntersection.smoothTensor Q I (η i) (hη i).1.continuous
        (hη i).2.1 (w i)) := by
  classical
  have hP i : Integrable (fun t => deriv (η i) t * T.pivot (U t) (w i))
      (volume.restrict I) :=
    pivotTesting_scalar_pivot_integrable T U (w i) (deriv (η i))
      ((contDiff_infty_iff_deriv.mp (hη i).1).2.continuous) (hη i).2.1.deriv
  have hF i := pivotTesting_scalar_dual_integrable F₀ (w i) (η i)
    (hη i).1.continuous (hη i).2.1
  have hK i := pivotTesting_scalar_H_integrable T k hk (w i) (η i)
    (hη i).1.continuous (hη i).2.1
  have hPeq : (fun t => T.pivot (U t) (∑ i, deriv (η i) t • w i)) =
      (fun t => ∑ i, deriv (η i) t * T.pivot (U t) (w i)) := by
    funext t
    simp only [map_sum, map_smul, smul_eq_mul]
  have hFeq : (fun t => F₀ t (∑ i, η i t • w i)) =
      (fun t => ∑ i, η i t * F₀ t (w i)) := by
    funext t
    simp only [map_sum, map_smul, smul_eq_mul]
  have hKeq : (fun t => T.pivot (k t) (∑ i, η i t • w i)) =
      (fun t => ∑ i, η i t * T.pivot (k t) (w i)) := by
    funext t
    simp only [map_sum, map_smul, smul_eq_mul]
  have hf :
      -(∫ t in I, T.pivot (U t) (∑ i, deriv (η i) t • w i)) =
      (∫ t in I, F₀ t (∑ i, η i t • w i)) +
      (∫ t in I, T.pivot (k t) (∑ i, η i t • w i)) +
      F (∑ i, EnergyIntersection.smoothTensor Q I (η i) (hη i).1.continuous
        (hη i).2.1 (w i)) := by
    rw [hPeq, hFeq, hKeq, map_sum]
    rw [integral_finsetSum _ (fun i _ => hP i),
      integral_finsetSum _ (fun i _ => hF i), integral_finsetSum _ (fun i _ => hK i)]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => heq (η i) (hη i).1 (hη i).2.1 (hη i).2.2 (w i))
    simpa only [Finset.sum_add_distrib, Finset.sum_neg_distrib] using hsum
  have htime : (∫ t in I, T.pivot (U t)
      (∑ i, deriv (η i) t • w i)) = ∫ t in I, ⟪U t, z t⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hz] with t ht
    rw [HilbertTriple.pivot_apply, ht]
  have hforcing : (∫ t in I, F₀ t (∑ i, η i t • w i)) = ∫ t in I, F₀ t (v t) :=
    integral_congr_ae (hv.symm.mono fun t ht => congrArg (F₀ t) ht)
  have hforcingH : (∫ t in I, T.pivot (k t) (∑ i, η i t • w i)) =
      ∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [HilbertTriple.pivot_apply, ht]
  rw [htime, hforcing, hforcingH] at hf
  exact hf

/-- Extend a raw compact smooth tensor equation for an arbitrary L² pivot
path to every public weak test. The energy test and its actual derivative
representative are constructed, without a zero-exterior solution path. -/
theorem pivotTensor_publicTest_variational_identity
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
      (_hT : T.inclusion = HsZero.toL2DomainCLM s D)
      (U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (F : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ),
    (∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η) (hc : HasCompactSupport η),
      tsupport η ⊆ Ioo a b → ∀ w : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (U t) w) =
        (∫ t in Ioo a b, η t * F₀ t w) + (∫ t in Ioo a b, η t * T.pivot (k t) w) +
        F (EnergyIntersection.smoothTensor (V := HsZero d s D)
          (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc w)) →
    ∀ (φ φt : SpaceTime d → ℝ), IsWeakTestFunction s (Ioo a b) D φ φt →
    ∃ (v : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
      (z : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (W : ParabolicEnergy d s D (Ioo a b)),
      W.val.1 = v ∧ ParabolicEnergy.Represents W φ ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (z t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      Integrable (fun t => ⟪U t, z t⟫_ℝ) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => F₀ t (v t)) (volume.restrict (Ioo a b)) ∧
      Integrable (fun t => ⟪k t, T.inclusion (v t)⟫_ℝ) (volume.restrict (Ioo a b)) ∧
      -(∫ t in Ioo a b, ⟪U t, z t⟫_ℝ) =
        (∫ t in Ioo a b, F₀ t (v t)) +
        (∫ t in Ioo a b, ⟪k t, T.inclusion (v t)⟫_ℝ) + F W := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro T hT U F₀ k hk F heq φ φt hφ
  let I := Ioo a b
  let Q := parabolicEnergyInclusion d s D
  have hrestrict : T.inclusion =
      (LpToLpRestrictCLM (Space d) ℝ ℝ volume 2 D).comp Q := by
    change T.inclusion = HsZero.toL2DomainCLM s D
    exact hT
  have hinclusion (w : HsZero d s D) :
      T.inclusion w = HsZero.toL2Domain s D w :=
    (congrArg (fun L : HsZero d s D →L[ℝ] Lp ℝ 2 (volume.restrict D) => L w) hT).trans
      (HsZero.toL2DomainCLM_apply s D w)
  obtain ⟨v₀, h, z₀, N, w, η, p⟩ :=
    publicTest_finiteTensor_full_approximation hd hs0 hs1 hab hD hbD hφ
  have hv₀ := p.1
  have hvrep := p.2.1
  have hc := p.2.2.1
  have hrep := p.2.2.2.2.2.1
  have hzrep := p.2.2.2.2.2.2.1
  have hη := p.2.2.2.2.2.2.2.1
  have ht := p.2.2.2.2.2.2.2.2.1
  have prest := p.2.2.2.2.2.2.2.2.2.2
  have hUV := prest.1
  have hUZ := prest.2.1
  have hlimV := prest.2.2.1
  have hlimZ := prest.2.2.2.1
  have hmix := prest.2.2.2.2.2.2.1
  have hunif := prest.2.2.2.2.2.2.2
  let Vn : ℕ → ℝ → HsZero d s D := fun n t => ∑ i, η n i t • w n i
  let Zn : ℕ → ℝ → Lp ℝ 2 (volume.restrict D) :=
    fun n t => HsZero.toL2Domain s D (∑ i, deriv (η n i) t • w n i)
  let Φ : ℕ → SpaceTime d → ℝ :=
    fun n x => ∑ i, η n i x.1 * energyTestRep (w n i) x.2
  let v : Lp (HsZero d s D) 2 (volume.restrict I) := hv₀.toLp v₀
  let z : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I) :=
    (Lp.memLp z₀).toLp (z₀ : ℝ → Lp ℝ 2 (volume.restrict D))
  let vn : ℕ → Lp (HsZero d s D) 2 (volume.restrict I) :=
    fun n => ((hUV n).mono_measure Measure.restrict_le_self).toLp (Vn n)
  let zn : ℕ → Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I) :=
    fun n => ((hUZ n).mono_measure Measure.restrict_le_self).toLp (Zn n)
  have hvlim : Tendsto vn atTop (𝓝 v) :=
    pivotTesting_restricted_l2 measurableSet_Ioo Vn v₀ hUV hv₀ hlimV
  have hzlim : Tendsto zn atTop (𝓝 z) :=
    pivotTesting_restricted_l2 measurableSet_Ioo Zn (z₀ : ℝ → _) hUZ (Lp.memLp z₀) hlimZ
  have hvphys : ∀ᵐ t ∂volume.restrict I,
      (Q (v t) : Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x)) := by
    filter_upwards [hv₀.coeFn_toLp, hvrep] with t htv ht
    change (Q ((hv₀.toLp v₀ : Lp (HsZero d s D) 2 (volume.restrict I)) t) :
      Space d → ℝ) =ᵐ[volume] (fun x => φ (t, x))
    rw [htv]
    exact ht
  have hWex := EnergyIntersection.of_representative (V := HsZero d s D) Q v φ
    hφ.1.1.aestronglyMeasurable hvphys (publicTest_mixedNorms hd hs0 hs1 hab hD hφ).1
  let W : ParabolicEnergy d s D I := Classical.choose hWex
  have hWv : W.val.1 = v := (Classical.choose_spec hWex).1
  have hWrep : ParabolicEnergy.Represents W φ := (Classical.choose_spec hWex).2
  let Wn : ℕ → ParabolicEnergy d s D I := fun n =>
    ∑ i, EnergyIntersection.smoothTensor (V := HsZero d s D) Q I (η n i)
      (hη n i).1.continuous (hη n i).2.1 (w n i)
  have hWnfst n : ((Wn n).val.1 : ℝ → HsZero d s D) =ᵐ[volume.restrict I] Vn n :=
    pivotTesting_sum_fst_ae Q I (w n) (η n)
      (fun i => (hη n i).1.continuous) (fun i => (hη n i).2.1)
  have hWnclass n : (Wn n).val.1 = vn n :=
    Lp.ext ((hWnfst n).trans (((hUV n).mono_measure Measure.restrict_le_self).coeFn_toLp).symm)
  have hWnrep n : ParabolicEnergy.Represents (Wn n) (Φ n) := by
    refine ⟨(ht n).1.1.aestronglyMeasurable, ?_⟩
    filter_upwards [hWnfst n] with t ht₀
    have he : Q ((Wn n).val.1 t) = Q (Vn n t) := congrArg Q ht₀
    have he' : (Q ((Wn n).val.1 t) : Space d → ℝ) =
        (Q (Vn n t) : Space d → ℝ) :=
      congrArg (fun v : Lp ℝ 2 (volume : Measure (Space d)) => (v : Space d → ℝ)) he
    exact (Filter.EventuallyEq.of_eq he').trans
      (energyFiniteTensor_rep hD.measurableSet (w n) (fun i => η n i t))
  have hWlim : Tendsto Wn atTop (𝓝 W) :=
    pivotTesting_energy_tendsto Q Wn W Φ φ hWnrep hWrep
      (by simpa only [hWnclass, hWv] using hvlim) hmix
  have hFlim : Tendsto (fun n => F (Wn n)) atTop (𝓝 (F W)) :=
    F.continuous.tendsto W |>.comp hWlim
  have hhv : h =ᵐ[volume.restrict I] (fun t => T.inclusion (v t)) := by
    filter_upwards [hrep, hvphys] with t ht hvpt
    apply Lp.ext
    have hi : (T.inclusion (v t) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => φ (t, x)) :=
      pivotTesting_inclusion_rep T Q hrestrict (v t) (fun x => φ (t, x)) hvpt
    exact ht.trans hi.symm
  have hmaxEx : ∃ c ∈ Icc a b, IsMaxOn (fun t => ‖h t‖) (Icc a b) c :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hc.norm
  let c : ℝ := Classical.choose hmaxEx
  have hmax : IsMaxOn (fun t => ‖h t‖) (Icc a b) c :=
    (Classical.choose_spec hmaxEx).2
  have hbound : ∀ᵐ t ∂volume.restrict I, ‖h t‖ ≤ ‖h c‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht₀
    exact hmax (Ioo_subset_Icc_self ht₀)
  have hm : AEStronglyMeasurable h (volume.restrict I) :=
    hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hnmeas n : AEStronglyMeasurable
      (fun t => HsZero.toL2Domain s D (Vn n t)) (volume.restrict I) := by
    apply Continuous.aestronglyMeasurable
    apply (HsZero.toL2DomainCLM s D).continuous.comp
    exact continuous_finsetSum _ (fun i _ => (hη n i).1.continuous.smul continuous_const)
  have hninc n : (fun t => T.inclusion (vn n t)) =ᵐ[volume.restrict I]
      (fun t => HsZero.toL2Domain s D (Vn n t)) := by
    have hnraw : (vn n : ℝ → HsZero d s D) =ᵐ[volume.restrict I] Vn n :=
      ((hUV n).mono_measure Measure.restrict_le_self).coeFn_toLp
    exact (hnraw.fun_comp T.inclusion).trans
      (Eventually.of_forall fun t => hinclusion (Vn n t))
  have hKraw := l1_inner_tendsto_of_tendstoUniformlyOn volume measurableSet_Ioo k hk
    (fun n t => HsZero.toL2Domain s D (Vn n t)) h hnmeas ‖h c‖ hbound
    (hunif.mono Ioo_subset_Icc_self)
  have hKn n : (∫ t in I, ⟪k t, T.inclusion (vn n t)⟫_ℝ) =
      ∫ t in I, ⟪k t, HsZero.toL2Domain s D (Vn n t)⟫_ℝ :=
    integral_congr_ae ((hninc n).mono fun t ht₀ => congrArg (fun q => ⟪k t, q⟫_ℝ) ht₀)
  have hKv : (∫ t in I, ⟪k t, h t⟫_ℝ) = ∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ :=
    integral_congr_ae (hhv.mono fun t ht₀ => congrArg (fun q => ⟪k t, q⟫_ℝ) ht₀)
  have hKlim : Tendsto (fun n => ∫ t in I, ⟪k t, T.inclusion (vn n t)⟫_ℝ) atTop
      (𝓝 (∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ)) := by
    have hraw : Tendsto (fun n => ∫ t in I,
        ⟪k t, HsZero.toL2Domain s D (Vn n t)⟫_ℝ) atTop
        (𝓝 (∫ t in I, ⟪k t, h t⟫_ℝ)) := hKraw
    rw [hKv] at hraw
    exact hraw.congr' (Eventually.of_forall fun n => (hKn n).symm)
  have hkTest : Integrable (fun t => ⟪k t, T.inclusion (v t)⟫_ℝ) (volume.restrict I) :=
    (energy_l1H_pairing_bound _ k h hk hm ‖h c‖ hbound).1.congr
      (hhv.mono fun t ht₀ => congrArg (fun q => ⟪k t, q⟫_ℝ) ht₀)
  have heqn n :
      -(∫ t in I, ⟪U t, zn n t⟫_ℝ) =
        (∫ t in I, F₀ t (vn n t)) +
        (∫ t in I, ⟪k t, T.inclusion (vn n t)⟫_ℝ) + F (Wn n) := by
    have hvr : ((vn n : Lp (HsZero d s D) 2 (volume.restrict I)) :
        ℝ → HsZero d s D) =ᵐ[volume.restrict I] Vn n :=
      ((hUV n).mono_measure Measure.restrict_le_self).coeFn_toLp
    have hzr : ((zn n : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I)) :
        ℝ → Lp ℝ 2 (volume.restrict D)) =ᵐ[volume.restrict I]
        (fun t => T.inclusion (∑ i, deriv (η n i) t • w n i)) := by
      have hzraw : (zn n : ℝ → Lp ℝ 2 (volume.restrict D))
          =ᵐ[volume.restrict I] Zn n :=
        ((hUZ n).mono_measure Measure.restrict_le_self).coeFn_toLp
      exact hzraw.trans (Eventually.of_forall fun t =>
        (hinclusion (∑ i, deriv (η n i) t • w n i)).symm)
    exact pivotTesting_finite_equation_of_representatives T Q I U F₀ k hk F heq
      (w n) (η n) (hη n) (vn n) (zn n) hvr hzr
  have htime : Tendsto (fun n => ∫ t in I, ⟪U t, zn n t⟫_ℝ) atTop
      (𝓝 (∫ t in I, ⟪U t, z t⟫_ℝ)) := by
    have hl : Tendsto (fun n => ⟪U, zn n⟫_ℝ) atTop (𝓝 ⟪U, z⟫_ℝ) :=
      (tendsto_const_nhds (x := U)).inner hzlim
    simpa only [L2.inner_def] using hl
  have hforcing : Tendsto (fun n => ∫ t in I, F₀ t (vn n t)) atTop
      (𝓝 (∫ t in I, F₀ t (v t))) := by
    have hl := (dualPairFunctional F₀).continuous.tendsto v |>.comp hvlim
    simpa only [Function.comp_def, dualPairFunctional_apply] using hl
  have hidentity : -(∫ t in I, ⟪U t, z t⟫_ℝ) =
      (∫ t in I, F₀ t (v t)) +
      (∫ t in I, ⟪k t, T.inclusion (v t)⟫_ℝ) + F W :=
    tendsto_nhds_unique htime.neg
      (((hforcing.add hKlim).add hFlim).congr (fun n => (heqn n).symm))
  have hzphysical : ∀ᵐ t ∂volume.restrict I,
      (z t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φt (t, x)) := by
    filter_upwards [(Lp.memLp z₀).coeFn_toLp, hzrep] with t ht₀ ht₁
    change (((Lp.memLp z₀).toLp (z₀ : ℝ → Lp ℝ 2 (volume.restrict D)) :
      Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I)) t : Space d → ℝ)
        =ᵐ[volume.restrict D] (fun x => φt (t, x))
    rw [ht₀]
    exact ht₁
  exact ⟨v, z, W, hWv, hWrep, hzphysical,
    L2.integrable_inner (𝕜 := ℝ) U z, dualPair_integrable F₀ v, hkTest, hidentity⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
