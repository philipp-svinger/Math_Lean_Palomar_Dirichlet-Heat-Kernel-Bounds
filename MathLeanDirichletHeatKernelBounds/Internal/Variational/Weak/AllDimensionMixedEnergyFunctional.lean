/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AllDimensionMixedForcing

/-! Genuine mixed-source functionals on actual zero-exterior parabolic energy
paths in every positive dimension. Exterior vanishing is derived internally. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- An actual HsZero-valued path representative vanishes jointly a.e. outside any enclosing ball.
No boundary density or regularity of D is used. -/
theorem all_dimension_HsZero_path_representative_zero_exterior
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (v : ℝ → HsZero d s D) (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => w (t, x)))
    (x₀ : Space d) (R : ℝ) (hDB : D ⊆ Metric.ball x₀ R) :
    w =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let W : SpaceTime d → ℝ := hw.mk w
  have hW : Measurable W := hw.measurable_mk
  have he : w =ᵐ[volume.restrict (I ×ˢ univ)] W := hw.ae_eq_mk
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict he
  have hWzero : W =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 := by
    rw [spacetime_restrict_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hW measurable_const)).2
    filter_upwards [hrep, hslices] with t ht hwt
    change (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => w (t, x)) at ht
    have hrep : (Hs.toL2 s (v t : Hs d s) : Space d → ℝ)
        =ᵐ[volume.restrict (Metric.ball x₀ R)ᶜ] (fun x => W (t, x)) :=
      (ht.trans hwt).filter_mono (ae_mono Measure.restrict_le_self)
    have hzero : (Hs.toL2 s (v t : Hs d s) : Space d → ℝ)
        =ᵐ[volume.restrict (Metric.ball x₀ R)ᶜ] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (compl_subset_compl.mpr hDB) (HsZero.exterior_ae_zero s D (v t))
    exact hrep.symm.trans hzero
  have heOutside := he.filter_mono (ae_mono
    (Measure.restrict_mono
      (prod_mono_right (subset_univ ((Metric.ball x₀ R)ᶜ))) le_rfl))
  exact heOutside.trans hWzero

private theorem all_dimension_functional_energy_version {d : ℕ} {s : ℝ} {I : Set ℝ}
    (w : SpaceTime d → ℝ)
    (hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ))) :
    ∃ W : SpaceTime d → ℝ, Measurable W ∧
      w =ᵐ[volume.restrict (I ×ˢ univ)] W ∧
      mixedLpNorm ∞ 2 I univ w = mixedLpNorm ∞ 2 I univ W ∧
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) =
        ∫⁻ t in I, fractionalEnergy s univ univ (fun x => W (t, x)) := by
  refine ⟨hw.mk w, hw.measurable_mk, hw.ae_eq_mk,
    mixedLpNorm_congr_ae ∞ 2 I univ hw.ae_eq_mk, ?_⟩
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => hw.mk w (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  apply lintegral_congr_ae
  filter_upwards [hslices] with t ht
  exact fractionalEnergy_congr_ae s univ univ ht

/-- Linear energy-functional estimate, as opposed to an L²-time V* norm
estimate. It applies to every represented L²(V) path with finite L∞(L²)
norm; no derivative, weak equation, or assumed forcing conclusion is used. -/
theorem all_dimension_mixedForcing_energyPairing {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 0 < d)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R →
      ∀ (f w : SpaceTime d → ℝ) (v : ℝ → HsZero d s D),
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm q r I D f < ∞ → mixedLpNorm ∞ 2 I univ w < ∞ →
      MemLp v 2 (volume.restrict I) →
      (∀ᵐ t ∂volume.restrict I,
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => w (t, x))) →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      ‖∫ z in I ×ˢ D, f z * w z‖ₑ ≤
        (mixedLpNorm q r I D f * ENNReal.ofReal
          (C * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q))) *
          (mixedLpNorm ∞ 2 I univ w +
            ENNReal.ofReal (∫ t in I, ‖v t‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := all_dimension_parabolic_forcing_cylinder_bound s hs hd q q' r r' hforcing
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hDB f w v I hf hw hfN hA hv hrep
  have hEn := energyPath_integratedEnergy_le v hv w hrep
  have hE := lt_of_le_of_lt hEn ENNReal.ofReal_lt_top
  obtain ⟨W, hW, he, hN, heE⟩ := all_dimension_functional_energy_version (s := s) w hw
  have hfN' := mixedLpNorm_congr_ae q r I D hf.ae_eq_mk
  have hwzero := all_dimension_HsZero_path_representative_zero_exterior
    v w hw hrep x₀ R hDB
  have heOutside := he.filter_mono (ae_mono
    (Measure.restrict_mono
      (prod_mono_right (subset_univ ((Metric.ball x₀ R)ᶜ))) le_rfl))
  have hWzero : W =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 :=
    heOutside.symm.trans hwzero
  obtain ⟨hdual, hbound⟩ := hb R hR t₀ x₀ D hDB W hW (hN ▸ hA) (heE ▸ hE) hWzero
  have hi := integrableOn_mul_of_mixedLpNorm q q' r r' I D (hf.mk f) W
    hf.measurable_mk hW (hfN' ▸ hfN) hdual
  have heD := he.filter_mono (ae_mono
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
  have hp : (fun z => f z * w z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => hf.mk f z * W z) := by
    filter_upwards [hf.ae_eq_mk, heD] with z hz hwz
    rw [hz, hwz]
  refine ⟨hi.congr hp.symm, ?_⟩
  have hpair := ((eNorm_integral_le_lintegral_eNorm _).trans
    (mixedLpNorm_holder q q' r r' I D (hf.mk f) W hf.measurable_mk hW
      (hfN' ▸ hfN) hdual)).trans (mul_le_mul' le_rfl hbound)
  rw [← hfN', ← hN, ← heE, ← integral_congr_ae hp, ← mul_assoc] at hpair
  exact hpair.trans (mul_le_mul' le_rfl (add_le_add le_rfl
    (ENNReal.rpow_le_rpow hEn (show (0 : ℝ) ≤ 1 / 2 by norm_num))))

/-- A genuine strict mixed source defines a continuous linear functional on
the full compatible L∞(L²) ∩ L²(HsZero) energy space. Its value is the absolute
source integral for every measurable representative. The original mixed norm
and both infinite exponents are retained; no L²-time dual bound is asserted. -/
theorem all_dimension_mixedForcing_energyFunctional {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hd : 0 < d)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R → ∀ f : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      mixedLpNorm q r I D f < ∞ →
      ∃ F : ParabolicEnergy d s D I →L[ℝ] ℝ,
        ‖F‖ ≤ C * R ^ ((d : ℝ) / 2 + 2 * s -
          (d : ℝ) * invExponent r - 2 * s * invExponent q) *
            (mixedLpNorm q r I D f).toReal ∧
        ∀ (u : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ),
          ParabolicEnergy.Represents u w →
          Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
          F u = ∫ z in I ×ˢ D, f z * w z := by
  obtain ⟨C, hC, hb⟩ := all_dimension_mixedForcing_energyPairing hs hd q q' r r' hforcing
  refine ⟨2 * C, by positivity, ?_⟩
  intro R hR t₀ x₀ D hDB f I hf hfN
  let Q := parabolicEnergyInclusion d s D
  let A := C * R ^ ((d : ℝ) / 2 + 2 * s -
    (d : ℝ) * invExponent r - 2 * s * invExponent q)
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.rpow_pos_of_pos hR _).le
  obtain ⟨F, hF, hval⟩ := EnergyIntersection.sourceFunctional_of_energyPairing
    (d := d) (V := HsZero d s D) (I := I) Q D f
    (mixedLpNorm q r I D f * ENNReal.ofReal A)
    (ENNReal.mul_ne_top hfN.ne ENNReal.ofReal_ne_top) (by
      intro w v hw hN hv hrep
      exact hb R hR t₀ x₀ D hDB f w v hf hw hfN hN hv hrep)
  refine ⟨F, hF.trans_eq ?_, hval⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]
  dsimp [A]
  ring


end MathLeanDirichletHeatKernelBounds.Internal.Variational
