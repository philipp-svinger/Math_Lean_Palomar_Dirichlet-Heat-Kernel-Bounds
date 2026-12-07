/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.AllDimensionParabolicForcing

/-! Mixed-forcing estimates for zero-exterior representatives in every positive dimension. See the
local energy argument in `DirichletHeatKernelBounds.tex`, lines 579–647. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A represented HsZero path vanishes jointly a.e. outside any enclosing ball.
No boundary density or regularity of D is used. -/
theorem all_dimension_parabolicEnergy_representative_zero_exterior
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (U : ParabolicEnergy d s D I) (w : SpaceTime d → ℝ)
    (hw : ParabolicEnergy.Represents U w)
    (x₀ : Space d) (R : ℝ) (hDB : D ⊆ Metric.ball x₀ R) :
    w =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let W : SpaceTime d → ℝ := hw.1.mk w
  have hW : Measurable W := hw.1.measurable_mk
  have he : w =ᵐ[volume.restrict (I ×ˢ univ)] W := hw.1.ae_eq_mk
  have hslices : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict he
  have hWzero : W =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 := by
    rw [spacetime_restrict_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hW measurable_const)).2
    filter_upwards [hw.2, hslices] with t ht hwt
    change (Hs.toL2 s (U.val.1 t : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => w (t, x)) at ht
    have hrep : (Hs.toL2 s (U.val.1 t : Hs d s) : Space d → ℝ)
        =ᵐ[volume.restrict (Metric.ball x₀ R)ᶜ] (fun x => W (t, x)) :=
      (ht.trans hwt).filter_mono (ae_mono Measure.restrict_le_self)
    have hzero : (Hs.toL2 s (U.val.1 t : Hs d s) : Space d → ℝ)
        =ᵐ[volume.restrict (Metric.ball x₀ R)ᶜ] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (compl_subset_compl.mpr hDB) (HsZero.exterior_ae_zero s D (U.val.1 t))
    exact hrep.symm.trans hzero
  have heOutside := he.filter_mono (ae_mono
    (Measure.restrict_mono
      (prod_mono_right (subset_univ ((Metric.ball x₀ R)ᶜ))) le_rfl))
  exact heOutside.trans hWzero

private theorem all_dimension_energy_version {d : ℕ} {s : ℝ} {I : Set ℝ}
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

/-- The full strict-range estimate holds for actual a.e. strongly measurable
zero-exterior energy representatives in every positive dimension.
Both infinite source exponents are allowed and the source norm is retained. -/
theorem all_dimension_mixedForcing_representative_scaled_bound {d : ℕ} {s : ℝ}
    (hs : 0 < s ∧ s < 1) (hdNat : 0 < d)
    (q q' r r' : ℝ≥0∞) [ENNReal.HolderConjugate q q']
    [ENNReal.HolderConjugate r r']
    (hforcing : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 < R → ∀ (t₀ : ℝ) (x₀ : Space d)
      (D : Set (Space d)), D ⊆ Metric.ball x₀ R →
      ∀ f w : SpaceTime d → ℝ,
      let I := Ioo (t₀ - R ^ (2 * s)) t₀
      AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
      AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) →
      mixedLpNorm q r I D f < ∞ → mixedLpNorm ∞ 2 I univ w < ∞ →
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ →
      w =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 →
      Integrable (fun z => f z * w z) (volume.restrict (I ×ˢ D)) ∧
      |∫ z in I ×ˢ D, f z * w z| ≤
        ε * ((mixedLpNorm ∞ 2 I univ w).toReal ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal) +
        C * R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I D f).toReal ^ 2 := by
  obtain ⟨C, hC, hb⟩ := all_dimension_parabolic_forcing_pairing s hs hdNat q q' r r' hforcing ε hε
  refine ⟨C, hC, ?_⟩
  intro R hR t₀ x₀ D hDB f w I hf hw hfN hA hE hzero
  obtain ⟨W, hW, he, hN, heE⟩ := all_dimension_energy_version (s := s) w hw
  have hfN' := mixedLpNorm_congr_ae q r I D hf.ae_eq_mk
  have heOutside := he.filter_mono (ae_mono
    (Measure.restrict_mono
      (prod_mono_right (subset_univ ((Metric.ball x₀ R)ᶜ))) le_rfl))
  have hWzero : W =ᵐ[volume.restrict (I ×ˢ (Metric.ball x₀ R)ᶜ)] 0 :=
    heOutside.symm.trans hzero
  obtain ⟨hi, hbound⟩ := hb R hR t₀ x₀ D hDB (hf.mk f) W hf.measurable_mk hW
    (hfN' ▸ hfN) (hN ▸ hA) (heE ▸ hE) hWzero
  have heD := he.filter_mono (ae_mono
    (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl))
  have hp : (fun z => f z * w z) =ᵐ[volume.restrict (I ×ˢ D)]
      (fun z => hf.mk f z * W z) := by
    filter_upwards [hf.ae_eq_mk, heD] with z hz hwz
    rw [hz, hwz]
  refine ⟨hi.congr hp.symm, ?_⟩
  rw [integral_congr_ae hp, hN, heE, hfN']
  exact hbound

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
