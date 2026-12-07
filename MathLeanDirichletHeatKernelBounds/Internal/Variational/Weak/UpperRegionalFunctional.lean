/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.RegionalEnergyFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing

/-! Regional interaction functionals under an upper kernel bound alone. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open scoped ENNReal

variable {d : ℕ}

/-- Absolute integrability of the actual kernel pairing on the local interaction
region, using only the upper kernel bound. -/
theorem localInteractionPair_integrable_upper {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ) (D U : Set (Space d))
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (g w : Space d → ℝ) (hg : MemLocalEnergy s D U g) (hw : MemHs s w) :
    Integrable (energyIntegrand K t g w)
      ((volume : Measure (Space d × Space d)).restrict (energyInteraction D U)) := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)
  have hGg : MemLp (gagliardoDifference s g) 2 μ :=
    memLp_gagliardo_localInteraction s D U hg.1 hg.2.2
  have hGw : MemLp (gagliardoDifference s w) 2 μ :=
    (((memHs_iff_memLp_gagliardo s w).1 hw).2).mono_measure Measure.restrict_le_self
  have hprod : Integrable
      (fun z : Space d × Space d =>
        gagliardoDifference s g z * gagliardoDifference s w z) μ :=
    hGg.integrable_mul hGw
  have hmaj : Integrable
      (fun z : Space d × Space d =>
        Λ * |gagliardoDifference s g z * gagliardoDifference s w z|) μ :=
    hprod.abs.const_mul Λ
  let g' := hg.1.mk g
  let w' := hw.1.aestronglyMeasurable.aemeasurable.mk w
  have hgpair : ∀ᵐ z ∂μ, g z.1 = g' z.1 ∧ g z.2 = g' z.2 := by
    have h := ae_pair_of_ae_restrict hg.1.ae_eq_mk hg.1.ae_eq_mk
    exact ae_restrict_of_ae_restrict_of_subset
      (show energyInteraction D U ⊆ U ×ˢ U from fun _ hz => hz.1) h
  have hwpair : ∀ᵐ z ∂μ, w z.1 = w' z.1 ∧ w z.2 = w' z.2 := by
    have h := ae_pair_of_ae
      hw.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
      hw.1.aestronglyMeasurable.aemeasurable.ae_eq_mk
    rw [← space_pair_volume_eq_prod] at h
    exact ae_restrict_of_ae h
  have heq : energyIntegrand K t g w =ᵐ[μ] energyIntegrand K t g' w' := by
    filter_upwards [hgpair, hwpair] with z hz hwz
    simp only [energyIntegrand, hz.1, hz.2, hwz.1, hwz.2]
  have hmeas : AEStronglyMeasurable (energyIntegrand K t g w) μ := by
    have hm : Measurable (energyIntegrand K t g' w') := by
      unfold energyIntegrand
      exact (((hg.1.measurable_mk.comp measurable_fst).sub
        (hg.1.measurable_mk.comp measurable_snd)).mul
        ((hw.1.aestronglyMeasurable.aemeasurable.measurable_mk.comp measurable_fst).sub
        (hw.1.aestronglyMeasurable.aemeasurable.measurable_mk.comp measurable_snd))).mul
        hKm.ennreal_toReal
    exact hm.aestronglyMeasurable.congr heq.symm
  apply Integrable.mono hmaj hmeas
  filter_upwards [] with z
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hΛ (abs_nonneg _))]
  exact upperKernel_energyIntegrand_abs_le hΛ t hK g w z

private theorem upperRegional_test_energy_le_norm (s : ℝ) (v : Hs d s) :
    (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ) ≤ ‖v‖ := by
  have hle : (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ≤ ‖v‖ ^ 2 := by
    rw [Hs.norm_sq_eq_energy]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← Real.sqrt_eq_rpow]
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    using Real.sqrt_le_sqrt hle

/-- Cauchy--Schwarz bound for the literal regional pairing under the upper
kernel bound alone. -/
theorem localInteractionPair_bound_upper {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ) (D U : Set (Space d))
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (g : Space d → ℝ) (hg : MemLocalEnergy s D U g) (v : Hs d s) :
    |localInteractionPair K t D U g (Hs.toL2 s v)| ≤
      (Λ / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) * ‖v‖ := by
  let μ : Measure (Space d × Space d) :=
    (volume : Measure (Space d × Space d)).restrict (energyInteraction D U)
  have hGg : MemLp (gagliardoDifference s g) 2 μ :=
    memLp_gagliardo_localInteraction s D U hg.1 hg.2.2
  have hGw : MemLp (gagliardoDifference s (Hs.toL2 s v)) 2 μ := by
    have h := ((memHs_iff_memLp_gagliardo s (Hs.toL2 s v)).1
      (Hs.memHs_rep s v)).2
    exact h.mono_measure Measure.restrict_le_self
  have hprod : Integrable
      (fun z : Space d × Space d =>
        gagliardoDifference s g z * gagliardoDifference s (Hs.toL2 s v) z) μ :=
    hGg.integrable_mul hGw
  have hmaj : Integrable (fun z : Space d × Space d =>
      Λ * |gagliardoDifference s g z| *
        |gagliardoDifference s (Hs.toL2 s v) z|) μ := by
    convert hprod.abs.const_mul Λ using 1
    ext z
    rw [abs_mul]
    ring
  have hraw := localInteractionPair_integrable_upper hΛ t D U hKm hK
    g (Hs.toL2 s v) hg (Hs.memHs_rep s v)
  have hpoint : ∀ᵐ z ∂μ, |energyIntegrand K t g (Hs.toL2 s v) z| ≤
      Λ * |gagliardoDifference s g z| *
        |gagliardoDifference s (Hs.toL2 s v) z| := by
    filter_upwards [] with z
    calc
      |energyIntegrand K t g (Hs.toL2 s v) z| ≤
          Λ * |gagliardoDifference s g z *
            gagliardoDifference s (Hs.toL2 s v) z| :=
        upperKernel_energyIntegrand_abs_le hΛ t hK g (Hs.toL2 s v) z
      _ = Λ * |gagliardoDifference s g z| *
          |gagliardoDifference s (Hs.toL2 s v) z| := by
        rw [abs_mul]
        ring
  have hCS :
      (∫ z : Space d × Space d in energyInteraction D U,
        |gagliardoDifference s g z| *
          |gagliardoDifference s (Hs.toL2 s v) z|) ≤
        (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s D U (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ) := by
    have hGg' : MemLp (gagliardoDifference s g) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGg
    have hGw' : MemLp (gagliardoDifference s (Hs.toL2 s v))
        (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGw
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
      (f := gagliardoDifference s g)
      (g := gagliardoDifference s (Hs.toL2 s v))
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hGg' hGw'
    simp only [Real.norm_eq_abs, one_div] at h
    have hgE := integral_gagliardo_localInteraction_sq s D U g hGg
    have hvE := integral_gagliardo_localInteraction_sq s D U
      (Hs.toL2 s v) hGw
    simp_rw [Real.rpow_two, sq_abs] at h
    rw [hgE, hvE] at h
    simpa only [one_div] using h
  have hvenergy : fractionalEnergy s D U (Hs.toL2 s v) ≤
      fractionalEnergy s Set.univ Set.univ (Hs.toL2 s v) :=
    fractionalEnergy_mono s (Hs.toL2 s v) (Set.subset_univ _) (Set.subset_univ _)
  have hvreal : (fractionalEnergy s D U (Hs.toL2 s v)).toReal ≤
      (fractionalEnergy s Set.univ Set.univ (Hs.toL2 s v)).toReal :=
    ENNReal.toReal_mono (Hs.memHs_rep s v).2.ne hvenergy
  calc
    |localInteractionPair K t D U g (Hs.toL2 s v)| ≤
        (Λ / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ) := by
      rw [localInteractionPair, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc
        _ ≤ (1 / 2 : ℝ) * (Λ *
            (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) *
            (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
          calc
            |∫ z in energyInteraction D U,
                energyIntegrand K t g (Hs.toL2 s v) z| ≤
                ∫ z in energyInteraction D U,
                  |energyIntegrand K t g (Hs.toL2 s v) z| :=
              abs_integral_le_integral_abs
            _ ≤ ∫ z in energyInteraction D U,
                Λ * |gagliardoDifference s g z| *
                  |gagliardoDifference s (Hs.toL2 s v) z| :=
              integral_mono_ae hraw.abs hmaj hpoint
            _ = Λ * ∫ z in energyInteraction D U,
                |gagliardoDifference s g z| *
                  |gagliardoDifference s (Hs.toL2 s v) z| := by
              rw [show (fun z : Space d × Space d =>
                  Λ * |gagliardoDifference s g z| *
                    |gagliardoDifference s (Hs.toL2 s v) z|) =
                  (fun z => Λ * (|gagliardoDifference s g z| *
                    |gagliardoDifference s (Hs.toL2 s v) z|)) by
                    ext z; ring,
                integral_const_mul]
            _ ≤ Λ * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) *
                (fractionalEnergy s D U (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ) := by
              convert mul_le_mul_of_nonneg_left hCS hΛ using 1
              ring
            _ ≤ Λ * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) *
                (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal ^ (1 / 2 : ℝ) := by
              apply mul_le_mul_of_nonneg_left
              · exact Real.rpow_le_rpow (ENNReal.toReal_nonneg) hvreal (by norm_num)
              · exact mul_nonneg hΛ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (upperRegional_test_energy_le_norm s v)
      (mul_nonneg (div_nonneg hΛ (by norm_num))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))

/-- Additivity of the literal regional pairing under an upper kernel bound. -/
theorem localInteractionPair_add_right_upper {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ) (D U : Set (Space d))
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (g : Space d → ℝ) (hg : MemLocalEnergy s D U g) (v w : Hs d s) :
    localInteractionPair K t D U g (Hs.toL2 s (v + w)) =
      localInteractionPair K t D U g (Hs.toL2 s v) +
        localInteractionPair K t D U g (Hs.toL2 s w) := by
  have hrep : (Hs.toL2 s (v + w) : Space d → ℝ) =ᵐ[volume]
      (fun x => Hs.toL2 s v x + Hs.toL2 s w x) := Lp.coeFn_add _ _
  have hpair := ae_pair_of_ae hrep hrep
  rw [← space_pair_volume_eq_prod] at hpair
  have heq : energyIntegrand K t g (Hs.toL2 s (v + w)) =ᵐ[
      volume.restrict (energyInteraction D U)]
      (fun z => energyIntegrand K t g (Hs.toL2 s v) z +
        energyIntegrand K t g (Hs.toL2 s w) z) := by
    filter_upwards [ae_restrict_of_ae hpair] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
    ring
  have hv := localInteractionPair_integrable_upper hΛ t D U hKm hK g
    (Hs.toL2 s v) hg (Hs.memHs_rep s v)
  have hw := localInteractionPair_integrable_upper hΛ t D U hKm hK g
    (Hs.toL2 s w) hg (Hs.memHs_rep s w)
  simp only [localInteractionPair]
  rw [integral_congr_ae heq, integral_add hv hw]
  ring

/-- The upper-only regional pairing as a continuous functional on global Hˢ. -/
def localInteractionFunctionalUpper {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ) (D U : Set (Space d))
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (g : Space d → ℝ) (hg : MemLocalEnergy s D U g) : Hs d s →L[ℝ] ℝ := by
  let F : Hs d s →ₗ[ℝ] ℝ := {
    toFun := fun v => localInteractionPair K t D U g (Hs.toL2 s v)
    map_add' := localInteractionPair_add_right_upper hΛ t D U hKm hK g hg
    map_smul' := fun c v => localInteractionPair_smul_right K t c D U g v }
  exact F.mkContinuous ((Λ / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ))
    (fun v => localInteractionPair_bound_upper hΛ t D U hKm hK g hg v)

@[simp] theorem localInteractionFunctionalUpper_apply {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ) (D U : Set (Space d))
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (g : Space d → ℝ) (hg : MemLocalEnergy s D U g) (v : Hs d s) :
    localInteractionFunctionalUpper hΛ t D U hKm hK g hg v =
      localInteractionPair K t D U g (Hs.toL2 s v) := rfl

/-- Uniform operator norm bound with the literal one-half normalization. -/
theorem localInteractionFunctionalUpper_norm_le {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ) (D U : Set (Space d))
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (g : Space d → ℝ) (hg : MemLocalEnergy s D U g) :
    ‖localInteractionFunctionalUpper hΛ t D U hKm hK g hg‖ ≤
      (Λ / 2) * (fractionalEnergy s D U g).toReal ^ (1 / 2 : ℝ) := by
  apply (localInteractionFunctionalUpper hΛ t D U hKm hK g hg).opNorm_le_bound
    (mul_nonneg (div_nonneg hΛ (by norm_num))
      (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  exact fun v => localInteractionPair_bound_upper hΛ t D U hKm hK g hg v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
