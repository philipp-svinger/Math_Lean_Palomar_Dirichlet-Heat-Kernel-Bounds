/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperRegionalTimeFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms

/-! The time-dependent interaction of exterior data with zero-exterior tests
under an upper kernel bound alone. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem upperInteractionLift_localEnergy_ae
    {d : ℕ} (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (g : SpaceTime d → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp g 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => g (t, x))) < ∞) :
    ∀ᵐ t ∂volume.restrict I,
      MemLocalEnergy s D univ (fun x => g (t, x)) := by
  let V : SpaceTime d → ℝ := hg.mk g
  have hV : Measurable V := hg.measurable_mk
  have heq : g =ᵐ[volume.restrict (I ×ˢ univ)] V := hg.ae_eq_mk
  have hsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => g (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict heq
  have hVL2 : MemLp V 2 (volume.restrict (I ×ˢ D)) := hL2.ae_eq
    (heq.filter_mono (ae_mono (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl)))
  have hL2sec : ∀ᵐ t ∂volume.restrict I,
      MemLp (fun x => V (t, x)) 2 (volume.restrict D) := by
    have hi := hVL2.integrable_sq
    rw [spacetime_restrict_eq_prod] at hi
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq
      ((hV.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)).mpr ht
  have hEm : Measurable (fun t : ℝ =>
      fractionalEnergy s D univ (fun x => V (t, x))) := by
    unfold fractionalEnergy
    have hm : Measurable (fun z : ℝ × Space d × Space d =>
        ENNReal.ofReal ((V (z.1, z.2.1) - V (z.1, z.2.2)) ^ 2 /
          ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) + 2 * s))) := by
      fun_prop
    exact hm.lintegral_prod_right
  have hEEq : (fun t => fractionalEnergy s D univ
      (fun x => V (t, x))) =ᵐ[volume.restrict I]
      (fun t => fractionalEnergy s D univ (fun x => g (t, x))) := by
    filter_upwards [hsec] with t ht
    exact fractionalEnergy_congr_ae s D univ ht.symm
  have hVE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => V (t, x))) < ∞ := by
    rw [lintegral_congr_ae hEEq]
    exact hE
  have hVsection (t : ℝ) : Measurable (fun x : Space d => V (t, x)) :=
    hV.comp (measurable_const.prodMk measurable_id)
  filter_upwards [hsec, hL2sec, ae_lt_top hEm hVE.ne] with t ht hLt hEt
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using
      ((hVsection t).aestronglyMeasurable.congr ht.symm).aemeasurable
  · exact hLt.ae_eq (ae_restrict_of_ae ht.symm)
  · rw [fractionalEnergy_congr_ae s D univ ht]
    exact hEt

private theorem upperInteractionLift_section_pair_integrable
    {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (t : ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (g : Space d → ℝ) (hg : MemLocalEnergy s D univ g)
    (v : HsZero d s D) :
    Integrable (energyIntegrand K t g (Hs.toL2 s (v : Hs d s)))
      (volume : Measure (Space d × Space d)) := by
  have hKm_t : Measurable (fun z : Space d × Space d => K t z.1 z.2) := by
    exact hKm.comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
  exact localEnergy_supported_pair_integrable_upper D hD hΛ t hKm_t (hK t)
    g (Hs.toL2 s (v : Hs d s)) hg (Hs.memHs_rep s (v : Hs d s))
    (HsZero.exterior_ae_zero s D v)

private theorem upperInteractionLift_section_pair_eq_energyForm
    {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (t : ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (g : Space d → ℝ) (hg : MemLocalEnergy s D univ g)
    (v : HsZero d s D) :
    localInteractionPair K t D univ g (Hs.toL2 s (v : Hs d s)) =
      energyForm K t g (Hs.toL2 s (v : Hs d s)) := by
  have hint := upperInteractionLift_section_pair_integrable
    hΛ hKm hK t D hD g hg v
  have hform : energyForm K t g (Hs.toL2 s (v : Hs d s)) =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand K t g (Hs.toL2 s (v : Hs d s)) z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hint]
    rfl
  have hregion :
      (∫ z in energyInteraction D univ,
        energyIntegrand K t g (Hs.toL2 s (v : Hs d s)) z) =
      ∫ z : Space d × Space d,
        energyIntegrand K t g (Hs.toL2 s (v : Hs d s)) z := by
    simpa using (localEnergy_near_ambient_eq_interaction K t D univ g
      (Hs.toL2 s (v : Hs d s)) (HsZero.exterior_ae_zero s D v)).symm
  calc
    localInteractionPair K t D univ g (Hs.toL2 s (v : Hs d s)) =
        (1 / 2 : ℝ) * ∫ z in energyInteraction D univ,
          energyIntegrand K t g (Hs.toL2 s (v : Hs d s)) z := rfl
    _ = (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand K t g (Hs.toL2 s (v : Hs d s)) z :=
      congrArg (fun r : ℝ => (1 / 2 : ℝ) * r) hregion
    _ = energyForm K t g (Hs.toL2 s (v : Hs d s)) := hform.symm

private theorem upperInteraction_dual_lp_sq_bound
    {X : Type*} [NormedAddCommGroup X]
    (I : Set ℝ) (G : Lp X 2 (volume.restrict I))
    (E : ℝ → ℝ≥0∞) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂volume.restrict I,
      ‖G t‖ ≤ C * (E t).toReal ^ (1 / 2 : ℝ)) :
    ‖G‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal C ^ (2 : ℕ) * ∫⁻ t in I, E t := by
  have hp : ∀ᵐ t ∂volume.restrict I,
      ‖G t‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal C ^ (2 : ℕ) * E t := by
    filter_upwards [hbound] with t ht
    have hs : ‖G t‖ ^ 2 ≤ C ^ 2 * (E t).toReal := by
      calc
        _ ≤ (C * (E t).toReal ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr
        _ = C ^ 2 * (E t).toReal := by
          rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt ENNReal.toReal_nonneg]
    calc
      _ = ENNReal.ofReal (‖G t‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (C ^ 2 * (E t).toReal) := ENNReal.ofReal_le_ofReal hs
      _ = ENNReal.ofReal C ^ (2 : ℕ) * ENNReal.ofReal (E t).toReal := by
        rw [ENNReal.ofReal_mul (sq_nonneg C), ENNReal.ofReal_pow hC]
      _ ≤ _ := by
        gcongr
        exact ENNReal.ofReal_toReal_le
  have hn := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal))
    (by norm_num) (Lp.aestronglyMeasurable G)
  norm_num at hn
  rw [← Lp.eNorm_def G] at hn
  calc
    _ = ∫⁻ t in I, ‖G t‖ₑ ^ (2 : ℕ) := hn
    _ ≤ ∫⁻ t in I, ENNReal.ofReal C ^ (2 : ℕ) * E t := lintegral_mono_ae hp
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

/-- Under a measurable upper kernel bound, finite interaction energy of the lift gives an
L²-in-time energy-dual path. On a common full-measure time set it acts by `energyForm` on every
zero-exterior test. -/
theorem interactionLift_timeFunctional_upper
    {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (I : Set ℝ) (D : Set (Space d)) (hD : MeasurableSet D)
    (g : SpaceTime d → ℝ)
    (hg : AEStronglyMeasurable g (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp g 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D univ
      (fun x => g (t, x))) < ∞) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I),
      ∃ G₀ : ℝ → (HsZero d s D →L[ℝ] ℝ),
        StronglyMeasurable G₀ ∧
        (G : ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[volume.restrict I] G₀ ∧
        (∀ᵐ t ∂volume.restrict I,
          (∀ v : HsZero d s D,
            G t v = energyForm K t (fun x => g (t, x))
              (Hs.toL2 s (v : Hs d s))) ∧
          (∀ v : HsZero d s D,
            Integrable
              (energyIntegrand K t (fun x => g (t, x))
                (Hs.toL2 s (v : Hs d s)))
              (volume : Measure (Space d × Space d))) ∧
          ‖G t‖ ≤ (Λ / 2) *
            (fractionalEnergy s D univ (fun x => g (t, x))).toReal ^
              (1 / 2 : ℝ)) ∧
        ‖G‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (Λ / 2) ^ (2 : ℕ) *
          ∫⁻ t in I, fractionalEnergy s D univ (fun x => g (t, x)) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let j : HsZero d s D →L[ℝ] Hs d s := (HsZero d s D).subtypeL
  let htime := localInteractionTimeFunctional_upper
    hΛ hKm hK I D univ g hg hL2 hE
  let F : Lp (Hs d s →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose htime
  let hF := (Classical.choose_spec (Classical.choose_spec htime)).2.2
  let P : (Hs d s →L[ℝ] ℝ) →L[ℝ] (HsZero d s D →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (HsZero d s D) (Hs d s) ℝ).flip j
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := P.compLp F
  let F₀ : ℝ → (Hs d s →L[ℝ] ℝ) := Classical.choose (Classical.choose_spec htime)
  let G₀ : ℝ → (HsZero d s D →L[ℝ] ℝ) := fun t => P (F₀ t)
  have hG₀ : StronglyMeasurable G₀ := P.continuous.comp_stronglyMeasurable
    (Classical.choose_spec (Classical.choose_spec htime)).1
  have hGae : (G : ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[volume.restrict I] G₀ := by
    filter_upwards [P.coeFn_compLp F,
      (Classical.choose_spec (Classical.choose_spec htime)).2.1] with t hP hF₀
    exact hP.trans (congrArg P hF₀)
  have hGpoint : ∀ᵐ t ∂volume.restrict I, G t = P (F t) :=
    P.coeFn_compLp F
  have hLoc := upperInteractionLift_localEnergy_ae s I D g hg hL2 hE
  have hjnorm : ‖j‖ ≤ 1 := by
    simpa only [j] using Submodule.norm_subtypeL_le (HsZero d s D)
  have hnormPoint : ∀ᵐ t ∂volume.restrict I,
      ‖G t‖ ≤ (Λ / 2) *
        (fractionalEnergy s D univ (fun x => g (t, x))).toReal ^ (1 / 2 : ℝ) := by
    filter_upwards [hGpoint, hF] with t hGt hFt
    have hn : ‖G t‖ ≤ ‖F t‖ := by
      calc
        _ = ‖(F t).comp j‖ := congrArg norm hGt
        _ ≤ ‖F t‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le (F t) j
        _ ≤ ‖F t‖ * 1 := mul_le_mul_of_nonneg_left hjnorm (norm_nonneg (F t))
        _ = ‖F t‖ := mul_one _
    exact hn.trans hFt.2
  have hnormLp := upperInteraction_dual_lp_sq_bound I G
    (fun t => fractionalEnergy s D univ (fun x => g (t, x))) (Λ / 2)
    (div_nonneg hΛ (by norm_num)) hnormPoint
  refine ⟨G, G₀, hG₀, hGae, ?_, hnormLp⟩
  filter_upwards [hGpoint, hF, hLoc] with t hGt hFt hLt
  have hnorm : ‖G t‖ ≤ ‖F t‖ := by
    calc
      ‖G t‖ = ‖P (F t)‖ := congrArg (fun L : HsZero d s D →L[ℝ] ℝ => ‖L‖) hGt
      _ = ‖(F t).comp j‖ := rfl
      _ ≤ ‖F t‖ * ‖j‖ := ContinuousLinearMap.opNorm_comp_le (F t) j
      _ ≤ ‖F t‖ * 1 := mul_le_mul_of_nonneg_left hjnorm (norm_nonneg (F t))
      _ = ‖F t‖ := mul_one _
  refine ⟨?_, ?_, ?_⟩
  · intro v
    calc
      G t v = P (F t) v := congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) hGt
      _ = F t (j v) := rfl
      _ = localInteractionPair K t D univ (fun x => g (t, x))
          (Hs.toL2 s (j v : Hs d s)) := hFt.1 (j v)
      _ = energyForm K t (fun x => g (t, x))
          (Hs.toL2 s (v : Hs d s)) := by
        simpa only [j, Submodule.subtypeL_apply] using
          upperInteractionLift_section_pair_eq_energyForm hΛ hKm hK t D hD
            (fun x => g (t, x)) hLt v
  · intro v
    exact upperInteractionLift_section_pair_integrable hΛ hKm hK t D hD
      (fun x => g (t, x)) hLt v
  · exact hnorm.trans hFt.2

end MathLeanDirichletHeatKernelBounds.Internal.Variational
