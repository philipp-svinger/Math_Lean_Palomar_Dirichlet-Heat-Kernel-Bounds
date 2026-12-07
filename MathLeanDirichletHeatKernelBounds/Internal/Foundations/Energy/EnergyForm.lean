/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergySpace

/-! Absolute integrability and estimates for the public spatial bilinear form. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set

variable {d : ℕ}

/-- The actual, unnormalized integrand in the public iterated form. -/
def energyIntegrand (K : Kernel d) (t : ℝ) (v w : Space d → ℝ)
    (z : Space d × Space d) : ℝ :=
  (v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal

private theorem difference_product_identity (s : ℝ) (v w : Space d → ℝ)
    (z : Space d × Space d) :
    (v z.1 - v z.2) * (w z.1 - w z.2) =
      gagliardoDifference s v z * gagliardoDifference s w z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
  by_cases h : z.1 = z.2
  · simp [h, gagliardoDifference]
  · have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have hp : 0 < ‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s) :=
      Real.rpow_pos_of_pos hn _
    rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
        (‖z.1 - z.2‖ ^ (((d : ℝ) / 2) + s)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn)]; congr 1; ring]
    simp only [gagliardoDifference]
    field_simp

private theorem realKernel_weight_le (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (z : Space d × Space d) :
    realKernel K t z.1 z.2 * ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤ Λ := by
  by_cases h : z.1 = z.2
  · have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
    simpa [h, realKernel] using hΛ
  · have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
      Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
    have hu := (realKernel_bounds hK hlambda hLambda t h).2
    exact (mul_le_mul_of_nonneg_right hu hp.le).trans_eq (div_mul_cancel₀ Λ hp.ne')

private theorem realKernel_integrand_bound (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t : ℝ) (v w : Space d → ℝ) (z : Space d × Space d) :
    |(v z.1 - v z.2) * (w z.1 - w z.2) * realKernel K t z.1 z.2| ≤
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
  rw [difference_product_identity s v w z]
  have hn := realKernel_nonneg (K := K) t z.1 z.2
  have hp : 0 ≤ ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_nonneg (norm_nonneg _) _
  calc
    _ = (|gagliardoDifference s v z| * |gagliardoDifference s w z|) *
        (realKernel K t z.1 z.2 * ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hp]
      ring
    _ ≤ (|gagliardoDifference s v z| * |gagliardoDifference s w z|) * Λ :=
      mul_le_mul_of_nonneg_left (realKernel_weight_le hK hlambda hLambda t z)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by ring

/-- Under ellipticity and two concrete `Hˢ` hypotheses, the public integrand is integrable. -/
theorem energyIntegrand_integrable (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w) :
    Integrable (energyIntegrand K t v w)
      (volume : Measure (Space d × Space d)) := by
  let μ : Measure (Space d × Space d) := volume
  have hGv := ((memHs_iff_memLp_gagliardo s v).1 hv).2
  have hGw := ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hprod : Integrable (fun z : Space d × Space d =>
      gagliardoDifference s v z * gagliardoDifference s w z) μ :=
    hGv.integrable_mul hGw
  have hmaj : Integrable (fun z : Space d × Space d =>
      Λ * |gagliardoDifference s v z * gagliardoDifference s w z|) μ :=
    hprod.abs.const_mul Λ
  have hmeas : AEStronglyMeasurable (energyIntegrand K t v w) μ := by
    have hv' := hv.1.aestronglyMeasurable.aemeasurable
    have hw' := hw.1.aestronglyMeasurable.aemeasurable
    change AEStronglyMeasurable (energyIntegrand K t v w)
      (volume : Measure (Space d × Space d))
    rw [space_pair_volume_eq_prod]
    change AEStronglyMeasurable (fun z : Space d × Space d =>
      (v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal) _
    exact (((hv'.comp_fst.sub hv'.comp_snd).mul
      (hw'.comp_fst.sub hw'.comp_snd)).mul
      (kernel_toReal_measurable_fixedTime hK t).aemeasurable).aestronglyMeasurable
  apply Integrable.mono hmaj hmeas
  filter_upwards [realKernel_ae_eq (K := K) hd t] with z hz
  change ‖(v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal‖ ≤ _
  rw [← hz, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| :=
      realKernel_integrand_bound hK hlambda hLambda t v w z
    _ = _ := by
      simp only [abs_mul, abs_abs, abs_of_nonneg (le_trans hlambda.le hLambda)]
      ring

/-- Fubini identifies the product-volume integral with the public iterated form. -/
theorem energyForm_eq_productIntegral (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w) :
    energyForm K t v w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t v w z := by
  unfold energyForm
  rw [integral_space_pair_eq_iterated (energyIntegrand K t v w)
    (energyIntegrand_integrable hd hK hlambda hLambda t v w hv hw)]
  rfl

/-- The squared difference-field integral is the finite concrete energy. -/
theorem integral_gagliardoDifference_sq (s : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    (∫ z : Space d × Space d, (gagliardoDifference s v z) ^ 2) =
      (fractionalEnergy s Set.univ Set.univ v).toReal := by
  have hG := ((memHs_iff_memLp_gagliardo s v).1 hv).2
  rw [integral_eq_lintegral_of_nonneg_ae]
  rotate_left
  · exact Filter.Eventually.of_forall (fun z => sq_nonneg _)
  · exact hG.integrable_sq.aestronglyMeasurable
  congr 1
  simp only [fractionalEnergy]
  simp only [Set.compl_univ, Set.prod_empty, Set.sdiff_empty, Set.univ_prod_univ,
    Measure.restrict_univ]
  apply lintegral_congr
  intro z
  rw [gagliardoDifference_sq]

/-- The public form obeys the sharp Cauchy–Schwarz estimate with its factor `1/2`. -/
theorem energyForm_abs_le (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w) :
    |energyForm K t v w| ≤ (Λ / 2) *
      (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (Space d × Space d) := volume
  have hGv := ((memHs_iff_memLp_gagliardo s v).1 hv).2
  have hGw := ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hprod : Integrable (fun z : Space d × Space d =>
      gagliardoDifference s v z * gagliardoDifference s w z) μ :=
    hGv.integrable_mul hGw
  have hmaj : Integrable (fun z : Space d × Space d =>
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z|) μ := by
    convert hprod.abs.const_mul Λ using 1
    ext z
    rw [abs_mul]
    ring
  have hraw := energyIntegrand_integrable hd hK hlambda hLambda t v w hv hw
  have hpoint : ∀ᵐ z ∂μ, |energyIntegrand K t v w z| ≤
      Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
    filter_upwards [realKernel_ae_eq (K := K) hd t] with z hz
    change |(v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal| ≤ _
    rw [← hz]
    exact realKernel_integrand_bound hK hlambda hLambda t v w z
  have hCS : (∫ z : Space d × Space d,
      |gagliardoDifference s v z| * |gagliardoDifference s w z|) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := by
    have hGv' : MemLp (gagliardoDifference s v) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGv
    have hGw' : MemLp (gagliardoDifference s w) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGw
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
      (f := gagliardoDifference s v) (g := gagliardoDifference s w)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hGv' hGw'
    simp only [Real.norm_eq_abs, one_div] at h
    have hvE := integral_gagliardoDifference_sq s v hv
    have hwE := integral_gagliardoDifference_sq s w hw
    simp_rw [Real.rpow_two, sq_abs] at h
    rw [hvE, hwE] at h
    simpa only [one_div] using h
  rw [energyForm_eq_productIntegral hd hK hlambda hLambda t v w hv hw,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  calc
    (1 / 2 : ℝ) * |∫ z : Space d × Space d, energyIntegrand K t v w z| ≤
        (1 / 2 : ℝ) * ∫ z : Space d × Space d, |energyIntegrand K t v w z| :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact integral_mono_ae hraw.abs hmaj hpoint
    _ = (Λ / 2) * ∫ z : Space d × Space d,
        |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
      rw [show (fun z : Space d × Space d =>
          Λ * |gagliardoDifference s v z| * |gagliardoDifference s w z|) =
          (fun z => Λ * (|gagliardoDifference s v z| *
            |gagliardoDifference s w z|)) by ext z; ring, integral_const_mul]
      ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hCS
        (div_nonneg hΛ (by norm_num : (0 : ℝ) ≤ 2)) using 1
      ring

/-- Ellipticity gives the energy lower bound without an added L² term. -/
theorem energyForm_lower_bound (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v : Space d → ℝ)
    (hv : MemHs s v) :
    («λ» / 2) * (fractionalEnergy s Set.univ Set.univ v).toReal ≤
      energyForm K t v v := by
  let μ : Measure (Space d × Space d) := volume
  have hweight (z : Space d × Space d) :
      «λ» ≤ realKernel K t z.1 z.2 *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ∨ z.1 = z.2 := by
    by_cases h : z.1 = z.2
    · exact Or.inr h
    · left
      have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h)) _
      have hl := (realKernel_bounds hK hlambda hLambda t h).1
      calc
        «λ» = («λ» / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) *
            ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
          rw [div_mul_cancel₀ _ hp.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right hl hp.le
  have hpoint : ∀ᵐ z ∂μ,
      «λ» * (gagliardoDifference s v z) ^ 2 ≤ energyIntegrand K t v v z := by
    filter_upwards [realKernel_ae_eq (K := K) hd t] with z hz
    change «λ» * (gagliardoDifference s v z) ^ 2 ≤
      (v z.1 - v z.2) * (v z.1 - v z.2) * (K t z.1 z.2).toReal
    rw [← hz, difference_product_identity s v v z]
    rcases hweight z with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h
          (sq_nonneg (gagliardoDifference s v z))]
    · simp [h, gagliardoDifference]
  have hG := ((memHs_iff_memLp_gagliardo s v).1 hv).2
  have hleft : Integrable (fun z : Space d × Space d =>
      «λ» * (gagliardoDifference s v z) ^ 2) μ :=
    hG.integrable_sq.const_mul «λ»
  have hraw := energyIntegrand_integrable hd hK hlambda hLambda t v v hv hv
  rw [energyForm_eq_productIntegral hd hK hlambda hLambda t v v hv hv]
  have hint := integral_mono_ae hleft hraw hpoint
  rw [integral_const_mul, integral_gagliardoDifference_sq s v hv] at hint
  nlinarith

/-- Changes of either representative on a null set preserve the public form. -/
theorem energyForm_congr_ae (K : Kernel d) (t : ℝ)
    {v v' w w' : Space d → ℝ}
    (hv : v =ᵐ[(volume : Measure (Space d))] v')
    (hw : w =ᵐ[(volume : Measure (Space d))] w') :
    energyForm K t v w = energyForm K t v' w' := by
  have hp := ae_pair_difference_product hv hw
  rw [space_pair_volume_eq_prod] at hp
  have hs := Measure.ae_ae_of_ae_prod hp
  unfold energyForm
  congr 1
  apply integral_congr_ae
  filter_upwards [hs] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hxy
  exact congrArg (fun a : ℝ => a * (K t x y).toReal) hxy

/-- Symmetry in the two arguments of the public form. -/
theorem energyForm_symm (K : Kernel d) (t : ℝ) (v w : Space d → ℝ) :
    energyForm K t v w = energyForm K t w v := by
  unfold energyForm
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [] with y
  ring

/-- Additivity in the first argument of the public form. -/
theorem energyForm_add_left (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v₁ v₂ w : Space d → ℝ)
    (hv₁ : MemHs s v₁) (hv₂ : MemHs s v₂) (hw : MemHs s w) :
    energyForm K t (v₁ + v₂) w =
      energyForm K t v₁ w + energyForm K t v₂ w := by
  rw [energyForm_eq_productIntegral hd hK hlambda hLambda t _ _ (hv₁.add s hv₂) hw,
    energyForm_eq_productIntegral hd hK hlambda hLambda t _ _ hv₁ hw,
    energyForm_eq_productIntegral hd hK hlambda hLambda t _ _ hv₂ hw]
  have hp : energyIntegrand K t (v₁ + v₂) w =
      energyIntegrand K t v₁ w + energyIntegrand K t v₂ w := by
    funext z
    simp only [energyIntegrand, Pi.add_apply]
    ring
  rw [hp]
  simp only [Pi.add_apply]
  rw [integral_add
    (energyIntegrand_integrable hd hK hlambda hLambda t v₁ w hv₁ hw)
    (energyIntegrand_integrable hd hK hlambda hLambda t v₂ w hv₂ hw)]
  ring

/-- Homogeneity in the first argument of the public form. -/
theorem energyForm_smul_left (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t c : ℝ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w) :
    energyForm K t (c • v) w = c * energyForm K t v w := by
  rw [energyForm_eq_productIntegral hd hK hlambda hLambda t _ _ (hv.smul s c) hw,
    energyForm_eq_productIntegral hd hK hlambda hLambda t _ _ hv hw]
  have hp : energyIntegrand K t (c • v) w =
      c • energyIntegrand K t v w := by
    funext z
    simp only [energyIntegrand, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hp]
  simp only [Pi.smul_apply]
  rw [integral_smul]
  simp only [smul_eq_mul]
  ring

/-- Additivity in the second argument. -/
theorem energyForm_add_right (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (v w₁ w₂ : Space d → ℝ)
    (hv : MemHs s v) (hw₁ : MemHs s w₁) (hw₂ : MemHs s w₂) :
    energyForm K t v (w₁ + w₂) =
      energyForm K t v w₁ + energyForm K t v w₂ := by
  rw [energyForm_symm, energyForm_add_left hd hK hlambda hLambda t w₁ w₂ v
    hw₁ hw₂ hv, energyForm_symm K t w₁ v, energyForm_symm K t w₂ v]

/-- Homogeneity in the second argument. -/
theorem energyForm_smul_right (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t c : ℝ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w) :
    energyForm K t v (c • w) = c * energyForm K t v w := by
  rw [energyForm_symm, energyForm_smul_left hd hK hlambda hLambda t c w v
    hw hv, energyForm_symm K t w v]

/-- A real signed kernel difference controls the change in the public form. -/
theorem energyForm_perturbation_abs_le (hd : 0 < d)
    (hK₁ : IsEllipticKernel s «λ» Λ K₁)
    (hK₂ : IsEllipticKernel s «λ» Λ K₂)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (t ε : ℝ) (hε : 0 ≤ ε) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w)
    (hpert : ∀ᵐ z : Space d × Space d ∂(volume : Measure (Space d × Space d)),
      |(K₁ t z.1 z.2).toReal - (K₂ t z.1 z.2).toReal| ≤
        ε / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :
    |energyForm K₁ t v w - energyForm K₂ t v w| ≤
      (ε / 2) * (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) *
        (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (Space d × Space d) := volume
  let F : Space d × Space d → ℝ := fun z =>
    energyIntegrand K₁ t v w z - energyIntegrand K₂ t v w z
  have h₁ := energyIntegrand_integrable hd hK₁ hlambda hLambda t v w hv hw
  have h₂ := energyIntegrand_integrable hd hK₂ hlambda hLambda t v w hv hw
  have hF : Integrable F μ := h₁.sub h₂
  have hform : energyForm K₁ t v w - energyForm K₂ t v w =
      (1 / 2 : ℝ) * ∫ z, F z ∂μ := by
    rw [energyForm_eq_productIntegral hd hK₁ hlambda hLambda t v w hv hw,
      energyForm_eq_productIntegral hd hK₂ hlambda hLambda t v w hv hw]
    rw [integral_sub h₁ h₂]
    ring
  have hGv := ((memHs_iff_memLp_gagliardo s v).1 hv).2
  have hGw := ((memHs_iff_memLp_gagliardo s w).1 hw).2
  have hprod : Integrable (fun z : Space d × Space d =>
      gagliardoDifference s v z * gagliardoDifference s w z) μ :=
    hGv.integrable_mul hGw
  have hmaj : Integrable (fun z : Space d × Space d =>
      ε * |gagliardoDifference s v z| * |gagliardoDifference s w z|) μ := by
    convert hprod.abs.const_mul ε using 1
    ext z
    rw [abs_mul]
    ring
  have hpoint : ∀ᵐ z ∂μ, |F z| ≤
      ε * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
    filter_upwards [hpert] with z hz
    by_cases hxy : z.1 = z.2
    · simp [F, energyIntegrand, hxy, gagliardoDifference]
    · have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
      have hbound : |(K₁ t z.1 z.2).toReal - (K₂ t z.1 z.2).toReal| *
          ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤ ε := by
        have := mul_le_mul_of_nonneg_right hz hp.le
        simpa [div_mul_cancel₀ ε hp.ne'] using this
      have hid := difference_product_identity s v w z
      change |(v z.1 - v z.2) * (w z.1 - w z.2) * (K₁ t z.1 z.2).toReal -
        (v z.1 - v z.2) * (w z.1 - w z.2) * (K₂ t z.1 z.2).toReal| ≤ _
      rw [← mul_sub, hid]
      calc
        _ = (|gagliardoDifference s v z| * |gagliardoDifference s w z|) *
            (|(K₁ t z.1 z.2).toReal - (K₂ t z.1 z.2).toReal| *
              ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by
          simp only [abs_mul, abs_of_nonneg hp.le]
          ring
        _ ≤ (|gagliardoDifference s v z| * |gagliardoDifference s w z|) * ε :=
          mul_le_mul_of_nonneg_left hbound
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = _ := by ring
  have hCS : (∫ z : Space d × Space d,
      |gagliardoDifference s v z| * |gagliardoDifference s w z|) ≤
      (fractionalEnergy s Set.univ Set.univ v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) := by
    have hGv' : MemLp (gagliardoDifference s v) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGv
    have hGw' : MemLp (gagliardoDifference s w) (ENNReal.ofReal (2 : ℝ)) μ := by
      simpa [μ] using hGw
    have h := integral_mul_norm_le_Lp_mul_Lq
      (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ))
      (f := gagliardoDifference s v) (g := gagliardoDifference s w)
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hGv' hGw'
    simp only [Real.norm_eq_abs, one_div] at h
    simp_rw [Real.rpow_two, sq_abs] at h
    rw [integral_gagliardoDifference_sq s v hv,
      integral_gagliardoDifference_sq s w hw] at h
    simpa only [one_div] using h
  rw [hform, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * |∫ z, F z ∂μ| ≤ (1 / 2 : ℝ) * ∫ z, |F z| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        ε * |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
      exact mul_le_mul_of_nonneg_left (integral_mono_ae hF.abs hmaj hpoint) (by norm_num)
    _ = (ε / 2) * ∫ z : Space d × Space d,
        |gagliardoDifference s v z| * |gagliardoDifference s w z| := by
      rw [show (fun z : Space d × Space d =>
          ε * |gagliardoDifference s v z| * |gagliardoDifference s w z|) =
          (fun z => ε * (|gagliardoDifference s v z| *
            |gagliardoDifference s w z|)) by ext z; ring, integral_const_mul]
      ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hCS
        (div_nonneg hε (by norm_num : (0 : ℝ) ≤ 2)) using 1
      ring

/-- The bilinear form on graph elements uses their canonical concrete L² representatives. -/
def hsEnergyForm (K : Kernel d) (t : ℝ) (u v : Hs d s) : ℝ :=
  energyForm K t (Hs.toL2 s u) (Hs.toL2 s v)

/-- The graph form recovers the public form for any two concrete representatives. -/
theorem hsEnergyForm_ofMemHs (K : Kernel d) (t : ℝ)
    (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w) :
    hsEnergyForm K t (Hs.ofMemHs s v hv) (Hs.ofMemHs s w hw) =
      energyForm K t v w := by
  unfold hsEnergyForm
  exact energyForm_congr_ae K t (Hs.ofMemHs_ae s v hv) (Hs.ofMemHs_ae s w hw)

/-- The graph form inherits the concrete energy bound. -/
theorem hsEnergyForm_abs_le (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u v : Hs d s) :
    |hsEnergyForm K t u v| ≤ (Λ / 2) *
      (fractionalEnergy s Set.univ Set.univ (Hs.toL2 s u : Space d → ℝ)).toReal ^
        (1 / 2 : ℝ) *
      (fractionalEnergy s Set.univ Set.univ (Hs.toL2 s v : Space d → ℝ)).toReal ^
        (1 / 2 : ℝ) := by
  exact energyForm_abs_le hd hK hlambda hLambda t _ _
    (Hs.memHs_rep s u) (Hs.memHs_rep s v)

/-- Symmetry descends to arbitrary graph elements. -/
theorem hsEnergyForm_symm (K : Kernel d) (t : ℝ) (u v : Hs d s) :
    hsEnergyForm K t u v = hsEnergyForm K t v u :=
  energyForm_symm K t _ _

/-- Graph addition is compatible with the public form despite the choice of representatives. -/
theorem hsEnergyForm_add_left (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u v w : Hs d s) :
    hsEnergyForm K t (u + v) w = hsEnergyForm K t u w + hsEnergyForm K t v w := by
  unfold hsEnergyForm
  rw [Hs.toL2_add]
  calc
    _ = energyForm K t
        ((Hs.toL2 s u : Space d → ℝ) + (Hs.toL2 s v : Space d → ℝ))
        (Hs.toL2 s w) :=
      energyForm_congr_ae K t (Lp.coeFn_add _ _) Filter.EventuallyEq.rfl
    _ = _ := energyForm_add_left hd hK hlambda hLambda t _ _ _
      (Hs.memHs_rep s u) (Hs.memHs_rep s v) (Hs.memHs_rep s w)

/-- Graph scalar multiplication is compatible with the public form. -/
theorem hsEnergyForm_smul_left (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t c : ℝ) (u v : Hs d s) :
    hsEnergyForm K t (c • u) v = c * hsEnergyForm K t u v := by
  unfold hsEnergyForm
  rw [Hs.toL2_smul]
  calc
    _ = energyForm K t (c • (Hs.toL2 s u : Space d → ℝ)) (Hs.toL2 s v) :=
      energyForm_congr_ae K t (Lp.coeFn_smul c _) Filter.EventuallyEq.rfl
    _ = _ := energyForm_smul_left hd hK hlambda hLambda t c _ _
      (Hs.memHs_rep s u) (Hs.memHs_rep s v)

/-- Additivity in the second graph argument. -/
theorem hsEnergyForm_add_right (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u v w : Hs d s) :
    hsEnergyForm K t u (v + w) = hsEnergyForm K t u v + hsEnergyForm K t u w := by
  rw [hsEnergyForm_symm, hsEnergyForm_add_left hd hK hlambda hLambda,
    hsEnergyForm_symm K t v u, hsEnergyForm_symm K t w u]

/-- Homogeneity in the second graph argument. -/
theorem hsEnergyForm_smul_right (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t c : ℝ) (u v : Hs d s) :
    hsEnergyForm K t u (c • v) = c * hsEnergyForm K t u v := by
  rw [hsEnergyForm_symm, hsEnergyForm_smul_left hd hK hlambda hLambda,
    hsEnergyForm_symm K t v u]

/-- The graph form retains the exact lower bound in the concrete energy seminorm. -/
theorem hsEnergyForm_lower_bound (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u : Hs d s) :
    («λ» / 2) *
      (fractionalEnergy s Set.univ Set.univ (Hs.toL2 s u : Space d → ℝ)).toReal ≤
      hsEnergyForm K t u u :=
  energyForm_lower_bound hd hK hlambda hLambda t _ (Hs.memHs_rep s u)

end MathLeanDirichletHeatKernelBounds.Internal
