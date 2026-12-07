/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergySpaceComplete
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Bounded energy forms on the Gagliardo Hilbert space. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal


variable {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}


private theorem energy_sqrt_le_norm (u : Hs d s) :
    (fractionalEnergy s univ univ (Hs.toL2 s u : Space d → ℝ)).toReal ^
      (1 / 2 : ℝ) ≤ ‖u‖ := by
  have he : 0 ≤ (fractionalEnergy s univ univ
      (Hs.toL2 s u : Space d → ℝ)).toReal := ENNReal.toReal_nonneg
  have hle : (fractionalEnergy s univ univ
      (Hs.toL2 s u : Space d → ℝ)).toReal ≤ ‖u‖ ^ 2 := by
    rw [Hs.norm_sq_eq_energy]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← Real.sqrt_eq_rpow] 
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using
    (Real.sqrt_le_sqrt hle)

/-- The graph energy is bounded by the product of graph norms. -/
theorem hsEnergyForm_norm_bound (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u v : Hs d s) :
    |hsEnergyForm K t u v| ≤ (Λ / 2) * ‖u‖ * ‖v‖ := by
  calc
    _ ≤ (Λ / 2) *
        (fractionalEnergy s univ univ (Hs.toL2 s u : Space d → ℝ)).toReal ^
          (1 / 2 : ℝ) *
        (fractionalEnergy s univ univ (Hs.toL2 s v : Space d → ℝ)).toReal ^
          (1 / 2 : ℝ) := hsEnergyForm_abs_le hd hK hlambda hLambda t u v
    _ ≤ _ := by
      have hΛ : 0 ≤ Λ / 2 := div_nonneg (le_trans hlambda.le hLambda) (by norm_num)
      gcongr
      · exact energy_sqrt_le_norm u
      · exact energy_sqrt_le_norm v

/-- The energy form as a bounded bilinear map on the full graph space. -/
def hsKernelBilin (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ) (t : ℝ) :
    Hs d s →L[ℝ] Hs d s →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (hsEnergyForm K t)
    (hsEnergyForm_add_left hd hK hlambda hLambda t)
    (fun c u v => by simpa only [smul_eq_mul] using
      hsEnergyForm_smul_left hd hK hlambda hLambda t c u v)
    (hsEnergyForm_add_right hd hK hlambda hLambda t)
    (fun c u v => by simpa only [smul_eq_mul] using
      hsEnergyForm_smul_right hd hK hlambda hLambda t c u v)).mkContinuous₂
      (Λ / 2) (fun u v => by
        simpa only [LinearMap.mk₂_apply, Real.norm_eq_abs] using
          hsEnergyForm_norm_bound hd hK hlambda hLambda t u v)

@[simp] theorem hsKernelBilin_apply (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u v : Hs d s) :
    hsKernelBilin hd hK hlambda hLambda t u v = hsEnergyForm K t u v := by
  simp [hsKernelBilin]

/-- Restriction of the bounded graph form to zero-exterior elements. -/
def kernelBilin (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ) (D : Set (Space d)) (t : ℝ) :
    HsZero d s D →L[ℝ] HsZero d s D →L[ℝ] ℝ := by
  letI : NormedSpace ℝ (HsZero d s D) := inferInstance
  let B : HsZero d s D →ₗ[ℝ] HsZero d s D →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun u v => hsEnergyForm K t (u : Hs d s) (v : Hs d s))
      (fun u v w => by exact hsEnergyForm_add_left hd hK hlambda hLambda t _ _ _)
      (fun c u v => by simpa only [smul_eq_mul, Submodule.coe_smul] using
        hsEnergyForm_smul_left hd hK hlambda hLambda t c (u : Hs d s) (v : Hs d s))
      (fun u v w => by exact hsEnergyForm_add_right hd hK hlambda hLambda t _ _ _)
      (fun c u v => by simpa only [smul_eq_mul, Submodule.coe_smul] using
        hsEnergyForm_smul_right hd hK hlambda hLambda t c (u : Hs d s) (v : Hs d s))
  refine LinearMap.mkContinuous₂ (E := HsZero d s D) (F := HsZero d s D)
    (G := ℝ) B (Λ / 2) ?_
  intro u v
  simpa only [B, LinearMap.mk₂_apply, Real.norm_eq_abs, Submodule.norm_coe] using
    hsEnergyForm_norm_bound hd hK hlambda hLambda t (u : Hs d s) (v : Hs d s)

@[simp] theorem kernelBilin_apply (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (D : Set (Space d)) (t : ℝ)
    (u v : HsZero d s D) :
    kernelBilin hd hK hlambda hLambda D t u v =
      energyForm K t (Hs.toL2 s (u : Hs d s)) (Hs.toL2 s (v : Hs d s)) := by
  simp [kernelBilin, hsEnergyForm]

/-- The real L² norm is the integral of the square of any canonical L² representative. -/
theorem hs_l2_integral_sq (u : Hs d s) :
    (∫ x : Space d, (Hs.toL2 s u x) ^ 2) = ‖Hs.toL2 s u‖ ^ 2 := by
  let f := Hs.toL2 s u
  calc
    (∫ x : Space d, (f x) ^ 2) =
        ∫ x : Space d, inner ℝ (f x) (f x) := by
          congr 1
          funext x
          simp [Real.norm_eq_abs, sq_abs]
    _ = inner ℝ f f := (MeasureTheory.L2.inner_def f f).symm
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

/-- The squared graph norm is bounded by energy for functions supported in a ball. -/
theorem hsZero_norm_sq_le_energy (hd : 0 < d) (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (hDB : D ⊆ Metric.ball x₀ R)
    (u : HsZero d s D) :
    ‖u‖ ^ 2 ≤
      (1 + ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
        (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
          (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1))) *
        R ^ (2 * s)) *
      (fractionalEnergy s univ univ
        (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal := by
  let v : Space d → ℝ := Hs.toL2 s (u : Hs d s)
  have hP := poincare_zeroExterior_subdomain hd hs D hD x₀ hR hDB v
    (Hs.memHs_rep s (u : Hs d s)) (HsZero.exterior_ae_zero s D u)
  rw [hs_l2_integral_sq] at hP
  rw [← Submodule.norm_coe (x := u), Hs.norm_sq_eq_energy]
  nlinarith [hP]

/-- The zero-exterior energy form is coercive when the domain lies in a ball. -/
theorem kernelBilin_isCoercive (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (D : Set (Space d)) (hD : MeasurableSet D)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) (hDB : D ⊆ Metric.ball x₀ R)
    (t : ℝ) : @IsCoercive (HsZero d s D) inferInstance inferInstance
      (kernelBilin hd hK hlambda hLambda D t) := by
  let C : ℝ := ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
    (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
      (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1))) * R ^ (2 * s)
  have hq : 0 ≤ (3 : ℝ) ^ d - (2 : ℝ) ^ d := by
    apply sub_nonneg.mpr
    gcongr
    norm_num
  have hC : 0 ≤ C := by
    dsimp [C]
    apply mul_nonneg
    · exact div_nonneg (Real.rpow_nonneg (by norm_num) _)
        (mul_nonneg hq (unit_ball_volume_real_pos hd).le)
    · exact Real.rpow_nonneg hR.le _
  have hden : 0 < 1 + C := by linarith
  let α : ℝ := «λ» / (2 * (1 + C))
  have hα : 0 < α := div_pos hlambda (mul_pos (by norm_num) hden)
  have hscale : α * (1 + C) = «λ» / 2 := by
    dsimp [α]
    field_simp
  refine ⟨α, hα, ?_⟩
  intro u
  have hnorm := hsZero_norm_sq_le_energy hd hs D hD x₀ hR hDB u
  have hform := hsEnergyForm_lower_bound hd hK hlambda hLambda t (u : Hs d s)
  calc
    α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
    _ ≤ α * ((1 + C) *
        (fractionalEnergy s univ univ
          (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal) :=
      mul_le_mul_of_nonneg_left hnorm hα.le
    _ = («λ» / 2) *
        (fractionalEnergy s univ univ
          (Hs.toL2 s (u : Hs d s) : Space d → ℝ)).toReal := by
      rw [← mul_assoc, hscale]
    _ ≤ kernelBilin hd hK hlambda hLambda D t u u := by
      simpa [kernelBilin_apply, hsEnergyForm] using hform

/-- The L² inner product, pulled back to the graph space. -/
def hsL2Bilin (s : ℝ) : Hs d s →L[ℝ] Hs d s →L[ℝ] ℝ :=
  (((innerSL ℝ (E := Lp ℝ 2 (volume : Measure (Space d))) :
      Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ]
        Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ] ℝ).comp
    (Hs.toL2CLM s)).flip.comp (Hs.toL2CLM s)).flip

@[simp] theorem hsL2Bilin_apply (s : ℝ) (u v : Hs d s) :
    hsL2Bilin s u v = inner ℝ (Hs.toL2 s u) (Hs.toL2 s v) := by
  simp [hsL2Bilin]

/-- The energy form with an L² mass term on full Hˢ. -/
def hsKernelPlusL2 (hd : 0 < d) (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ) (t : ℝ) :
    Hs d s →L[ℝ] Hs d s →L[ℝ] ℝ :=
  hsKernelBilin hd hK hlambda hLambda t + hsL2Bilin s

theorem hsKernelPlusL2_isCoercive (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) :
    @IsCoercive (Hs d s) inferInstance inferInstance
      (hsKernelPlusL2 hd hK hlambda hLambda t) := by
  let α := min («λ» / 2) 1
  have hα : 0 < α := lt_min (div_pos hlambda (by norm_num)) (by norm_num)
  refine ⟨α, hα, ?_⟩
  intro u
  have hform := hsEnergyForm_lower_bound hd hK hlambda hLambda t u
  have hnorm := Hs.norm_sq_eq_energy s u
  have henergy : 0 ≤ (fractionalEnergy s univ univ
    (Hs.toL2 s u : Space d → ℝ)).toReal := ENNReal.toReal_nonneg
  have hl2 : 0 ≤ ‖Hs.toL2 s u‖ ^ 2 := sq_nonneg _
  have hαle : α ≤ «λ» / 2 := min_le_left _ _
  have hαone : α ≤ 1 := min_le_right _ _
  calc
    α * ‖u‖ * ‖u‖ = α * ‖u‖ ^ 2 := by ring
    _ = α * (‖Hs.toL2 s u‖ ^ 2 +
        (fractionalEnergy s univ univ
          (Hs.toL2 s u : Space d → ℝ)).toReal) := by rw [hnorm]
    _ ≤ ‖Hs.toL2 s u‖ ^ 2 + («λ» / 2) *
        (fractionalEnergy s univ univ
          (Hs.toL2 s u : Space d → ℝ)).toReal := by
      nlinarith
    _ ≤ ‖Hs.toL2 s u‖ ^ 2 + hsEnergyForm K t u u :=
      add_le_add_right hform _
    _ = hsKernelPlusL2 hd hK hlambda hLambda t u u := by
      change ‖Hs.toL2 s u‖ ^ 2 + hsEnergyForm K t u u =
        hsKernelBilin hd hK hlambda hLambda t u u + hsL2Bilin s u u
      rw [hsKernelBilin_apply, hsL2Bilin_apply, real_inner_self_eq_norm_sq]
      ring

/-- Fixed spatial functions give a measurable time-dependent energy form. -/
theorem measurable_energyForm_time (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (v w : Space d → ℝ)
    (hv : MemHs s v) (hw : MemHs s w)
    (hmv : Measurable v) (hmw : Measurable w) :
    Measurable (fun t : ℝ => energyForm K t v w) := by
  have hmK := hK.1
  have hI : Measurable (fun z : ℝ × (Space d × Space d) =>
      energyIntegrand K z.1 v w z.2) := by
    unfold energyIntegrand
    fun_prop
  have hInt : Measurable (fun t : ℝ =>
      ∫ z : Space d × Space d, energyIntegrand K t v w z) :=
    hI.stronglyMeasurable.integral_prod_right'.measurable
  have heq : (fun t : ℝ => energyForm K t v w) =
      fun t : ℝ => (1 / 2 : ℝ) *
        ∫ z : Space d × Space d, energyIntegrand K t v w z := by
    funext t
    exact energyForm_eq_productIntegral hd hK hlambda hLambda t v w hv hw
  rw [heq]
  exact measurable_const.mul hInt

/-- Time measurability is independent of the L² representatives of graph elements. -/
theorem measurable_hsEnergyForm_time (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (u v : Hs d s) :
    Measurable (fun t : ℝ => hsEnergyForm K t u v) := by
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s v
  have hf := (Lp.aestronglyMeasurable (Hs.toL2 s u)).measurable_mk
  have hg := (Lp.aestronglyMeasurable (Hs.toL2 s v)).measurable_mk
  let f' := (Lp.aestronglyMeasurable (Hs.toL2 s u)).mk f
  let g' := (Lp.aestronglyMeasurable (Hs.toL2 s v)).mk g
  have hfae : f =ᵐ[volume] f' :=
    (Lp.aestronglyMeasurable (Hs.toL2 s u)).ae_eq_mk
  have hgae : g =ᵐ[volume] g' :=
    (Lp.aestronglyMeasurable (Hs.toL2 s v)).ae_eq_mk
  have hmf : MemHs s f' := by
    have hu : MemHs s f := Hs.memHs_rep s u
    refine ⟨(memLp_congr_ae hfae).mp hu.1, ?_⟩
    simpa only [← fractionalEnergy_congr_ae s univ univ hfae] using hu.2
  have hmg : MemHs s g' := by
    have hv : MemHs s g := Hs.memHs_rep s v
    refine ⟨(memLp_congr_ae hgae).mp hv.1, ?_⟩
    simpa only [← fractionalEnergy_congr_ae s univ univ hgae] using hv.2
  have h := measurable_energyForm_time hd hK hlambda hLambda f' g' hmf hmg hf hg
  convert h using 1
  funext t
  exact energyForm_congr_ae K t hfae hgae

/-- The fixed-element energy form is integrable on every finite half-open interval. -/
theorem hsEnergyForm_intervalIntegrable (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (a b : ℝ) (u v : Hs d s) :
    IntegrableOn (fun t : ℝ => hsEnergyForm K t u v) (Ioc a b) volume := by
  apply Measure.integrableOn_of_bounded
  · simp [Real.volume_Ioc]
  · exact (measurable_hsEnergyForm_time hd hK hlambda hLambda u v).aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    exact hsEnergyForm_norm_bound hd hK hlambda hLambda t u v

/-- The time integral has the explicit interval-length factor. -/
theorem hsEnergyForm_interval_bound (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) {a b : ℝ} (hab : a ≤ b) (u v : Hs d s) :
    |∫ t in Ioc a b, hsEnergyForm K t u v ∂volume| ≤
      (b - a) * (Λ / 2) * ‖u‖ * ‖v‖ := by
  have hfinite : (volume : Measure ℝ) (Ioc a b) < ∞ := by
    simp [Real.volume_Ioc]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Ioc a b)
    (f := fun t : ℝ => hsEnergyForm K t u v)
    (C := (Λ / 2) * ‖u‖ * ‖v‖)
    hfinite
    (fun t _ => by
      simpa only [Real.norm_eq_abs] using
        hsEnergyForm_norm_bound hd hK hlambda hLambda t u v)
  rw [Real.volume_real_Ioc_of_le hab] at h
  simpa only [Real.norm_eq_abs, mul_assoc, mul_left_comm, mul_comm] using h

/-- The absolute energy is integrable with the same interval-length bound. -/
theorem hsEnergyForm_interval_abs_bound (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) {a b : ℝ} (hab : a ≤ b) (u v : Hs d s) :
    (∫ t in Ioc a b, |hsEnergyForm K t u v| ∂volume) ≤
      (b - a) * (Λ / 2) * ‖u‖ * ‖v‖ := by
  have hfinite : (volume : Measure ℝ) (Ioc a b) < ∞ := by
    simp [Real.volume_Ioc]
  have h := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) (s := Ioc a b)
    (f := fun t : ℝ => |hsEnergyForm K t u v|)
    (C := (Λ / 2) * ‖u‖ * ‖v‖)
    hfinite
    (fun t _ => by
      simpa only [Real.norm_eq_abs, abs_abs] using
        hsEnergyForm_norm_bound hd hK hlambda hLambda t u v)
  have hnonneg : 0 ≤ ∫ t in Ioc a b, |hsEnergyForm K t u v| ∂volume :=
    setIntegral_nonneg measurableSet_Ioc (fun _ _ => abs_nonneg _)
  rw [Real.volume_real_Ioc_of_le hab, Real.norm_eq_abs,
    abs_of_nonneg hnonneg] at h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

/-- The time-dependent zero-exterior form is measurable. -/
theorem measurable_kernelBilin_time (hd : 0 < d)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (D : Set (Space d)) (u v : HsZero d s D) :
    Measurable (fun t : ℝ => kernelBilin hd hK hlambda hLambda D t u v) := by
  simpa only [kernelBilin_apply, hsEnergyForm] using
    measurable_hsEnergyForm_time hd hK hlambda hLambda (u : Hs d s) (v : Hs d s)

end MathLeanDirichletHeatKernelBounds.Internal
