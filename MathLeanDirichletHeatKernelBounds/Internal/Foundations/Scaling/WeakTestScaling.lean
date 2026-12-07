/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeakDerivativeBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling

/-! Support and exterior conditions for affine transport of public weak tests. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The full spatial energy scales for an a.e. measurable representative. -/
theorem fractionalEnergy_full_spatialAffine_aemeasurable (s : ℝ)
    (v : Space d → ℝ)
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    fractionalEnergy s univ univ
      (fun x => v (spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (R ^ (2 * s - d)) * fractionalEnergy s univ univ v := by
  let S := spatialAffine x₀ R hR O
  let w := hv.mk v
  have htrans : (fun x => v (S x)) =ᵐ[volume] (fun x => w (S x)) := by
    have h0 : ∀ᵐ y ∂(volume : Measure (Space d)).restrict univ,
        v y = w y := by
      rw [Measure.restrict_univ]
      exact hv.ae_eq_mk
    have h := spatialAffine_ae_pull x₀ R hR O univ h0
    change ∀ᵐ x ∂(volume : Measure (Space d)), v (S x) = w (S x)
    simpa only [Set.preimage_univ, Measure.restrict_univ] using h
  calc
    fractionalEnergy s univ univ (fun x => v (S x)) =
        fractionalEnergy s univ univ (fun x => w (S x)) :=
      fractionalEnergy_congr_ae s univ univ htrans
    _ = ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s univ univ w := by
      simpa only [Set.preimage_univ] using
        fractionalEnergy_spatialAffine s univ univ MeasurableSet.univ
          MeasurableSet.univ w hv.measurable_mk x₀ R hR O
    _ = ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s univ univ v := by
      rw [fractionalEnergy_congr_ae s univ univ hv.ae_eq_mk]

/-- The product L² field of a public test has a.e. measurable spatial sections. -/
theorem weakTest_ae_aemeasurable_spatial_section (s : ℝ)
    (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      AEMeasurable (fun x => φ (t, x)) (volume : Measure (Space d)) := by
  let ha := hφ.1.1.aestronglyMeasurable.aemeasurable
  let w := ha.mk φ
  have hw : Measurable w := ha.measurable_mk
  have hEq : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      φ z = w z := ha.ae_eq_mk
  have hsl := ae_slices_of_ae_spacetime_restrict hEq
  filter_upwards [hsl] with t ht
  have hwt : Measurable (fun x => w (t, x)) :=
    hw.comp (measurable_const.prodMk measurable_id)
  have ht' : (fun x => w (t, x)) =ᵐ[volume] (fun x => φ (t, x)) := by
    change ∀ᵐ x ∂(volume : Measure (Space d)), w (t, x) = φ (t, x)
    simpa only [Measure.restrict_univ] using ht.mono (fun x hx => hx.symm)
  exact hwt.aemeasurable.congr ht'

/-- The full spatial energy of a public test scales at almost every original time. -/
theorem weakTest_ae_energy_spatialAffine (s : ℝ)
    (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      fractionalEnergy s univ univ
        (fun x => φ (t, spatialAffine x₀ R hR O x)) =
      ENNReal.ofReal (R ^ (2 * s - d)) *
        fractionalEnergy s univ univ (fun x => φ (t, x)) := by
  filter_upwards [weakTest_ae_aemeasurable_spatial_section s I D φ φt hφ]
    with t ht
  exact fractionalEnergy_full_spatialAffine_aemeasurable s
    (fun x => φ (t, x)) ht x₀ R hR O

/-- Integrated full energy transports for a public weak test with only product L² measurability. -/
theorem weakTest_integratedEnergy_rescale (s : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s univ univ
        (fun x => φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) =
      ENNReal.ofReal (R ^ (-(d : ℝ))) *
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))) := by
  let ha := hφ.1.1.aestronglyMeasurable.aemeasurable
  let w := ha.mk φ
  have hw : Measurable w := ha.measurable_mk
  have hEq : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      φ z = w z := ha.ae_eq_mk
  have hsl : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ᵐ x ∂(volume : Measure (Space d)), φ (t, x) = w (t, x) := by
    simpa only [Measure.restrict_univ] using
      (ae_slices_of_ae_spacetime_restrict hEq)
  have hsource : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      fractionalEnergy s univ univ (fun x => φ (t, x)) =
        fractionalEnergy s univ univ (fun x => w (t, x)) := by
    filter_upwards [hsl] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht
  have hslR := timeAffine_ae_pull t₀ R s hR I hsl
  have hnorm : ∀ᵐ t ∂(volume : Measure ℝ).restrict
      (timeAffine t₀ R s hR ⁻¹' I),
      fractionalEnergy s univ univ
        (fun x => φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x)) =
      fractionalEnergy s univ univ
        (fun x => w (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x)) := by
    filter_upwards [hslR] with t ht
    have ht0 : ∀ᵐ x ∂(volume : Measure (Space d)).restrict univ,
        φ (timeAffine t₀ R s hR t, x) =
          w (timeAffine t₀ R s hR t, x) := by
      simpa only [Measure.restrict_univ] using ht
    have htS := spatialAffine_ae_pull x₀ R hR O univ ht0
    have htS' : (fun x => φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x)) =ᵐ[volume]
        (fun x => w (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x)) := by
      change ∀ᵐ x ∂(volume : Measure (Space d)), _
      simpa only [Set.preimage_univ, Measure.restrict_univ] using htS
    exact fractionalEnergy_congr_ae s univ univ htS'
  calc
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s univ univ
        (fun x => φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) =
        (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
          fractionalEnergy s univ univ
            (fun x => w (timeAffine t₀ R s hR t,
              spatialAffine x₀ R hR O x))) := lintegral_congr_ae hnorm
    _ = ENNReal.ofReal (R ^ (-(d : ℝ))) *
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) := by
      simpa only [Set.preimage_univ] using
        fractionalEnergy_time_spatialAffine s I hI univ univ
          MeasurableSet.univ MeasurableSet.univ w hw t₀ x₀ R hR O
    _ = ENNReal.ofReal (R ^ (-(d : ℝ))) *
          (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))) := by
      rw [lintegral_congr_ae hsource]

/-- Amplitude scaling and the space-time Jacobian give finite energy for the pulled-back test. -/
theorem weakTest_integratedEnergy_rescale_amplitude (s c : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s univ univ
        (fun x => c * φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) =
      ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (R ^ (-(d : ℝ))) *
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => φ (t, x))) := by
  simp_rw [fractionalEnergy_smul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [weakTest_integratedEnergy_rescale s I hI D φ φt hφ t₀ x₀ R hR O]
  ac_rfl

/-- The normalized public test's integrated energy remains finite. -/
theorem weakTest_integratedEnergy_rescale_lt_top (s : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s univ univ
        (fun x => a⁻¹ * φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) < ∞ := by
  rw [weakTest_integratedEnergy_rescale_amplitude s a⁻¹ I hI D φ φt hφ
    t₀ x₀ R hR O]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp))
    hφ.2.2.2.2

/-- Scalar multiples remain public weak tests, including the zero multiple. -/
theorem IsWeakTestFunction.const_mul (s : ℝ) (I : Set ℝ)
    (D : Set (Space d)) (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt) (c : ℝ) :
    IsWeakTestFunction s I D (fun z => c * φ z) (fun z => c * φt z) := by
  refine ⟨HasWeakTimeDerivative.const_mul I φ φt hφ.1 c, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hφ.2.1] with z hz
    simp [hz]
  · exact hφ.2.2.1.mul_left
  · intro z hz
    exact hφ.2.2.2.1
      ((tsupport_mul_subset_right (f := fun _ : SpaceTime d => c) (g := φ)) hz)
  · simp_rw [fractionalEnergy_smul]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top (by simp) hφ.2.2.2.2

/-- Product L² membership survives an affine change of space-time variables. -/
theorem memLp_spacetimeAffine_pull (I : Set (SpaceTime d))
    (hI : MeasurableSet I) (φ : SpaceTime d → ℝ)
    (hφ : MemLp φ 2 ((volume : Measure (SpaceTime d)).restrict I))
    (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    MemLp (fun z => φ (spacetimeAffine t₀ x₀ R s hR O z)) 2
      ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' I)) := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  have hm : Measure.map P
      ((volume : Measure (SpaceTime d)).restrict (P ⁻¹' I)) =
      ENNReal.ofReal ((R ^ (d + 2 * s))⁻¹) •
        (volume : Measure (SpaceTime d)).restrict I :=
    spacetimeAffine_map_restrict t₀ x₀ R s hR O I hI
  have hφ' : MemLp φ 2 (Measure.map P
      ((volume : Measure (SpaceTime d)).restrict (P ⁻¹' I))) := by
    rw [hm]
    exact hφ.smul_measure (by simp [Real.rpow_pos_of_pos hR])
  exact hφ'.comp_of_map P.continuous.measurable.aemeasurable

/-- The public weak time derivative obeys the exact parabolic chain factor. -/
theorem HasWeakTimeDerivative.rescale (I : Set ℝ) (hI : MeasurableSet I)
    (φ φt : SpaceTime d → ℝ)
    (hφ : HasWeakTimeDerivative I φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    HasWeakTimeDerivative (timeAffine t₀ R s hR ⁻¹' I)
      (fun z => φ (spacetimeAffine t₀ x₀ R s hR O z))
      (fun z => R ^ (2 * s) *
        φt (spacetimeAffine t₀ x₀ R s hR O z)) := by
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let c := R ^ (2 * s)
  have hc : c ≠ 0 := (Real.rpow_pos_of_pos hR _).ne'
  have hset : P ⁻¹' (I ×ˢ univ) = (T ⁻¹' I) ×ˢ univ := by
    ext z
    simp [P, T, spacetimeAffine, Set.mem_prod, Set.mem_preimage]
  have hLp := memLp_spacetimeAffine_pull (I ×ˢ univ)
    (hI.prod MeasurableSet.univ) φ hφ.1 t₀ x₀ R s hR O
  have hLp_t := memLp_spacetimeAffine_pull (I ×ˢ univ)
    (hI.prod MeasurableSet.univ) φt hφ.2.1 t₀ x₀ R s hR O
  rw [hset] at hLp hLp_t
  refine ⟨hLp, hLp_t.const_mul c, ?_⟩
  intro η hη hsupp htsupp
  let g : ℝ → ℝ := fun u => η (T.symm u)
  have hg := smoothTimeTest_inverse_affine t₀ R s hR I η hη hsupp htsupp
  have hweak := hφ.2.2 g hg.1 hg.2.1 hg.2.2.1
  have hweak0 : ∀ᵐ x ∂(volume : Measure (Space d)).restrict univ,
      (∫ u in I, φ (u, x) * deriv g u) =
        -(∫ u in I, φt (u, x) * g u) := by
    simpa only [Measure.restrict_univ] using hweak
  have hweakS := spatialAffine_ae_pull x₀ R hR O univ hweak0
  have hweakS' : ∀ᵐ x ∂(volume : Measure (Space d)),
      (∫ u in I, φ (u, S x) * deriv g u) =
        -(∫ u in I, φt (u, S x) * g u) := by
    simpa only [Set.preimage_univ, Measure.restrict_univ] using hweakS
  filter_upwards [hweakS'] with x hx
  have hL := timeAffine_integral_restrict_any t₀ R s hR I hI
    (fun u => φ (u, S x) * deriv g u)
  have hRt := timeAffine_integral_restrict_any t₀ R s hR I hI
    (fun u => φt (u, S x) * g u)
  have hderiv (t : ℝ) : deriv η t = c * deriv g (T t) := by
    have hd := hg.2.2.2 t
    change deriv g (T t) = c⁻¹ * deriv η t at hd
    rw [hd]
    simp [hc]
  have hleft : (∫ t in T ⁻¹' I, φ (T t, S x) * deriv η t) =
      ∫ u in I, φ (u, S x) * deriv g u := by
    calc
      (∫ t in T ⁻¹' I, φ (T t, S x) * deriv η t) =
          ∫ t in T ⁻¹' I, c * (φ (T t, S x) * deriv g (T t)) := by
        congr 1
        funext t
        rw [hderiv t]
        ring
      _ = c * (∫ t in T ⁻¹' I, φ (T t, S x) * deriv g (T t)) :=
        integral_const_mul c _
      _ = c * (c⁻¹ * (∫ u in I, φ (u, S x) * deriv g u)) := by
        rw [hL]
      _ = ∫ u in I, φ (u, S x) * deriv g u := by
        field_simp [hc]
  have hright : (∫ t in T ⁻¹' I, c * φt (T t, S x) * η t) =
      ∫ u in I, φt (u, S x) * g u := by
    calc
      (∫ t in T ⁻¹' I, c * φt (T t, S x) * η t) =
          c * (∫ t in T ⁻¹' I, φt (T t, S x) * g (T t)) := by
        rw [← integral_const_mul]
        congr 1
        funext t
        simp only [g, T.symm_apply_apply]
        ring
      _ = c * (c⁻¹ * (∫ u in I, φt (u, S x) * g u)) := by
        rw [hRt]
      _ = ∫ u in I, φt (u, S x) * g u := by
        field_simp [hc]
  change (∫ t in T ⁻¹' I, φ (T t, S x) * deriv η t) =
    -(∫ t in T ⁻¹' I, c * φt (T t, S x) * η t)
  rw [hleft, hright]
  simpa only [Set.preimage_univ, Measure.restrict_univ] using hx

/-- Both L² fields in a public weak test have the expected rescaled representatives. -/
theorem weakTest_memLp_rescale (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (hI : MeasurableSet I) (φ φt : SpaceTime d → ℝ)
    (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    MemLp (fun z => φ (spacetimeAffine t₀ x₀ R s hR O z)) 2
      ((volume : Measure (SpaceTime d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ univ)) ∧
    MemLp (fun z => R ^ (2 * s) *
      φt (spacetimeAffine t₀ x₀ R s hR O z)) 2
      ((volume : Measure (SpaceTime d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ univ)) := by
  have hset : spacetimeAffine t₀ x₀ R s hR O ⁻¹' (I ×ˢ univ) =
      (timeAffine t₀ R s hR ⁻¹' I) ×ˢ univ := by
    ext z
    simp [spacetimeAffine, Set.mem_prod, Set.mem_preimage]
  constructor
  · simpa only [hset] using
      memLp_spacetimeAffine_pull (I ×ˢ univ) (hI.prod MeasurableSet.univ)
        φ hφ.1.1 t₀ x₀ R s hR O
  · have ht := memLp_spacetimeAffine_pull (I ×ˢ univ)
        (hI.prod MeasurableSet.univ) φt hφ.1.2.1 t₀ x₀ R s hR O
    rw [hset] at ht
    exact ht.const_mul (R ^ (2 * s))

/-- A compactly supported public test stays compactly supported after parabolic pullback. -/
theorem weakTest_compactSupport_rescale (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    HasCompactSupport (fun z => φ (spacetimeAffine t₀ x₀ R s hR O z)) := by
  exact hφ.2.2.1.comp_homeomorph (spacetimeAffine t₀ x₀ R s hR O)

/-- The time support of the pulled-back public test remains in the pulled-back interval. -/
theorem weakTest_tsupport_rescale (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    tsupport (fun z => φ (spacetimeAffine t₀ x₀ R s hR O z)) ⊆
      (timeAffine t₀ R s hR ⁻¹' I) ×ˢ univ := by
  change tsupport (φ ∘ (spacetimeAffine t₀ x₀ R s hR O)) ⊆ _
  rw [tsupport_comp_eq_preimage φ (spacetimeAffine t₀ x₀ R s hR O)]
  intro z hz
  have h := hφ.2.2.2.1 hz
  exact h

/-- Exterior a.e. vanishing transports to the actual rescaled spatial domain. -/
theorem weakTest_zeroExterior_rescale (s : ℝ) (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    (fun z => φ (spacetimeAffine t₀ x₀ R s hR O z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict
        ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ
          (spatialAffine x₀ R hR O ⁻¹' D)ᶜ)] 0 := by
  have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ Dᶜ) hφ.2.1
  have hset : spacetimeAffine t₀ x₀ R s hR O ⁻¹' (I ×ˢ Dᶜ) =
      (timeAffine t₀ R s hR ⁻¹' I) ×ˢ
        (spatialAffine x₀ R hR O ⁻¹' D)ᶜ := by
    ext z
    simp [spacetimeAffine, Set.mem_prod, Set.mem_preimage]
  rw [hset] at h
  change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      ((timeAffine t₀ R s hR ⁻¹' I) ×ˢ
        (spatialAffine x₀ R hR O ⁻¹' D)ᶜ),
      φ (spacetimeAffine t₀ x₀ R s hR O z) = 0
  simpa using h

/-- A public weak test pulls back to a legal test with the exact weak-time factor. -/
theorem IsWeakTestFunction.rescale (s : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) (hφ : IsWeakTestFunction s I D φ φt)
    (t₀ : ℝ) (x₀ : Space d) (R c : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsWeakTestFunction s (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D)
      (fun z => c * φ (spacetimeAffine t₀ x₀ R s hR O z))
      (fun z => R ^ (2 * s) * c *
        φt (spacetimeAffine t₀ x₀ R s hR O z)) := by
  let ψ : SpaceTime d → ℝ := fun z => c * φ z
  let ψt : SpaceTime d → ℝ := fun z => c * φt z
  have hψ : IsWeakTestFunction s I D ψ ψt :=
    IsWeakTestFunction.const_mul s I D φ φt hφ c
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa only [ψ, ψt, mul_assoc] using
      HasWeakTimeDerivative.rescale I hI ψ ψt hψ.1 t₀ x₀ R s hR O
  · exact weakTest_zeroExterior_rescale s I D ψ ψt hψ t₀ x₀ R hR O
  · exact weakTest_compactSupport_rescale s I D ψ ψt hψ t₀ x₀ R hR O
  · exact weakTest_tsupport_rescale s I D ψ ψt hψ t₀ x₀ R hR O
  · have hE := weakTest_integratedEnergy_rescale_amplitude s c I hI D φ φt
      hφ t₀ x₀ R hR O
    change (∫⁻ t in timeAffine t₀ R s hR ⁻¹' I,
      fractionalEnergy s univ univ
        (fun x => c * φ (timeAffine t₀ R s hR t,
          spatialAffine x₀ R hR O x))) < ∞
    rw [hE]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) (by simp))
      hφ.2.2.2.2

/-- The inverse time map is another positive affine time map. -/
theorem timeAffine_symm_as_affine (t₀ R s : ℝ) (hR : 0 < R) :
    timeAffine (-(R ^ (2 * s))⁻¹ * t₀) R⁻¹ s (inv_pos.mpr hR) =
      (timeAffine t₀ R s hR).symm := by
  ext t
  simp only [timeAffine_apply, timeAffine_symm_apply,
    Real.inv_rpow hR.le]
  ring

/-- The inverse spatial map uses the inverse orthogonal map and reciprocal scale. -/
theorem spatialAffine_symm_as_affine (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spatialAffine (O.symm (-(R⁻¹ • x₀))) R⁻¹ (inv_pos.mpr hR) O.symm =
      (spatialAffine x₀ R hR O).symm := by
  ext x
  simp only [spatialAffine_apply, spatialAffine_symm_apply,
    map_neg, map_smul, map_sub, smul_sub]
  abel_nf

/-- The inverse parabolic map is itself a forward parabolic affine map. -/
theorem spacetimeAffine_symm_as_affine (t₀ : ℝ) (x₀ : Space d)
    (R s : ℝ) (hR : 0 < R) (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spacetimeAffine (-(R ^ (2 * s))⁻¹ * t₀)
      (O.symm (-(R⁻¹ • x₀))) R⁻¹ s (inv_pos.mpr hR) O.symm =
      (spacetimeAffine t₀ x₀ R s hR O).symm := by
  change Homeomorph.prodCongr _ _ =
    (Homeomorph.prodCongr (timeAffine t₀ R s hR)
      (spatialAffine x₀ R hR O)).symm
  rw [timeAffine_symm_as_affine, spatialAffine_symm_as_affine]
  rfl

/-- Inverse affine transport for an arbitrary public weak time derivative, including
an arbitrary scalar amplitude and the reciprocal parabolic derivative factor. -/
theorem HasWeakTimeDerivative.inverse_rescale (I : Set ℝ) (hI : MeasurableSet I)
    (ψ ψt : SpaceTime d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R s a : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hψ : HasWeakTimeDerivative (timeAffine t₀ R s hR ⁻¹' I) ψ ψt) :
    HasWeakTimeDerivative I
      (fun z => a * ψ ((spacetimeAffine t₀ x₀ R s hR O).symm z))
      (fun z => (R ^ (2 * s))⁻¹ * a *
        ψt ((spacetimeAffine t₀ x₀ R s hR O).symm z)) := by
  let T := timeAffine t₀ R s hR
  have hIr : MeasurableSet (T ⁻¹' I) := hI.preimage T.continuous.measurable
  have hback := HasWeakTimeDerivative.rescale (T ⁻¹' I) hIr
    (fun z => a * ψ z) (fun z => a * ψt z)
    (HasWeakTimeDerivative.const_mul (T ⁻¹' I) ψ ψt hψ a)
    (-(R ^ (2 * s))⁻¹ * t₀) (O.symm (-(R⁻¹ • x₀)))
    R⁻¹ s (inv_pos.mpr hR) O.symm
  rw [timeAffine_symm_as_affine t₀ R s hR,
    spacetimeAffine_symm_as_affine t₀ x₀ R s hR O] at hback
  have hsetT : T.symm ⁻¹' (T ⁻¹' I) = I := by
    ext t
    simp
  rw [hsetT] at hback
  simpa only [Real.inv_rpow hR.le, mul_assoc] using hback

/-- Forward and inverse transport characterize the public weak-test class. -/
theorem IsWeakTestFunction.rescale_iff (s : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R c : ℝ)
    (hR : 0 < R) (hc : c ≠ 0)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    IsWeakTestFunction s I D φ φt ↔
      IsWeakTestFunction s (timeAffine t₀ R s hR ⁻¹' I)
        (spatialAffine x₀ R hR O ⁻¹' D)
        (fun z => c * φ (spacetimeAffine t₀ x₀ R s hR O z))
        (fun z => R ^ (2 * s) * c *
          φt (spacetimeAffine t₀ x₀ R s hR O z)) := by
  constructor
  · intro h
    exact IsWeakTestFunction.rescale s I hI D φ φt h t₀ x₀ R c hR O
  · intro h
    let T := timeAffine t₀ R s hR
    let S := spatialAffine x₀ R hR O
    let P := spacetimeAffine t₀ x₀ R s hR O
    have hIr : MeasurableSet (T ⁻¹' I) := hI.preimage T.continuous.measurable
    have hback := IsWeakTestFunction.rescale s (T ⁻¹' I) hIr (S ⁻¹' D)
      (fun z => c * φ (P z))
      (fun z => R ^ (2 * s) * c * φt (P z)) h
      (-(R ^ (2 * s))⁻¹ * t₀) (O.symm (-(R⁻¹ • x₀)))
      R⁻¹ c⁻¹ (inv_pos.mpr hR) O.symm
    rw [timeAffine_symm_as_affine t₀ R s hR,
      spatialAffine_symm_as_affine x₀ R hR O,
      spacetimeAffine_symm_as_affine t₀ x₀ R s hR O] at hback
    have hsetT : T.symm ⁻¹' (T ⁻¹' I) = I := by
      ext t
      simp
    have hsetS : S.symm ⁻¹' (S ⁻¹' D) = D := by
      ext x
      simp
    rw [hsetT, hsetS] at hback
    convert hback using 1 <;> ext z <;>
      simp [P, hc, Real.inv_rpow hR.le, mul_assoc]
    field_simp [hc, (Real.rpow_pos_of_pos hR _).ne']

/-- An arbitrary normalized public test gives a legal original-variable test. -/
theorem IsWeakTestFunction.inverse_rescale (s : ℝ)
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d))
    (ψ ψt : SpaceTime d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R a : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hψ : IsWeakTestFunction s (timeAffine t₀ R s hR ⁻¹' I)
      (spatialAffine x₀ R hR O ⁻¹' D) ψ ψt) :
    IsWeakTestFunction s I D
      (fun z => a * ψ ((spacetimeAffine t₀ x₀ R s hR O).symm z))
      (fun z => (R ^ (2 * s))⁻¹ * a *
        ψt ((spacetimeAffine t₀ x₀ R s hR O).symm z)) := by
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  have hIr : MeasurableSet (T ⁻¹' I) := hI.preimage T.continuous.measurable
  have hback := IsWeakTestFunction.rescale s (T ⁻¹' I) hIr (S ⁻¹' D)
    ψ ψt hψ (-(R ^ (2 * s))⁻¹ * t₀) (O.symm (-(R⁻¹ • x₀)))
    R⁻¹ a (inv_pos.mpr hR) O.symm
  rw [timeAffine_symm_as_affine t₀ R s hR,
    spatialAffine_symm_as_affine x₀ R hR O,
    spacetimeAffine_symm_as_affine t₀ x₀ R s hR O] at hback
  have hsetT : T.symm ⁻¹' (T ⁻¹' I) = I := by
    ext t
    simp
  have hsetS : S.symm ⁻¹' (S ⁻¹' D) = D := by
    ext x
    simp
  rw [hsetT, hsetS] at hback
  simpa only [Real.inv_rpow hR.le] using hback

end MathLeanDirichletHeatKernelBounds.Internal
