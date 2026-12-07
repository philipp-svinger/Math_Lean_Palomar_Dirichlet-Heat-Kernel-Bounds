/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Elementary operations on the public weak time derivative. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ContDiff
open scoped ENNReal

variable {d : ℕ}

/-- The inverse affine pullback of a normalized smooth time test is an original time test. -/
theorem smoothTimeTest_inverse_affine (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) (η : ℝ → ℝ)
    (hη : ContDiff ℝ ∞ η) (hsupp : HasCompactSupport η)
    (htsupp : tsupport η ⊆ timeAffine t₀ R s hR ⁻¹' I) :
    ContDiff ℝ ∞ (fun u => η ((timeAffine t₀ R s hR).symm u)) ∧
    HasCompactSupport (fun u => η ((timeAffine t₀ R s hR).symm u)) ∧
    tsupport (fun u => η ((timeAffine t₀ R s hR).symm u)) ⊆ I ∧
    ∀ t, deriv (fun u => η ((timeAffine t₀ R s hR).symm u))
      (timeAffine t₀ R s hR t) =
        (R ^ (2 * s))⁻¹ * deriv η t := by
  let T := timeAffine t₀ R s hR
  have hTsmooth : ContDiff ℝ ∞ (fun u : ℝ => T.symm u) := by
    simp only [T, timeAffine_symm_apply]
    fun_prop
  refine ⟨hη.comp hTsmooth, hsupp.comp_homeomorph T.symm, ?_, ?_⟩
  · change tsupport (η ∘ T.symm) ⊆ I
    rw [tsupport_comp_eq_preimage η T.symm]
    intro u hu
    have hu' := htsupp hu
    change T (T.symm u) ∈ I at hu'
    rwa [T.apply_symm_apply] at hu'
  · intro t
    have hlin : HasDerivAt (fun u : ℝ => T.symm u) (R ^ (2 * s))⁻¹ (T t) := by
      have hfun : (fun u : ℝ => T.symm u) =
          fun u => (R ^ (2 * s))⁻¹ * (u - t₀) := by
        funext u
        exact timeAffine_symm_apply t₀ R s hR u
      rw [hfun]
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id (T t)).sub_const t₀).const_mul (R ^ (2 * s))⁻¹)
    have hdiff : DifferentiableAt ℝ η t := (hη.differentiable (by simp)) t
    have hdiff' : DifferentiableAt ℝ η (T.symm (T t)) := by
      simpa only [T.symm_apply_apply] using hdiff
    have h := hdiff'.hasDerivAt.comp (T t) hlin
    change deriv (η ∘ T.symm) (T t) = (R ^ (2 * s))⁻¹ * deriv η t
    simpa only [T.symm_apply_apply, mul_comm] using h.deriv

/-- Affine time substitution for an a.e. measurable real integrand on a restricted interval. -/
theorem timeAffine_integral_restrict_aemeasurable (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) (hI : MeasurableSet I) (f : ℝ → ℝ)
    (hf : AEMeasurable f ((volume : Measure ℝ).restrict I)) :
    (∫ t in timeAffine t₀ R s hR ⁻¹' I, f (timeAffine t₀ R s hR t)) =
      (R ^ (2 * s))⁻¹ * (∫ t in I, f t) := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have heq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, f t = g t :=
    hf.ae_eq_mk
  have heqR := timeAffine_ae_pull t₀ R s hR I heq
  calc
    (∫ t in timeAffine t₀ R s hR ⁻¹' I, f (timeAffine t₀ R s hR t)) =
        (∫ t in timeAffine t₀ R s hR ⁻¹' I, g (timeAffine t₀ R s hR t)) :=
      integral_congr_ae heqR
    _ = (R ^ (2 * s))⁻¹ * (∫ t in I, g t) :=
      timeAffine_integral_restrict t₀ R s hR I hI g hg
    _ = (R ^ (2 * s))⁻¹ * (∫ t in I, f t) := by
      rw [integral_congr_ae heq]

/-- Affine substitution also holds for arbitrary real integrands by measurable embedding. -/
theorem timeAffine_integral_restrict_any (t₀ R s : ℝ) (hR : 0 < R)
    (I : Set ℝ) (hI : MeasurableSet I) (f : ℝ → ℝ) :
    (∫ t in timeAffine t₀ R s hR ⁻¹' I, f (timeAffine t₀ R s hR t)) =
      (R ^ (2 * s))⁻¹ * (∫ t in I, f t) := by
  let T := timeAffine t₀ R s hR
  calc
    (∫ t, f (T t) ∂(volume : Measure ℝ).restrict (T ⁻¹' I)) =
        ∫ u, f u ∂Measure.map T
          ((volume : Measure ℝ).restrict (T ⁻¹' I)) :=
      (T.measurableEmbedding.integral_map f).symm
    _ = (R ^ (2 * s))⁻¹ * (∫ t in I, f t) := by
      rw [timeAffine_map_restrict t₀ R s hR I hI, integral_smul_measure]
      simp [ENNReal.toReal_ofReal,
        inv_nonneg.mpr (Real.rpow_pos_of_pos hR _).le]

/-- A constant spatial and temporal amplitude multiplies the weak derivative by the same factor. -/
theorem HasWeakTimeDerivative.const_mul (I : Set ℝ)
    (φ φt : SpaceTime d → ℝ) (h : HasWeakTimeDerivative I φ φt) (c : ℝ) :
    HasWeakTimeDerivative I (fun z => c * φ z) (fun z => c * φt z) := by
  rcases h with ⟨hφ, hφt, hweak⟩
  refine ⟨hφ.const_mul c, hφt.const_mul c, ?_⟩
  intro η hη hsupp htsupp
  filter_upwards [hweak η hη hsupp htsupp] with x hx
  simp only [mul_assoc, integral_const_mul, hx]
  ring

/-- Reverse the restricted product Fubini conclusion without requiring the predicate to be
measurable; the implication from product a.e. to iterated a.e. works for arbitrary predicates. -/
theorem ae_time_slices_of_ae_spacetime_restrict {I : Set ℝ} {D : Set (Space d)}
    {p : SpaceTime d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), p z) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict D,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict I, p (t, x) := by
  rw [spacetime_restrict_eq_prod] at h
  have hs : ∀ᵐ z ∂((volume : Measure (Space d)).restrict D).prod
      ((volume : Measure ℝ).restrict I), p (z.2, z.1) := by
    have hm := (Measure.measurePreserving_swap :
      MeasurePreserving Prod.swap
        (((volume : Measure (Space d)).restrict D).prod
          ((volume : Measure ℝ).restrict I))
        (((volume : Measure ℝ).restrict I).prod
          ((volume : Measure (Space d)).restrict D)))
    exact ae_of_ae_map hm.measurable.aemeasurable (by simpa [Measure.prod_swap] using h)
  exact Measure.ae_ae_of_ae_prod hs

/-- Each smooth time test annihilates the derivative on the exterior, with the
exceptional spatial set allowed to depend on the test. -/
theorem HasWeakTimeDerivative.zero_exterior_test (I : Set ℝ) (D : Set (Space d))
    (φ φt : SpaceTime d → ℝ) (h : HasWeakTimeDerivative I φ φt)
    (hzero : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hsupp : HasCompactSupport η)
    (htsupp : tsupport η ⊆ I) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ,
      (∫ t in I, φt (t, x) * η t) = 0 := by
  have hz := ae_time_slices_of_ae_spacetime_restrict (I := I) (D := Dᶜ) hzero
  have hw := ae_restrict_of_ae (s := Dᶜ) (h.2.2 η hη hsupp htsupp)
  filter_upwards [hz, hw] with x hx hweak
  have hleft : (∫ t in I, φ (t, x) * deriv η t) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with t ht
    simp [ht]
  rw [hleft] at hweak
  exact neg_eq_zero.mp hweak.symm

/-- The scalar final step after a simultaneous exceptional-set argument has supplied all
time tests at one spatial point. The integrability is retained explicitly. -/
theorem weak_derivative_scalar_zero_of_all_tests (I : Set ℝ) (hI : IsOpen I)
    (f : ℝ → ℝ) (hf : IntegrableOn f I)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ I → (∫ t in I, f t * η t) = 0) :
    f =ᵐ[(volume : Measure ℝ).restrict I] 0 := by
  have hz := hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := (volume : Measure ℝ).restrict I) (f := f)
    (LocallyIntegrable.locallyIntegrableOn
      (Integrable.locallyIntegrable (show Integrable f
        ((volume : Measure ℝ).restrict I) from hf)) I)
    (fun η hη hsupp htsupp => by
      simpa only [smul_eq_mul, mul_comm] using h η hη hsupp htsupp)
  filter_upwards [hz, ae_restrict_mem hI.measurableSet] with t ht htI
  exact ht htI

/-- The public weak identity depends only on the space-time a.e. classes of both fields. -/
theorem HasWeakTimeDerivative.congr_ae (I : Set ℝ)
    (φ ψ φt ψt : SpaceTime d → ℝ)
    (h : HasWeakTimeDerivative I φ φt)
    (hφ : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψ)
    (hφt : φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψt) :
    HasWeakTimeDerivative I ψ ψt := by
  have hψLp : MemLp ψ 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
    (memLp_congr_ae hφ).mp h.1
  have hψtLp : MemLp ψt 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)) :=
    (memLp_congr_ae hφt).mp h.2.1
  refine ⟨hψLp, hψtLp, ?_⟩
  have hφs := ae_time_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ) hφ
  have hφts := ae_time_slices_of_ae_spacetime_restrict (I := I) (D := Set.univ) hφt
  simp only [Measure.restrict_univ] at hφs hφts
  intro η hη hsupp htsupp
  filter_upwards [h.2.2 η hη hsupp htsupp, hφs, hφts]
    with x hx hxs hxts
  calc
    (∫ t in I, ψ (t, x) * deriv η t) =
        (∫ t in I, φ (t, x) * deriv η t) := by
      apply integral_congr_ae
      filter_upwards [hxs] with t ht
      rw [← ht]
    _ = -(∫ t in I, φt (t, x) * η t) := hx
    _ = -(∫ t in I, ψt (t, x) * η t) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hxts] with t ht
      rw [ht]

/-- A public weak derivative can be represented by jointly measurable fields without changing
its weak identity or its space-time a.e. classes. -/
theorem HasWeakTimeDerivative.measurable_representatives (I : Set ℝ)
    (φ φt : SpaceTime d → ℝ) (h : HasWeakTimeDerivative I φ φt) :
    ∃ ψ ψt : SpaceTime d → ℝ,
      Measurable ψ ∧ Measurable ψt ∧ HasWeakTimeDerivative I ψ ψt ∧
      φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψ ∧
      φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψt := by
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ Set.univ)
  let hφ := h.1.aestronglyMeasurable.aemeasurable
  let hφt := h.2.1.aestronglyMeasurable.aemeasurable
  let ψ := hφ.mk φ
  let ψt := hφt.mk φt
  have heq : φ =ᵐ[μ] ψ := hφ.ae_eq_mk
  have heqt : φt =ᵐ[μ] ψt := hφt.ae_eq_mk
  exact ⟨ψ, ψt, hφ.measurable_mk, hφt.measurable_mk,
    HasWeakTimeDerivative.congr_ae I φ ψ φt ψt h heq heqt, heq, heqt⟩

/-- Product L² membership identifies the canonical L²-valued time sections with the
concrete spatial slices for almost every time in the given interval. -/
theorem ae_spatialL2Section_rep (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : Measurable u)
    (hLp : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (spatialL2Section u t : Space d → ℝ) =ᵐ[volume]
        (fun x => u (t, x)) := by
  have hN : mixedLpNorm 2 2 I Set.univ u < (⊤ : ENNReal) := by
    rw [mixedLpNorm_two_two_eq_prod I Set.univ u hu]
    exact hLp.eLpNorm_lt_top
  have hN' : eLpNorm
      (fun t : ℝ => eLpNorm (fun x => u (t, x)) 2
        (volume : Measure (Space d))) 2
      ((volume : Measure ℝ).restrict I) < (⊤ : ENNReal) := by
    simpa only [mixedLpNorm, Measure.restrict_univ] using hN
  have ha := ae_lt_top_of_ennreal_eLpNorm_lt_top
    ((volume : Measure ℝ).restrict I) 2 (by norm_num)
    (fun t : ℝ => eLpNorm (fun x => u (t, x)) 2
      (volume : Measure (Space d))) hN'
  filter_upwards [ha] with t ht
  exact spatialL2Section_ae u t ht

/-- A concrete space-time L² field gives a strongly measurable L²-valued time map
that itself belongs to temporal L². -/
theorem memLp_spatialL2Section (I : Set ℝ) (u : SpaceTime d → ℝ)
    (hu : Measurable u)
    (hLp : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ))) :
    MemLp (spatialL2Section u) 2 ((volume : Measure ℝ).restrict I) := by
  let μ : Measure ℝ := (volume : Measure ℝ).restrict I
  let N : ℝ → ENNReal := fun t =>
    eLpNorm (fun x => u (t, x)) 2 (volume : Measure (Space d))
  have hN : eLpNorm N 2 μ < (⊤ : ENNReal) := by
    have h : mixedLpNorm 2 2 I Set.univ u < (⊤ : ENNReal) := by
      rw [mixedLpNorm_two_two_eq_prod I Set.univ u hu]
      exact hLp.eLpNorm_lt_top
    simpa only [N, μ, mixedLpNorm, Measure.restrict_univ] using h
  have ha := ae_lt_top_of_ennreal_eLpNorm_lt_top μ 2 (by norm_num) N hN
  have hF := measurable_spatialL2Section u hu
  have heq : ∀ᵐ t ∂μ, ‖spatialL2Section u t‖ₑ = N t := by
    filter_upwards [ha] with t ht
    rw [Lp.eNorm_def, eLpNorm_congr_ae (spatialL2Section_ae u t ht)]
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num), ← eLpNorm_eNorm (spatialL2Section u)
    (hF.aestronglyMeasurable.mono_measure Measure.restrict_le_self)]
  exact (eLpNorm_congr_ae heq).trans_lt hN

/-- An exterior zero condition for a jointly measurable field passes to its canonical
L²-valued time sections, with one exceptional set of times independent of space. -/
theorem ae_spatialL2Section_zero_exterior (I : Set ℝ) (D : Set (Space d))
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hLp : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (hzero : u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (spatialL2Section u t : Space d → ℝ) =ᵐ[
        (volume : Measure (Space d)).restrict Dᶜ] 0 := by
  have hrep := ae_spatialL2Section_rep I u hu hLp
  have hz := ae_slices_of_ae_spacetime_restrict hzero
  filter_upwards [hrep, hz] with t ht htz
  filter_upwards [ae_restrict_of_ae (s := Dᶜ) ht, htz] with x htx hx
  exact htx.trans hx

/-- A smooth compactly supported time test multiplies an L²-valued time section
to a Bochner-integrable L² field, the analytic input for the vector-valued
fundamental lemma. -/
theorem integrable_smoothTimeTest_smul_spatialL2Section (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hLp : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hsupp : HasCompactSupport η) :
    Integrable (fun t => η t • spatialL2Section u t)
      ((volume : Measure ℝ).restrict I) := by
  have hη2 : MemLp η 2 ((volume : Measure ℝ).restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hsupp).mono_measure
      Measure.restrict_le_self
  exact memLp_one_iff_integrable.mp
    (hη2.smul (memLp_spatialL2Section I u hu hLp))

/-- The tensor of two scalar L² fields is in product L². This supplies the absolute
integrability needed to interchange time integration and a spatial L² pairing. -/
theorem memLp_time_space_tensor (I : Set ℝ) (η : ℝ → ℝ)
    (hη : MemLp η 2 ((volume : Measure ℝ).restrict I))
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    MemLp (fun z : SpaceTime d => η z.1 * v z.2) 2
      (((volume : Measure ℝ).restrict I).prod (volume : Measure (Space d))) := by
  apply (memLp_two_iff_integrable_sq
    (hη.aestronglyMeasurable.comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd)).2
  simpa only [Pi.mul_apply, mul_pow] using hη.integrable_sq.mul_prod (Lp.memLp v).integrable_sq

/-- Fubini identifies a smooth-time Bochner pairing with the public scalar time
pairings, after testing against an arbitrary spatial L² vector. -/
theorem inner_integral_smoothTimeTest_spatialL2Section (I : Set ℝ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (hLp : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hsupp : HasCompactSupport η)
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    inner ℝ v (∫ t in I, η t • spatialL2Section u t) =
      ∫ x, v x * (∫ t in I, u (t, x) * η t) := by
  have hηLp : MemLp η 2 ((volume : Measure ℝ).restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hsupp).mono_measure
      Measure.restrict_le_self
  have huLp : MemLp u 2
      (((volume : Measure ℝ).restrict I).prod (volume : Measure (Space d))) := by
    simpa only [spacetime_restrict_eq_prod, Measure.restrict_univ] using hLp
  have hint : Integrable (fun z : SpaceTime d => v z.2 * (u z * η z.1))
      (((volume : Measure ℝ).restrict I).prod (volume : Measure (Space d))) := by
    have h := memLp_one_iff_integrable.mp
      ((memLp_time_space_tensor I η hηLp v).mul huLp)
    convert h using 1
    ext z
    simp only [Pi.mul_apply]
    ring
  rw [← integral_inner
    (integrable_smoothTimeTest_smul_spatialL2Section I u hu hLp η hη hsupp)]
  calc
    (∫ t in I, inner ℝ v (η t • spatialL2Section u t)) =
        ∫ t in I, ∫ x, v x * (u (t, x) * η t) := by
      apply integral_congr_ae
      filter_upwards [ae_spatialL2Section_rep I u hu hLp] with t ht
      rw [inner_smul_right, L2.inner_def, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      simp only [RCLike.inner_apply, conj_trivial, hx]
      ring
    _ = ∫ x, ∫ t in I, v x * (u (t, x) * η t) :=
      integral_integral_swap hint
    _ = ∫ x, v x * (∫ t in I, u (t, x) * η t) := by
      simp only [integral_const_mul]

/-- The public scalar weak identity is an identity of Bochner integrals in spatial L².
There is no exchange of the smooth-test quantifier with an a.e. spatial quantifier. -/
theorem HasWeakTimeDerivative.l2_identity (I : Set ℝ)
    (φ φt : SpaceTime d → ℝ) (hφ : Measurable φ) (hφt : Measurable φt)
    (h : HasWeakTimeDerivative I φ φt)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hsupp : HasCompactSupport η)
    (htsupp : tsupport η ⊆ I) :
    (∫ t in I, deriv η t • spatialL2Section φ t) =
      -(∫ t in I, η t • spatialL2Section φt t) := by
  apply ext_inner_left ℝ
  intro v
  rw [inner_neg_right,
    inner_integral_smoothTimeTest_spatialL2Section I φ hφ h.1
      (deriv η) (contDiff_infty_iff_deriv.mp hη).2 hsupp.deriv v,
    inner_integral_smoothTimeTest_spatialL2Section I φt hφt h.2.1 η hη hsupp v,
    ← integral_neg]
  apply integral_congr_ae
  filter_upwards [h.2.2 η hη hsupp htsupp] with x hx
  rw [hx, mul_neg]

/-- Temporal L² vector fields are determined by their smooth compact time pairings. -/
theorem ae_eq_of_smoothTimeTest_integrals_eq
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (I : Set ℝ) (hI : IsOpen I) (f g : ℝ → F)
    (hf : MemLp f 2 ((volume : Measure ℝ).restrict I))
    (hg : MemLp g 2 ((volume : Measure ℝ).restrict I))
    (heq : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ I → (∫ t in I, η t • f t) = ∫ t in I, η t • g t) :
    f =ᵐ[(volume : Measure ℝ).restrict I] g := by
  have hz := hI.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (μ := (volume : Measure ℝ).restrict I) (f := fun t => f t - g t)
    (((hf.sub hg).locallyIntegrable (by norm_num)).locallyIntegrableOn I) ?_
  · filter_upwards [hz, ae_restrict_mem hI.measurableSet] with t ht htI
    exact sub_eq_zero.mp (ht htI)
  · intro η hη hsupp htsupp
    have hηLp : MemLp η 2 ((volume : Measure ℝ).restrict I) :=
      (hη.continuous.memLp_of_hasCompactSupport hsupp).mono_measure
        Measure.restrict_le_self
    simp only [smul_sub]
    have hfi : Integrable (fun t => η t • f t) ((volume : Measure ℝ).restrict I) :=
      memLp_one_iff_integrable.mp (hηLp.smul hf)
    have hgi : Integrable (fun t => η t • g t) ((volume : Measure ℝ).restrict I) :=
      memLp_one_iff_integrable.mp (hηLp.smul hg)
    rw [integral_sub hfi hgi, heq η hη hsupp htsupp, sub_self]

/-- Equality of canonical spatial L² sections recovers equality of the concrete
jointly measurable fields in space-time. -/
theorem ae_eq_spacetime_of_ae_spatialL2Section (I : Set ℝ)
    (u v : SpaceTime d → ℝ) (hu : Measurable u) (hv : Measurable v)
    (huLp : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (hvLp : MemLp v 2 ((volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)))
    (heq : spatialL2Section u =ᵐ[(volume : Measure ℝ).restrict I] spatialL2Section v) :
    u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] v := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hu hv)).2
  filter_upwards [heq, ae_spatialL2Section_rep I u hu huLp,
    ae_spatialL2Section_rep I v hv hvLp] with t ht htu htv
  rw [ht] at htu
  exact htu.symm.trans htv

/-- Uniqueness of the public weak derivative for jointly measurable representatives. -/
theorem HasWeakTimeDerivative.unique_measurable (I : Set ℝ) (hI : IsOpen I)
    (φ φt ψt : SpaceTime d → ℝ)
    (hφ : Measurable φ) (hφt : Measurable φt) (hψt : Measurable ψt)
    (h : HasWeakTimeDerivative I φ φt) (h' : HasWeakTimeDerivative I φ ψt) :
    φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψt := by
  apply ae_eq_spacetime_of_ae_spatialL2Section I φt ψt hφt hψt h.2.1 h'.2.1
  apply ae_eq_of_smoothTimeTest_integrals_eq I hI
    (spatialL2Section φt) (spatialL2Section ψt)
    (memLp_spatialL2Section I φt hφt h.2.1)
    (memLp_spatialL2Section I ψt hψt h'.2.1)
  intro η hη hsupp htsupp
  exact neg_injective ((HasWeakTimeDerivative.l2_identity I φ φt hφ hφt h
    η hη hsupp htsupp).symm.trans
      (HasWeakTimeDerivative.l2_identity I φ ψt hφ hψt h' η hη hsupp htsupp))

/-- The public weak time derivative is unique on every open time interval. -/
theorem HasWeakTimeDerivative.unique (I : Set ℝ) (hI : IsOpen I)
    (φ φt ψt : SpaceTime d → ℝ)
    (h : HasWeakTimeDerivative I φ φt) (h' : HasWeakTimeDerivative I φ ψt) :
    φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] ψt := by
  obtain ⟨f, ft, hf, hft, hw, he, het⟩ :=
    HasWeakTimeDerivative.measurable_representatives I φ φt h
  let hg := h'.2.1.aestronglyMeasurable.aemeasurable
  let gt := hg.mk ψt
  have hgt : Measurable gt := hg.measurable_mk
  have hegt : ψt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)] gt :=
    hg.ae_eq_mk
  have hw' := HasWeakTimeDerivative.congr_ae I φ f ψt gt h' he hegt
  exact het.trans ((HasWeakTimeDerivative.unique_measurable I hI f ft gt
    hf hft hgt hw hw').trans hegt.symm)

/-- Spatial restriction of the L²-valued identity proves exterior support, without
assuming the exterior is measurable or choosing exceptional sets for all tests. -/
theorem HasWeakTimeDerivative.zero_outside_measurable (I : Set ℝ) (hI : IsOpen I)
    (D : Set (Space d)) (φ φt : SpaceTime d → ℝ)
    (hφ : Measurable φ) (hφt : Measurable φt) (h : HasWeakTimeDerivative I φ φt)
    (hzero : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
  let L := LpToLpRestrictCLM (Space d) ℝ ℝ (volume : Measure (Space d)) 2 Dᶜ
  have hφzero : (fun t => L (spatialL2Section φ t)) =ᵐ[
      (volume : Measure ℝ).restrict I] 0 := by
    filter_upwards [ae_spatialL2Section_zero_exterior I D φ hφ h.1 hzero] with t ht
    apply Lp.ext
    exact (LpToLpRestrictCLM_coeFn ℝ Dᶜ (spatialL2Section φ t)).trans
      (ht.trans (Lp.coeFn_zero ℝ 2 ((volume : Measure (Space d)).restrict Dᶜ)).symm)
  have hφtzero : (fun t => L (spatialL2Section φt t)) =ᵐ[
      (volume : Measure ℝ).restrict I] 0 := by
    apply ae_eq_of_smoothTimeTest_integrals_eq I hI _ _
      (L.comp_memLp' (memLp_spatialL2Section I φt hφt h.2.1)) (MemLp.zero)
    intro η hη hsupp htsupp
    have hid := congrArg L
      (HasWeakTimeDerivative.l2_identity I φ φt hφ hφt h η hη hsupp htsupp)
    have hi := integrable_smoothTimeTest_smul_spatialL2Section I φ hφ h.1
      (deriv η) (contDiff_infty_iff_deriv.mp hη).2 hsupp.deriv
    have hit := integrable_smoothTimeTest_smul_spatialL2Section I φt hφt h.2.1
      η hη hsupp
    rw [map_neg, ← L.integral_comp_comm hi, ← L.integral_comp_comm hit] at hid
    simp only [map_smul] at hid
    have hz : (∫ t in I, deriv η t • L (spatialL2Section φ t)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hφzero] with t ht
      simp [ht]
    rw [hz] at hid
    simpa using neg_eq_zero.mp hid.symm
  rw [spacetime_restrict_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hφt measurable_const)).2
  filter_upwards [hφtzero, ae_spatialL2Section_rep I φt hφt h.2.1] with t ht hrep
  have hr := LpToLpRestrictCLM_coeFn ℝ Dᶜ (spatialL2Section φt t)
  change (L (spatialL2Section φt t) : Space d → ℝ) =ᵐ[_] _ at hr
  rw [ht] at hr
  have hrep' : (spatialL2Section φt t : Space d → ℝ) =ᵐ[
      (volume : Measure (Space d)).restrict Dᶜ] (fun x => φt (t, x)) :=
    ae_restrict_of_ae hrep
  filter_upwards [hrep', hr,
    Lp.coeFn_zero ℝ 2 ((volume : Measure (Space d)).restrict Dᶜ)] with x hx hrx hz
  exact hx.symm.trans (hrx.symm.trans hz)

/-- If a public weak test vanishes outside a spatial set, its time derivative also
vanishes there, as a simultaneous space-time a.e. statement. -/
theorem HasWeakTimeDerivative.zero_outside (I : Set ℝ) (hI : IsOpen I)
    (D : Set (Space d)) (φ φt : SpaceTime d → ℝ)
    (h : HasWeakTimeDerivative I φ φt)
    (hzero : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0) :
    φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] 0 := by
  obtain ⟨f, ft, hf, hft, hw, he, het⟩ :=
    HasWeakTimeDerivative.measurable_representatives I φ φt h
  have hsub : I ×ˢ Dᶜ ⊆ I ×ˢ Set.univ :=
    Set.prod_mono (Set.Subset.rfl) (Set.subset_univ _)
  have he' : φ =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] f :=
    ae_restrict_of_ae_restrict_of_subset hsub he
  have het' : φt =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ Dᶜ)] ft :=
    ae_restrict_of_ae_restrict_of_subset hsub het
  exact het'.trans (HasWeakTimeDerivative.zero_outside_measurable I hI D f ft
    hf hft hw (he'.symm.trans hzero))

end MathLeanDirichletHeatKernelBounds.Internal
