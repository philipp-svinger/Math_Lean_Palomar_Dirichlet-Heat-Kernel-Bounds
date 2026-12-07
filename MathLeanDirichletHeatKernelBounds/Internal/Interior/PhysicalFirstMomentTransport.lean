/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A parabolic affine change of variables transports the integrable first translation moment from
physical to unit coordinates. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem shifted_halfBall_mem_doubleBall
    {d : ℕ} (x₀ x k : Space d) {R : ℝ} (hR : 0 < R) (hk : ‖k‖ ≤ 1 / 256)
    (hx : x ∈ ball x₀ (R / 2)) : x + R • k ∈ ball x₀ (2 * R) := by
  change dist x x₀ < R / 2 at hx
  have hxnorm : ‖x - x₀‖ < R / 2 := by
    simpa only [dist_eq_norm] using hx
  have hshiftNorm : ‖R • k‖ ≤ R / 256 := by
    calc
      ‖R • k‖ = R * ‖k‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      _ ≤ R * (1 / 256 : ℝ) := mul_le_mul_of_nonneg_left hk hR.le
      _ = R / 256 := by ring
  have hnorm : ‖(x + R • k) - x₀‖ < 2 * R := by
    calc
      ‖(x + R • k) - x₀‖ = ‖(x - x₀) + R • k‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖R • k‖ := norm_add_le _ _
      _ ≤ ‖x - x₀‖ + R / 256 := add_le_add le_rfl hshiftNorm
      _ < R / 2 + R / 256 := by linarith only [hxnorm]
      _ < 2 * R := by nlinarith [hR]
  rw [Metric.mem_ball, dist_eq_norm]
  exact hnorm

/-- The actual first spatial-difference `p`-moment on the physical half-ball
is integrable, its affine unit-scale counterpart is integrable, and their
nested ordinary integrals have the exact parabolic Jacobian relation. The unit
function is the actual composition `u ∘ P`; no measurable representative or
moment-integrability premise is supplied. -/
theorem physical_first_moment_transport
    {d : ℕ} (_hd : 0 < d) {s : ℝ} (_hs : 0 < s) (b : ℝ)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) {p : ℝ} (hp : 0 < p)
    (k : Space d) (hk : ‖k‖ ≤ (1 : ℝ) / 256)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo (b - R ^ (2 * s)) b ×ˢ (Set.univ : Set (Space d)))))
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (b - R ^ (2 * s)) b ×ˢ ball x₀ (2 * R)), |u z| ≤ 1) :
    let J : Set ℝ := Ioo (b - R ^ (2 * s)) b
    let Iunit : Set ℝ := Ioo (-1) 0
    let Bphysical : Set (Space d) := ball x₀ (R / 2)
    let Bunit : Set (Space d) := ball (0 : Space d) (1 / 2)
    let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
    let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine b x₀ R s hR O
    let uR : SpaceTime d → ℝ := fun z => u (P z)
    let F : SpaceTime d → ℝ := fun z =>
      |u (z.1, z.2 + R • k) - u z| ^ p
    let G : SpaceTime d → ℝ := fun z =>
      |uR (z.1, z.2 + k) - uR z| ^ p
    Integrable F (volume.restrict (J ×ˢ Bphysical)) ∧
      Integrable G (volume.restrict (Iunit ×ˢ Bunit)) ∧
      (∫ t in Iunit, ∫ x in Bunit, G (t, x)) =
        (R ^ ((d : ℝ) + 2 * s))⁻¹ *
          (∫ t in J, ∫ x in Bphysical, F (t, x)) := by
  let J : Set ℝ := Ioo (b - R ^ (2 * s)) b
  let Iunit : Set ℝ := Ioo (-1) 0
  let Bphysical : Set (Space d) := ball x₀ (R / 2)
  let Bunit : Set (Space d) := ball (0 : Space d) (1 / 2)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T : ℝ ≃ₜ ℝ := timeAffine b R s hR
  let S : Space d ≃ₜ Space d := spatialAffine x₀ R hR O
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine b x₀ R s hR O
  let uR : SpaceTime d → ℝ := fun z => u (P z)
  let F : SpaceTime d → ℝ := fun z =>
    |u (z.1, z.2 + R • k) - u z| ^ p
  let G : SpaceTime d → ℝ := fun z =>
    |uR (z.1, z.2 + k) - uR z| ^ p
  let A : Set (SpaceTime d) := J ×ˢ Bphysical
  let Aunit : Set (SpaceTime d) := Iunit ×ˢ Bunit
  let E : Set (SpaceTime d) := J ×ˢ ball x₀ (2 * R)
  let μJ : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (J ×ˢ (Set.univ : Set (Space d)))
  let μA : Measure (SpaceTime d) := (volume : Measure (SpaceTime d)).restrict A
  let μunit : Measure (SpaceTime d) := (volume : Measure (SpaceTime d)).restrict Aunit
  let τ : SpaceTime d → SpaceTime d := fun z => (z.1, z.2 + R • k)
  change Integrable F μA ∧ Integrable G μunit ∧
    (∫ t in Iunit, ∫ x in Bunit, G (t, x)) =
      (R ^ ((d : ℝ) + 2 * s))⁻¹ *
        (∫ t in J, ∫ x in Bphysical, F (t, x))
  have hJmeas : MeasurableSet J := measurableSet_Ioo
  have hIunitmeas : MeasurableSet Iunit := measurableSet_Ioo
  have hBphysicalmeas : MeasurableSet Bphysical := Metric.isOpen_ball.measurableSet
  have hBunitmeas : MeasurableSet Bunit := Metric.isOpen_ball.measurableSet
  have hAmeas : MeasurableSet A := hJmeas.prod hBphysicalmeas
  have hAunitmeas : MeasurableSet Aunit := hIunitmeas.prod hBunitmeas
  have hEmeas : MeasurableSet E := hJmeas.prod Metric.isOpen_ball.measurableSet
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict J) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict Bphysical) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict Iunit) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict Bunit) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hμAfin : IsFiniteMeasure μA := by
    change IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict
      (J ×ˢ Bphysical))
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hμunitfin : IsFiniteMeasure μunit := by
    change IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict
      (Iunit ×ˢ Bunit))
    rw [spacetime_restrict_eq_prod]
    infer_instance
  let : IsFiniteMeasure μA := hμAfin
  let : IsFiniteMeasure μunit := hμunitfin
  have hrad : R / 2 ≤ 2 * R := by linarith
  have hAsubE : A ⊆ E := by
    exact Set.prod_mono Subset.rfl (ball_subset_ball hrad)
  have hAsubJ : A ⊆ J ×ˢ (Set.univ : Set (Space d)) := by
    exact Set.prod_mono Subset.rfl (Set.subset_univ _)
  have hτpreserving : MeasurePreserving τ μJ μJ := by
    dsimp only [τ, μJ]
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
    exact (MeasurePreserving.id (volume.restrict J)).prod
      (measurePreserving_add_right (volume : Measure (Space d)) (R • k))
  have hshiftAESM : AEStronglyMeasurable (fun z => u (τ z)) μJ := by
    simpa only [Function.comp_def] using hu.comp_measurePreserving hτpreserving
  have hdeltaAESM : AEStronglyMeasurable (fun z => u (τ z) - u z) μA := by
    have hdeltaJ : AEStronglyMeasurable (fun z => u (τ z) - u z) μJ :=
      hshiftAESM.sub hu
    exact hdeltaJ.mono_measure (Measure.restrict_mono hAsubJ le_rfl)
  have hlocalImp : ∀ᵐ z ∂μJ, z ∈ E → |u z| ≤ 1 := by
    exact ae_restrict_of_ae ((ae_restrict_iff' hEmeas).1 hlocal)
  have hshiftImp : ∀ᵐ z ∂μJ, τ z ∈ E → |u (τ z)| ≤ 1 := by
    simpa only [Function.comp_def] using
      hτpreserving.quasiMeasurePreserving.ae hlocalImp
  have hbaseBound : ∀ᵐ z ∂μA, |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset hAsubE hlocal
  have hshiftImpA : ∀ᵐ z ∂μA, τ z ∈ E → |u (τ z)| ≤ 1 :=
    hshiftImp.filter_mono (ae_mono (Measure.restrict_mono hAsubJ le_rfl))
  have hτmapsA : ∀ z ∈ A, τ z ∈ E := fun z hz =>
    ⟨hz.1, shifted_halfBall_mem_doubleBall x₀ z.2 k hR hk hz.2⟩
  have hshiftBound : ∀ᵐ z ∂μA, |u (τ z)| ≤ 1 := by
    filter_upwards [hshiftImpA, ae_restrict_mem hAmeas] with z hz hzA
    exact hz (hτmapsA z hzA)
  have hdeltaBound : ∀ᵐ z ∂μA, |u (τ z) - u z| ≤ 2 := by
    filter_upwards [hbaseBound, hshiftBound] with z hu0 hu1
    calc
      |u (τ z) - u z| ≤ |u (τ z)| + |u z| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add hu1 hu0
      _ = 2 := by norm_num
  have hpowerAESM : AEStronglyMeasurable
      (fun z => |u (τ z) - u z| ^ p) μA := by
    have hpow : Continuous (fun a : ℝ => |a| ^ p) :=
      continuous_abs.rpow_const (fun _ => Or.inr hp.le)
    exact hpow.comp_aestronglyMeasurable hdeltaAESM
  have hpowerBound : ∀ᵐ z ∂μA,
      |(|u (τ z) - u z| ^ p)| ≤ (2 : ℝ) ^ p := by
    filter_upwards [hdeltaBound] with z hz
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hz hp.le
  have hFint : Integrable F μA := by
    change Integrable (fun z => |u (τ z) - u z| ^ p) μA
    exact (integrable_const ((2 : ℝ) ^ p)).mono' hpowerAESM hpowerBound
  have hJpre : T ⁻¹' J = Iunit := by
    simpa only [T, J, Iunit, backwardInterval] using
      timeAffine_preimage_backwardInterval b R s hR
  have hcenter : S 0 = x₀ := by
    simp [S, O, spatialAffine_apply]
  have hradhalf : R * (1 / 2 : ℝ) = R / 2 := by ring
  have hBpre : S ⁻¹' Bphysical = Bunit := by
    dsimp only [Bphysical, Bunit]
    rw [← hcenter, ← hradhalf]
    exact spatialAffine_preimage_ball x₀ R hR O 0 (1 / 2)
  have hpreProd (I : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (I ×ˢ D) = (T ⁻¹' I) ×ˢ (S ⁻¹' D) := by
    ext z
    rfl
  have hpreA : P ⁻¹' A = Aunit := by
    rw [hpreProd, hJpre, hBpre]
  have hPshift : ∀ z : SpaceTime d,
      P (z.1, z.2 + k) = ((P z).1, (P z).2 + R • k) := by
    intro z
    rcases z with ⟨t, x⟩
    change (timeAffine b R s hR t,
      spatialAffine x₀ R hR O (x + k)) =
      (timeAffine b R s hR t,
        spatialAffine x₀ R hR O x + R • k)
    simp [O, spatialAffine_apply, smul_add, add_assoc]
  have hGcomp : ∀ z, G z = F (P z) := by
    intro z
    change |u (P (z.1, z.2 + k)) - u (P z)| ^ p =
      |u ((P z).1, (P z).2 + R • k) - u (P z)| ^ p
    rw [hPshift z]
  have htransport := spacetimeAffine_integral_restrict_of_integrable
    b x₀ R s 1 hR O A hAmeas F hFint
  have hGpreint : Integrable G
      ((volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)) := by
    exact htransport.1.congr (Filter.Eventually.of_forall fun z => by
      simp only [one_mul]
      exact (hGcomp z).symm)
  have hGint : Integrable G μunit := by
    dsimp only [μunit]
    rw [← hpreA]
    exact hGpreint
  have hjointIntegral :
      (∫ z, G z ∂μunit) =
        (R ^ ((d : ℝ) + 2 * s))⁻¹ *
          (∫ z, F z ∂μA) := by
    dsimp only [μunit]
    rw [← hpreA]
    calc
      (∫ z, G z ∂(volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)) =
          ∫ z, 1 * F (P z)
            ∂(volume : Measure (SpaceTime d)).restrict (P ⁻¹' A) := by
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [one_mul, hGcomp]
      _ = 1 * (R ^ ((d : ℝ) + 2 * s))⁻¹ *
          (∫ z, F z ∂(volume : Measure (SpaceTime d)).restrict A) := htransport.2
      _ = (R ^ ((d : ℝ) + 2 * s))⁻¹ *
          (∫ z, F z ∂μA) := by ring
  have hphysicalIter :=
    integral_spacetime_restrict_eq_iterated_of_integrable J Bphysical F hFint
  have hunitIter :=
    integral_spacetime_restrict_eq_iterated_of_integrable Iunit Bunit G hGint
  refine ⟨hFint, hGint, ?_⟩
  calc
    (∫ t in Iunit, ∫ x in Bunit, G (t, x)) =
        ∫ z, G z ∂μunit := hunitIter.symm
    _ = (R ^ ((d : ℝ) + 2 * s))⁻¹ *
        (∫ z, F z ∂μA) := hjointIntegral
    _ = (R ^ ((d : ℝ) + 2 * s))⁻¹ *
        (∫ t in J, ∫ x in Bphysical, F (t, x)) := by
          rw [hphysicalIter]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
