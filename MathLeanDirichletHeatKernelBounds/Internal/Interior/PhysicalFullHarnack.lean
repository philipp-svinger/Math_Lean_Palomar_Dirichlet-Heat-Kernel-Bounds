/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitFullHarnack
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Scaling the buffered full Harnack estimate to physical coordinates for unforced symmetric weak
solutions. See `Kassmann2024-v2-main.tex`, lines 305–318 and 1150–1191. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

private theorem spacetime_eLpNorm_affine_infty
    {d : ℕ} (v : SpaceTime d → ℝ) (hv : Measurable v)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    eLpNorm (fun z => v (spacetimeAffine t₀ x₀ R s hR O z)) ∞
      ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) =
    eLpNorm v ∞ ((volume : Measure (SpaceTime d)).restrict A) := by
  let P := spacetimeAffine t₀ x₀ R s hR O
  let c : ℝ≥0∞ := ENNReal.ofReal ((R ^ ((d : ℝ) + 2 * s))⁻¹)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact (ENNReal.ofReal_pos.mpr
      (inv_pos.mpr (Real.rpow_pos_of_pos hR _))).ne'
  have hmap : Measure.map P
      ((volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)) =
      c • ((volume : Measure (SpaceTime d)).restrict A) := by
    simpa only [P, c] using
      spacetimeAffine_map_restrict t₀ x₀ R s hR O A hA
  calc
    eLpNorm (fun z => v (P z)) ∞
        ((volume : Measure (SpaceTime d)).restrict (P ⁻¹' A)) =
        eLpNorm v ∞ (Measure.map P
          ((volume : Measure (SpaceTime d)).restrict (P ⁻¹' A))) := by
      symm
      exact eLpNorm_map_measure hv.aestronglyMeasurable
        P.continuous.measurable.aemeasurable
    _ = eLpNorm v ∞ (c •
        ((volume : Measure (SpaceTime d)).restrict A)) := by rw [hmap]
    _ = eLpNorm v ∞ ((volume : Measure (SpaceTime d)).restrict A) := by
      rw [eLpNorm_smul_measure_of_ne_zero hc]
      simp

/-- The actual field needs only AE strong measurability on the original
restricted carrier. The measurable representative is private proof machinery. -/
private theorem actual_spacetime_eLpNorm_affine_infty
    {d : ℕ} (u : SpaceTime d → ℝ)
    (A : Set (SpaceTime d)) (hA : MeasurableSet A)
    (hu : AEStronglyMeasurable u ((volume : Measure (SpaceTime d)).restrict A))
    (t₀ : ℝ) (x₀ : Space d) (R s : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    eLpNorm (fun z => u (spacetimeAffine t₀ x₀ R s hR O z)) ∞
      ((volume : Measure (SpaceTime d)).restrict
        (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) =
    eLpNorm u ∞ ((volume : Measure (SpaceTime d)).restrict A) := by
  let um : SpaceTime d → ℝ := hu.mk u
  have hum : Measurable um := hu.measurable_mk
  have hueq : u =ᵐ[(volume : Measure (SpaceTime d)).restrict A] um := hu.ae_eq_mk
  have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O A hueq
  calc
    _ = eLpNorm (fun z => um (spacetimeAffine t₀ x₀ R s hR O z)) ∞
        ((volume : Measure (SpaceTime d)).restrict
          (spacetimeAffine t₀ x₀ R s hR O ⁻¹' A)) := eLpNorm_congr_ae hpull
    _ = eLpNorm um ∞ ((volume : Measure (SpaceTime d)).restrict A) :=
      spacetime_eLpNorm_affine_infty um hum A hA t₀ x₀ R s hR O
    _ = eLpNorm u ∞ ((volume : Measure (SpaceTime d)).restrict A) :=
      (eLpNorm_congr_ae hueq).symm

/-- Actual original-cylinder data transported to the unit cylinder, with the
actual early infinity norm and exact future carrier preserved. -/
private theorem full_harnack_rescaled_data
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (K : Kernel d) (u : SpaceTime d → ℝ)
    (hu : IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
      (ball x₀ (16 * R / 7)) u 0)
    (pTail : ℝ≥0∞)
    (htail : tailTimeNorm pTail (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
      s (8 * R / 7) x₀ u < ∞)
    (hu0 : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)) ×ˢ univ), 0 ≤ u z) :
    let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine t₀ x₀ R s hR O
    let uUnit : SpaceTime d → ℝ := fun z => u (P z)
    IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (Ioo (-1) 1) (ball 0 (16 / 7)) uUnit (fun _ => 0) ∧
    tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 uUnit < ∞ ∧
    (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ uUnit z) ∧
    eLpNorm uUnit ∞ (volume.restrict
      (Ioo (-(17 / 32 : ℝ)) (-(15 / 32 : ℝ)) ×ˢ ball 0 (1 / 8))) =
      eLpNorm u ∞ (volume.restrict
        (Ioo (t₀ - (17 / 32) * R ^ (2 * s))
          (t₀ - (15 / 32) * R ^ (2 * s)) ×ˢ ball x₀ (R / 8))) ∧
    P ⁻¹' (Ioo (t₀ + R ^ (2 * s) * (3 / 8))
      (t₀ + R ^ (2 * s) * (5 / 8)) ×ˢ ball x₀ (R / 8)) =
      Ioo (3 / 8) (5 / 8) ×ˢ ball 0 (1 / 8) := by
  dsimp only
  let Rpow : ℝ := R ^ (2 * s)
  let I : Set ℝ := Ioo (t₀ - Rpow) (t₀ + Rpow)
  let B : Set (Space d) := ball x₀ (16 * R / 7)
  let Iunit : Set ℝ := Ioo (-1) 1
  let Bunit : Set (Space d) := ball 0 (16 / 7)
  let Qunit : Set (SpaceTime d) := Ioo (3 / 8) (5 / 8) ×ˢ ball 0 (1 / 8)
  let Qphysical : Set (SpaceTime d) :=
    Ioo (t₀ + Rpow * (3 / 8)) (t₀ + Rpow * (5 / 8)) ×ˢ ball x₀ (R / 8)
  let Qminus : Set (SpaceTime d) :=
    Ioo (t₀ - (17 / 32) * Rpow) (t₀ - (15 / 32) * Rpow) ×ˢ ball x₀ (R / 8)
  let QminusUnit : Set (SpaceTime d) :=
    Ioo (-(17 / 32 : ℝ)) (-(15 / 32 : ℝ)) ×ˢ ball (0 : Space d) (1 / 8)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  let fZero : SpaceTime d → ℝ := fun _ => 0
  have hRpow : 0 < Rpow := Real.rpow_pos_of_pos hR _
  have htime (a b : ℝ) :
      T ⁻¹' Ioo (t₀ + Rpow * a) (t₀ + Rpow * b) = Ioo a b := by
    change timeAffine t₀ R s hR ⁻¹' _ = _
    rw [timeAffine_preimage_Ioo]
    have heq (c : ℝ) : (timeAffine t₀ R s hR).symm (t₀ + Rpow * c) = c := by
      rw [timeAffine_symm_apply]
      dsimp only [Rpow]
      field_simp [hRpow.ne']
      ring
    rw [heq, heq]
  have hIpre : T ⁻¹' I = Iunit := by
    have heq : I = Ioo (t₀ + Rpow * (-1)) (t₀ + Rpow * 1) := by
      simp only [I, mul_neg_one, mul_one, sub_eq_add_neg]
    rw [heq]
    exact htime (-1) 1
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [O, spatialAffine_apply]
  have hball (r : ℝ) : S ⁻¹' ball x₀ (R * r) = ball (0 : Space d) r := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) r
    rw [hcenter] at h
    exact h
  have hBpre : S ⁻¹' B = Bunit := by
    simpa only [B, Bunit, show R * (16 / 7) = 16 * R / 7 by ring] using hball (16 / 7)
  have hpreProd (J : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (J ×ˢ D) = (T ⁻¹' J) ×ˢ (S ⁻¹' D) := by
    ext z
    rfl
  have hpreParent : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := by
    rw [hpreProd, hIpre]
    simp
  have hQpre : P ⁻¹' Qphysical = Qunit := by
    change P ⁻¹' (Ioo (t₀ + Rpow * (3 / 8)) (t₀ + Rpow * (5 / 8)) ×ˢ ball x₀ (R / 8)) = _
    rw [hpreProd, htime]
    have hb : S ⁻¹' ball x₀ (R / 8) = ball (0 : Space d) (1 / 8) := by
      simpa only [mul_one_div] using hball (1 / 8)
    rw [hb]
  have hrescaled := IsWeakSolution.rescale hd s hs0 K I B u fZero hu
    t₀ x₀ R 1 hR (by norm_num) O
  have hUnitWeak : IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      Iunit Bunit uUnit (fun _ => 0) := by
    change IsWeakSolution s (rescaleKernel K s t₀ x₀ R hR O)
      (T ⁻¹' I) (S ⁻¹' B) (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (R ^ (2 * s) / 1) * fZero (P z)) at hrescaled
    rw [hIpre, hBpre] at hrescaled
    simpa only [uUnit, fZero, inv_one, one_mul, div_one, Pi.zero_apply, mul_zero] using hrescaled
  have hum : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1
  let um := hum.mk u
  have humMeas : Measurable um := hum.measurable_mk
  have huAe : u =ᵐ[volume.restrict (I ×ˢ (univ : Set (Space d)))] um := hum.ae_eq_mk
  have htailScale := (tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 pTail I measurableSet_Ioo u um huAe humMeas t₀ x₀ R hR O 0 (8 / 7)
      (by norm_num)).2
  have htailUnitEq : tailTimeNorm pTail Iunit s (8 / 7) 0 uUnit =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent pTail)) *
        tailTimeNorm pTail I s (8 * R / 7) x₀ u := by
    change tailTimeNorm pTail (T ⁻¹' I) s (8 / 7) 0 uUnit = _ at htailScale
    rw [hIpre] at htailScale
    simpa only [hcenter, show R * (8 / 7) = 8 * R / 7 by ring] using htailScale
  have htailUnit : tailTimeNorm pTail Iunit s (8 / 7) 0 uUnit < ∞ := by
    rw [htailUnitEq]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  have hnonnegUnit : ∀ᵐ z ∂volume.restrict (Iunit ×ˢ (univ : Set (Space d))), 0 ≤ uUnit z := by
    have h := spacetimeAffine_ae_pull t₀ x₀ R s hR O (I ×ˢ (univ : Set (Space d))) hu0
    rw [hpreParent] at h
    exact h
  have hQminusPre : P ⁻¹' Qminus = QminusUnit := by
    have hleft : t₀ - (17 / 32) * Rpow = t₀ + Rpow * (-(17 / 32 : ℝ)) := by ring
    have hright : t₀ - (15 / 32) * Rpow = t₀ + Rpow * (-(15 / 32 : ℝ)) := by ring
    change P ⁻¹' (Ioo (t₀ - (17 / 32) * Rpow)
      (t₀ - (15 / 32) * Rpow) ×ˢ ball x₀ (R / 8)) = _
    rw [hleft, hright, hpreProd, htime]
    have hb : S ⁻¹' ball x₀ (R / 8) = ball (0 : Space d) (1 / 8) := by
      simpa only [mul_one_div] using hball (1 / 8)
    rw [hb]
  have hQminusSubset : Qminus ⊆ I ×ˢ (univ : Set (Space d)) := by
    intro z hz
    refine ⟨?_, Set.mem_univ _⟩
    change t₀ - Rpow < z.1 ∧ z.1 < t₀ + Rpow
    have hztime : t₀ - (17 / 32) * Rpow < z.1 ∧
        z.1 < t₀ - (15 / 32) * Rpow := hz.1
    constructor <;> nlinarith only [hztime.1, hztime.2, hRpow]
  have huMinus : AEStronglyMeasurable u (volume.restrict Qminus) :=
    hum.mono_measure (Measure.restrict_mono hQminusSubset le_rfl)
  have hNormScale : eLpNorm uUnit ∞ (volume.restrict QminusUnit) =
      eLpNorm u ∞ (volume.restrict Qminus) := by
    have h := actual_spacetime_eLpNorm_affine_infty u Qminus
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet)
      huMinus t₀ x₀ R s hR O
    change eLpNorm uUnit ∞ (volume.restrict (P ⁻¹' Qminus)) = _ at h
    rw [hQminusPre] at h
    exact h
  exact ⟨hUnitWeak, htailUnit, hnonnegUnit, hNormScale, hQpre⟩

/-- Fixed buffered physical full Harnack inequality, for every positive
radius. The constant is the unit constant and precedes all physical geometry,
kernels, solutions, and original extended tail exponents. Nonnegativity is
required almost everywhere only on the original physical time interval times
all space. The early quantity is the actual essential supremum. -/
theorem publicWeak_physical_full_harnack_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
          (ball x₀ (16 * R / 7)) u 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)) ×ˢ
            (univ : Set (Space d))), 0 ≤ u z) →
        ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
          tailTimeNorm pTail (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)))
            s (8 * R / 7) x₀ u < ⊤ →
          let Qminus : Set (SpaceTime d) :=
            Ioo (t₀ - (17 / 32) * R ^ (2 * s))
              (t₀ - (15 / 32) * R ^ (2 * s)) ×ˢ ball x₀ (R / 8)
          let Qfuture : Set (SpaceTime d) :=
            Ioo (t₀ + (3 / 8) * R ^ (2 * s))
              (t₀ + (5 / 8) * R ^ (2 * s)) ×ˢ ball x₀ (R / 8)
          let Nminus : ℝ≥0∞ := eLpNorm u ∞ (volume.restrict Qminus)
          Nminus < ⊤ ∧
          ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict Qfuture,
            Nminus ≤ ENNReal.ofReal (C * u z) := by
  obtain ⟨C, hC, hunit⟩ := publicWeak_unit_full_harnack_exists
    hd hs0 hs1 hds lambda Lambda hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR K hK u hu hu0 pTail hpTail htail
  dsimp only
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine t₀ x₀ R s hR O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  let Qminus : Set (SpaceTime d) :=
    Ioo (t₀ - (17 / 32) * R ^ (2 * s))
      (t₀ - (15 / 32) * R ^ (2 * s)) ×ˢ ball x₀ (R / 8)
  let Qfuture : Set (SpaceTime d) :=
    Ioo (t₀ + (3 / 8) * R ^ (2 * s))
      (t₀ + (5 / 8) * R ^ (2 * s)) ×ˢ ball x₀ (R / 8)
  let QminusUnit : Set (SpaceTime d) :=
    Ioo (-(17 / 32 : ℝ)) (-(15 / 32 : ℝ)) ×ˢ ball (0 : Space d) (1 / 8)
  let QfutureUnit : Set (SpaceTime d) :=
    Ioo (3 / 8) (5 / 8) ×ˢ ball (0 : Space d) (1 / 8)
  obtain ⟨hUnitWeak, htailUnit, hnonnegUnit, hNormScale, hQpre⟩ :=
    full_harnack_rescaled_data hd hs0 t₀ x₀ R hR K u hu pTail htail hu0
  have hKunit := IsEllipticKernel.rescale hK t₀ x₀ R hR O
  obtain ⟨hunitFinite, hunitBound⟩ :=
    hunit (rescaleKernel K s t₀ x₀ R hR O) hKunit uUnit hUnitWeak
      hnonnegUnit pTail hpTail htailUnit
  change eLpNorm uUnit ∞ (volume.restrict QminusUnit) =
    eLpNorm u ∞ (volume.restrict Qminus) at hNormScale
  change eLpNorm uUnit ∞ (volume.restrict QminusUnit) < ⊤ at hunitFinite
  change ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict QfutureUnit,
    eLpNorm uUnit ∞ (volume.restrict QminusUnit) ≤
      ENNReal.ofReal (C * uUnit z) at hunitBound
  have hQpre' : P ⁻¹' Qfuture = QfutureUnit := by
    simpa only [Qfuture, QfutureUnit,
      mul_comm (3 / 8 : ℝ) (R ^ (2 * s)),
      mul_comm (5 / 8 : ℝ) (R ^ (2 * s))] using hQpre
  refine ⟨?_, ?_⟩
  · rw [← hNormScale]
    exact hunitFinite
  · have hpreBound : ∀ᵐ w ∂(volume : Measure (SpaceTime d)).restrict
        (P ⁻¹' Qfuture),
        eLpNorm u ∞ (volume.restrict Qminus) ≤ ENNReal.ofReal (C * uUnit w) := by
      rw [hQpre', ← hNormScale]
      exact hunitBound
    have hpush := spacetimeAffine_ae_push t₀ x₀ R s hR O Qfuture hpreBound
    filter_upwards [hpush] with z hz
    simpa only [uUnit, P, Homeomorph.apply_symm_apply] using hz

end MathLeanDirichletHeatKernelBounds.Internal.Interior
