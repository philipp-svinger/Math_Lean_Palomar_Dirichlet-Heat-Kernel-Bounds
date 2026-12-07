/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BufferedTailSplit
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Actual original-PDE data after a buffered parabolic rescaling. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private def normalizedRescaledTailConstant (d : ℕ) (s R : ℝ) : ℝ :=
  1 +
    R ^ (-(d : ℝ)) *
      ((volume : Measure (Space d)) (ball (0 : Space d) 1)).toReal +
    R ^ (2 * s) *
      (((1 : ℝ) - (1 / 2)) / 1) ^ (-((d : ℝ) + 2 * s)) *
      (1 : ℝ) ^ (-2 * s)

private theorem normalizedRescaledTailConstant_pos
    {d : ℕ} {s R : ℝ} (hR : 0 < R) :
    0 < normalizedRescaledTailConstant d s R := by
  unfold normalizedRescaledTailConstant
  positivity

/-- The radius-R physical tail at any center in B(0,1/2) is controlled by
the actual original extended tail and the original local AE bound. The
measurable model is used for sections and tail measurability. -/
private theorem normalized_original_radius_tail_bound
    {d : ℕ} {s : ℝ} (hs : 0 < s) {K : Kernel d}
    (R : ℝ) (hR : 0 < R) (x₀ : Space d) (hx₀ : ‖x₀‖ ≤ (1 : ℝ) / 2)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0)
      (ball (0 : Space d) 2) u (fun _ => 0))
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1
      (0 : Space d) u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) :
    tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s R x₀ u ≤
      ENNReal.ofReal
        (normalizedRescaledTailConstant d s R *
          (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1
            (0 : Space d) u).toReal)) := by
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let B : Set (Space d) := ball (0 : Space d) 1
  let μI : Measure ℝ := volume.restrict I
  let mENN : ℝ≥0∞ := (volume : Measure (Space d)) B
  let m : ℝ := mENN.toReal
  let A0 : ℝ := R ^ (-(d : ℝ))
  let B0 : ℝ :=
    R ^ (2 * s) *
      (((1 : ℝ) - (1 / 2)) / 1) ^ (-((d : ℝ) + 2 * s)) *
      (1 : ℝ) ^ (-2 * s)
  let cNear : ℝ := A0 * m
  let cFar : ℝ := B0
  let C : ℝ := normalizedRescaledTailConstant d s R
  let Acoef : ℝ≥0∞ := ENNReal.ofReal A0
  let Bcoef : ℝ≥0∞ := ENNReal.ofReal B0
  let Sorig : ℝ≥0∞ :=
    tailTimeNorm ∞ I s 1 (0 : Space d) u
  have hmfin : mENN < ∞ := by
    dsimp [mENN, B]
    exact measure_ball_lt_top
  have hmReal : ENNReal.ofReal m = mENN := by
    exact ENNReal.ofReal_toReal hmfin.ne
  have hA0 : 0 ≤ A0 := by
    dsimp [A0]
    exact (Real.rpow_pos_of_pos hR _).le
  have hB0 : 0 ≤ B0 := by
    dsimp [B0]
    positivity
  have hcNear : 0 ≤ cNear := by
    dsimp [cNear]
    positivity
  have hcFar : 0 ≤ cFar := by
    dsimp [cFar]
    exact hB0
  have hCform : C = 1 + cNear + cFar := by
    dsimp [C, cNear, cFar, A0, m, mENN, B0,
      normalizedRescaledTailConstant]
  have huMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) :=
    hu.2.2.2.1
  let uModel : SpaceTime d → ℝ := huMeas.mk u
  have huModelMeas : Measurable uModel := huMeas.measurable_mk
  have huModelEq :
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))] uModel :=
    huMeas.ae_eq_mk
  have hlocalB :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ B),
        |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : I ⊆ I)
        (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2))) hlocal
  have huModelB :
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ B)] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : I ⊆ I) (Set.subset_univ B)) huModelEq
  have hlocalModel :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ B),
        |uModel z| ≤ 1 := by
    filter_upwards [hlocalB, huModelB] with z hz heq
    rw [← heq]
    exact hz
  have hlocalProd :
      ∀ᵐ z ∂((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict B), |uModel z| ≤ 1 := by
    rw [← spacetime_restrict_eq_prod I B]
    exact hlocalModel
  let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict B) :=
    isFiniteMeasure_restrict.mpr hmfin.ne
  have hlocalSlices := Measure.ae_ae_of_ae_prod hlocalProd
  let M : ℝ → ℝ≥0∞ := fun t =>
    ∫⁻ y in B, ENNReal.ofReal |uModel (t, y)|
  have hMbound : ∀ᵐ t ∂μI, M t ≤ mENN := by
    filter_upwards [hlocalSlices] with t hsec
    calc
      M t ≤ ∫⁻ y in B, (1 : ℝ≥0∞) := by
        apply lintegral_mono_ae
        filter_upwards [hsec] with y hy
        simpa only [ENNReal.ofReal_one] using
          ENNReal.ofReal_le_ofReal hy
      _ = mENN := by simp [mENN, B]
  have huSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huModelEq
  have huSliceEq : ∀ᵐ t ∂μI,
      (fun y : Space d => u (t, y)) =ᵐ[volume]
        (fun y : Space d => uModel (t, y)) := by
    filter_upwards [huSlices] with t ht
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
  let Tsmall : ℝ → ℝ≥0∞ := fun t => tail s R x₀ uModel t
  let Tlarge : ℝ → ℝ≥0∞ := fun t => tail s 1 0 uModel t
  have hsmallAE :
      (fun t => tail s R x₀ u t) =ᵐ[μI] Tsmall := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s R x₀ t ht
  have hlargeAE :
      (fun t => tail s 1 0 u t) =ᵐ[μI] Tlarge := by
    filter_upwards [huSliceEq] with t ht
    exact tail_congr_ae s 1 0 t ht
  have hsmallNorm : eLpNorm Tsmall ∞ μI =
      tailTimeNorm ∞ I s R x₀ u := by
    change eLpNorm Tsmall ∞ μI =
      eLpNorm (fun t => tail s R x₀ u t) ∞ μI
    exact (eLpNorm_congr_ae hsmallAE).symm
  have hlargeNorm : eLpNorm Tlarge ∞ μI = Sorig := by
    change eLpNorm Tlarge ∞ μI =
      eLpNorm (fun t => tail s 1 0 u t) ∞ μI
    exact (eLpNorm_congr_ae hlargeAE).symm
  have hTsmallMeas : Measurable Tsmall :=
    measurable_tail_time s R x₀ huModelMeas
  have hTlargeMeas : Measurable Tlarge :=
    measurable_tail_time s 1 0 huModelMeas
  have hTsmallStrong : AEStronglyMeasurable Tsmall μI :=
    hTsmallMeas.aestronglyMeasurable
  have hTlargeStrong : AEStronglyMeasurable Tlarge μI :=
    hTlargeMeas.aestronglyMeasurable
  have hlargeEssSup : eLpNormEssSup Tlarge μI = Sorig := by
    calc
      eLpNormEssSup Tlarge μI = eLpNorm Tlarge ∞ μI :=
        (eLpNorm_exponent_top hTlargeStrong).symm
      _ = Sorig := hlargeNorm
  have hTlargeBound : ∀ᵐ t ∂μI, Tlarge t ≤ Sorig := by
    filter_upwards [ae_le_eLpNormEssSup (f := Tlarge) (μ := μI)] with t ht
    rw [hlargeEssSup] at ht
    simpa only [eNorm_eq_self] using ht
  have hxcenter : ‖x₀ - (0 : Space d)‖ ≤ (1 : ℝ) / 2 := by
    simpa only [sub_zero] using hx₀
  have hsplit (t : ℝ) :
      Tsmall t ≤ Acoef * M t + Bcoef * Tlarge t := by
    simpa only [Tsmall, Tlarge, M, Acoef, Bcoef, A0, B0, B] using
      (tail_le_buffered_center_split_add_ball_mass
        s R 1 (1 / 2) 1 hs hR
        (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
        (0 : Space d) x₀ hxcenter uModel t)
  let G : ℝ≥0∞ := Acoef * mENN + Bcoef * Sorig
  have hpoint : ∀ᵐ t ∂μI, Tsmall t ≤ G := by
    filter_upwards [hMbound, hTlargeBound] with t hM hlarge
    exact (hsplit t).trans
      (add_le_add (mul_le_mul_right hM Acoef)
        (mul_le_mul_right hlarge Bcoef))
  have hnormSmall : eLpNorm Tsmall ∞ μI ≤ G := by
    rw [eLpNorm_exponent_top hTsmallStrong]
    apply eLpNormEssSup_le_of_ae_eNorm_bound
    simpa only [eNorm_eq_self] using hpoint
  have hAvol : Acoef * mENN = ENNReal.ofReal cNear := by
    change ENNReal.ofReal A0 * mENN = ENNReal.ofReal (A0 * m)
    rw [← hmReal, ENNReal.ofReal_mul hA0]
  have hBtail :
      Bcoef * Sorig = ENNReal.ofReal (cFar * Sorig.toReal) := by
    change ENNReal.ofReal B0 * Sorig = ENNReal.ofReal (B0 * Sorig.toReal)
    rw [ENNReal.ofReal_mul hB0, ENNReal.ofReal_toReal htail.ne]
  have hGeq :
      G = ENNReal.ofReal (cNear + cFar * Sorig.toReal) := by
    dsimp [G]
    rw [hAvol, hBtail,
      ← ENNReal.ofReal_add hcNear (mul_nonneg hcFar ENNReal.toReal_nonneg)]
  have hSnonneg : 0 ≤ Sorig.toReal := ENNReal.toReal_nonneg
  have hreal :
      cNear + cFar * Sorig.toReal ≤ C * (1 + Sorig.toReal) := by
    rw [hCform]
    nlinarith only [hcNear, hcFar, hSnonneg, mul_nonneg hcNear hSnonneg]
  have hGbound : G ≤ ENNReal.ofReal (C * (1 + Sorig.toReal)) := by
    rw [hGeq]
    exact ENNReal.ofReal_le_ofReal hreal
  calc
    tailTimeNorm ∞ I s R x₀ u = eLpNorm Tsmall ∞ μI := hsmallNorm.symm
    _ ≤ G := hnormSmall
    _ ≤ ENNReal.ofReal (C * (1 + Sorig.toReal)) := hGbound

/-- The normalized original solution has actual rescaled PDE data at every
buffered physical point. The data constant is selected from (d,s,R) before
the kernel, solution, center, or endpoint. -/
theorem publicWeak_normalized_rescaled_data
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs : 0 < s) (_hs1 : s < 1)
    (R : ℝ) (hR : 0 < R) (hRsmall : R ≤ (1 : ℝ) / 8)
    (hRtime : R ^ (2 * s) ≤ (1 : ℝ) / 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
      ∀ {u : SpaceTime d → ℝ},
        IsWeakSolution s K (Ioo (-1 : ℝ) 0)
          (ball (0 : Space d) 2) u (fun _ => 0) →
        (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
        ∀ (x₀ : Space d), ‖x₀‖ ≤ (1 : ℝ) / 2 →
        ∀ (b : ℝ), b ∈ Icc (-(1 : ℝ) / 2) 0 →
        let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
        let P := spacetimeAffine b x₀ R s hR O
        let uR : SpaceTime d → ℝ := fun z => u (P z)
        let KR : Kernel d := rescaleKernel K s b x₀ R hR O
        IsEllipticKernel s lambda Lambda KR ∧
        (∀ (t : ℝ) (x y a : Space d), KR t (x + a) (y + a) = KR t x y) ∧
        IsWeakSolution s KR (Ioo (-1 : ℝ) 0)
          (ball (0 : Space d) 2) uR (fun _ => 0) ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |uR z| ≤ 1) ∧
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) uR < ∞ ∧
        tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) uR ≤
          ENNReal.ofReal
            (C * (1 + (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1
              (0 : Space d) u).toReal)) := by
  let C := normalizedRescaledTailConstant d s R
  have hC : 0 < C := normalizedRescaledTailConstant_pos hR
  refine ⟨C, hC, ?_⟩
  intro K hK u hu htrans htail hlocal x₀ hx₀ b hb
  dsimp only
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let J : Set ℝ := Ioo (b - R ^ (2 * s)) b
  let D : Set (Space d) := ball x₀ (R * 2)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let T := timeAffine b R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine b x₀ R s hR O
  let uR : SpaceTime d → ℝ := fun z => u (P z)
  let KR : Kernel d := rescaleKernel K s b x₀ R hR O
  let Rpow : ℝ := R ^ (2 * s)
  have hRpow : 0 < Rpow := by
    dsimp [Rpow]
    exact Real.rpow_pos_of_pos hR _
  have hbIcc : -(1 : ℝ) / 2 ≤ b ∧ b ≤ 0 := by
    simpa only [Set.mem_Icc] using hb
  have hJI : J ⊆ I := by
    intro t ht
    have hlow : -1 ≤ b - Rpow := by
      dsimp [Rpow]
      linarith
    constructor
    · exact lt_of_le_of_lt hlow ht.1
    · exact lt_of_lt_of_le ht.2 hbIcc.2
  have hDsub : D ⊆ ball (0 : Space d) 2 := by
    intro y hy
    have hy' : ‖y - x₀‖ < R * 2 := by
      simpa only [D, Metric.mem_ball, dist_eq_norm] using hy
    have htriangle : ‖y‖ ≤ ‖y - x₀‖ + ‖x₀‖ := by
      calc
        ‖y‖ = ‖(y - x₀) + x₀‖ := by congr 1; abel
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
    have hR2 : R * 2 ≤ (1 : ℝ) / 4 := by
      nlinarith
    have hy0 : ‖y‖ < 2 := by
      linarith
    simpa only [Metric.mem_ball, dist_eq_norm, sub_zero] using hy0
  have hJopen : IsOpen J := isOpen_Ioo
  have hJmeas : MeasurableSet J := measurableSet_Ioo
  have hIunit : T ⁻¹' J = I := by
    have hJform : J = Ioo (b + Rpow * (-1)) (b + Rpow * 0) := by
      apply congrArg₂ Set.Ioo <;> dsimp [J, Rpow] <;> ring
    have hsymm (c : ℝ) :
        (timeAffine b R s hR).symm (b + Rpow * c) = c := by
      rw [timeAffine_symm_apply]
      change Rpow⁻¹ * (b + Rpow * c - b) = c
      field_simp [hRpow.ne']
      ring
    rw [hJform, timeAffine_preimage_Ioo]
    rw [hsymm (-1), hsymm 0]
  have hcenter : spatialAffine x₀ R hR O (0 : Space d) = x₀ := by
    simp [O]
  have hDpre : S ⁻¹' D = ball (0 : Space d) 2 := by
    change S ⁻¹' ball x₀ (R * 2) = _
    have hball := spatialAffine_preimage_ball x₀ R hR O 0 2
    rw [hcenter] at hball
    exact hball
  have hpre (A : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (A ×ˢ E) = (T ⁻¹' A) ×ˢ (S ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hboundPhysical :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (J ×ˢ D),
        |u z| ≤ 1 :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hJI hDsub) hlocal
  have hboundUnit :
      ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (I ×ˢ ball (0 : Space d) 2), |uR z| ≤ 1 := by
    have hpull := spacetimeAffine_ae_pull b x₀ R s hR O
      (J ×ˢ D) hboundPhysical
    rw [hpre, hIunit, hDpre] at hpull
    simpa only [uR, P] using hpull
  have hweakPhysical := IsWeakSolution.restrict s K I J
    (ball (0 : Space d) 2) D u (fun _ => 0) hu
    hJopen hJI isOpen_ball hDsub
  have hrescaled := IsWeakSolution.rescale hd s hs K J D u
    (fun _ => 0) hweakPhysical b x₀ R 1 hR (by norm_num) O
  have hweakUnit : IsWeakSolution s KR I (ball (0 : Space d) 2)
      uR (fun _ => 0) := by
    change IsWeakSolution s (rescaleKernel K s b x₀ R hR O)
      (T ⁻¹' J) (S ⁻¹' D)
      (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun z => (R ^ (2 * s) / 1) * (fun _ => (0 : ℝ)) (P z)) at hrescaled
    rw [hIunit, hDpre] at hrescaled
    simpa only [KR, uR, inv_one, one_mul, Real.one_rpow, div_one,
      Pi.zero_apply, mul_zero] using hrescaled
  have hKunit : IsEllipticKernel s lambda Lambda KR :=
    IsEllipticKernel.rescale hK b x₀ R hR O
  have hKunitTranslation :
      ∀ (t : ℝ) (x y a : Space d), KR t (x + a) (y + a) = KR t x y := by
    intro t x y a
    change ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        K (timeAffine b R s hR t)
          (spatialAffine x₀ R hR O (x + a))
          (spatialAffine x₀ R hR O (y + a)) =
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) *
        K (timeAffine b R s hR t)
          (spatialAffine x₀ R hR O x)
          (spatialAffine x₀ R hR O y)
    have hSadd (z a : Space d) :
        spatialAffine x₀ R hR O (z + a) =
          spatialAffine x₀ R hR O z + R • O a := by
      simp only [spatialAffine_apply, map_add, smul_add]
      abel
    rw [hSadd x a, hSadd y a]
    rw [htrans (timeAffine b R s hR t)
      (spatialAffine x₀ R hR O x) (spatialAffine x₀ R hR O y) (R • O a)]
  have hTailR := normalized_original_radius_tail_bound
    hs R hR x₀ hx₀ hu htail hlocal
  have huMeas : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))) :=
    hu.2.2.2.1
  let uModel : SpaceTime d → ℝ := huMeas.mk u
  have huModelMeas : Measurable uModel := huMeas.measurable_mk
  have huModelEq :
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (I ×ˢ (Set.univ : Set (Space d)))] uModel :=
    huMeas.ae_eq_mk
  have hmodelJ :
      u =ᵐ[(volume : Measure (SpaceTime d)).restrict
        (J ×ˢ (Set.univ : Set (Space d)))] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hJI (Set.subset_univ (Set.univ : Set (Space d)))) huModelEq
  have hTailAffine :=
    tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
      hd hs ∞ J hJmeas u uModel hmodelJ huModelMeas
      b x₀ R hR O (0 : Space d) 1 (by norm_num)
  have hTailScale :
      tailTimeNorm ∞ I s 1 (0 : Space d) uR =
        tailTimeNorm ∞ J s R x₀ u := by
    have hAffine := hTailAffine.2
    change tailTimeNorm ∞ (T ⁻¹' J) s 1 (0 : Space d)
        (fun z => u (P z)) = _ at hAffine
    rw [hIunit] at hAffine
    simpa only [invExponent_top, mul_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul, mul_one, hcenter, uR, P, T, S] using
      hAffine
  have hTailOnJ :
      tailTimeNorm ∞ J s R x₀ u ≤
        ENNReal.ofReal
          (C * (1 + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal)) := by
    calc
      tailTimeNorm ∞ J s R x₀ u ≤ tailTimeNorm ∞ I s R x₀ u := by
        unfold tailTimeNorm
        exact eLpNorm_mono_measure _
          (Measure.restrict_mono hJI le_rfl)
      _ ≤ _ := hTailR
  have hTailUnit :
      tailTimeNorm ∞ I s 1 (0 : Space d) uR ≤
        ENNReal.ofReal
          (C * (1 + (tailTimeNorm ∞ I s 1 (0 : Space d) u).toReal)) := by
    rw [hTailScale]
    exact hTailOnJ
  have hTailFinite :
      tailTimeNorm ∞ I s 1 (0 : Space d) uR < ∞ :=
    lt_of_le_of_lt hTailUnit ENNReal.ofReal_lt_top
  exact ⟨hKunit, hKunitTranslation, hweakUnit, hboundUnit,
    hTailFinite, hTailUnit⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
