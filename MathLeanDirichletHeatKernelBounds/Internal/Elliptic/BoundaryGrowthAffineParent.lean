/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryGrowthPhysicalParent
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling

/-! Source-facing physical scaling of sharp terminal boundary growth in one fixed chart. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem boundary_affine_radius_power
    {s A r R D : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hAr : A * r = R) (hD : 0 ≤ D) :
    r ^ (-s) * (A⁻¹ * D) ^ s = R ^ (-s) * D ^ s := by
  rw [Real.mul_rpow (inv_nonneg.mpr hA.le) hD, ← mul_assoc, Real.inv_rpow hA.le,
    ← Real.rpow_neg hA.le, ← Real.mul_rpow hr.le hA.le, mul_comm r A, hAr]

private theorem boundary_affine_forcing_norm
    {d : ℕ} {s tA A : ℝ} {c : Space d} (hA : 0 < A) (O : Space d ≃ₗᵢ[ℝ] Space d)
    {I : Set ℝ} {E : Set (Space d)} (hI : MeasurableSet I) (hE : MeasurableSet E)
    {f : SpaceTime d → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ E))) :
    mixedLpNorm ∞ ∞ (timeAffine tA A s hA ⁻¹' I) (spatialAffine c A hA O ⁻¹' E)
      (fun z => A ^ (2 * s) * f (spacetimeAffine tA c A s hA O z)) =
        ENNReal.ofReal (A ^ (2 * s)) * mixedLpNorm ∞ ∞ I E f := by
  let T := timeAffine tA A s hA
  let S := spatialAffine c A hA O
  let P := spacetimeAffine tA c A s hA O
  let fm := hf.mk f
  have hpre : P ⁻¹' (I ×ˢ E) = (T ⁻¹' I) ×ˢ (S ⁻¹' E) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hfPull := spacetimeAffine_ae_pull tA c A s hA O (I ×ˢ E) hf.ae_eq_mk
  change (fun z => f (P z)) =ᵐ[volume.restrict (P ⁻¹' (I ×ˢ E))] (fun z => fm (P z)) at hfPull
  rw [hpre] at hfPull
  have hscale := mixedLpNorm_rescaled_forcing_rpow ∞ ∞ I E
    hI hE fm hf.measurable_mk tA c A s 1 hA (by norm_num) O
  calc
    _ = mixedLpNorm ∞ ∞ (T ⁻¹' I) (S ⁻¹' E) (fun z => A ^ (2 * s) * fm (P z)) := by
      apply mixedLpNorm_congr_ae
      filter_upwards [hfPull] with z hz
      exact congrArg (A ^ (2 * s) * ·) hz
    _ = ENNReal.ofReal (A ^ (2 * s)) * mixedLpNorm ∞ ∞ I E fm := by
      change mixedLpNorm ∞ ∞ (T ⁻¹' I) (S ⁻¹' E)
        (fun z => A ^ (2 * s) * fm (T z.1, S z.2)) = _
      simpa [P, T, S, invExponent] using hscale
    _ = _ := by rw [← mixedLpNorm_congr_ae ∞ ∞ I E hf.ae_eq_mk]

private theorem continuousWithinAt_spacetimeAffine
    {d : ℕ} {s tA A t₀ t₁ T₀ T₁ : ℝ} {c x : Space d}
    (hA : 0 < A) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hlo : timeAffine tA A s hA t₀ = T₀) (hhi : timeAffine tA A s hA t₁ = T₁)
    {Ω : Set (Space d)} {u : SpaceTime d → ℝ}
    (hu : ContinuousWithinAt u (Ioc T₀ T₁ ×ˢ Ω)
      (T₁, spatialAffine c A hA O x)) :
    ContinuousWithinAt (fun z => u (spacetimeAffine tA c A s hA O z))
      (Ioc t₀ t₁ ×ˢ (spatialAffine c A hA O ⁻¹' Ω)) (t₁, x) := by
  let T := timeAffine tA A s hA
  let S := spatialAffine c A hA O
  let P := spacetimeAffine tA c A s hA O
  have hPmaps : MapsTo P (Ioc t₀ t₁ ×ˢ (S ⁻¹' Ω)) (Ioc T₀ T₁ ×ˢ Ω) := by
    rintro ⟨τ, y⟩ h
    change T τ ∈ Ioc T₀ T₁ ∧ S y ∈ Ω
    refine ⟨?_, h.2⟩
    have hz := mem_image_of_mem T h.1
    rw [show T '' Ioc t₀ t₁ = Ioc (T t₀) (T t₁) from timeAffine_image_Ioc tA A s hA _ _,
      show T t₀ = T₀ from hlo, show T t₁ = T₁ from hhi] at hz
    exact hz
  have hPpoint : P (t₁, x) = (T₁, S x) :=
    Prod.ext hhi rfl
  rw [← hPpoint] at hu
  exact hu.comp P.continuous.continuousWithinAt hPmaps

/-- Transport the exact fixed-cap terminal boundary estimate through one fixed
physical boundary chart. The chart and auxiliary cap are fixed before the
kernel, terminal point, and physical radius are chosen. -/
theorem sharp_boundary_terminal_growth_on_affine_chart_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D₁ : Set (Space d)) (c : Space d) (hc : c ∈ frontier Ω)
    (A : ℝ) (hA : 0 < A) (O : Space d ≃ₗᵢ[ℝ] Space d)
    (hΩ₁ : IsC1AlphaDomain α (spatialAffine c A hA O ⁻¹' Ω))
    (hD₁ : IsC1AlphaDomain α D₁)
    (hIn : (spatialAffine c A hA O ⁻¹' Ω) ∩ ball 0 1 ⊆ D₁)
    (hOut : D₁ ⊆ (spatialAffine c A hA O ⁻¹' Ω) ∩ ball 0 2) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (x : Space d), x ∈ Ω →
        (spatialAffine c A hA O).symm x ∈ ball 0 (1 / 8) →
        IsHolderKernelOn s σ upper (cylinder s (univ : Set (Space d)) 1)
          (rescaleKernel K s (t - A ^ (2 * s) *
            (-((1 / 8 : ℝ) ^ (2 * s)) / 2)) c A hA O) →
        ∀ R : ℝ, 0 < R → R / A ≤ R₀ →
        ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
          let I := backwardInterval s t R
          let E := Ω ∩ ball x R
          let F := mixedLpNorm ∞ ∞ I E f
          IsWeakSolution s K I E u f →
          u =ᵐ[volume.restrict (I ×ˢ (ball x R \ Ω))] 0 →
          (∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))), |u z| ≤ M) →
          F < ∞ →
          ContinuousWithinAt u (Ioc (t - R ^ (2 * s)) t ×ˢ Ω) (t, x) →
          |u (t, x)| ≤ C * R ^ (-s) *
            (M + R ^ (2 * s) * F.toReal) * boundaryDistance Ω x ^ s := by
  let S : Space d ≃ₜ Space d := spatialAffine c A hA O
  let Ω₁ : Set (Space d) := S ⁻¹' Ω
  have hΩ₁' : IsC1AlphaDomain α Ω₁ := by
    simpa only [S, Ω₁] using hΩ₁
  have h₀ : (0 : Space d) ∈ frontier Ω₁ := by
    rw [← S.preimage_frontier]
    simpa [S, spatialAffine_apply] using hc
  have hIn' : Ω₁ ∩ ball 0 1 ⊆ D₁ := by
    simpa only [S, Ω₁] using hIn
  have hOut' : D₁ ⊆ Ω₁ ∩ ball 0 2 := by
    simpa only [S, Ω₁] using hOut
  obtain ⟨C, R₀, hC, hR₀, hR₀₁₆, hFixed⟩ :=
    sharp_boundary_terminal_growth_on_fixed_cap_exists hd hs hs₁ hds hα hαs
      hσ hσs hlower hupper Ω₁ D₁ hΩ₁' hD₁ h₀ hIn' hOut'
  refine ⟨C, R₀, hC, hR₀, hR₀₁₆, ?_⟩
  intro K hK t x hx hx₈ hKH R hR hRA u f M hM
  dsimp only
  intro hweak hzero hbound hF hCont
  let t' : ℝ := -((1 / 8 : ℝ) ^ (2 * s)) / 2
  let tA : ℝ := t - A ^ (2 * s) * t'
  let x' : Space d := S.symm x
  let r : ℝ := R / A
  let I : Set ℝ := backwardInterval s t R
  let E : Set (Space d) := Ω ∩ ball x R
  let I₁ : Set ℝ := backwardInterval s t' r
  let E₁ : Set (Space d) := Ω₁ ∩ ball x' r
  let T : ℝ ≃ₜ ℝ := timeAffine tA A s hA
  let P : SpaceTime d ≃ₜ SpaceTime d := spacetimeAffine tA c A s hA O
  let u₁ : SpaceTime d → ℝ := fun z => 1⁻¹ * u (P z)
  let f₁ : SpaceTime d → ℝ := fun z => (A ^ (2 * s) / 1) * f (P z)
  let F₁ : ℝ≥0∞ := mixedLpNorm ∞ ∞ I₁ E₁ f₁
  have hr : 0 < r := div_pos hR hA
  have hAr : A * r = R := by
    dsimp only [r]
    field_simp [hA.ne']
  have hTimeScale : A ^ (2 * s) * r ^ (2 * s) = R ^ (2 * s) := by
    calc
      _ = (A * r) ^ (2 * s) :=
        (Real.mul_rpow hA.le hr.le).symm
      _ = _ := by rw [hAr]
  have hTupper : T t' = t := by
    change tA + A ^ (2 * s) * t' = t
    dsimp only [tA]
    ring
  have hTlower : T (t' - r ^ (2 * s)) = t - R ^ (2 * s) := by
    change tA + A ^ (2 * s) * (t' - r ^ (2 * s)) = _
    rw [mul_sub, hTimeScale]
    dsimp only [tA]
    ring
  have hIpre : T ⁻¹' I = I₁ := by
    change timeAffine tA A s hA ⁻¹' Ioo (t - R ^ (2 * s)) t =
      Ioo (t' - r ^ (2 * s)) t'
    rw [timeAffine_preimage_Ioo, ← hTlower, ← hTupper]
    change Ioo (T.symm (T (t' - r ^ (2 * s)))) (T.symm (T t')) = _
    simp only [T.symm_apply_apply]
  have hcenter : S x' = x := by
    exact S.apply_symm_apply x
  have hball : S ⁻¹' ball x R = ball x' r := by
    simpa only [S, hcenter, hAr] using
      (spatialAffine_preimage_ball c A hA O x' r)
  have hEpre : S ⁻¹' E = E₁ := by
    simp only [E, E₁, Ω₁, preimage_inter, hball]
  have hpreProd (J : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (J ×ˢ D) = (T ⁻¹' J) ×ˢ (S ⁻¹' D) := by
    ext z
    rcases z with ⟨τ, y⟩
    rfl
  have hpreDomain : P ⁻¹' (I ×ˢ E) = I₁ ×ˢ E₁ := by
    rw [hpreProd, hIpre, hEpre]
  have hpreZero : P ⁻¹' (I ×ˢ (ball x R \ Ω)) =
      I₁ ×ˢ (ball x' r \ Ω₁) := by
    rw [hpreProd, hIpre, preimage_sdiff, hball]
  have hpreAll : P ⁻¹' (I ×ˢ (univ : Set (Space d))) =
      I₁ ×ˢ (univ : Set (Space d)) := by
    rw [hpreProd, hIpre]
    simp
  have hK₁ : IsEllipticKernel s lower upper
      (rescaleKernel K s tA c A hA O) :=
    IsEllipticKernel.rescale hK tA c A hA O
  have hweakRescaled := IsWeakSolution.rescale hd s hs K I E u f hweak
    tA c A 1 hA (by norm_num) O
  have hweak₁ : IsWeakSolution s (rescaleKernel K s tA c A hA O)
      I₁ E₁ u₁ f₁ := by
    change IsWeakSolution s (rescaleKernel K s tA c A hA O)
      (T ⁻¹' I) (S ⁻¹' E)
      (fun z => 1⁻¹ * u (P z))
      (fun z => (A ^ (2 * s) / 1) * f (P z)) at hweakRescaled
    rw [hIpre, hEpre] at hweakRescaled
    exact hweakRescaled
  have hzero₁ : u₁ =ᵐ[volume.restrict (I₁ ×ˢ (ball x' r \ Ω₁))] 0 := by
    have hpull := spacetimeAffine_ae_pull tA c A s hA O (I ×ˢ (ball x R \ Ω)) hzero
    simpa only [hpreZero, u₁, inv_one, one_mul, P, Pi.zero_apply, EventuallyEq] using hpull
  have hbound₁ : ∀ᵐ z ∂volume.restrict (I₁ ×ˢ (univ : Set (Space d))), |u₁ z| ≤ M := by
    have hpull := spacetimeAffine_ae_pull tA c A s hA O (I ×ˢ (univ : Set (Space d))) hbound
    simpa only [hpreAll, u₁, inv_one, one_mul, P] using hpull
  have hsourceScale : F₁ = ENNReal.ofReal (A ^ (2 * s)) * mixedLpNorm ∞ ∞ I E f := by
    change mixedLpNorm ∞ ∞ I₁ E₁ (fun z => (A ^ (2 * s) / 1) * f (P z)) = _
    rw [div_one, ← hIpre, ← hEpre]
    exact boundary_affine_forcing_norm hA O measurableSet_Ioo hweak.2.1.measurableSet
      hweak.2.2.2.2.1
  have hF₁ : F₁ < ∞ := by
    rw [hsourceScale]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF
  have hΩx' : x' ∈ Ω₁ := by
    change S x' ∈ Ω
    rw [hcenter]
    exact hx
  have htime' : t' ∈ Ioo (-((1 / 8 : ℝ) ^ (2 * s))) 0 := by
    have ha : 0 < (1 / 8 : ℝ) ^ (2 * s) :=
      Real.rpow_pos_of_pos (by norm_num) _
    dsimp only [t']
    constructor <;> nlinarith
  have hpoint : (t', x') ∈ cylinder s Ω₁ (1 / 8) := by
    change t' ∈ Ioo (-((1 / 8 : ℝ) ^ (2 * s))) 0 ∧
      x' ∈ Ω₁ ∩ ball 0 (1 / 8)
    exact ⟨htime', hΩx', hx₈⟩
  have hPpoint : P (t', x') = (t, x) := Prod.ext hTupper hcenter
  have hCont₁ : ContinuousWithinAt u₁ (Ioc (t' - r ^ (2 * s)) t' ×ˢ Ω₁) (t', x') := by
    rw [← hcenter] at hCont
    simpa only [u₁, inv_one, one_mul, P] using continuousWithinAt_spacetimeAffine hA O
      hTlower hTupper hCont
  have hlocal : |u₁ (t', x')| ≤
      C * r ^ (-s) * (M + r ^ (2 * s) * F₁.toReal) *
        boundaryDistance Ω₁ x' ^ s :=
    hFixed (rescaleKernel K s tA c A hA O) hK₁ hKH t' x' hpoint
      r hr hRA u₁ f₁ M hM hweak₁ hzero₁ hbound₁ hF₁ hCont₁
  have hFreal : F₁.toReal = A ^ (2 * s) *
      (mixedLpNorm ∞ ∞ I E f).toReal := by
    rw [hsourceScale, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hA _).le]
  have hDnonneg : 0 ≤ boundaryDistance Ω x := Metric.infDist_nonneg
  have hbd : boundaryDistance Ω₁ x' =
      A⁻¹ * boundaryDistance Ω x := by
    simpa only [S, Ω₁, hcenter] using
      (boundaryDistance_spatialAffine_preimage c A hA O Ω x')
  have hradial : r ^ (-s) * (A⁻¹ * boundaryDistance Ω x) ^ s =
      R ^ (-s) * boundaryDistance Ω x ^ s := boundary_affine_radius_power hA hr hAr hDnonneg
  have hforcing : r ^ (2 * s) *
      (A ^ (2 * s) * (mixedLpNorm ∞ ∞ I E f).toReal) =
      R ^ (2 * s) * (mixedLpNorm ∞ ∞ I E f).toReal := by
    calc
      _ = (A ^ (2 * s) * r ^ (2 * s)) *
          (mixedLpNorm ∞ ∞ I E f).toReal := by ring
      _ = _ := by rw [hTimeScale]
  have hRhs : C * r ^ (-s) *
      (M + r ^ (2 * s) * F₁.toReal) *
        boundaryDistance Ω₁ x' ^ s =
      C * R ^ (-s) *
        (M + R ^ (2 * s) * (mixedLpNorm ∞ ∞ I E f).toReal) *
          boundaryDistance Ω x ^ s := by
    rw [hFreal, hbd, hforcing]
    calc
      _ = (C * (M + R ^ (2 * s) * (mixedLpNorm ∞ ∞ I E f).toReal)) *
            (r ^ (-s) * (A⁻¹ * boundaryDistance Ω x) ^ s) := by ring
      _ = _ := by rw [hradial]; ring
  calc
    |u (t, x)| = |u₁ (t', x')| := by
      dsimp only [u₁]
      rw [hPpoint]
      simp
    _ ≤ C * r ^ (-s) *
        (M + r ^ (2 * s) * F₁.toReal) *
          boundaryDistance Ω₁ x' ^ s := hlocal
    _ = C * R ^ (-s) *
        (M + R ^ (2 * s) * (mixedLpNorm ∞ ∞ I E f).toReal) *
          boundaryDistance Ω x ^ s := hRhs

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
