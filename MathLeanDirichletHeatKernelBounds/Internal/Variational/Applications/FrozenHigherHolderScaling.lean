/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: Byun2023-main.tex 1750–1830, especially 1810–1826;
DirichletHeatKernelBounds.tex 1122–1179 and 627–647.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NormScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Affine transfer of the physical frozen comparison data and its Hölder bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal

private theorem frozenHigher_time_preimage_Ioo
    (t₀ R s a : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Ioo (t₀ - a * R ^ (2 * s)) t₀ = Ioo (-a) 0 := by
  rw [timeAffine_preimage_Ioo]
  have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hl : (timeAffine t₀ R s hR).symm (t₀ - a * R ^ (2 * s)) = -a := by
    rw [timeAffine_symm_apply]
    field_simp [hp.ne']
    ring
  have hr : (timeAffine t₀ R s hR).symm t₀ = 0 := by
    simp only [timeAffine_symm_apply, sub_self, mul_zero]
  rw [hl, hr]

private theorem frozenHigher_time_preimage_Ioc
    (t₀ R s a : ℝ) (hR : 0 < R) :
    timeAffine t₀ R s hR ⁻¹' Ioc (t₀ - a * R ^ (2 * s)) t₀ = Ioc (-a) 0 := by
  rw [timeAffine_preimage_Ioc]
  have hp : 0 < R ^ (2 * s) := Real.rpow_pos_of_pos hR _
  have hl : (timeAffine t₀ R s hR).symm (t₀ - a * R ^ (2 * s)) = -a := by
    rw [timeAffine_symm_apply]
    field_simp [hp.ne']
    ring
  have hr : (timeAffine t₀ R s hR).symm t₀ = 0 := by
    simp only [timeAffine_symm_apply, sub_self, mul_zero]
  rw [hl, hr]


theorem frozenHigher_physical_section_bound {d : ℕ} {I : Set ℝ} {x₀ : Space d} {R Bactual : ℝ}
    (w : SpaceTime d → ℝ) (hBnonneg : 0 ≤ Bactual)
    (hBudget : (⨆ t : ℝ, ⨆ (_ht : t ∈ I),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) ≤
        ENNReal.ofReal Bactual) (t : ℝ) (ht : t ∈ I) :
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
      ENNReal.ofReal (Real.sqrt Bactual) := by
  let N := eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))
  have hNsup : N ^ 2 ≤ (⨆ (t : ℝ), ⨆ (_ht : t ∈ I),
      (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R))) ^ 2) := by
    apply le_iSup_of_le t
    apply le_iSup_of_le ht
    exact le_rfl
  have hN2 : N ^ 2 ≤ ENNReal.ofReal Bactual :=
    hNsup.trans hBudget
  have hNfinite : N < ∞ := by
    have hp := lt_of_le_of_lt hN2 ENNReal.ofReal_lt_top
    rcases ENNReal.pow_lt_top_iff.mp hp with h | h
    · exact h
    · norm_num at h
  apply (ENNReal.le_ofReal_iff_toReal_le hNfinite.ne (Real.sqrt_nonneg _)).mpr
  apply Real.le_sqrt_of_sq_le
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hN2
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_ofReal hBnonneg] using h

theorem frozenHigher_half_geometry {d : ℕ} {s t₀ R : ℝ} {x₀ : Space d}
    (hs0 : 0 < s) (hR : 0 < R) :
    let A := R / 2
    let hA : 0 < A := div_pos hR (by norm_num)
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let J := Ioo (t₀ - A ^ (2 * s)) t₀
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let T := timeAffine t₀ A s hA
    let S := spatialAffine x₀ A hA O
    let P := spacetimeAffine t₀ x₀ A s hA O
    let Iunit := Ioo (-1 : ℝ) 0
    J ⊆ I ∧ T ⁻¹' J = Iunit ∧ S ⁻¹' ball x₀ R = ball (0 : Space d) 2 ∧
      P ⁻¹' (J ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := by
  intro A hA I J O T S P Iunit
  have hAR : A ≤ R := by dsimp [A]; linarith only [hR]
  have hJI : J ⊆ I := by
    have hp := Real.rpow_le_rpow hA.le hAR (by positivity : 0 ≤ 2 * s)
    intro t ht
    exact ⟨(sub_le_sub_left hp t₀).trans_lt ht.1, ht.2⟩
  have hIpre : T ⁻¹' J = Iunit := by
    simpa only [T, J, Iunit, one_mul] using frozenHigher_time_preimage_Ioo t₀ A s 1 hA
  have hcenter : S (0 : Space d) = x₀ := by simp [S, spatialAffine_apply]
  have hballPre (a : ℝ) : S ⁻¹' ball x₀ (A * a) = ball (0 : Space d) a := by
    have h := spatialAffine_preimage_ball x₀ A hA O (0 : Space d) a
    rw [hcenter] at h
    exact h
  have hBpre : S ⁻¹' ball x₀ R = ball (0 : Space d) 2 := by
    rw [show R = A * 2 by dsimp [A]; ring]
    exact hballPre 2
  have hpreProd (Q : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (Q ×ˢ E) = (T ⁻¹' Q) ×ˢ (S ⁻¹' E) := by
    ext z
    rfl
  have hpreGlobal : P ⁻¹' (J ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ := by
    rw [hpreProd, hIpre, preimage_univ]
  exact ⟨hJI, hIpre, hBpre, hpreGlobal⟩

theorem frozenHigher_scaled_correction {d : ℕ} (hd : 0 < d) {s t₀ R Bactual lambda Lambda : ℝ}
    (hs0 : 0 < s) (hR : 0 < R) {x₀ : Space d}
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K) (u w : SpaceTime d → ℝ) :
    let A := R / 2
    let hA : 0 < A := div_pos hR (by norm_num)
    let I := Ioo (t₀ - R ^ (2 * s)) t₀
    let J := Ioo (t₀ - A ^ (2 * s)) t₀
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let T := timeAffine t₀ A s hA
    let S := spatialAffine x₀ A hA O
    let P := spacetimeAffine t₀ x₀ A s hA O
    let Iunit := Ioo (-1 : ℝ) 0
    let U : SpaceTime d → ℝ := fun z => u (P z)
    let W : SpaceTime d → ℝ := fun z => w (P z)
    let L := A ^ (-(d : ℝ) / 2) * Real.sqrt Bactual
    let Jkernel := rescaleKernel (frozenKernel K t₀ x₀) s t₀ x₀ A hA O
    J ⊆ I → T ⁻¹' J = Iunit → S ⁻¹' ball x₀ R = ball (0 : Space d) 2 →
    P ⁻¹' (J ×ˢ (univ : Set (Space d))) = Iunit ×ˢ univ →
    IsWeakSolution s (frozenKernel K t₀ x₀) I (ball x₀ R) (fun z => u z - w z) 0 →
    AEStronglyMeasurable w (volume.restrict (J ×ˢ univ)) →
    (∀ t x, x ∉ ball x₀ R → w (t, x) = 0) →
    (∀ t ∈ I, eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
      ENNReal.ofReal (Real.sqrt Bactual)) →
    AEStronglyMeasurable W (volume.restrict (Iunit ×ˢ univ)) ∧
    (∀ᵐ z ∂volume.restrict (Iunit ×ˢ (ball (0 : Space d) 2)ᶜ), W z = 0) ∧
    IsWeakSolution s Jkernel Iunit (ball (0 : Space d) 2) (fun z => U z - W z) 0 ∧
    IsEllipticKernel s lambda Lambda Jkernel ∧
    (∀ (t : ℝ) (x y a : Space d), Jkernel t (x + a) (y + a) = Jkernel t x y) ∧
    (∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
      eLpNorm (fun x => W (t, x)) 2 (volume.restrict (ball (0 : Space d) 2)) ≤
        ENNReal.ofReal L) := by
  intro A hA I J O T S P Iunit U W L Jkernel hJI hIpre hBpre hpreGlobal
    hwWeak hwJ hwZero hwL2
  have hWeakJ := IsWeakSolution.restrict_time s (frozenKernel K t₀ x₀) I J
    (ball x₀ R) (fun z => u z - w z) 0 hwWeak isOpen_Ioo hJI
  have hW : AEStronglyMeasurable W (volume.restrict (Iunit ×ˢ (univ : Set (Space d)))) := by
    have h := aestronglyMeasurable_affine_mul s 1 _ w hwJ t₀ x₀ A hA O
    simpa only [hpreGlobal, one_mul, W, P] using h
  have hWZero : ∀ᵐ z ∂volume.restrict (Iunit ×ˢ (ball (0 : Space d) 2)ᶜ), W z = 0 := by
    apply (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_ball.compl)).mpr
    filter_upwards [] with z hz
    apply hwZero (P z).1 (P z).2
    intro hzB
    have hmem : z.2 ∈ S ⁻¹' ball x₀ R := hzB
    rw [hBpre] at hmem
    exact hz.2 hmem
  have hUnitWeak : IsWeakSolution s (rescaleKernel (frozenKernel K t₀ x₀) s t₀ x₀ A hA O)
      Iunit (ball (0 : Space d) 2) (fun z => U z - W z) 0 := by
    have h := IsWeakSolution.rescale hd s hs0 (frozenKernel K t₀ x₀) J (ball x₀ R)
      (fun z => u z - w z) 0 hWeakJ t₀ x₀ A 1 hA (by norm_num) O
    change IsWeakSolution s (rescaleKernel (frozenKernel K t₀ x₀) s t₀ x₀ A hA O)
      (T ⁻¹' J) (S ⁻¹' ball x₀ R) (fun z => (1 : ℝ)⁻¹ * (u (P z) - w (P z)))
      (fun z => (A ^ (2 * s) / 1) * (0 : SpaceTime d → ℝ) (P z)) at h
    rw [hIpre, hBpre] at h
    simpa only [inv_one, one_mul, Pi.zero_apply, Pi.zero_def, mul_zero, U, W] using h
  have hKunit := IsEllipticKernel.rescale (frozenKernel_isElliptic hK t₀ x₀) t₀ x₀ A hA O
  have htransUnit : ∀ (t : ℝ) (x y a : Space d),
      rescaleKernel (frozenKernel K t₀ x₀) s t₀ x₀ A hA O t (x + a) (y + a) =
        rescaleKernel (frozenKernel K t₀ x₀) s t₀ x₀ A hA O t x y := by
    intro t x y a
    have hx : spatialAffine x₀ A hA O (x + a) = spatialAffine x₀ A hA O x + A • O a := by
      simp [spatialAffine_apply, map_add, smul_add, add_assoc]
    have hy : spatialAffine x₀ A hA O (y + a) = spatialAffine x₀ A hA O y + A • O a := by
      simp [spatialAffine_apply, map_add, smul_add, add_assoc]
    simp only [rescaleKernel]
    rw [hx, hy]
    exact congrArg (fun q : ℝ≥0∞ => ENNReal.ofReal (A ^ ((d : ℝ) + 2 * s)) * q)
      (frozenKernel_translation_invariant K t₀ x₀ (T t) (A • O a) (S x) (S y))
  -- Apply the actual spatial Jacobian to a measurable model of this same w.
  let wModel : SpaceTime d → ℝ := hwJ.mk w
  have hwModel : Measurable wModel := hwJ.measurable_mk
  have hslices : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      (fun x : Space d => w (t, x)) =ᵐ[volume] (fun x => wModel (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hwJ.ae_eq_mk
  have hphysicalSlices : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      (fun x : Space d => w (t, x)) =ᵐ[volume] (fun x => wModel (t, x)) ∧
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict (ball x₀ R)) ≤
        ENNReal.ofReal (Real.sqrt Bactual) := by
    filter_upwards [hslices, ae_restrict_mem measurableSet_Ioo] with t ht htJ
    exact ⟨ht, hwL2 t (hJI htJ)⟩
  have hpullSlices := timeAffine_ae_pull t₀ A s hA J hphysicalSlices
  rw [hIpre] at hpullSlices
  have hWL2 : ∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
      eLpNorm (fun x => W (t, x)) 2 (volume.restrict (ball (0 : Space d) 2)) ≤
        ENNReal.ofReal L := by
    filter_upwards [hpullSlices] with t ht
    have heqPhys : (fun x => w (T t, x)) =ᵐ[volume.restrict (ball x₀ R)]
        (fun x => wModel (T t, x)) := ae_mono Measure.restrict_le_self ht.1
    have heqPull := spatialAffine_ae_pull x₀ A hA O (ball x₀ R) heqPhys
    rw [hBpre] at heqPull
    have hscale := spatial_eLpNorm_affine 2 (ball x₀ R) measurableSet_ball
      (fun x => wModel (T t, x))
      (hwModel.comp (measurable_const.prodMk measurable_id)) x₀ A hA O
    rw [hBpre, spatialNormFactor_eq_rpow 2 A hA, invExponent_two] at hscale
    have hexp : -(d : ℝ) * (1 / 2) = -(d : ℝ) / 2 := by ring
    rw [hexp] at hscale
    calc
      _ = eLpNorm (fun x => wModel (T t, S x)) 2 (volume.restrict (ball (0 : Space d) 2)) :=
        eLpNorm_congr_ae heqPull
      _ = ENNReal.ofReal (A ^ (-(d : ℝ) / 2)) *
          eLpNorm (fun x => wModel (T t, x)) 2 (volume.restrict (ball x₀ R)) := hscale
      _ ≤ ENNReal.ofReal (A ^ (-(d : ℝ) / 2)) * ENNReal.ofReal (Real.sqrt Bactual) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        rw [← eLpNorm_congr_ae heqPhys]
        exact ht.2
      _ = ENNReal.ofReal L := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
  exact ⟨hW, hWZero, hUnitWeak, hKunit, htransUnit, hWL2⟩

theorem frozenHigher_half_mass_scale (d : ℕ) {R E : ℝ} (hR : 0 < R) :
    (R / 2) ^ (-(d : ℝ) / 2) * Real.sqrt E =
      (2 : ℝ) ^ ((d : ℝ) / 2) * (R ^ (-(d : ℝ) / 2) * Real.sqrt E) := by
  rw [Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2)]
  have he : -(d : ℝ) / 2 = -((d : ℝ) / 2) := by ring
  rw [he, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  ring

theorem frozenHigher_push_representative {d : ℕ}
    {s gamma t₀ R TAU RHO C Da Uamp Amp : ℝ} {x₀ : Space d} (hR : 0 < R)
    (hC : 0 < C) (hUamp : 0 ≤ Uamp) (hAmp : Uamp ≤ Da * Amp)
    (u w : SpaceTime d → ℝ) :
    let A := R / 2
    let hA : 0 < A := div_pos hR (by norm_num)
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine t₀ x₀ A s hA O
    let Dunit := Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ
      ball (0 : Space d) (RHO * (1 / 4 : ℝ))
    let D := Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * A ^ (2 * s)) t₀ ×ˢ
      ball x₀ ((RHO * (1 / 4 : ℝ)) * A)
    let Dg := (2 : ℝ) ^ gamma + ((2 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s)) + 1
    (∃ v : {z : SpaceTime d // z ∈ Dunit} → ℝ,
      Continuous v ∧
      (∀ᵐ z : {z : SpaceTime d // z ∈ Dunit} ∂volume.comap Subtype.val,
        u (P z.val) - w (P z.val) = v z) ∧
      ∀ z p : {z : SpaceTime d // z ∈ Dunit},
        |v z - v p| ≤ C * Uamp * (‖z.val.2 - p.val.2‖ ^ gamma +
          |z.val.1 - p.val.1| ^ (gamma / (2 * s)))) →
    ∃ v : {z : SpaceTime d // z ∈ D} → ℝ, Continuous v ∧
      (∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂volume.comap Subtype.val, u z.val - w z.val = v z) ∧
      ∀ z p : {z : SpaceTime d // z ∈ D},
        |v z - v p| ≤ (C * Da * Dg) * Amp * ((‖z.val.2 - p.val.2‖ / R) ^ gamma +
          (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s))) := by
  intro A hA O P Dunit D Dg hrep
  let T := timeAffine t₀ A s hA
  let S := spatialAffine x₀ A hA O
  let U : SpaceTime d → ℝ := fun z => u (P z)
  let W : SpaceTime d → ℝ := fun z => w (P z)
  have hDg : 0 < Dg := by dsimp [Dg]; positivity
  obtain ⟨vUnit, hvUnit, hAEunit, hHolderUnit⟩ := hrep
  have hcenter : S (0 : Space d) = x₀ := by simp [S, spatialAffine_apply]
  have hballPre (a : ℝ) : S ⁻¹' ball x₀ (A * a) = ball (0 : Space d) a := by
    have h := spatialAffine_preimage_ball x₀ A hA O (0 : Space d) a
    rw [hcenter] at h
    exact h
  have hpreProd (Q : Set ℝ) (E : Set (Space d)) :
      P ⁻¹' (Q ×ˢ E) = (T ⁻¹' Q) ×ˢ (S ⁻¹' E) := by
    ext z
    rfl
  have hpreD : P ⁻¹' D = Dunit := by
    change P ⁻¹' (Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * A ^ (2 * s)) t₀ ×ˢ
      ball x₀ ((RHO * (1 / 4 : ℝ)) * A)) = Dunit
    rw [hpreProd]
    have ht := frozenHigher_time_preimage_Ioc t₀ A s (TAU * (1 / 4 : ℝ) ^ (2 * s)) hA
    have hb : S ⁻¹' ball x₀ ((RHO * (1 / 4 : ℝ)) * A) =
        ball (0 : Space d) (RHO * (1 / 4 : ℝ)) := by
      rw [mul_comm (RHO * (1 / 4 : ℝ)) A]
      exact hballPre _
    rw [show T ⁻¹' Ioc (t₀ - (TAU * (1 / 4 : ℝ) ^ (2 * s)) * A ^ (2 * s)) t₀ =
      Ioc (-(TAU * (1 / 4 : ℝ) ^ (2 * s))) 0 by exact ht, hb]
  have hFmem (z : {z : SpaceTime d // z ∈ D}) : P.symm z.val ∈ Dunit := by
    rw [← hpreD]
    change P (P.symm z.val) ∈ D
    rw [P.apply_symm_apply]
    exact z.property
  let F : {z : SpaceTime d // z ∈ D} → {z : SpaceTime d // z ∈ Dunit} :=
    fun z => ⟨P.symm z.val, hFmem z⟩
  have hFcont : Continuous F :=
    (P.symm.continuous.comp continuous_subtypeVal).subtype_mk hFmem
  let v : {z : SpaceTime d // z ∈ D} → ℝ := fun z => vUnit (F z)
  have hv : Continuous v := hvUnit.comp hFcont
  have hAEunitAmbient : ∀ᵐ z ∂volume.restrict Dunit,
      ∀ hz : z ∈ Dunit, U z - W z = vUnit ⟨z, hz⟩ := by
    apply (ae_restrict_iff_subtype (measurableSet_Ioc.prod measurableSet_ball)).mpr
    filter_upwards [hAEunit] with z hz
    intro _
    exact hz
  have hAEpre : ∀ᵐ z ∂volume.restrict (P ⁻¹' D),
      ∀ hz : z ∈ Dunit, U z - W z = vUnit ⟨z, hz⟩ := by
    rw [hpreD]
    exact hAEunitAmbient
  have hpush := spacetimeAffine_ae_push t₀ x₀ A s hA O D hAEpre
  have hAEphysAmbient : ∀ᵐ z ∂volume.restrict D,
      ∀ hz : z ∈ D, u z - w z = v ⟨z, hz⟩ := by
    filter_upwards [hpush] with z hz
    intro hzMem
    have h := hz (hFmem ⟨z, hzMem⟩)
    change u (P (P.symm z)) - w (P (P.symm z)) = vUnit (F ⟨z, hzMem⟩) at h
    rw [P.apply_symm_apply] at h
    exact h
  have hAEphys : ∀ᵐ z : {z : SpaceTime d // z ∈ D} ∂(volume : Measure (SpaceTime d)).comap
      (Subtype.val : {z : SpaceTime d // z ∈ D} → SpaceTime d), u z.val - w z.val = v z := by
    have h := (ae_restrict_iff_subtype
      (measurableSet_Ioc.prod measurableSet_ball)).mp hAEphysAmbient
    filter_upwards [h] with z hz
    exact hz z.property
  have hSpace (z p : SpaceTime d) :
      ‖(P.symm z).2 - (P.symm p).2‖ = ‖z.2 - p.2‖ / A := by
    change ‖S.symm z.2 - S.symm p.2‖ = _
    apply (eq_div_iff hA.ne').mpr
    have h := spatialAffine_dist x₀ A hA O (S.symm z.2) (S.symm p.2)
    change dist (S (S.symm z.2)) (S (S.symm p.2)) = A * dist (S.symm z.2) (S.symm p.2) at h
    rw [S.apply_symm_apply, S.apply_symm_apply] at h
    simpa only [dist_eq_norm, mul_comm] using h.symm
  have hTime (z p : SpaceTime d) :
      |(P.symm z).1 - (P.symm p).1| = |z.1 - p.1| / A ^ (2 * s) := by
    change |T.symm z.1 - T.symm p.1| = _
    rw [timeAffine_symm_apply, timeAffine_symm_apply]
    have heq : (A ^ (2 * s))⁻¹ * (z.1 - t₀) - (A ^ (2 * s))⁻¹ * (p.1 - t₀) =
        (A ^ (2 * s))⁻¹ * (z.1 - p.1) := by ring
    rw [heq, abs_mul, abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hA _))]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  refine ⟨v, hv, hAEphys, ?_⟩
  intro z p
  have hpoint := hHolderUnit (F z) (F p)
  change |v z - v p| ≤ C * Uamp *
    (‖(P.symm z.val).2 - (P.symm p.val).2‖ ^ gamma +
      |(P.symm z.val).1 - (P.symm p.val).1| ^ (gamma / (2 * s))) at hpoint
  rw [hSpace, hTime] at hpoint
  have hSpaceGap : (‖z.val.2 - p.val.2‖ / A) ^ gamma =
      (2 : ℝ) ^ gamma * (‖z.val.2 - p.val.2‖ / R) ^ gamma := by
    rw [show ‖z.val.2 - p.val.2‖ / A = 2 * (‖z.val.2 - p.val.2‖ / R) by
      dsimp [A]; ring]
    exact Real.mul_rpow (by norm_num) (div_nonneg (norm_nonneg _) hR.le)
  have hTimeGap : (|z.val.1 - p.val.1| / A ^ (2 * s)) ^ (gamma / (2 * s)) =
      ((2 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s)) *
        (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s)) := by
    have hp : A ^ (2 * s) = R ^ (2 * s) / (2 : ℝ) ^ (2 * s) :=
      Real.div_rpow hR.le (by norm_num : (0 : ℝ) ≤ 2) (2 * s)
    rw [show |z.val.1 - p.val.1| / A ^ (2 * s) =
        (2 : ℝ) ^ (2 * s) * (|z.val.1 - p.val.1| / R ^ (2 * s)) by
      rw [hp, div_div_eq_mul_div]
      ring]
    exact Real.mul_rpow (by positivity) (div_nonneg (abs_nonneg _) (by positivity))
  let G := (‖z.val.2 - p.val.2‖ / R) ^ gamma +
    (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hgapBound : (‖z.val.2 - p.val.2‖ / A) ^ gamma +
      (|z.val.1 - p.val.1| / A ^ (2 * s)) ^ (gamma / (2 * s)) ≤ Dg * G := by
    rw [hSpaceGap, hTimeGap]
    have hx : 0 ≤ (‖z.val.2 - p.val.2‖ / R) ^ gamma := by positivity
    have ht : 0 ≤ (|z.val.1 - p.val.1| / R ^ (2 * s)) ^ (gamma / (2 * s)) := by positivity
    have hc1 : 0 ≤ (2 : ℝ) ^ gamma := by positivity
    have hc2 : 0 ≤ ((2 : ℝ) ^ (2 * s)) ^ (gamma / (2 * s)) := by positivity
    dsimp [Dg, G]
    nlinarith only [hx, ht, mul_nonneg hc1 ht, mul_nonneg hc2 hx]
  calc
    _ ≤ C * Uamp * ((‖z.val.2 - p.val.2‖ / A) ^ gamma +
        (|z.val.1 - p.val.1| / A ^ (2 * s)) ^ (gamma / (2 * s))) := hpoint
    _ ≤ C * Uamp * (Dg * G) :=
      mul_le_mul_of_nonneg_left hgapBound (mul_nonneg hC.le hUamp)
    _ ≤ C * (Da * Amp) * (Dg * G) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAmp hC.le) (mul_nonneg hDg.le hG)
    _ = _ := by dsimp [G]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
