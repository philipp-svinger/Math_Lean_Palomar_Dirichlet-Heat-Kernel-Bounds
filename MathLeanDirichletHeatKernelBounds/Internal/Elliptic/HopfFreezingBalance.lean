/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfHomogeneousEnergyDerivative
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfIndicatorForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EnergyTraceRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding

/-! The exact endpoint balance of the difference of the two indicator barriers. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Interval

private theorem interaction_form_sub_left {d : ℕ} (K : Kernel d) (t : ℝ)
    (u v z : Space d → ℝ)
    (hu : Integrable (energyIntegrand K t u z) volume)
    (hv : Integrable (energyIntegrand K t v z) volume) :
    energyForm K t (u - v) z = energyForm K t u z - energyForm K t v z := by
  have hSub : energyIntegrand K t (u - v) z =
      energyIntegrand K t u z - energyIntegrand K t v z := by
    funext xy
    simp only [energyIntegrand, Pi.sub_apply]
    ring
  have hInt : Integrable (energyIntegrand K t (u - v) z) volume := hSub ▸ hu.sub hv
  have h (q : Space d → ℝ) (hq : Integrable (energyIntegrand K t q z) volume) :
      energyForm K t q z = (1 / 2 : ℝ) * ∫ xy, energyIntegrand K t q z xy := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hq]
    rfl
  rw [h _ hInt, h _ hu, h _ hv, hSub]
  simp only [Pi.sub_apply, integral_sub hu hv, mul_sub]

private theorem interaction_integrable_congr_right {d : ℕ} (K : Kernel d) (t : ℝ)
    (u z ζ : Space d → ℝ) (he : z =ᵐ[volume] ζ)
    (h : Integrable (energyIntegrand K t u z) volume) :
    Integrable (energyIntegrand K t u ζ) volume := by
  apply h.congr
  have hPair : ∀ᵐ xy : Space d × Space d ∂volume,
      z xy.1 = ζ xy.1 ∧ z xy.2 = ζ xy.2 := by
    rw [space_pair_volume_eq_prod]
    exact ae_pair_of_ae he he
  filter_upwards [hPair] with xy hxy
  simp only [energyIntegrand, hxy.1, hxy.2]

private theorem indicator_interior_energy_path {d : ℕ} (hd : 0 < d)
    {s lower upper a b : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hDb : Bornology.IsBounded D) (hBb : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (u : SpaceTime d → ℝ) (hu : IsWeakSolution s K (Ioo a b) D u 0)
    (hExt : ∀ t x, x ∉ D → u (t, x) = B.indicator (fun _ => (1 : ℝ)) x) :
    ∃ W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)),
      ∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          fun x => u (t, x) - B.indicator (fun _ => (1 : ℝ)) x := by
  let g := B.indicator (fun _ => (1 : ℝ))
  let w : SpaceTime d → ℝ := fun z => u z - g z.2
  let f : SpaceTime d → ℝ := fun z => ∫ y in B, (K z.1 z.2 y).toReal
  have hData := exterior_indicator_subtraction_isWeakSolution hd hs hs₁
    D B hD hB hDb hBb hδ hsep K hK hlower hupper u hu hExt
  have hw : IsWeakSolution s K (Ioo a b) D w f := hData.1
  have hwExt : ∀ t x, x ∉ D → w (t, x) = 0 := hData.2.1
  have hw₀ : w =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
    exact hwExt z.1 z.2 hz.2
  exact publicZeroExterior_energyClass hd hs hw hw₀

private theorem indicator_interior_sections {d : ℕ} {s : ℝ} {I : Set ℝ}
    {D B : Set (Space d)} (hD : MeasurableSet D)
    (hDB : ∀ x ∈ D, x ∉ B)
    (u : SpaceTime d → ℝ) (W : Lp (HsZero d s D) 2 (volume.restrict I))
    (hW : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        fun x => u (t, x) - B.indicator (fun _ => (1 : ℝ)) x) :
    ∀ᵐ t ∂volume.restrict I,
      (HsZero.toL2Domain s D (W t) : Space d → ℝ) =ᵐ[volume.restrict D]
        fun x => u (t, x) := by
  filter_upwards [hW] with t ht
  have htD : (Hs.toL2 s (W t : Hs d s) : Space d → ℝ) =ᵐ[volume.restrict D]
      fun x => u (t, x) - B.indicator (fun _ => (1 : ℝ)) x := ae_restrict_of_ae ht
  refine (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (W t : Hs d s))).trans ?_
  filter_upwards [htD, ae_restrict_mem hD] with x hx hxD
  simpa only [indicator_of_notMem (hDB x hxD), sub_zero] using hx

private theorem linear_lp_sub_sections {V X : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace X] {I : Set ℝ} {μ : Measure X}
    (L : V →L[ℝ] Lp ℝ 2 μ) (P Q : Lp V 2 (volume.restrict I)) :
    ∀ᵐ t ∂volume.restrict I,
      (L ((P - Q) t) : X → ℝ) =ᵐ[μ] fun x => L (P t) x - L (Q t) x := by
  filter_upwards [Lp.coeFn_sub P Q] with t ht
  have ht' : (P - Q) t = P t - Q t := ht
  have hEq : L ((P - Q) t) = L (P t) - L (Q t) := (congrArg L ht').trans (map_sub L _ _)
  rw [hEq]
  exact Lp.coeFn_sub _ _

private theorem sub_sections_with_common_datum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (A B u v g : X → ℝ)
    (hA : A =ᵐ[μ] fun x => u x - g x) (hB : B =ᵐ[μ] fun x => v x - g x) :
    (fun x => A x - B x) =ᵐ[μ] fun x => u x - v x := by
  filter_upwards [hA, hB] with x hx hy
  rw [hx, hy]
  ring

private theorem endpoint_action_arithmetic {A B C D E F : ℝ}
    (h₁ : A = E - F) (h₂ : F = D) (h₃ : B = C - E) : A + B = C - D := by
  linarith only [h₁, h₂, h₃]

private theorem derivative_sub_neg
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (I : Set ℝ)
    (P Q : Lp V 2 (volume.restrict I))
    (G F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (hG : HasEnergyTimeDerivative T I P (-G)) (hF : HasEnergyTimeDerivative T I Q (-F)) :
    HasEnergyTimeDerivative T I (P - Q) (F - G) := by
  have h := hG.add T I (hF.smul T I (-1 : ℝ))
  simpa only [neg_one_smul, neg_neg, sub_eq_add_neg, add_comm (-G) F] using h

private theorem zero_initial_endpoint_balance_of_action
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (Z : Lp V 2 (volume.restrict (Ioo a b)))
    (A : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hZA : HasEnergyTimeDerivative T (Ioo a b) Z A)
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b)) (hinit : h a = 0)
    (hTrace : h =ᵐ[volume.restrict (Ioo a b)] fun t => T.inclusion (Z t))
    (B₀ D₀ D₁ : ℝ → ℝ)
    (hD₀int : Integrable D₀ (volume.restrict (Ioo a b)))
    (hD₁int : Integrable D₁ (volume.restrict (Ioo a b)))
    (hDA : ∀ᵐ t ∂volume.restrict (Ioo a b), A t (Z t) + B₀ t = D₀ t - D₁ t) :
    ∀ e ∈ Icc a b, (1 / 2 : ℝ) * ‖h e‖ ^ 2 + (∫ t in a..e, B₀ t) =
      ∫ t in a..e, D₀ t - D₁ t := by
  let I := Ioo a b
  have hB₀int : Integrable B₀ (volume.restrict I) := by
    have hp : (fun t => D₀ t - D₁ t - A t (Z t)) =ᵐ[volume.restrict I] B₀ := by
      filter_upwards [hDA] with t ht
      linarith only [ht]
    exact ((hD₀int.sub hD₁int).sub (dualPair_integrable A Z)).congr hp
  intro e he
  let E := Ioo a e
  have hEI : (volume : Measure ℝ).restrict E ≤ volume.restrict I :=
    Measure.restrict_mono (Ioo_subset_Ioo_right he.2) le_rfl
  have hDE : (∫ t in E, A t (Z t) + B₀ t) = ∫ t in E, D₀ t - D₁ t :=
    integral_congr_ae (hDA.filter_mono (ae_mono hEI))
  rw [integral_add ((dualPair_integrable A Z).mono_measure hEI) (hB₀int.mono_measure hEI)] at hDE
  let Path : energyTimeSubmodule T a b := ⟨(Z, A), hZA⟩
  let H₁ := energyTraceRep T a b hab Path
  have hEq : EqOn H₁ h (Icc a b) :=
    energyTrace_unique T a b hab Z H₁ h (energyTraceRep_spec T a b hab Path).1 hc
      (energyTraceRep_spec T a b hab Path).2 hTrace
  have hBalance := energy_identity T a b hab Z A hZA a e ⟨le_rfl, hab.le⟩ he he.1
  change (∫ t in a..e, A t (Z t)) =
    (1 / 2 : ℝ) * ‖H₁ e‖ ^ 2 - (1 / 2 : ℝ) * ‖H₁ a‖ ^ 2 at hBalance
  have hAtZero : H₁ a = 0 := (hEq ⟨le_rfl, hab.le⟩).trans hinit
  rw [hEq he, hAtZero] at hBalance
  simp only [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hBalance
  have hInt (F : ℝ → ℝ) : (∫ t in a..e, F t) = ∫ t in E, F t := by
    rw [intervalIntegral.integral_of_le he.1, integral_Ioc_eq_integral_Ioo]
  change (1 / 2 : ℝ) * ‖h e‖ ^ 2 + (∫ t in a..e, B₀ t) = ∫ t in a..e, D₀ t - D₁ t
  rw [← hBalance, hInt (fun t => A t (Z t)), hInt B₀, hInt (fun t => D₀ t - D₁ t)]
  exact hDE

/-- For barriers with matching exterior indicators, the difference has zero initial trace. Its
frozen-form energy balance has a source given by the difference of the form actions on the
variable-kernel solution. -/
theorem hopf_indicator_freezing_endpoint_balance
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hDb : Bornology.IsBounded D) (hBb : Bornology.IsBounded B)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K K₀ : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (hK₀ : IsEllipticKernel s lower upper K₀)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (u v : SpaceTime d → ℝ) (hu : IsWeakSolution s K (Ioo a b) D u 0)
    (hv : IsWeakSolution s K₀ (Ioo a b) D v 0)
    (huE : (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞)
    (hvE : (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => v (t, x))) < ∞)
    (huExt : ∀ t x, x ∉ D → u (t, x) = B.indicator (fun _ => (1 : ℝ)) x)
    (hvExt : ∀ t x, x ∉ D → v (t, x) = B.indicator (fun _ => (1 : ℝ)) x)
    (H J : ℝ → Lp ℝ 2 (volume.restrict D))
    (hH : ContinuousOn H (Icc a b)) (hH₀ : H a = 0)
    (hJ : ContinuousOn J (Icc a b)) (hJ₀ : J a = 0)
    (hHu : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x))
    (hJv : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (J t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => v (t, x)) :
    let I := Ioo a b
    let w := fun z => u z - v z
    let h := fun t => H t - J t
    ∃ W : ParabolicEnergy d s D I,
      ParabolicEnergy.Represents W w ∧
      (∀ᵐ t ∂volume.restrict I, HsZero.toL2Domain s D (W.val.1 t) = h t) ∧
      (∀ᵐ t ∂volume.restrict I,
        Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x))) volume ∧
        Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x))) volume) ∧
      ∀ e ∈ Icc a b, (1 / 2 : ℝ) * ‖h e‖ ^ 2 +
        (∫ t in a..e, energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))) =
        ∫ t in a..e, energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x)) -
          energyForm K t (fun x => u (t, x)) (fun x => w (t, x)) := by
  intro I w h
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs hs₁ D hD
  have pData : ∃ P : Lp (HsZero d s D) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, (Hs.toL2 s (P t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        fun x => u (t, x) - B.indicator (fun _ => (1 : ℝ)) x :=
    indicator_interior_energy_path hd hs hs₁ D B hD hB hDb hBb hδ hsep K hK hlower hupper u hu huExt
  have qData : ∃ Q : Lp (HsZero d s D) 2 (volume.restrict I),
      ∀ᵐ t ∂volume.restrict I, (Hs.toL2 s (Q t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        fun x => v (t, x) - B.indicator (fun _ => (1 : ℝ)) x :=
    indicator_interior_energy_path hd hs hs₁ D B hD hB hDb hBb hδ hsep
      K₀ hK₀ hlower hupper v hv hvExt
  let P : Lp (HsZero d s D) 2 (volume.restrict I) := Classical.choose pData
  let Q : Lp (HsZero d s D) 2 (volume.restrict I) := Classical.choose qData
  have hP : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (P t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        fun x => u (t, x) - B.indicator (fun _ => (1 : ℝ)) x :=
    Classical.choose_spec pData
  have hQ : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (Q t : Hs d s) : Space d → ℝ) =ᵐ[volume]
        fun x => v (t, x) - B.indicator (fun _ => (1 : ℝ)) x :=
    Classical.choose_spec qData
  have huD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl)
  have hvD : AEStronglyMeasurable v (volume.restrict (I ×ˢ D)) :=
    hv.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ _)) le_rfl)
  have hu₂ : MemLp u 2 (volume.restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      D hDb.measure_lt_top u huD hu.2.2.2.2.2.2.1
  have hv₂ : MemLp v 2 (volume.restrict (I ×ˢ D)) :=
    memLp_two_of_finite_mixedLpNorm 2 2 le_rfl le_rfl I measure_Ioo_lt_top
      D hDb.measure_lt_top v hvD hv.2.2.2.2.2.2.1
  let GData := interactionLift_timeFunctional hd hK hlower hupper
    I D u hu.2.2.2.1 hu₂ huE
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose GData
  have hG := (Classical.choose_spec (Classical.choose_spec GData)).2.2.1
  let FData := interactionLift_timeFunctional hd hK₀ hlower hupper
    I D v hv.2.2.2.1 hv₂ hvE
  let F : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose FData
  have hF := (Classical.choose_spec (Classical.choose_spec FData)).2.2.1
  have hNotB (x : Space d) (hx : x ∈ D) : x ∉ B := by
    intro h
    have hh := hsep x hx x h
    rw [sub_self, norm_zero] at hh
    exact hδ.not_ge hh
  have hPI := indicator_interior_sections hD.measurableSet hNotB u P hP
  have hQI := indicator_interior_sections hD.measurableSet hNotB v Q hQ
  have hPG : HasEnergyTimeDerivative T I P (-G) :=
    homogeneous_energyTimeDerivative_of_form_action hd hs hs₁ u hu P G
      hPI (hG.mono fun _ ht => ht.1)
  have hQF : HasEnergyTimeDerivative T I Q (-F) :=
    homogeneous_energyTimeDerivative_of_form_action hd hs hs₁ v hv Q F
      hQI (hF.mono fun _ ht => ht.1)
  let Z := P - Q
  let A := F - G
  have hZA : HasEnergyTimeDerivative T I Z A := derivative_sub_neg T I P Q G F hPG hQF
  have hLpSub := linear_lp_sub_sections (parabolicEnergyInclusion d s D) P Q
  have hZ : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (Z t : Hs d s) : Space d → ℝ) =ᵐ[volume] fun x => w (t, x) := by
    filter_upwards [hP, hQ, hLpSub] with t hp hq ht
    exact ht.trans (sub_sections_with_common_datum
      (Hs.toL2 s (P t : Hs d s)) (Hs.toL2 s (Q t : Hs d s))
      (fun x => u (t, x)) (fun x => v (t, x)) (B.indicator (fun _ => 1)) hp hq)
  have hTrace : h =ᵐ[volume.restrict I] fun t => T.inclusion (Z t) := by
    filter_upwards [hPI, hQI, hHu, hJv, Lp.coeFn_sub P Q] with t hp hq ht hs hZt
    have hPtrace : H t = T.inclusion (P t) := Lp.ext (ht.trans hp.symm)
    have hQtrace : J t = T.inclusion (Q t) := Lp.ext (hs.trans hq.symm)
    change H t - J t = T.inclusion (Z t)
    exact (congrArg₂ (· - ·) hPtrace hQtrace).trans
      ((map_sub T.inclusion _ _).symm.trans (congrArg T.inclusion hZt.symm))
  have hc : ContinuousOn h (Icc a b) := hH.sub hJ
  have hinit : h a = 0 := by simp only [h, hH₀, hJ₀, sub_zero]
  have hTraceDomain : h =ᵐ[volume.restrict I] fun t => HsZero.toL2Domain s D (Z t) := hTrace
  let WData := ParabolicEnergy.exists_represented_of_continuous_trace
    hab hD.measurableSet Z h hc hTraceDomain
  let W : ParabolicEnergy d s D I := Classical.choose WData
  have hW : W.val.1 = Z := (Classical.choose_spec (Classical.choose_spec WData)).1
  have hwMeas := hu.2.2.2.1.sub hv.2.2.2.1
  have hwRep := ParabolicEnergy.represents_of_fst_eq W Z hW w hwMeas hZ
  have hWtrace : ∀ᵐ t ∂volume.restrict I, HsZero.toL2Domain s D (W.val.1 t) = h t := by
    filter_upwards [hTraceDomain] with t ht
    exact (congrArg (fun P : Lp (HsZero d s D) 2 (volume.restrict I) =>
      HsZero.toL2Domain s D (P t)) hW).trans ht.symm
  let LData := interactionLift_timeFunctional hd hK₀ hlower hupper
    I D u hu.2.2.2.1 hu₂ huE
  let L : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := Classical.choose LData
  have hL := (Classical.choose_spec (Classical.choose_spec LData)).2.2.1
  let B₀ := fun t => energyForm K₀ t (fun x => w (t, x)) (fun x => w (t, x))
  let D₀ := fun t => energyForm K₀ t (fun x => u (t, x)) (fun x => w (t, x))
  let D₁ := fun t => energyForm K t (fun x => u (t, x)) (fun x => w (t, x))
  have hPair : ∀ᵐ t ∂volume.restrict I,
      Integrable (energyIntegrand K₀ t (fun x => u (t, x)) (fun x => w (t, x))) volume ∧
      Integrable (energyIntegrand K t (fun x => u (t, x)) (fun x => w (t, x))) volume := by
    filter_upwards [hL, hG, hZ] with t hlt hgt hz
    exact ⟨interaction_integrable_congr_right K₀ t _ _ _ hz (hlt.2.1 (Z t)),
      interaction_integrable_congr_right K t _ _ _ hz (hgt.2.1 (Z t))⟩
  refine ⟨W, hwRep, hWtrace, hPair, ?_⟩
  have hD₀ : (fun t => L t (Z t)) =ᵐ[volume.restrict I] D₀ := by
    filter_upwards [hL, hZ] with t ht hz
    exact (ht.1 (Z t)).trans (energyForm_congr_ae K₀ t EventuallyEq.rfl hz)
  have hD₁ : (fun t => G t (Z t)) =ᵐ[volume.restrict I] D₁ := by
    filter_upwards [hG, hZ] with t ht hz
    exact (ht.1 (Z t)).trans (energyForm_congr_ae K t EventuallyEq.rfl hz)
  have hD₀int := (dualPair_integrable L Z).congr hD₀
  have hD₁int := (dualPair_integrable G Z).congr hD₁
  have hDA : ∀ᵐ t ∂volume.restrict I, A t (Z t) + B₀ t = D₀ t - D₁ t := by
    filter_upwards [hD₀, hD₁, hF, hL, hZ, Lp.coeFn_sub F G] with t h0 h1 hf hl hz hAlg
    let ζ : Space d → ℝ := Hs.toL2 s (Z t : Hs d s)
    have hLinear : energyForm K₀ t (fun x => w (t, x)) ζ =
        energyForm K₀ t (fun x => u (t, x)) ζ - energyForm K₀ t (fun x => v (t, x)) ζ :=
      interaction_form_sub_left K₀ t _ _ ζ (hl.2.1 (Z t)) (hf.2.1 (Z t))
    have hB₀ : energyForm K₀ t (fun x => w (t, x)) ζ = B₀ t :=
      energyForm_congr_ae K₀ t EventuallyEq.rfl hz
    have hFrozenU : energyForm K₀ t (fun x => u (t, x)) ζ = D₀ t :=
      energyForm_congr_ae K₀ t EventuallyEq.rfl hz
    have hFrozenV : F t (Z t) = energyForm K₀ t (fun x => v (t, x)) ζ := (hf.1 (Z t))
    have hAt : A t (Z t) = F t (Z t) - G t (Z t) :=
      congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L (Z t)) hAlg
    have hForm : B₀ t = D₀ t - F t (Z t) :=
      hB₀.symm.trans (hLinear.trans (congrArg₂ (· - ·) hFrozenU hFrozenV.symm))
    exact endpoint_action_arithmetic hAt h1 hForm
  exact zero_initial_endpoint_balance_of_action T hab Z A hZA h hc hinit hTrace
    B₀ D₀ D₁ hD₀int hD₁int hDA

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
