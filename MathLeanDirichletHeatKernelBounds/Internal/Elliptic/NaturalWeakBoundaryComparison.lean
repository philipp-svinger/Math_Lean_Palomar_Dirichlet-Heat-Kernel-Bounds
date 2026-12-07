/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryDirichletWeightedBound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalStationaryWeightedInteriorLowerBound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalEllipticMaximumPrinciple
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothCompactWeakForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothBumpNegativeForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.BufferedLocalEnergyCutoffForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Homogeneous weak boundary comparison for profiles normalized by the actual
internal weighted tail. No viscosity or inhomogeneous source assertion is made. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal

private theorem weakComparison_inclusion_coe
    {d : ℕ} {s : ℝ} {D E : Set (Space d)} (hDE : D ⊆ E) (p : HsZero d s D) :
    (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

private theorem weakComparison_form_restrict
    {d : ℕ} {s : ℝ} (K : Kernel d) (u : Space d → ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E)
    (h : ∀ p : HsZero d s E, energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ p : HsZero d s D, energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  have he := h (HsZero.mono s hDE p)
  rw [weakComparison_inclusion_coe hDE p] at he
  exact he

private theorem weakComparison_zero_outside
    {d : ℕ} (f : Space d → ℝ) (A : Set (Space d)) (h : tsupport f ⊆ A) :
    ∀ x, x ∉ A → f x = 0 := by
  intro x hx
  by_contra hf
  have hm : x ∈ tsupport f := subset_closure (Function.mem_support.mpr hf)
  exact hx (h hm)

private theorem weakComparison_hs_natural
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s)
    (f : Space d → ℝ) (hf : Continuous f) (hHs : MemHs s f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) :
    (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R)
      (ball (0 : Space d) R) f) ∧ weightedTailNorm s f < ⊤ := by
  refine ⟨?_, ?_⟩
  · intro R _hR
    exact ⟨hf.measurable.aemeasurable.restrict,
      hHs.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s f (subset_univ _) (subset_univ _)).trans_lt hHs.2⟩
  · apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 B hs0 le_rfl
      (by linarith only [hs0]) hB hf.measurable.aemeasurable
    exact Eventually.of_forall fun x => by simpa only [Real.rpow_zero, mul_one] using hb x

private theorem weakComparison_one_natural
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) :
    (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R)
      (ball (0 : Space d) R) (fun _ => (1 : ℝ))) ∧
      weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ⊤ := by
  refine ⟨?_, ?_⟩
  · intro R _hR
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball 0 R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    refine ⟨aemeasurable_const, memLp_const 1, ?_⟩
    simp [fractionalEnergy]
  · apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 1 hs0 le_rfl
      (by linarith only [hs0]) zero_le_one aemeasurable_const
    exact Eventually.of_forall fun _ => by simp only [abs_one, Real.rpow_zero, one_mul, le_rfl]

private theorem weakComparison_forcing_bound
    {d : ℕ} {s : ℝ} (D S : Set (Space d))
    (hDm : MeasurableSet D) (hSm : MeasurableSet S) (hDb : Bornology.IsBounded D)
    (hDS : D ⊆ S) (p : HsZero d s D)
    (hp : (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ))
    (F : Space d → ℝ)
    (hInt : Integrable (fun x => F x * (Hs.toL2 s (p : Hs d s)) x) (volume.restrict S))
    (B : ℝ) (hbound : ∀ x ∈ D, F x ≤ B) :
    (∫ x in S, F x * (Hs.toL2 s (p : Hs d s)) x) ≤
      B * (∫ x in D, (Hs.toL2 s (p : Hs d s)) x) := by
  let w : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have h2 : MemLp w 2 (volume.restrict D) :=
    (Hs.memHs_rep s (p : Hs d s)).1.mono_measure Measure.restrict_le_self
  have h1 : Integrable w (volume.restrict D) :=
    memLp_one_iff_integrable.mp (h2.mono_exponent (by norm_num))
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ Dᶜ → w x = 0 := by
    simpa only [w, Pi.zero_apply] using
      ae_imp_of_ae_restrict (HsZero.exterior_ae_zero s D p)
  have hzero : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ S \ D → F x * w x = 0 := by
    filter_upwards [hz] with x hx hmem
    rw [hx hmem.2, mul_zero]
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hSm.nullMeasurableSet hDS hzero]
  have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, F x * w x ≤ B * w x := by
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hDm] with x hx hmem
    exact mul_le_mul_of_nonneg_right (hbound x hmem) hx
  have hi := integral_mono_ae (hInt.mono_measure (Measure.restrict_mono_set volume hDS))
    (h1.const_mul B) hpoint
  rw [integral_const_mul] at hi
  exact hi

private theorem weakComparison_scalar_forms
    (Cu C2 C3 eK eJ eW eG eXi eOne eV eEta eU2 : ℝ)
    (hK : eK = 1 * eXi + (-1) * eOne)
    (hJ : eJ = 1 * eV + Cu * eK)
    (hW : eW = 1 * eJ + C2 * eEta)
    (hG : eG = 1 * eW + (-C3) * eU2)
    (hOne : eOne = 0) (hU2 : eU2 = 0) :
    eG = eV + Cu * eXi + C2 * eEta := by
  rw [hG, hW, hJ, hK, hOne, hU2]
  ring

private theorem weakComparison_inner_order
    (w u Cu C2 Cl C3 : ℝ) (hbase : w ≤ Cu + C2)
    (hlower : 1 ≤ Cl * u) (hA : 0 ≤ Cu + C2)
    (hC3 : C3 = Cl * (Cu + C2)) : w ≤ C3 * u := by
  calc
    w ≤ Cu + C2 := hbase
    _ = (Cu + C2) * 1 := (mul_one _).symm
    _ ≤ (Cu + C2) * (Cl * u) := mul_le_mul_of_nonneg_left hlower hA
    _ = C3 * u := by rw [hC3]; ring

private theorem weakComparison_interior_bump {d : ℕ} (center : Space d) {rho : ℝ}
    (hrho : 0 < rho) :
    ∃ η : Space d → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η ∧ HasCompactSupport η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
      (∀ x ∈ ball center (rho / 2), 1 ≤ η x) ∧
      (∀ x, x ∉ closedBall center rho → η x = 0) := by
  have hrhalf := half_pos hrho
  let ηb : ContDiffBump center := ⟨rho / 2, 3 * rho / 4, hrhalf, by linarith only [hrho]⟩
  let η : Space d → ℝ := ηb
  have hηsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) η := ηb.contDiff
  have hηcompact : HasCompactSupport η := ηb.hasCompactSupport
  have hηrange (x : Space d) : 0 ≤ η x ∧ η x ≤ 1 := ⟨ηb.nonneg, ηb.le_one⟩
  have hηone : ∀ x ∈ ball center (rho / 2), 1 ≤ η x := by
    intro x hx
    exact (ηb.one_of_mem_closedBall (ball_subset_closedBall hx)).ge
  have hηsupp : tsupport η ⊆ ball center rho := by
    change tsupport (ηb : Space d → ℝ) ⊆ _
    rw [ηb.tsupport_eq]
    exact closedBall_subset_ball (by dsimp only [ηb]; linarith only [hrho])
  have hηzero : ∀ x, x ∉ closedBall center rho → η x = 0 :=
    weakComparison_zero_outside η (closedBall center rho) (hηsupp.trans ball_subset_closedBall)
  exact ⟨η, hηsmooth, hηcompact, hηrange, hηone, hηzero⟩

private theorem weakComparison_subsolution_form
    {d : ℕ} (hd : 0 < d) {s lower upper Cu C2 C3 Cf Cx ce : ℝ}
    (hs0 : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞) (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    {D : Set (Space d)} (hDopen : IsOpen D) (hDb : Bornology.IsBounded D)
    (hDsmall : D ⊆ ball (0 : Space d) (2 / 3))
    (u1 u2 ξ η v k j w g F Fx Fe : Space d → ℝ)
    (hCu : 0 ≤ Cu) (hC2 : 0 ≤ C2) (hC2ce : C2 * ce = Cf + Cu * Cx + 1)
    (hu1D : ∀ p : HsZero d s D, energyForm (fun _ : ℝ => K0) 0 u1 (Hs.toL2 s (p : Hs d s)) = 0)
    (hu2D : ∀ p : HsZero d s D, energyForm (fun _ : ℝ => K0) 0 u2 (Hs.toL2 s (p : Hs d s)) = 0)
    (hFarForm : ∀ q : HsZero d s (ball (0 : Space d) (2 / 3)),
      energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (q : Hs d s)) =
        energyForm (fun _ : ℝ => K0) 0 u1 (Hs.toL2 s (q : Hs d s)) +
        ∫ x in ball (0 : Space d) (2 / 3), F x * (Hs.toL2 s (q : Hs d s)) x)
    (hFLp : MemLp F 2 (volume.restrict (ball (0 : Space d) (2 / 3))))
    (hFbound : ∀ x ∈ ball (0 : Space d) (2 / 3), |F x| ≤ Cf)
    (hXiData : ∀ p : HsZero d s D, Integrable (fun x => Fx x * (Hs.toL2 s (p : Hs d s)) x) volume ∧
      energyForm (fun _ : ℝ => K0) 0 ξ (Hs.toL2 s (p : Hs d s)) =
        ∫ x, Fx x * (Hs.toL2 s (p : Hs d s)) x)
    (hEtaData : ∀ p : HsZero d s D, Integrable (fun x => Fe x * (Hs.toL2 s (p : Hs d s)) x) volume ∧
      energyForm (fun _ : ℝ => K0) 0 η (Hs.toL2 s (p : Hs d s)) =
        ∫ x, Fe x * (Hs.toL2 s (p : Hs d s)) x)
    (hFxbound : ∀ x, Fx x ≤ Cx) (hFebound : ∀ x ∈ D, Fe x ≤ -ce)
    (hξc : Continuous ξ) (hηc : Continuous η) (hvcont : Continuous v) (hc2 : Continuous u2)
    (hkcont : Continuous k) (hjcont : Continuous j) (hwcont : Continuous w)
    (hξnat : (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) ξ) ∧
      weightedTailNorm s ξ < ∞)
    (hηnat : (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) η) ∧
      weightedTailNorm s η < ∞)
    (hvnat : (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      weightedTailNorm s v < ∞)
    (hl2 : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u2)
    (ht2 : weightedTailNorm s u2 < ∞)
    (hklocal : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) k)
    (hktail : weightedTailNorm s k < ∞)
    (hjlocal : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) j)
    (hjtail : weightedTailNorm s j < ∞)
    (hwlocal : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) w)
    (hwtail : weightedTailNorm s w < ∞)
    (hkDef : k = fun x => 1 * ξ x + (-1) * 1)
    (hjDef : j = fun x => 1 * v x + Cu * k x)
    (hwDef : w = fun x => 1 * j x + C2 * η x)
    (hgDef : g = fun x => 1 * w x + (-C3) * u2 x) :
    ∀ p : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
      energyForm (fun _ : ℝ => K0) 0 g (Hs.toL2 s (p : Hs d s)) ≤ 0 := by
  let one : Space d → ℝ := fun _ => 1
  have honenat := weakComparison_one_natural hd hs0
  intro p hp
  let P : ℝ := ∫ x in D, (Hs.toL2 s (p : Hs d s)) x
  have hP : 0 ≤ P := integral_nonneg_of_ae (ae_restrict_of_ae hp)
  let q := HsZero.mono s hDsmall p
  have hq : (q : Hs d s) = (p : Hs d s) := weakComparison_inclusion_coe hDsmall p
  have hFarEq := hFarForm q
  rw [hq, hu1D p, zero_add] at hFarEq
  have hp2 : MemLp (Hs.toL2 s (p : Hs d s) : Space d → ℝ) 2
      (volume.restrict (ball (0 : Space d) (2 / 3))) :=
    (Hs.memHs_rep s (p : Hs d s)).1.mono_measure Measure.restrict_le_self
  have hFInt : Integrable (fun x => F x * (Hs.toL2 s (p : Hs d s)) x)
      (volume.restrict (ball (0 : Space d) (2 / 3))) := hFLp.integrable_mul hp2
  have hV : energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) ≤ Cf * P := by
    rw [hFarEq]
    apply weakComparison_forcing_bound D (ball (0 : Space d) (2 / 3))
      hDopen.measurableSet measurableSet_ball hDb hDsmall p hp F hFInt Cf
    intro x hx
    have hh := hFbound x (hDsmall hx)
    exact (le_abs_self (F x)).trans hh
  have hXiEq := (hXiData p).2
  have hEtaEq := (hEtaData p).2
  have hXi : energyForm (fun _ : ℝ => K0) 0 ξ (Hs.toL2 s (p : Hs d s)) ≤ Cx * P := by
    rw [hXiEq]
    have hh := weakComparison_forcing_bound D univ hDopen.measurableSet MeasurableSet.univ
      hDb (subset_univ D) p hp Fx
      (by simpa only [Measure.restrict_univ] using (hXiData p).1)
      Cx (fun x _ => hFxbound x)
    simpa only [Measure.restrict_univ] using hh
  have hEta : energyForm (fun _ : ℝ => K0) 0 η (Hs.toL2 s (p : Hs d s)) ≤ (-ce) * P := by
    rw [hEtaEq]
    have hh := weakComparison_forcing_bound D univ hDopen.measurableSet MeasurableSet.univ
      hDb (subset_univ D) p hp Fe
      (by simpa only [Measure.restrict_univ] using (hEtaData p).1)
      (-ce) hFebound
    simpa only [Measure.restrict_univ] using hh
  let E : (Space d → ℝ) → ℝ := fun f =>
    energyForm (fun _ : ℝ => K0) 0 f (Hs.toL2 s (p : Hs d s))
  have hkform : E k = 1 * E ξ + (-1) * E one := by
    rw [hkDef]
    exact natural_energyForm_linear_combination hd hs0 hK hlower hupper 0 ξ one
      hξc continuous_const hξnat.1 honenat.1 hξnat.2 honenat.2 D hDb
      hDopen.measurableSet p 1 (-1)
  have hjform : E j = 1 * E v + Cu * E k := by
    rw [hjDef]
    exact natural_energyForm_linear_combination hd hs0 hK hlower hupper 0 v k
      hvcont hkcont hvnat.1 hklocal hvnat.2 hktail D hDb hDopen.measurableSet p 1 Cu
  have hwform : E w = 1 * E j + C2 * E η := by
    rw [hwDef]
    exact natural_energyForm_linear_combination hd hs0 hK hlower hupper 0 j η
      hjcont hηc hjlocal hηnat.1 hjtail hηnat.2 D hDb hDopen.measurableSet p 1 C2
  have hgform : E g = 1 * E w + (-C3) * E u2 := by
    rw [hgDef]
    exact natural_energyForm_linear_combination hd hs0 hK hlower hupper 0 w u2
      hwcont hc2 hwlocal hl2 hwtail ht2 D hDb hDopen.measurableSet p 1 (-C3)
  have hone : energyForm (fun _ : ℝ => K0) 0 one (Hs.toL2 s (p : Hs d s)) = 0 := by
    simp only [energyForm, one, sub_self, zero_mul, integral_zero, mul_zero]
  have hEq : energyForm (fun _ : ℝ => K0) 0 g (Hs.toL2 s (p : Hs d s)) =
      energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs d s)) +
        Cu * energyForm (fun _ : ℝ => K0) 0 ξ (Hs.toL2 s (p : Hs d s)) +
        C2 * energyForm (fun _ : ℝ => K0) 0 η (Hs.toL2 s (p : Hs d s)) := by
    exact weakComparison_scalar_forms Cu C2 C3 (E k) (E j) (E w) (E g)
      (E ξ) (E one) (E v) (E η) (E u2) hkform hjform hwform hgform hone (hu2D p)
  rw [hEq]
  calc
    _ ≤ Cf * P + Cu * (Cx * P) + C2 * ((-ce) * P) :=
      add_le_add (add_le_add hV (mul_le_mul_of_nonneg_left hXi hCu))
        (mul_le_mul_of_nonneg_left hEta hC2)
    _ = (Cf + Cu * Cx - C2 * ce) * P := by ring
    _ = (-1 : ℝ) * P := by rw [hC2ce]; ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by norm_num) hP

private theorem weakComparison_exterior_order
    {d : ℕ} {Ω : Set (Space d)} {rho Cu C2 Cl C3 : ℝ} (center : Space d)
    (u1 u2 χ ξ η v w : Space d → ℝ)
    (hn2 : ∀ x, 0 ≤ u2 x) (hCu : 0 ≤ Cu) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (hC3eq : C3 = Cl * (Cu + C2))
    (hξrange : ∀ x, 0 ≤ ξ x ∧ ξ x ≤ 1) (hηrange : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hξzero : ∀ x, x ∉ ball (0 : Space d) (2 / 3) → ξ x = 0)
    (hηzero : ∀ x, x ∉ closedBall center rho → η x = 0)
    (hV : v = fun x => χ x * u1 x) (hvbound : ∀ x, v x ≤ Cu)
    (hwformula : ∀ x, w x = v x + Cu * (ξ x - 1) + C2 * η x)
    (hlowerClosed : ∀ x ∈ closedBall center rho, 1 ≤ Cl * u2 x)
    (hz1 : u1 =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω)] 0) :
    let D := (Ω ∩ ball (0 : Space d) (2 / 3)) \ closedBall center rho
    IsOpen D → ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, 1 * w x + (-C3) * u2 x ≤ 0 := by
  intro D hDopen
  have hz := ae_imp_of_ae_restrict hz1
  filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem hDopen.measurableSet.compl] with x hzx hx
  have hwle : w x ≤ C3 * u2 x := by
    by_cases hin : x ∈ closedBall center rho
    · have hl := hlowerClosed x hin
      have hbase : w x ≤ Cu + C2 := by
        rw [hwformula]
        have hxi := mul_nonpos_of_nonneg_of_nonpos hCu (sub_nonpos.mpr (hξrange x).2)
        have heta := mul_le_of_le_one_right hC2 (hηrange x).2
        linarith only [hvbound x, hxi, heta]
      exact weakComparison_inner_order (w x) (u2 x) Cu C2 Cl C3 hbase hl
        (add_nonneg hCu hC2) hC3eq
    · have heta := hηzero x hin
      by_cases hball : x ∈ ball (0 : Space d) (2 / 3)
      · have hnotOmega : x ∉ Ω := by
          intro ho
          exact hx ⟨⟨ho, hball⟩, hin⟩
        have hxin : x ∈ ball (0 : Space d) 1 \ Ω :=
          ⟨(ball_subset_ball (by norm_num : (2 / 3 : ℝ) ≤ 1)) hball, hnotOmega⟩
        have hu0 : u1 x = 0 := hzx hxin
        have hv0 : v x = 0 := by simp only [hV, hu0, mul_zero]
        rw [hwformula, hv0, heta]
        have hh := mul_nonpos_of_nonneg_of_nonpos hCu (sub_nonpos.mpr (hξrange x).2)
        have hr := mul_nonneg hC3 (hn2 x)
        linarith only [hh, hr]
      · have hxi := hξzero x hball
        rw [hwformula, hxi, heta]
        have hr := mul_nonneg hC3 (hn2 x)
        linarith only [hvbound x, hr]
  linarith only [hwle]

private theorem weakComparison_forcing_decay_bound {d : ℕ} {s Cx : ℝ}
    (hs0 : 0 < s) (hCx : 0 ≤ Cx) (Fx : Space d → ℝ)
    (hDecay : ∀ x, |Fx x| ≤ Cx / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) :
    ∀ x, Fx x ≤ Cx := by
  intro x
  have hb := hDecay x
  have hexp : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hden : 1 ≤ (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
    Real.one_le_rpow (by linarith only [norm_nonneg x]) hexp
  exact (le_abs_self (Fx x)).trans (hb.trans (div_le_self hCx hden))

/-- An internal homogeneous weak boundary comparison, normalized by the
literal weightedTailNorm. No equivalence with a viscosity or inhomogeneous
boundary Harnack statement is asserted. -/
theorem natural_stationary_weighted_normalized_boundary_comparison_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (rho : ℝ) (hrho : 0 < rho) (hrhoLe : rho ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (center : Space d), ‖center‖ ≤ 1 / 2 →
      ball center (2 * rho) ⊆ Ω ∩ ball (0 : Space d) (1 / 2) →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ => K0) →
      (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
      ∀ (u1 u2 : Space d → ℝ), Continuous u1 → Continuous u2 →
      (∀ x, 0 ≤ u1 x) → (∀ x, 0 ≤ u2 x) →
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u1) →
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u2) →
      weightedTailNorm s u1 < ⊤ → weightedTailNorm s u2 < ⊤ →
      (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
        energyForm (fun _ => K0) 0 u1 (Hs.toL2 s (p : Hs d s)) = 0) →
      (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
        energyForm (fun _ => K0) 0 u2 (Hs.toL2 s (p : Hs d s)) = 0) →
      u1 =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω)] 0 →
      u2 =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω)] 0 →
      (weightedTailNorm s u1).toReal = 1 → (weightedTailNorm s u2).toReal = 1 →
      ∀ x ∈ ball (0 : Space d) (1 / 2), u1 x ≤ C * u2 x := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let χb : ContDiffBump (0 : Space d) := ⟨17 / 24, 35 / 48, by norm_num, by norm_num⟩
  let ξb : ContDiffBump (0 : Space d) := ⟨1 / 2, 5 / 8, by norm_num, by norm_num⟩
  let χ : Space d → ℝ := χb
  let ξ : Space d → ℝ := ξb
  have hχsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := χb.contDiff
  have hξsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) ξ := ξb.contDiff
  have hχcompact : HasCompactSupport χ := χb.hasCompactSupport
  have hξcompact : HasCompactSupport ξ := ξb.hasCompactSupport
  have hχrange (x : Space d) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨χb.nonneg, χb.le_one⟩
  have hξrange (x : Space d) : 0 ≤ ξ x ∧ ξ x ≤ 1 := ⟨ξb.nonneg, ξb.le_one⟩
  have hχone : ∀ x ∈ ball (0 : Space d) (17 / 24), χ x = 1 := by
    intro x hx; exact χb.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hξone : ∀ x ∈ ball (0 : Space d) (1 / 2), ξ x = 1 := by
    intro x hx; exact ξb.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hχsupp : tsupport χ ⊆ ball (0 : Space d) (3 / 4) := by
    change tsupport (χb : Space d → ℝ) ⊆ _
    rw [χb.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [χb])
  have hξsupp : tsupport ξ ⊆ ball (0 : Space d) (2 / 3) := by
    change tsupport (ξb : Space d → ℝ) ⊆ _
    rw [ξb.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [ξb])
  obtain ⟨Cu, hCu, hUpper⟩ :=
    elliptic_natural_stationary_dirichlet_weighted_pointwise_bound_exists hd hs0 hs1 hlower hupper
  obtain ⟨Cl, hCl, hLower⟩ :=
    elliptic_natural_stationary_weighted_interior_lower_bound_exists hd hs0 hs1 hlower hupper
      rho hrho hrhoLe
  obtain ⟨Cf, hCf, hFar⟩ := buffered_local_energy_cutoff_forcing_exists hd hs0 hs1 hlower hupper
    (2 / 3) (17 / 24) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have huppos : 0 < upper := hlower.trans_le hupper
  obtain ⟨Cx, hCx, hXiForce⟩ := smooth_compact_weak_forcing_exists hd hs0 hs1 huppos
    ξ hξsmooth hξcompact
  have hrhalf : 0 < rho / 2 := div_pos hrho (by norm_num)
  obtain ⟨ce, hce, hNegative⟩ := smooth_nonnegative_bump_forcing_negative_exists
    hd hs0 hs1 hlower hupper (rho / 2) hrhalf (by linarith only [hrhoLe])
  let C2 : ℝ := (Cf + Cu * Cx + 1) / ce
  have hC2 : 0 < C2 := div_pos
    (by have hh := mul_nonneg hCu.le hCx; linarith only [hCf, hh]) hce
  have hC2ce : C2 * ce = Cf + Cu * Cx + 1 := div_mul_cancel₀ _ hce.ne'
  let C3 : ℝ := Cl * (Cu + C2)
  have hC3eq : C3 = Cl * (Cu + C2) := rfl
  have hC3 : 0 < C3 := mul_pos hCl (add_pos hCu hC2)
  refine ⟨C3, hC3, ?_⟩
  intro Ω hΩ center hcenter hInterior K0 hK htrans u1 u2 hc1 hc2 hn1 hn2
    hl1 hl2 ht1 ht2 he1 he2 hz1 hz2 hN1 hN2
  clear_value C2 C3
  have hupper1 : ∀ x ∈ ball (0 : Space d) (3 / 4), u1 x ≤ Cu := by
    intro x hx
    simpa only [hN1, mul_one] using hUpper Ω hΩ K0 hK u1 hc1 hn1 hl1 ht1 he1 hz1 x hx
  have hInnerUnit : ball center (2 * rho) ⊆ Ω ∩ ball (0 : Space d) 1 := by
    intro x hx
    exact ⟨(hInterior hx).1, (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) (hInterior hx).2⟩
  have hinnerEq := weakComparison_form_restrict (fun _ : ℝ => K0) u2 hInnerUnit he2
  have hlower2 : ∀ x ∈ ball center rho, 1 ≤ Cl * u2 x := by
    intro x hx
    simpa only [hN2] using hLower center hcenter K0 hK u2 hc2 hl2 ht2 hinnerEq
      (Eventually.of_forall hn2) x hx
  have hlowerClosed : ∀ x ∈ closedBall center rho, 1 ≤ Cl * u2 x := by
    have hclosed : IsClosed {x : Space d | 1 ≤ Cl * u2 x} :=
      isClosed_le continuous_const (continuous_const.mul hc2)
    have hh := closure_minimal (fun x hx => hlower2 x hx) hclosed
    rw [closure_ball center hrho.ne'] at hh
    exact hh
  obtain ⟨η, hηsmooth, hηcompact, hηrange, hηone, hηzero⟩ :=
    weakComparison_interior_bump center hrho
  have hξzero := weakComparison_zero_outside ξ (ball (0 : Space d) (2 / 3)) hξsupp
  obtain ⟨hvHs, _hFarInt, hFbound, _hFm, hFLp, _hFsign, hFarForm⟩ :=
    hFar K0 hK u1 hc1 hl1 ht1 χ hχsmooth hχcompact hχrange hχone hχsupp
  let v : Space d → ℝ := fun x => χ x * u1 x
  let F : Space d → ℝ := fun x => ∫ y in (ball (0 : Space d) (17 / 24))ᶜ,
    (u1 y - v y) * (K0 x y).toReal
  have hvcont : Continuous v := hχsmooth.continuous.mul hc1
  have hvnonneg (x : Space d) : 0 ≤ v x := mul_nonneg (hχrange x).1 (hn1 x)
  have hvbound (x : Space d) : v x ≤ Cu := by
    by_cases hx : χ x = 0
    · simpa only [v, hx, zero_mul] using hCu.le
    · have hm : x ∈ tsupport χ := subset_closure (Function.mem_support.mpr hx)
      exact (mul_le_of_le_one_left (hn1 x) (hχrange x).2).trans (hupper1 x (hχsupp hm))
  have hvnat := weakComparison_hs_natural hd hs0 v hvcont hvHs Cu hCu.le
    (fun x => by rw [abs_of_nonneg (hvnonneg x)]; exact hvbound x)
  have hξHs := memHs_of_contDiff_compact hd hs0 hs1 ξ hξsmooth hξcompact
  have hηHs := memHs_of_contDiff_compact hd hs0 hs1 η hηsmooth hηcompact
  have hξnat := weakComparison_hs_natural hd hs0 ξ hξsmooth.continuous hξHs 1 zero_le_one
    (fun x => by rw [abs_of_nonneg (hξrange x).1]; exact (hξrange x).2)
  have hηnat := weakComparison_hs_natural hd hs0 η hηsmooth.continuous hηHs 1 zero_le_one
    (fun x => by rw [abs_of_nonneg (hηrange x).1]; exact (hηrange x).2)
  let one : Space d → ℝ := fun _ => 1
  have honenat := weakComparison_one_natural hd hs0
  let k : Space d → ℝ := fun x => 1 * ξ x + (-1) * one x
  have hkDef : k = (fun x => 1 * ξ x + (-1) * one x) := rfl
  obtain ⟨hkcont, hklocal, hktail⟩ := natural_local_energy_linear_combination ξ one
    hξsmooth.continuous continuous_const hξnat.1 honenat.1 hξnat.2 honenat.2 1 (-1)
  change Continuous k at hkcont
  change (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) k) at hklocal
  change weightedTailNorm s k < ⊤ at hktail
  clear_value k
  let j : Space d → ℝ := fun x => 1 * v x + Cu * k x
  have hjDef : j = (fun x => 1 * v x + Cu * k x) := rfl
  obtain ⟨hjcont, hjlocal, hjtail⟩ := natural_local_energy_linear_combination v k
    hvcont hkcont hvnat.1 hklocal hvnat.2 hktail 1 Cu
  change Continuous j at hjcont
  change (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) j) at hjlocal
  change weightedTailNorm s j < ⊤ at hjtail
  clear_value j
  let w : Space d → ℝ := fun x => 1 * j x + C2 * η x
  have hwDef : w = (fun x => 1 * j x + C2 * η x) := rfl
  obtain ⟨hwcont, hwlocal, hwtail⟩ := natural_local_energy_linear_combination j η
    hjcont hηsmooth.continuous hjlocal hηnat.1 hjtail hηnat.2 1 C2
  change Continuous w at hwcont
  change (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) w) at hwlocal
  change weightedTailNorm s w < ⊤ at hwtail
  clear_value w
  let g : Space d → ℝ := fun x => 1 * w x + (-C3) * u2 x
  have hgDef : g = (fun x => 1 * w x + (-C3) * u2 x) := rfl
  obtain ⟨hgcont, hglocal, hgtail⟩ := natural_local_energy_linear_combination w u2
    hwcont hc2 hwlocal hl2 hwtail ht2 1 (-C3)
  change Continuous g at hgcont
  change (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) g) at hglocal
  change weightedTailNorm s g < ⊤ at hgtail
  clear_value g
  have hwformula (x : Space d) : w x = v x + Cu * (ξ x - 1) + C2 * η x := by
    rw [hwDef, hjDef, hkDef]
    dsimp only [one]
    ring
  let D : Set (Space d) := (Ω ∩ ball (0 : Space d) (2 / 3)) \ closedBall center rho
  have hDopen : IsOpen D := (hΩ.inter isOpen_ball).sdiff isClosed_closedBall
  have hDb : Bornology.IsBounded D := isBounded_ball.subset (by intro x hx; exact hx.1.2)
  have hDsmall : D ⊆ ball (0 : Space d) (2 / 3) := fun _ hx => hx.1.2
  have hDunit : D ⊆ Ω ∩ ball (0 : Space d) 1 := by
    intro x hx
    exact ⟨hx.1.1, (ball_subset_ball (by norm_num : (2 / 3 : ℝ) ≤ 1)) hx.1.2⟩
  have hu1D := weakComparison_form_restrict (fun _ : ℝ => K0) u1 hDunit he1
  have hu2D := weakComparison_form_restrict (fun _ : ℝ => K0) u2 hDunit he2
  let Fx : Space d → ℝ := fun x => (1 / 2 : ℝ) * ∫ h : Space d,
    (2 * ξ x - ξ (x + h) - ξ (x - h)) * (K0 0 h).toReal
  let Fe : Space d → ℝ := fun x => (1 / 2 : ℝ) * ∫ h : Space d,
    (2 * η x - η (x + h) - η (x - h)) * (K0 0 h).toReal
  have hXiData := hXiForce lower hlower hupper K0 hK htrans
  obtain ⟨_Ce, _hCe, hEtaForce⟩ := smooth_compact_weak_forcing_exists hd hs0 hs1 huppos
    η hηsmooth hηcompact
  have hEtaData := hEtaForce lower hlower hupper K0 hK htrans
  have hFxbound := weakComparison_forcing_decay_bound hs0 hCx Fx hXiData.2.1
  have hFebound : ∀ x ∈ D, Fe x ≤ -ce := by
    intro x hx
    have hnorm : ‖x‖ ≤ 1 := by
      have hh := hx.1.2
      simp only [mem_ball, dist_zero_right] at hh
      linarith only [hh]
    exact hNegative center hcenter η hηsmooth hηcompact (fun y => (hηrange y).1)
      hηone K0 hK x hnorm (hηzero x hx.2)
  have hFbound' (x : Space d) (hx : x ∈ ball (0 : Space d) (2 / 3)) : |F x| ≤ Cf := by
    have h := hFbound x hx
    rwa [hN1, mul_one] at h
  have hsub := weakComparison_subsolution_form hd hs0 hlower hupper K0 hK
    hDopen hDb hDsmall u1 u2 ξ η v k j w g F Fx Fe hCu.le hC2.le hC2ce hu1D hu2D
    hFarForm hFLp hFbound' (hXiData.2.2 D hDb hDopen.measurableSet)
    (hEtaData.2.2 D hDb hDopen.measurableSet) hFxbound hFebound
    hξsmooth.continuous hηsmooth.continuous hvcont hc2 hkcont hjcont hwcont
    hξnat hηnat hvnat hl2 ht2 hklocal hktail hjlocal hjtail hwlocal hwtail hkDef hjDef hwDef hgDef
  have hexterior : ∀ᵐ x ∂volume.restrict Dᶜ, g x ≤ 0 := by
    rw [hgDef]
    exact weakComparison_exterior_order center u1 u2 χ ξ η v w hn2 hCu.le hC2.le hC3.le
      hC3eq hξrange hηrange hξzero hηzero rfl hvbound hwformula hlowerClosed hz1 hDopen
  have hgNonpos := natural_elliptic_subsolution_nonpos_of_exterior_nonpos hd hs0 hs1
    hlower hupper K0 hK g hgcont hglocal hgtail D hDopen hDb hexterior hsub
  intro x hx
  have hchi := hχone x ((ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 17 / 24)) hx)
  have hxi := hξone x hx
  have hvx : v x = u1 x := by rw [show v x = χ x * u1 x from rfl, hchi, one_mul]
  have hh := hgNonpos x
  have heta := mul_nonneg hC2.le (hηrange x).1
  rw [hgDef] at hh
  simp only [one_mul] at hh
  rw [hwformula, hvx, hxi] at hh
  linarith only [hh, heta]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
