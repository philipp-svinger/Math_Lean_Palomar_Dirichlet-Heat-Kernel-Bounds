/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalSignedDirichletWeightedBound
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalEllipticMaximumPrinciple
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothCompactWeakForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothBumpNegativeForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.BufferedLocalEnergyCutoffForcing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The pointwise homogeneous one-dimensional boundary power estimate for
signed natural halfline weak solutions. No full Holder seminorm or PV claim. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal InnerProductSpace ContDiff

private theorem odnb_norm (x : Space 1) : ‖x‖ = |x 0| := by
  have hx : x = (PiLp.single 2 (0 : Fin 1) (x 0) : Space 1) := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  calc
    ‖x‖ = ‖(PiLp.single 2 (0 : Fin 1) (x 0) : Space 1)‖ := congrArg norm hx
    _ = |x 0| := by rw [PiLp.norm_single, Real.norm_eq_abs]

private theorem odnb_inner (x : Space 1) :
    inner ℝ x (PiLp.single 2 (0 : Fin 1) 1 : Space 1) = x 0 := by
  simp [PiLp.inner_apply, PiLp.single_apply]

private theorem odnb_sign_le_abs (sign t : ℝ) (h : |sign| = 1) : sign * t ≤ |t| := by
  calc
    sign * t ≤ |sign * t| := le_abs_self _
    _ = |t| := by rw [abs_mul, h, one_mul]

private theorem odnb_comparison_algebra (ev ew eg sign A B Q : ℝ)
    (hg : eg = sign * ev + (-A) * ew) (hv : sign * ev ≤ B)
    (hw : Q ≤ ew) (hA : 0 ≤ A) (hbudget : B ≤ A * Q) : eg ≤ 0 := by
  have hAw := mul_le_mul_of_nonneg_left hw hA
  calc
    eg = sign * ev - A * ew := by rw [hg]; ring
    _ ≤ B - A * Q := sub_le_sub hv hAw
    _ ≤ 0 := sub_nonpos.mpr hbudget

private theorem odnb_order_of_difference (a A w : ℝ) (h : a + (-A) * w ≤ 0) : a ≤ A * w := by
  have hh : a - A * w ≤ 0 := by simpa only [sub_eq_add_neg, neg_mul] using h
  exact sub_nonpos.mp hh

private theorem odnb_abs_of_upper_and_neg_upper (a B : ℝ) (ha : a ≤ B) (hna : -a ≤ B) :
    |a| ≤ B := by
  apply abs_le.mpr
  exact ⟨by linarith only [hna], ha⟩

private theorem odnb_coefficients (Cu Cf delta ce : ℝ)
    (hCu : 0 < Cu) (hCf : 0 < Cf) (hd : 0 < delta) (he : 0 < ce) :
    let k : ℝ := Cu / delta + Cf / (delta * ce) + 1
    0 < k ∧ Cu ≤ k * delta ∧ Cf ≤ k * delta * ce := by
  dsimp only
  have hfirst : (Cu / delta + Cf / (delta * ce) + 1) * delta =
      Cu + Cf / ce + delta := by
    field_simp [hd.ne', he.ne']
  have hsecond : (Cu / delta + Cf / (delta * ce) + 1) * delta * ce =
      Cu * ce + Cf + delta * ce := by
    field_simp [hd.ne', he.ne']
  refine ⟨by positivity, ?_, ?_⟩
  · rw [hfirst]
    have hp : 0 ≤ Cf / ce := div_nonneg hCf.le he.le
    linarith only [hp, hd]
  · rw [hsecond]
    have hp := mul_nonneg hCu.le he.le
    have hq := mul_nonneg hd.le he.le
    linarith only [hp, hq]

private theorem odnb_inclusion_coe
    {d : ℕ} {s : ℝ} {D E : Set (Space d)} (hDE : D ⊆ E) (p : HsZero d s D) :
    (HsZero.mono s hDE p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

private theorem odnb_form_restrict
    {d : ℕ} {s : ℝ} (K : Kernel d) (u : Space d → ℝ)
    {D E : Set (Space d)} (hDE : D ⊆ E)
    (h : ∀ p : HsZero d s E, energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ p : HsZero d s D, energyForm K 0 u (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  have he := h (HsZero.mono s hDE p)
  rw [odnb_inclusion_coe hDE p] at he
  exact he

private theorem odnb_zero_outside
    {d : ℕ} (f : Space d → ℝ) (A : Set (Space d)) (h : tsupport f ⊆ A) :
    ∀ x, x ∉ A → f x = 0 := by
  intro x hx
  by_contra hf
  have hm : x ∈ tsupport f := subset_closure (Function.mem_support.mpr hf)
  exact hx (h hm)

private theorem odnb_hs_natural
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

private theorem odnb_forcing_bound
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

private theorem odnb_integral_const_product
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : ℝ) (F p : α → ℝ) :
    a * (∫ x, F x * p x ∂μ) = ∫ x, (a * F x) * p x ∂μ := by
  simpa only [mul_assoc] using
    (integral_const_mul (μ := μ) a (fun x => F x * p x)).symm

private theorem odnb_cutoffs (center : Space 1) (hcenter0 : center 0 = (1 / 2 : ℝ)) :
    ∃ χ η : Space 1 → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧ HasCompactSupport χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ ball (0 : Space 1) (17 / 24), χ x = 1) ∧
      tsupport χ ⊆ ball (0 : Space 1) (3 / 4) ∧
      ContDiff ℝ (↑(⊤ : ℕ∞)) η ∧ HasCompactSupport η ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ ball center (1 / 16), 1 ≤ η x) ∧
      (∀ x : Space 1, x 0 ≤ 1 / 4 → η x = 0) := by
  let χb : ContDiffBump (0 : Space 1) := ⟨17 / 24, 35 / 48, by norm_num, by norm_num⟩
  let ηb : ContDiffBump center := ⟨1 / 16, 3 / 32, by norm_num, by norm_num⟩
  let χ : Space 1 → ℝ := χb
  let η : Space 1 → ℝ := ηb
  have hχsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) χ := χb.contDiff
  have hχcompact : HasCompactSupport χ := χb.hasCompactSupport
  have hχrange (x : Space 1) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨χb.nonneg, χb.le_one⟩
  have hχone : ∀ x ∈ ball (0 : Space 1) (17 / 24), χ x = 1 := by
    intro x hx
    exact χb.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hχsupp : tsupport χ ⊆ ball (0 : Space 1) (3 / 4) := by
    change tsupport (χb : Space 1 → ℝ) ⊆ _
    rw [χb.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [χb])
  have hηsmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) η := ηb.contDiff
  have hηcompact : HasCompactSupport η := ηb.hasCompactSupport
  have hηrange (x : Space 1) : 0 ≤ η x ∧ η x ≤ 1 := ⟨ηb.nonneg, ηb.le_one⟩
  have hηone : ∀ x ∈ ball center (1 / 16), 1 ≤ η x := by
    intro x hx
    exact (ηb.one_of_mem_closedBall (ball_subset_closedBall hx)).symm.le
  have hηsupp : tsupport η ⊆ ball center (1 / 8) := by
    change tsupport (ηb : Space 1 → ℝ) ⊆ _
    rw [ηb.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [ηb])
  have hηzero : ∀ x : Space 1, x 0 ≤ 1 / 4 → η x = 0 := by
    intro x hx
    apply odnb_zero_outside η (ball center (1 / 8)) hηsupp x
    intro hball
    have hh : |x 0 - 1 / 2| < (1 / 8 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm, odnb_norm, PiLp.sub_apply, hcenter0] using hball
    have hl := neg_le_abs (x 0 - 1 / 2)
    linarith only [hl, hh, hx]
  exact ⟨χ, η, hχsmooth, hχcompact, hχrange, hχone, hχsupp,
    hηsmooth, hηcompact, hηrange, hηone, hηzero⟩

private theorem odnb_signed_cutoff_comparison
    {s lower upper delta ce Cf L A : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hdelta : 0 < delta)
    (K0 : Space 1 → Space 1 → ℝ≥0∞) (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u v B η W F Fe : Space 1 → ℝ)
    (hvcont : Continuous v) (hBc : Continuous B) (hηc : Continuous η) (hWc : Continuous W)
    (hvnat : (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) v) ∧
      weightedTailNorm s v < ⊤)
    (hBl : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) B)
    (hBt : weightedTailNorm s B < ⊤)
    (hηnat : (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) η) ∧
      weightedTailNorm s η < ⊤)
    (hWl : ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) W)
    (hWt : weightedTailNorm s W < ⊤)
    (hWdef : W = fun x => 1 * B x + (-delta) * η x)
    (hvleft : ∀ x : Space 1, x 0 ≤ 0 → v x = 0)
    (hWleft : ∀ x : Space 1, x 0 ≤ 0 → W x = 0)
    (hWoutside : ∀ x : Space 1, (1 / 4 : ℝ) ≤ x 0 → delta ≤ W x)
    {Cu : ℝ} (hvbound : ∀ x, |v x| ≤ Cu * L) (hBudgetOuter : Cu * L ≤ A * delta)
    (hA : 0 ≤ A) (hBudget : Cf * L ≤ A * (delta * ce)) :
    let D : Set (Space 1) := {x | 0 < x 0 ∧ x 0 < 1 / 4}
    let S := ball (0 : Space 1) (2 / 3)
    IsOpen D → Bornology.IsBounded D → D ⊆ S →
    (∀ p : HsZero 1 s D, energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) = 0) →
    (∀ p : HsZero 1 s D, energyForm (fun _ : ℝ => K0) 0 B (Hs.toL2 s (p : Hs 1 s)) = 0) →
    MemLp F 2 (volume.restrict S) →
    (∀ x ∈ S, |F x| ≤ Cf * L) →
    (∀ p : HsZero 1 s S, energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs 1 s)) =
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) +
        ∫ x in S, F x * (Hs.toL2 s (p : Hs 1 s)) x) →
    (∀ p : HsZero 1 s D, Integrable (fun x => Fe x * (Hs.toL2 s (p : Hs 1 s)) x) volume ∧
      energyForm (fun _ : ℝ => K0) 0 η (Hs.toL2 s (p : Hs 1 s)) =
        ∫ x, Fe x * (Hs.toL2 s (p : Hs 1 s)) x) →
    (∀ x ∈ D, Fe x ≤ -ce) →
    ∀ (sign : ℝ), |sign| = 1 → ∀ x, sign * v x ≤ A * W x := by
  intro D S hDopen hDb hDsmall huD hBD hFLp hFbound hFarForm hEtaData hFeBound sign hsign
  let G : Space 1 → ℝ := fun x => sign * v x + (-A) * W x
  obtain ⟨hGc, hGl, hGt⟩ := natural_local_energy_linear_combination v W hvcont hWc
    hvnat.1 hWl hvnat.2 hWt sign (-A)
  have hexterior : ∀ᵐ x ∂(volume : Measure (Space 1)).restrict Dᶜ, G x ≤ 0 := by
    filter_upwards [ae_restrict_mem hDopen.measurableSet.compl] with x hx
    by_cases hleft : x 0 ≤ 0
    · simp only [G, hvleft x hleft, hWleft x hleft, mul_zero, add_zero, le_refl]
    · have hxquarter : (1 / 4 : ℝ) ≤ x 0 := by
        apply le_of_not_gt
        intro hh
        exact hx ⟨lt_of_not_ge hleft, hh⟩
      have horder : sign * v x ≤ A * W x :=
        (odnb_sign_le_abs sign (v x) hsign).trans
          ((hvbound x).trans (hBudgetOuter.trans
            (mul_le_mul_of_nonneg_left (hWoutside x hxquarter) hA)))
      change sign * v x + (-A) * W x ≤ 0
      have hh : sign * v x - A * W x ≤ 0 := sub_nonpos.mpr horder
      simpa only [sub_eq_add_neg, neg_mul] using hh
  have hsub : ∀ p : HsZero 1 s D,
      (0 : Space 1 → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) →
        energyForm (fun _ : ℝ => K0) 0 G (Hs.toL2 s (p : Hs 1 s)) ≤ 0 := by
    intro p hp
    let P : ℝ := ∫ x in D, (Hs.toL2 s (p : Hs 1 s)) x
    have hP : 0 ≤ P := integral_nonneg_of_ae (ae_restrict_of_ae hp)
    let qtest := HsZero.mono s hDsmall p
    have hq : (qtest : Hs 1 s) = (p : Hs 1 s) := odnb_inclusion_coe hDsmall p
    have hVEq := hFarForm qtest
    rw [hq, huD p, zero_add] at hVEq
    have hp2 : MemLp (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) 2
        (volume.restrict (ball (0 : Space 1) (2 / 3))) :=
      (Hs.memHs_rep s (p : Hs 1 s)).1.mono_measure Measure.restrict_le_self
    have hFInt : Integrable (fun x => F x * (Hs.toL2 s (p : Hs 1 s)) x)
        (volume.restrict (ball (0 : Space 1) (2 / 3))) := hFLp.integrable_mul hp2
    have hSignFInt : Integrable (fun x => (sign * F x) * (Hs.toL2 s (p : Hs 1 s)) x)
        (volume.restrict (ball (0 : Space 1) (2 / 3))) := by
      simpa only [mul_assoc] using hFInt.const_mul sign
    have hV : sign * energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs 1 s)) ≤
        (Cf * L) * P := by
      rw [hVEq]
      calc
        sign * (∫ x in ball (0 : Space 1) (2 / 3), F x * (Hs.toL2 s (p : Hs 1 s)) x) =
            ∫ x in ball (0 : Space 1) (2 / 3), (sign * F x) * (Hs.toL2 s (p : Hs 1 s)) x := by
          exact odnb_integral_const_product
            ((volume : Measure (Space 1)).restrict (ball (0 : Space 1) (2 / 3)))
            sign F (fun x => (Hs.toL2 s (p : Hs 1 s)) x)
        _ ≤ (Cf * L) * (∫ x in D, (Hs.toL2 s (p : Hs 1 s)) x) := by
          apply odnb_forcing_bound D (ball (0 : Space 1) (2 / 3))
            hDopen.measurableSet measurableSet_ball hDb hDsmall p hp
            (fun x => sign * F x) hSignFInt (Cf * L)
          intro x hx
          exact (odnb_sign_le_abs sign (F x) hsign).trans (hFbound x (hDsmall hx))
        _ = (Cf * L) * P := rfl
    have hEtaEq := (hEtaData p).2
    have hEta : energyForm (fun _ : ℝ => K0) 0 η (Hs.toL2 s (p : Hs 1 s)) ≤ (-ce) * P := by
      rw [hEtaEq]
      have hh := odnb_forcing_bound D univ hDopen.measurableSet MeasurableSet.univ
        hDb (subset_univ D) p hp Fe
        (by simpa only [Measure.restrict_univ] using (hEtaData p).1)
        (-ce) hFeBound
      simpa only [Measure.restrict_univ] using hh
    let E : (Space 1 → ℝ) → ℝ := fun f => energyForm (fun _ : ℝ => K0) 0 f (Hs.toL2 s (p : Hs 1
      s))
    have hWform : E W = 1 * E B + (-delta) * E η := by
      rw [hWdef]
      exact natural_energyForm_linear_combination (by norm_num : 0 < 1) hs0 hK hlower hupper 0
        B η hBc hηc hBl hηnat.1 hBt hηnat.2 D hDb hDopen.measurableSet p 1
          (-delta)
    have hEB : E B = 0 := hBD p
    have hWlower : delta * ce * P ≤ E W := by
      rw [hWform, hEB, mul_zero, zero_add]
      calc
        delta * ce * P = (-delta) * ((-ce) * P) := by ring
        _ ≤ (-delta) * E η := mul_le_mul_of_nonpos_left hEta (neg_nonpos.mpr hdelta.le)
    have hGform : E G = sign * E v + (-A) * E W :=
      natural_energyForm_linear_combination (by norm_num : 0 < 1) hs0 hK hlower hupper 0
        v W hvcont hWc hvnat.1 hWl hvnat.2 hWt D hDb hDopen.measurableSet p sign (-A)
    have hbudget : (Cf * L) * P ≤ A * (delta * ce * P) :=
      (mul_le_mul_of_nonneg_right hBudget hP).trans_eq (by ring)
    change E G ≤ 0
    exact odnb_comparison_algebra (E v) (E W) (E G) sign A ((Cf * L) * P)
      (delta * ce * P) hGform hV hWlower hA hbudget
  have hmax := natural_elliptic_subsolution_nonpos_of_exterior_nonpos
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper K0 hK G hGc hGl hGt D hDopen hDb hexterior hsub
  intro x
  exact odnb_order_of_difference (sign * v x) A (W x) (hmax x)

/-- The pointwise boundary power bound for signed natural halfline weak
solutions. The constant is structural, and the same-kernel barrier, cutoff,
and strict supersolution are constructed within the proof. -/
theorem natural_one_dimensional_halfline_boundary_power_bound_exists
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ K0 : Space 1 → Space 1 → ℝ≥0∞,
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) →
      ∀ u : Space 1 → ℝ, Continuous u →
        (∀ L : ℝ, 0 < L →
          MemLocalEnergy s (ball (0 : Space 1) L) (ball 0 L) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x, x 0 ≤ 0 → u x = 0) →
        (∀ p : HsZero 1 s (ball (0 : Space 1) 1 ∩ {x | 0 < x 0}),
          energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) = 0) →
        ∀ x : Space 1, 0 < x 0 → x 0 < 1 / 4 →
          |u x| ≤ C * (weightedTailNorm s u).toReal * (x 0) ^ s := by
  let nu : Space 1 := PiLp.single 2 (0 : Fin 1) 1
  have hnu : ‖nu‖ = 1 := by
    simp only [nu, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  have hinner (x : Space 1) : inner ℝ x nu = x 0 := odnb_inner x
  let center : Space 1 := (1 / 2 : ℝ) • nu
  have hcenter : ‖center‖ ≤ 1 / 2 := by
    simp only [center, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hnu, mul_one, le_refl]
  have hcenter0 : center 0 = (1 / 2 : ℝ) := by
    simp [center, nu]
  obtain ⟨χ, η, hχsmooth, hχcompact, hχrange, hχone, hχsupp,
    hηsmooth, hηcompact, hηrange, hηone, hηzero⟩ := odnb_cutoffs center hcenter0
  obtain ⟨cbar, Cbar, hcbar, hCbar, hBarrier⟩ :=
    exists_normalized_unique_natural_normal_barrier_uniform_dimension hs0 hs1 hlower hupper
  obtain ⟨Cu, hCu, hUpper⟩ :=
    elliptic_natural_stationary_signed_dirichlet_weighted_pointwise_bound_exists
      (by norm_num : 0 < 1) hs0 hs1 hlower hupper
  obtain ⟨Cf, hCf, hFar⟩ := buffered_local_energy_cutoff_forcing_exists
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper
    (2 / 3) (17 / 24) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ce, hce, hNegative⟩ := smooth_nonnegative_bump_forcing_negative_exists
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper (1 / 16) (by norm_num) (by norm_num)
  obtain ⟨Ceta, hCeta, hEtaForce⟩ := smooth_compact_weak_forcing_exists
    (by norm_num : 0 < 1) hs0 hs1 (hlower.trans_le hupper) η hηsmooth hηcompact
  let delta : ℝ := cbar * (1 / 4 : ℝ) ^ s / 2
  have hdelta : 0 < delta := div_pos
    (mul_pos hcbar (Real.rpow_pos_of_pos (by norm_num) _)) (by norm_num)
  let k : ℝ := Cu / delta + Cf / (delta * ce) + 1
  obtain ⟨hk, hkCu, hkCf⟩ := odnb_coefficients Cu Cf delta ce hCu hCf hdelta hce
  change 0 < k at hk
  change Cu ≤ k * delta at hkCu
  change Cf ≤ k * delta * ce at hkCf
  refine ⟨k * Cbar, mul_pos hk hCbar, ?_⟩
  intro K0 hK htrans u hucont huLocal hutail huzero hform
  let L : ℝ := (weightedTailNorm s u).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  let A : ℝ := k * L
  have hA : 0 ≤ A := mul_nonneg hk.le hL
  have hcoord : Continuous (fun x : Space 1 => x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0
  let H : Set (Space 1) := {x | 0 < x 0}
  let D : Set (Space 1) := {x | 0 < x 0 ∧ x 0 < 1 / 4}
  have hHopen : IsOpen H := isOpen_lt continuous_const hcoord
  have hDopen : IsOpen D :=
    (isOpen_lt continuous_const hcoord).inter (isOpen_lt hcoord continuous_const)
  have hDnorm (x : Space 1) (hx : x ∈ D) : ‖x‖ < (1 / 4 : ℝ) := by
    rw [odnb_norm, abs_of_pos hx.1]
    exact hx.2
  have hDsmall : D ⊆ ball (0 : Space 1) (2 / 3) := by
    intro x hx
    apply mem_ball.mpr
    rw [dist_zero_right]
    exact (hDnorm x hx).trans (by norm_num)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hDsmall
  have hDunit : D ⊆ ball (0 : Space 1) 1 ∩ H := by
    intro x hx
    refine ⟨mem_ball.mpr ?_, hx.1⟩
    rw [dist_zero_right]
    exact (hDnorm x hx).trans (by norm_num)
  have huD := odnb_form_restrict (fun _ : ℝ => K0) u hDunit hform
  have hformH : ∀ p : HsZero 1 s (H ∩ ball (0 : Space 1) 1),
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs 1 s)) = 0 :=
    odnb_form_restrict (fun _ : ℝ => K0) u
      (D := H ∩ ball (0 : Space 1) 1) (E := ball (0 : Space 1) 1 ∩ H)
      (fun _ hx => ⟨hx.2, hx.1⟩) hform
  have hzeroH : u =ᵐ[(volume : Measure (Space 1)).restrict (ball (0 : Space 1) 1 \ H)] 0 := by
    apply ae_restrict_of_forall_mem (measurableSet_ball.diff hHopen.measurableSet)
    intro x hx
    exact huzero x (le_of_not_gt hx.2)
  have huBound : ∀ x ∈ ball (0 : Space 1) (3 / 4), |u x| ≤ Cu * L :=
    hUpper H hHopen K0 hK u hucont huLocal hutail hformH hzeroH
  obtain ⟨b, hBdata⟩ := hBarrier 1 (by norm_num) K0 hK htrans nu hnu
  rcases hBdata with ⟨hBc, hBn, hBz, hBm, hBp, hBh, hBt, hBl, hBe, hBnu, hUnique⟩
  let B : Space 1 → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x nu))
  change Continuous B at hBc
  change weightedTailNorm s B < ⊤ at hBt
  change (∀ R : ℝ, 0 < R →
    MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) B) at hBl
  change (∀ x, inner ℝ x nu ≤ 0 → B x = 0) at hBz
  have hBpow (x : Space 1) (hx : 0 < x 0) :
      cbar * (x 0) ^ s ≤ B x ∧ B x ≤ Cbar * (x 0) ^ s := by
    have hh := hBp x (by rw [hinner]; exact hx)
    change cbar * (inner ℝ x nu) ^ s ≤ B x ∧
      B x ≤ Cbar * (inner ℝ x nu) ^ s at hh
    exact Eq.mp (congrArg (fun t : ℝ => cbar * t ^ s ≤ B x ∧
      B x ≤ Cbar * t ^ s) (hinner x)) hh
  have hBzero (x : Space 1) (hx : x 0 ≤ 0) : B x = 0 :=
    hBz x (by rw [hinner]; exact hx)
  have hBD : ∀ p : HsZero 1 s D,
      energyForm (fun _ : ℝ => K0) 0 B (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    apply odnb_form_restrict (fun _ : ℝ => K0) B
      (D := D) (E := ball (0 : Space 1) 1 ∩ {x | 0 < inner ℝ x nu})
    · intro x hx
      exact ⟨(hDunit hx).1, by change 0 < inner ℝ x nu; rw [hinner]; exact hx.1⟩
    · exact hBe 1 zero_lt_one
  obtain ⟨hvHs, hFarInt, hFbound, hFm, hFLp, hFsign, hFarForm⟩ :=
    hFar K0 hK u hucont huLocal hutail χ hχsmooth hχcompact hχrange hχone hχsupp
  let v : Space 1 → ℝ := fun x => χ x * u x
  let F : Space 1 → ℝ := fun x => ∫ y in (ball (0 : Space 1) (17 / 24))ᶜ,
    (u y - v y) * (K0 x y).toReal
  change MemHs s v at hvHs
  change MemLp F 2 ((volume : Measure (Space 1)).restrict (ball (0 : Space 1) (2 / 3))) at hFLp
  have hvcont : Continuous v := hχsmooth.continuous.mul hucont
  have hvbound (x : Space 1) : |v x| ≤ Cu * L := by
    by_cases hz : χ x = 0
    · simpa only [v, hz, zero_mul, abs_zero] using mul_nonneg hCu.le hL
    · have hx : x ∈ ball (0 : Space 1) (3 / 4) :=
        hχsupp (subset_closure (Function.mem_support.mpr hz))
      calc
        |v x| = χ x * |u x| := by
          change |χ x * u x| = χ x * |u x|
          rw [abs_mul, abs_of_nonneg (hχrange x).1]
        _ ≤ |u x| := mul_le_of_le_one_left (abs_nonneg _) (hχrange x).2
        _ ≤ Cu * L := huBound x hx
  have hvnat := odnb_hs_natural (by norm_num : 0 < 1) hs0 v hvcont hvHs
    (Cu * L) (mul_nonneg hCu.le hL) hvbound
  have hηHs := memHs_of_contDiff_compact (by norm_num : 0 < 1) hs0 hs1 η hηsmooth hηcompact
  have hηnat := odnb_hs_natural (by norm_num : 0 < 1) hs0 η hηsmooth.continuous hηHs
    1 zero_le_one (fun x => by rw [abs_of_nonneg (hηrange x).1]; exact (hηrange x).2)
  let W : Space 1 → ℝ := fun x => 1 * B x + (-delta) * η x
  have hWdef (x : Space 1) : W x = B x - delta * η x := by dsimp only [W]; ring
  obtain ⟨hWc, hWl, hWt⟩ := natural_local_energy_linear_combination B η hBc hηsmooth.continuous
    hBl hηnat.1 hBt hηnat.2 1 (-delta)
  have hWleft (x : Space 1) (hx : x 0 ≤ 0) : W x = 0 := by
    rw [hWdef, hBzero x hx, hηzero x (by linarith only [hx]), mul_zero, sub_zero]
  have hWoutside (x : Space 1) (hx : (1 / 4 : ℝ) ≤ x 0) : delta ≤ W x := by
    have hxpos : 0 < x 0 := lt_of_lt_of_le (by norm_num) hx
    have hpow : (1 / 4 : ℝ) ^ s ≤ (x 0) ^ s :=
      Real.rpow_le_rpow (by norm_num) hx hs0.le
    have hbase : cbar * (1 / 4 : ℝ) ^ s ≤ B x :=
      (mul_le_mul_of_nonneg_left hpow hcbar.le).trans (hBpow x hxpos).1
    have heta : delta * η x ≤ delta := mul_le_of_le_one_right hdelta.le (hηrange x).2
    calc
      delta = cbar * (1 / 4 : ℝ) ^ s - delta := by dsimp only [delta]; ring
      _ ≤ B x - delta * η x := sub_le_sub hbase heta
      _ = W x := (hWdef x).symm
  have hVonD (x : Space 1) (hx : x ∈ D) : v x = u x := by
    change χ x * u x = u x
    rw [hχone x ((ball_subset_ball (by norm_num : (2 / 3 : ℝ) ≤ 17 / 24)) (hDsmall hx)), one_mul]
  have hWonD (x : Space 1) (hx : x ∈ D) : W x = B x := by
    rw [hWdef, hηzero x hx.2.le, mul_zero, sub_zero]
  have hEtaData := hEtaForce lower hlower hupper K0 hK htrans
  let Fe : Space 1 → ℝ := fun x => (1 / 2 : ℝ) * ∫ h : Space 1,
    (2 * η x - η (x + h) - η (x - h)) * (K0 0 h).toReal
  have hFeBound : ∀ x ∈ D, Fe x ≤ -ce := by
    intro x hx
    apply hNegative center hcenter η hηsmooth hηcompact (fun y => (hηrange y).1)
      hηone K0 hK x
    · exact (hDnorm x hx).le.trans (by norm_num)
    · exact hηzero x hx.2.le
  have hBudgetOuter : Cu * L ≤ A * delta := by
    have hh := mul_le_mul_of_nonneg_right hkCu hL
    simpa only [A, mul_assoc, mul_left_comm, mul_comm] using hh
  have hvleft (x : Space 1) (hx : x 0 ≤ 0) : v x = 0 := by
    change χ x * u x = 0
    rw [huzero x hx, mul_zero]
  have hBudget : Cf * L ≤ A * (delta * ce) := by
    have h := mul_le_mul_of_nonneg_right hkCf hL
    exact h.trans_eq (by dsimp only [A]; ring)
  have hCompare := odnb_signed_cutoff_comparison hs0 hs1 hlower hupper hdelta K0 hK
    u v B η W F Fe hvcont hBc hηsmooth.continuous hWc hvnat hBl hBt hηnat hWl hWt rfl
    hvleft hWleft hWoutside hvbound hBudgetOuter hA hBudget
    hDopen hDb hDsmall huD hBD hFLp hFbound hFarForm
    (hEtaData.2.2 D hDb hDopen.measurableSet) hFeBound
  intro x hx0 hxquarter
  have hxD : x ∈ D := ⟨hx0, hxquarter⟩
  have hplus := hCompare 1 (by norm_num) x
  have hminus := hCompare (-1) (by norm_num) x
  rw [hVonD x hxD, hWonD x hxD, one_mul] at hplus
  rw [hVonD x hxD, hWonD x hxD, neg_one_mul] at hminus
  have habs : |u x| ≤ A * B x := odnb_abs_of_upper_and_neg_upper _ _ hplus hminus
  calc
    |u x| ≤ A * B x := habs
    _ ≤ A * (Cbar * (x 0) ^ s) := mul_le_mul_of_nonneg_left (hBpow x hx0).2 hA
    _ = (k * Cbar) * (weightedTailNorm s u).toReal * (x 0) ^ s := by
      dsimp only [A, L]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
