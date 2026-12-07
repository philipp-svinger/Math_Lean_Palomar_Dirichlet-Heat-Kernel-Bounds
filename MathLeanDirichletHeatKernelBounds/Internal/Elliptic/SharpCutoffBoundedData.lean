/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffReconstruction
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InnerFiniteLpOriginalL2Bound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenL1RegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffAuxiliary
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffSource

/-! Quantitative data of the actual cutoff solution and its two corrections. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open Variational.Applications
open scoped ENNReal

private theorem eLpNorm_eq_of_ae_zero_off_subset
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : ℝ≥0∞)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : A ⊆ B)
    (u : X → ℝ) (hZero : u =ᵐ[μ.restrict (B \ A)] 0) :
    eLpNorm u p (μ.restrict B) = eLpNorm u p (μ.restrict A) := by
  have hAE : A.indicator u =ᵐ[μ.restrict B] u := by
    rw [← union_sdiff_cancel hAB]
    apply (ae_restrict_union_iff _ _ _).2
    constructor
    · filter_upwards [ae_restrict_mem hA] with x hx
      exact indicator_of_mem hx _
    · filter_upwards [ae_restrict_mem (hB.diff hA), hZero] with x hx hux
      rw [indicator_of_notMem hx.2, hux, Pi.zero_apply]
  rw [← eLpNorm_congr_ae hAE, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet,
    Measure.restrict_restrict hA, inter_eq_left.mpr hAB]

/-- The original weak class has a finite product L² norm on the domain.
Its a.e. exterior-zero data identify that norm with the full spatial ball. -/
theorem unit_weak_l2_norm_eq_and_finite
    {d : ℕ} {s : ℝ} (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (K : Kernel d) (u f : SpaceTime d → ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let D := Ω ∩ ball (0 : Space d) 1
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
    eLpNorm u 2 (volume.restrict (J ×ˢ ball (0 : Space d) 1)) =
      eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) ∧
    eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) < ∞ := by
  intro J D hu huZero
  have hQ₁ : cylinder s Ω 1 = J ×ˢ D := by simp only [cylinder, J, D, Real.one_rpow]
  have hMass : eLpNorm u 2 (volume.restrict (J ×ˢ ball (0 : Space d) 1)) =
      eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) := by
    have hDiff : (J ×ˢ ball (0 : Space d) 1) \ (J ×ˢ D) = J ×ˢ (ball 0 1 \ Ω) := by
      ext z
      constructor
      · exact fun h => ⟨h.1.1, h.1.2, fun hz => h.2 ⟨h.1.1, hz, h.1.2⟩⟩
      · exact fun h => ⟨⟨h.1, h.2.1⟩, fun hz => h.2.2 hz.2.1⟩
    rw [hQ₁]
    exact eLpNorm_eq_of_ae_zero_off_subset volume 2
      (measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball))
      (measurableSet_Ioo.prod measurableSet_ball) (Set.prod_mono le_rfl inter_subset_right)
      u (hDiff ▸ huZero)
  have hMassFin : eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) < ∞ := by
    have hM := hu.2.2.2.1.mono_measure (Measure.restrict_mono
      (Set.prod_mono (le_rfl : J ⊆ J) (subset_univ D)) le_rfl)
    let g := hM.mk u
    have hEq : u =ᵐ[volume.restrict (J ×ˢ D)] g := hM.ae_eq_mk
    rw [hQ₁, eLpNorm_congr_ae hEq, ← mixedLpNorm_two_two_eq_prod J D g hM.measurable_mk,
      ← mixedLpNorm_congr_ae 2 2 J D hEq]
    exact hu.2.2.2.2.2.2.1
  exact ⟨hMass, hMassFin⟩

private theorem real_le_of_enorm_le_ofReal_mul
    {a b : ℝ≥0∞} {B : ℝ} (hb : b < ∞) (hB : 0 ≤ B)
    (h : a ≤ ENNReal.ofReal B * b) : a.toReal ≤ B * b.toReal := by
  have hFin : ENNReal.ofReal B * b ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.ne
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono hFin h

-- The three actual equations and their data lie on different restricted carriers.
/-- The sharp cutoff construction produces the original-source residual and
two genuine zero-exterior corrections. Each whole-space height plus its
actual mixed source is bounded by the original three data norms. -/
theorem sharp_cutoff_bounded_data_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let I := backwardInterval s 0 (6 / 9)
      let B := ball (0 : Space d) (6 / 9)
      let U := ball (0 : Space d) (7 / 9)
      let D := Ω ∩ ball (0 : Space d) 1
      let E := Ω ∩ B
      let μ := (volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
      let Kp := patchedKernel K s lower upper hlower hupper
      ∀ (u f : SpaceTime d → ℝ),
        let T := tailTimeNorm p J s (1 / 2) 0 u
        let F := mixedLpNorm q r J D f
        let N := eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) + T + F
        IsWeakSolution s K J D u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
        T < ∞ → F < ∞ →
        let F₁ : SpaceTime d → ℝ := fun z => exteriorCutoffSource K U 0 u z.1 z.2
        let F₂ : SpaceTime d → ℝ := fun z => u z *
          ∫ y in Uᶜ, (Kp z.1 z.2 y).toReal - (K z.1 z.2 y).toReal
        ∃ w₁ w₂ : SpaceTime d → ℝ,
          let v : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2 - w₁ z - w₂ z
          IsWeakSolution s Kp I E w₁ F₁ ∧ IsWeakSolution s Kp I E w₂ F₂ ∧
          IsWeakSolution s Kp I E v f ∧
          (∀ t x, x ∉ E → w₁ (t, x) = 0 ∧ w₂ (t, x) = 0) ∧
          v =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 ∧
          (∀ z : SpaceTime d, z.2 ∈ U → v z + w₁ z + w₂ z = u z) ∧
          N < ∞ ∧
          eLpNorm v ∞ μ < ∞ ∧ eLpNorm w₁ ∞ μ < ∞ ∧ eLpNorm w₂ ∞ μ < ∞ ∧
          mixedLpNorm q r I E f < ∞ ∧ mixedLpNorm p ∞ I E F₁ < ∞ ∧
          mixedLpNorm p ∞ I E F₂ < ∞ ∧
          (eLpNorm v ∞ μ).toReal + (mixedLpNorm q r I E f).toReal ≤ C * N.toReal ∧
          (eLpNorm w₁ ∞ μ).toReal + (mixedLpNorm p ∞ I E F₁).toReal ≤ C * N.toReal ∧
          (eLpNorm w₂ ∞ μ).toReal + (mixedLpNorm p ∞ I E F₂).toReal ≤ C * N.toReal := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  let : ENNReal.HolderConjugate q q.conjExponent := ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r.conjExponent := ENNReal.HolderConjugate.conjExponent hr
  obtain ⟨Cb, hCb, hLocal⟩ := Interior.publicWeak_finiteLp_tail_unit_inner_L2_bound
    hd hs hs₁ hds q r q.conjExponent r.conjExponent hq hr hGap'
    lower upper hlower hupper (7 / 9) (by norm_num) (by norm_num)
  let C₁ := upper * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)
  let C₂ := 2 * upper * (((d : ℝ) * (volume : Measure (Space d)).real
    (ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
  have hUp : 0 < upper := hlower.trans_le hupper
  have hUnit : 0 < (volume : Measure (Space d)).real (ball 0 1) := unit_ball_volume_real_pos hd
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ := by dsimp only [C₂]; positivity
  let C := Cb + 2 * C₁ + 2 * C₂ * Cb + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro J I B U D E μ K hK Kp u f T F N hu huZero hT hF F₁ F₂
  let a := -((6 / 9 : ℝ) ^ (2 * s))
  have hI : I = Ioo a 0 := by simp only [I, backwardInterval, zero_sub, a]
  have hPow : (6 / 9 : ℝ) ^ (2 * s) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hs₂.le
  have ha : a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hLen : 0 - a ≤ 1 := by simpa only [a, sub_neg_eq_add, zero_add] using hPow
  have hIJ : I ⊆ J := by rw [hI]; exact Ioo_subset_Ioo (neg_le_neg hPow) le_rfl
  have hB₁ : B ⊆ ball (0 : Space d) 1 := ball_subset_ball (by norm_num)
  have hU₁ : U ⊆ ball (0 : Space d) 1 := ball_subset_ball (by norm_num)
  have hBU : B ⊆ U := ball_subset_ball (by norm_num)
  have huI : IsWeakSolution s K I D u f :=
    IsWeakSolution.restrict_time s K J I D u f hu (hI ▸ isOpen_Ioo) hIJ
  have hZeroI : u =ᵐ[volume.restrict (I ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ le_rfl) huZero
  obtain ⟨hMass, hMassFin⟩ := unit_weak_l2_norm_eq_and_finite Ω hΩ K u f hu huZero
  have hN : N < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hMassFin, hT⟩, hF⟩
  have hTN : T ≤ N := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hFN : F ≤ N := le_add_left le_rfl
  have hT₀ : tailTimeNorm p I s (1 / 2) 0 u ≤ T :=
    eLpNorm_mono_measure _ (Measure.restrict_mono hIJ le_rfl)
  have hTfin := hT₀.trans_lt hT
  have hF₀ := frozen_mixed_source_norm_mono q r hIJ
    (inter_subset_inter_right Ω hB₁) hu.2.2.2.2.1
  have hFfin := hF₀.trans_lt hF
  let M := eLpNorm u ∞ (volume.restrict (I ×ˢ (Ω ∩ U)))
  have hM : M ≤ ENNReal.ofReal Cb * N := by
    have hI7 : I ⊆ backwardInterval s 0 (7 / 9) := backwardInterval_subset
      (sub_le_sub_left (Real.rpow_le_rpow (by norm_num) (by norm_num) hs₂.le) _) le_rfl
    have hSub : I ×ˢ (Ω ∩ U) ⊆ centeredCylinder s univ 0 0 (7 / 9) :=
      Set.prod_mono hI7 (inter_subset_inter_left U (subset_univ Ω))
    have hLoc := hLocal p hp Ω hΩ K hK u f hu huZero hF hT
    rw [hMass] at hLoc
    exact (eLpNorm_mono_measure _ (Measure.restrict_mono hSub le_rfl)).trans hLoc
  have hMfin := hM.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN)
  have hTimeV : (volume : Measure ℝ) I ≤ 1 := by
    rw [hI, Real.volume_Ioo, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hLen
  have hInv : invExponent p ≤ 1 / 2 := by
    have h := ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)
      (ENNReal.inv_le_inv.mpr hp)
    simpa [invExponent] using h
  have hTimeFactor : (0 - a) ^ (1 - invExponent p) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr ha.le) hLen (by linarith only [hInv])
  have hF₁b : mixedLpNorm p ∞ I E F₁ ≤ ENNReal.ofReal C₁ * tailTimeNorm p I s (1 / 2) 0 u :=
    indicatorCutoffSource_mixedLpNorm_le hd hs hK hlower hupper p I Ω hΩ u f huI
  have hF₂b : mixedLpNorm p ∞ I E F₂ ≤ ENNReal.ofReal C₂ * M :=
    patchedCutoff_f2_mixedLpNorm_le_productSup hd hs hK hlower hupper p
      ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp) I hTimeV Ω hΩ u
      (hu.2.2.2.1.mono_measure (Measure.restrict_mono
        (Set.prod_mono hIJ (subset_univ (Ω ∩ U))) le_rfl))
  have hF₁fin := hF₁b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTfin)
  have hF₂fin := hF₂b.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMfin)
  have hRec := patchedCutoff_reconstruction_publicSolution_exists hd hs hs₁ ha hLen Ω hΩ
    hp hK hlower hupper u f (hI ▸ huI) (hI ▸ hZeroI) (hI ▸ hTfin) (hI ▸ hMfin)
  rw [← hI] at hRec
  obtain ⟨w₁, h₁, w₂, h₂, hw₁, hw₂, hv, hSum, hvB, hvFin⟩ := hRec
  obtain ⟨hw₁, hExt₁, _, _, _, _, _, _, hM₁⟩ := hw₁
  obtain ⟨hw₂, hExt₂, _, _, _, _, _, _, hM₂⟩ := hw₂
  let v : SpaceTime d → ℝ := fun z => U.indicator (fun x => u (z.1, x)) z.2 - w₁ z - w₂ z
  have hvZero : v =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono le_rfl (sdiff_subset_sdiff_left hB₁)) hZeroI,
      ae_restrict_mem ((hI.symm ▸ measurableSet_Ioo).prod
        (measurableSet_ball.diff hΩ.measurableSet))]
      with z hz hzM
    have hx := hBU hzM.2.1
    have hExt : z.2 ∉ E := fun h => hzM.2.2 h.1
    have he := hSum z.1 z.2 hx
    change v z = _ at he
    rw [he, hz, Pi.zero_apply, hExt₁ _ _ hExt, hExt₂ _ _ hExt, sub_zero, sub_zero]
  have hN₀ : 0 ≤ N.toReal := ENNReal.toReal_nonneg
  have hMr := real_le_of_enorm_le_ofReal_mul hN hCb.le hM
  have hTr : (tailTimeNorm p I s (1 / 2) 0 u).toReal ≤ N.toReal :=
    ENNReal.toReal_mono hN.ne (hT₀.trans hTN)
  have hFr : (mixedLpNorm q r I E f).toReal ≤ N.toReal :=
    ENNReal.toReal_mono hN.ne (hF₀.trans hFN)
  have hF₁r := (real_le_of_enorm_le_ofReal_mul hTfin hC₁.le hF₁b).trans
    (mul_le_mul_of_nonneg_left hTr hC₁.le)
  have hF₂r := (real_le_of_enorm_le_ofReal_mul hMfin hC₂.le hF₂b).trans
    (mul_le_mul_of_nonneg_left hMr hC₂.le)
  let L₁ := (0 - a) ^ (1 - invExponent p) * C₁ * (tailTimeNorm p I s (1 / 2) 0 u).toReal
  let L₂ := (0 - a) ^ (1 - invExponent p) * C₂ * M.toReal
  have hL₁ : 0 ≤ L₁ := by dsimp only [L₁]; positivity
  have hL₂ : 0 ≤ L₂ := by dsimp only [L₂]; positivity
  have hL₁b : L₁ ≤ C₁ * N.toReal := by
    calc
      _ ≤ C₁ * (tailTimeNorm p I s (1 / 2) 0 u).toReal :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hC₁.le hTimeFactor) ENNReal.toReal_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_left hTr hC₁.le
  have hL₂b : L₂ ≤ (C₂ * Cb) * N.toReal := by
    calc
      _ ≤ C₂ * M.toReal :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hC₂.le hTimeFactor) ENNReal.toReal_nonneg
      _ ≤ _ := by
        rw [mul_assoc C₂ Cb N.toReal]
        exact mul_le_mul_of_nonneg_left hMr hC₂.le
  change eLpNorm w₁ ∞ μ ≤ ENNReal.ofReal L₁ at hM₁
  change eLpNorm w₂ ∞ μ ≤ ENNReal.ofReal L₂ at hM₂
  change eLpNorm v ∞ μ ≤ M + ENNReal.ofReal L₁ + ENNReal.ofReal L₂ at hvB
  have hM₁fin : eLpNorm w₁ ∞ μ < ∞ := hM₁.trans_lt ENNReal.ofReal_lt_top
  have hM₂fin : eLpNorm w₂ ∞ μ < ∞ := hM₂.trans_lt ENNReal.ofReal_lt_top
  have hM₁r : (eLpNorm w₁ ∞ μ).toReal ≤ L₁ := by
    simpa only [ENNReal.toReal_ofReal hL₁] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hM₁
  have hM₂r : (eLpNorm w₂ ∞ μ).toReal ≤ L₂ := by
    simpa only [ENNReal.toReal_ofReal hL₂] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hM₂
  have hvR : (eLpNorm v ∞ μ).toReal ≤ M.toReal + L₁ + L₂ := by
    have hb : M + ENNReal.ofReal L₁ + ENNReal.ofReal L₂ < ∞ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hMfin, ENNReal.ofReal_lt_top⟩,
        ENNReal.ofReal_lt_top⟩
    simpa only [ENNReal.toReal_add hMfin.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hMfin.ne, ENNReal.ofReal_ne_top⟩)
        ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hL₁, ENNReal.toReal_ofReal hL₂] using ENNReal.toReal_mono hb.ne hvB
  refine ⟨w₁, w₂, hw₁, hw₂, hv, fun t x hx => ⟨hExt₁ t x hx, hExt₂ t x hx⟩,
    hvZero, ?_, hN, hvFin, hM₁fin, hM₂fin, hFfin, hF₁fin, hF₂fin, ?_, ?_, ?_⟩
  · intro z hz
    change (v z + w₁ z + w₂ z) = u z
    have he := hSum z.1 z.2 hz
    change v z = u z - w₁ z - w₂ z at he
    rw [he]
    ring
  · exact (add_le_add (hvR.trans (add_le_add (add_le_add hMr hL₁b) hL₂b)) hFr).trans
      (by dsimp only [C]; nlinarith only [hN₀, mul_nonneg hC₁.le hN₀,
        mul_nonneg (mul_nonneg hC₂.le hCb.le) hN₀])
  · exact (add_le_add (hM₁r.trans hL₁b) hF₁r).trans
      (by dsimp only [C]; nlinarith only [hN₀, mul_nonneg hCb.le hN₀,
        mul_nonneg (mul_nonneg hC₂.le hCb.le) hN₀])
  · have hF₂r' : (mixedLpNorm p ∞ I E F₂).toReal ≤ (C₂ * Cb) * N.toReal := by
      simpa only [mul_assoc] using hF₂r
    exact (add_le_add (hM₂r.trans hL₂b) hF₂r').trans
      (by dsimp only [C]; nlinarith only [hN₀, mul_nonneg hCb.le hN₀,
        mul_nonneg hC₁.le hN₀])

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
