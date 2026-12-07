/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NaturalStationaryEquation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelHomogeneousCaccioppoli
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform regional energy for signed natural weak profiles with local
Dirichlet data on an arbitrary open domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

private theorem ndse_positive_part_norm_le (a : ℝ) :
    ‖levelPositivePart 0 a‖ ≤ ‖a‖ := by
  have hmax : max a 0 ≤ |a| := max_le (le_abs_self a) (abs_nonneg a)
  simpa only [Real.norm_eq_abs, levelPositivePart, sub_zero,
    abs_of_nonneg (le_max_right a 0)] using hmax

private theorem ndse_positive_negative_decomposition (a : ℝ) :
    levelPositivePart 0 a + (-1) * levelPositivePart 0 (-a) = a := by
  by_cases ha : 0 ≤ a
  · simp only [levelPositivePart, sub_zero, max_eq_left ha,
      max_eq_right (neg_nonpos.mpr ha), mul_zero, add_zero]
  · have hna : a ≤ 0 := le_of_not_ge ha
    simp only [levelPositivePart, sub_zero, max_eq_right hna,
      max_eq_left (neg_nonneg.mpr hna), neg_one_mul, neg_neg, zero_add]

private theorem ndse_sum_coefficients_bound (A B M T : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    A * M ^ 2 + B * T ^ 2 ≤ (1 + A + B) * (M ^ 2 + T ^ 2) := by
  have hcross : 0 ≤ M ^ 2 + T ^ 2 + A * T ^ 2 + B * M ^ 2 := by positivity
  calc
    _ ≤ A * M ^ 2 + B * T ^ 2 + (M ^ 2 + T ^ 2 + A * T ^ 2 + B * M ^ 2) :=
      le_add_of_nonneg_right hcross
    _ = _ := by ring

private theorem ndse_eLpNorm_two_toReal_sq_eq_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg (fun x => sq_nonneg ‖g x‖)

private theorem ndse_integral_const_Ioo
    (a b c : ℝ) (hab : a < b) :
    (∫ _t in Ioo a b, c) = (b - a) * c := by
  rw [integral_const]
  simp only [smul_eq_mul, Measure.restrict_apply_univ, measureReal_def,
    Real.volume_Ioo]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]

private theorem ndse_tail_large_le_scale
    {s R : ℝ} (hR : 1 ≤ R) (u : SpaceTime d → ℝ) :
    tail s R (0 : Space d) u 0 ≤
      ENNReal.ofReal (R ^ (2 * s)) * tail s 1 (0 : Space d) u 0 := by
  unfold tail
  have hballs : ball (0 : Space d) 1 ⊆ ball 0 R :=
    ball_subset_ball hR
  simp only [Real.one_rpow, ENNReal.ofReal_one, one_mul]
  exact mul_le_mul_of_nonneg_left
    (lintegral_mono_set (compl_subset_compl.mpr hballs))
    (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (R ^ (2 * s)) from bot_le)

private theorem ndse_tail_budget {d : ℕ} {s R Ctail T : ℝ}
    (hR : 0 < R) (hCtail : 0 < Ctail) (u : Space d → ℝ)
    (hTtail : (weightedTailNorm s u).toReal ≤ T) :
    let uST (z : SpaceTime d) := u z.2
    let Q := Ctail * max 1 (R ^ (2 * s)) * max 1 (R ^ (-(d : ℝ)))
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      tail s ρ (0 : Space d) uST 0 < ⊤ ∧
      (tail s ρ (0 : Space d) uST 0).toReal ≤
        Ctail * ρ ^ (-(d : ℝ)) * (weightedTailNorm s u).toReal) →
    (tail s R (0 : Space d) uST 0).toReal ≤ Q * T := by
  intro uST Q hTailAt
  have hQ : 0 < Q := by dsimp [Q]; positivity
  by_cases hRle : R ≤ 1
  · have hsmall := hTailAt R hR hRle
    have hcoef : Ctail * R ^ (-(d : ℝ)) ≤ Q := by
      have hmax1 : 1 ≤ max 1 (R ^ (2 * s)) := le_max_left _ _
      have hmax2 : R ^ (-(d : ℝ)) ≤ max 1 (R ^ (-(d : ℝ))) := le_max_right _ _
      dsimp [Q]
      calc
        Ctail * R ^ (-(d : ℝ)) ≤
            Ctail * max 1 (R ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left hmax2 hCtail.le
        _ ≤ Ctail * max 1 (R ^ (2 * s)) *
            max 1 (R ^ (-(d : ℝ))) := by
          have hfirst : Ctail ≤ Ctail * max 1 (R ^ (2 * s)) := by
            have h := mul_le_mul_of_nonneg_left hmax1 hCtail.le
            simpa only [mul_one] using h
          have hfactor : 0 ≤ max 1 (R ^ (-(d : ℝ))) :=
            le_trans zero_le_one (le_max_left _ _)
          exact mul_le_mul_of_nonneg_right hfirst hfactor
    calc
      _ ≤ Ctail * R ^ (-(d : ℝ)) * (weightedTailNorm s u).toReal := hsmall.2
      _ ≤ Q * (weightedTailNorm s u).toReal :=
        mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg
      _ ≤ Q * T := mul_le_mul_of_nonneg_left hTtail hQ.le
  · have hlarge : 1 ≤ R := le_of_not_ge hRle
    have hone := hTailAt 1 (by norm_num) le_rfl
    have hscale := ndse_tail_large_le_scale (d := d) (s := s) hlarge
      (fun z : SpaceTime d => u z.2)
    have hscaleFinite :
        ENNReal.ofReal (R ^ (2 * s)) *
          tail s 1 (0 : Space d) (fun z : SpaceTime d => u z.2) 0 < ⊤ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hone.1
    have hscaleReal := ENNReal.toReal_mono hscaleFinite.ne hscale
    have hscaleReal' :
        (tail s R (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal ≤
          R ^ (2 * s) *
            (tail s 1 (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal := by
      simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
        (Real.rpow_nonneg hR.le _)] using hscaleReal
    have hcoef : Ctail * R ^ (2 * s) ≤ Q := by
      have hmax1 : R ^ (2 * s) ≤ max 1 (R ^ (2 * s)) := le_max_right _ _
      have hmax2 : 1 ≤ max 1 (R ^ (-(d : ℝ))) := le_max_left _ _
      dsimp [Q]
      calc
        Ctail * R ^ (2 * s) ≤ Ctail * max 1 (R ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hmax1 hCtail.le
        _ = Ctail * max 1 (R ^ (2 * s)) * 1 := by ring
        _ ≤ Ctail * max 1 (R ^ (2 * s)) *
            max 1 (R ^ (-(d : ℝ))) :=
          mul_le_mul_of_nonneg_left hmax2 (by positivity)
    have htailOne :
        (tail s 1 (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal ≤
          Ctail * (weightedTailNorm s u).toReal := by
      simpa only [Real.one_rpow, one_mul, mul_one] using hone.2
    calc
      _ ≤ R ^ (2 * s) *
          (tail s 1 (0 : Space d) (fun z : SpaceTime d => u z.2) 0).toReal :=
        hscaleReal'
      _ ≤ R ^ (2 * s) * (Ctail * (weightedTailNorm s u).toReal) :=
        mul_le_mul_of_nonneg_left htailOne
          (Real.rpow_nonneg hR.le _)
      _ = (Ctail * R ^ (2 * s)) * (weightedTailNorm s u).toReal := by ring
      _ ≤ Q * (weightedTailNorm s u).toReal :=
        mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg
      _ ≤ Q * T := mul_le_mul_of_nonneg_left hTtail hQ.le

private theorem ndse_stationary_norms {d : ℕ} {Lout tailValue : ℝ}
    {Bouter : Set (Space d)} (u : Space d → ℝ) (hucont : Continuous u) (hLout : 0 < Lout) :
    let I := Ioo (0 - Lout) 0
    let uST (z : SpaceTime d) := u z.2
    let mass := ∫ x in Bouter, u x ^ 2
    let tailFun : ℝ → ℝ := fun _ => tailValue
    let tailNorm := eLpNorm tailFun 2 (volume.restrict I)
    let massNorm := eLpNorm (fun z => levelPositivePart 0 (uST z)) 2
      (volume.restrict (I ×ˢ Bouter))
    MemLp uST 2 (volume.restrict (I ×ˢ Bouter)) →
    Integrable (fun z : SpaceTime d => uST z ^ 2) ((volume.restrict I).prod
      (volume.restrict Bouter)) →
    MemLp tailFun 2 (volume.restrict I) →
    massNorm < ⊤ ∧ tailNorm < ⊤ ∧
    massNorm.toReal ^ 2 ≤ Lout * mass ∧ tailNorm.toReal ^ 2 = Lout * tailValue ^ 2 := by
  intro I uST mass tailFun tailNorm massNorm hmassST hmassProductIntegrable htailLp
  have hI : 0 - Lout < 0 := by linarith
  have hIlength : (0 : ℝ) - (0 - Lout) = Lout := by ring
  have hlevelSTmeas : AEStronglyMeasurable
      (fun z : SpaceTime d => levelPositivePart 0 (uST z))
      (volume.restrict (I ×ˢ Bouter)) :=
    ((levelPositivePart_lipschitz 0).continuous.comp
      (hucont.comp continuous_snd)).measurable.aestronglyMeasurable.restrict
  have hmassNormLe : massNorm ≤ eLpNorm uST 2
      (volume.restrict (I ×ˢ Bouter)) :=
    eLpNorm_mono_ae hlevelSTmeas
      (Filter.Eventually.of_forall (fun z => ndse_positive_part_norm_le (uST z)))
  have hrawMassNormIdentity :
      (eLpNorm uST 2 (volume.restrict (I ×ˢ Bouter))).toReal ^ 2 = Lout * mass := by
    rw [ndse_eLpNorm_two_toReal_sq_eq_integral_sq uST hmassST]
    calc
      (∫ z : SpaceTime d, (uST z) ^ 2
          ∂(volume.restrict (I ×ˢ Bouter))) =
        ∫ z : SpaceTime d, (uST z) ^ 2
          ∂((volume.restrict I).prod (volume.restrict Bouter)) := by
            rw [spacetime_restrict_eq_prod I Bouter]
      _ = ∫ t in I, ∫ x in Bouter, (u x) ^ 2 := by
        simpa only [uST] using integral_prod _ hmassProductIntegrable
      _ = ∫ t in I, mass := by
        apply integral_congr_ae
        filter_upwards [] with t
        rfl
      _ = Lout * mass := by
        simpa only [I, hIlength] using ndse_integral_const_Ioo
          (0 - Lout) 0 mass hI
  have hmassNormIdentity : massNorm.toReal ^ 2 ≤ Lout * mass := by
    have hrealLe := ENNReal.toReal_mono (MemLp.eLpNorm_lt_top hmassST).ne hmassNormLe
    have hsquare := (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2 hrealLe
    exact hsquare.trans_eq hrawMassNormIdentity
  have htailNormIdentity : tailNorm.toReal ^ 2 = Lout * tailValue ^ 2 := by
    rw [ndse_eLpNorm_two_toReal_sq_eq_integral_sq tailFun htailLp]
    simpa only [tailFun, I, hIlength] using ndse_integral_const_Ioo
      (0 - Lout) 0 (tailValue ^ 2) hI
  exact ⟨lt_of_le_of_lt hmassNormLe hmassST.eLpNorm_lt_top, htailLp.eLpNorm_lt_top,
    hmassNormIdentity, htailNormIdentity⟩

private theorem ndse_stationary_energy_budget
    (d : ℕ) {s R Cacc Q V M T mass tailValue : ℝ} {massNorm tailNorm E : ℝ≥0∞}
    (hR : 0 < R) (hCacc : 0 < Cacc) (hQ : 0 < Q)
    (hV : 0 ≤ V) (hT : 0 ≤ T) (htailReal : 0 ≤ tailValue)
    (hmassBound : mass ≤ V * M ^ 2) (htailValueBound : tailValue ≤ Q * T) :
    let Rout := 2 * R
    let Lin := R ^ (2 * s)
    let Lout := Rout ^ (2 * s)
    let Linner := (Rout / 2) ^ (2 * s)
    let Ih := Ioo (0 - Linner) 0
    let A := (Cacc * (Rout ^ (-2 * s) * Lout) / Lin) * V
    let B := (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin) * Q ^ 2
    let C := 1 + A + B
    let massTerm := ENNReal.ofReal (Rout ^ (-2 * s)) * massNorm ^ 2
    let tailTerm := ENNReal.ofReal (Rout ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2
    let rhs := ENNReal.ofReal Cacc * (massTerm + tailTerm)
    massNorm < ⊤ → tailNorm < ⊤ →
    massNorm.toReal ^ 2 ≤ Lout * mass → tailNorm.toReal ^ 2 = Lout * tailValue ^ 2 →
    (∫⁻ _ : ℝ in Ih, E) ≤ rhs →
    E < ⊤ ∧ E.toReal ≤ C * (M ^ 2 + T ^ 2) := by
  intro Rout Lin Lout Linner Ih A B C massTerm tailTerm rhs
    hmassNormFinite htailNormFinite hmassNormIdentity htailNormIdentity henergyPart'
  have hRout : 0 < Rout := by dsimp [Rout]; positivity
  have hLin : 0 < Lin := Real.rpow_pos_of_pos hR _
  have hLout : 0 < Lout := Real.rpow_pos_of_pos hRout _
  have hLinner : 0 < Linner := Real.rpow_pos_of_pos (by positivity) _
  have hIhlength : (0 : ℝ) - (0 - Linner) = Linner := by ring
  have hRin : Rout / 2 = R := by dsimp [Rout]; ring
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have henergyIntegral :
      (∫⁻ t in Ih, E) =
          ENNReal.ofReal Linner * E := by
    rw [lintegral_const]
    dsimp only [Ih]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, hIhlength]
    rw [mul_comm]
  have hmassTermFinite : massTerm < ⊤ := by
    dsimp [massTerm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hmassNormFinite)
  have htailTermFinite : tailTerm < ⊤ := by
    dsimp [tailTerm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top htailNormFinite)
  have hsumFinite : massTerm + tailTerm < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hmassTermFinite, htailTermFinite⟩
  have hrhsFinite : rhs < ⊤ := by
    dsimp [rhs]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsumFinite
  have henergyIntegralLe :
      ENNReal.ofReal Linner * E ≤ rhs := by
    rw [← henergyIntegral]
    exact henergyPart'
  have hLinEq : Linner = Lin := by
    change (Rout / 2) ^ (2 * s) = R ^ (2 * s)
    rw [hRin]
  have henergyFinite : E < ⊤ := by
    have hfinite :
        (∫⁻ _ in Ih, E) < ⊤ :=
      lt_of_le_of_lt (by rw [henergyIntegral]; exact henergyIntegralLe) hrhsFinite
    rw [henergyIntegral] at hfinite
    exact ENNReal.lt_top_of_mul_ne_top_right hfinite.ne
      (ne_of_gt (ENNReal.ofReal_pos.mpr hLinner))
  have hrealENN :
      (ENNReal.ofReal Linner * E).toReal ≤
        rhs.toReal := by
    apply ENNReal.toReal_mono hrhsFinite.ne
    exact henergyIntegralLe
  have hreal :
      Linner * E.toReal ≤
        Cacc * (Rout ^ (-2 * s) * massNorm.toReal ^ 2 +
          Rout ^ ((d : ℝ) - 2 * s) * tailNorm.toReal ^ 2) := by
    simpa only [rhs, massTerm, tailTerm,
      ENNReal.toReal_mul,
      ENNReal.toReal_add hmassTermFinite.ne htailTermFinite.ne,
      ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hRout.le _),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hRout.le _),
      ENNReal.toReal_ofReal hCacc.le,
      ENNReal.toReal_ofReal hLin.le, hLinEq] using hrealENN
  rw [htailNormIdentity] at hreal
  have hmassTermLe : Rout ^ (-2 * s) * massNorm.toReal ^ 2 ≤
      Rout ^ (-2 * s) * (Lout * mass) :=
    mul_le_mul_of_nonneg_left hmassNormIdentity (Real.rpow_nonneg hRout.le _)
  have hrealBound :
      Linner * E.toReal ≤
      Cacc * (Rout ^ (-2 * s) * (Lout * mass) +
        Rout ^ ((d : ℝ) - 2 * s) * (Lout * tailValue ^ 2)) :=
    hreal.trans (mul_le_mul_of_nonneg_left
      (add_le_add hmassTermLe le_rfl) hCacc.le)
  have henergyBound :
      E.toReal ≤
        (Cacc * (Rout ^ (-2 * s) * Lout) / Lin) * mass +
          (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin) * tailValue ^ 2 := by
    have hreal' : Lin * E.toReal ≤
        Cacc * (Rout ^ (-2 * s) * (Lout * mass) +
          Rout ^ ((d : ℝ) - 2 * s) * (Lout * tailValue ^ 2)) := by
      simpa only [hLinEq, mul_comm, mul_left_comm, mul_assoc] using hrealBound
    have hdiv :
        E.toReal ≤
          (Cacc * (Rout ^ (-2 * s) * (Lout * mass) +
            Rout ^ ((d : ℝ) - 2 * s) * (Lout * tailValue ^ 2))) / Lin := by
      apply (le_div_iff₀ hLin).2
      calc
        E.toReal * Lin = Lin * E.toReal := by ring
        _ ≤ _ := hreal'
    calc
      _ ≤ (Cacc * (Rout ^ (-2 * s) * (Lout * mass) +
          Rout ^ ((d : ℝ) - 2 * s) * (Lout * tailValue ^ 2))) / Lin := hdiv
      _ = (Cacc * (Rout ^ (-2 * s) * Lout) / Lin) * mass +
          (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin) * tailValue ^ 2 := by
        field_simp [ne_of_gt hLin]
  have htailValueSq : tailValue ^ 2 ≤ Q ^ 2 * T ^ 2 := by
    have hproduct :
        0 ≤ (Q * T - tailValue) * (Q * T + tailValue) :=
      mul_nonneg (sub_nonneg.mpr htailValueBound) (by positivity)
    nlinarith [hproduct]
  have henergyFinal :
      E.toReal ≤ C *
        (M ^ 2 + T ^ 2) := by
    have hcoefA : 0 ≤ Cacc * (Rout ^ (-2 * s) * Lout) / Lin := by positivity
    have hcoefB : 0 ≤ Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin :=
      by positivity
    have hmassTerm :
        (Cacc * (Rout ^ (-2 * s) * Lout) / Lin) * mass ≤ A * M ^ 2 := by
      dsimp [A]
      calc
        _ ≤ (Cacc * (Rout ^ (-2 * s) * Lout) / Lin) * (V * M ^ 2) :=
          mul_le_mul_of_nonneg_left hmassBound hcoefA
        _ = (Cacc * (Rout ^ (-2 * s) * Lout) / Lin * V) * M ^ 2 := by ring
    have htailTerm :
        (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin) * tailValue ^ 2 ≤
          B * T ^ 2 := by
      dsimp [B]
      calc
        _ ≤ (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin) *
            (Q ^ 2 * T ^ 2) := mul_le_mul_of_nonneg_left htailValueSq hcoefB
        _ = (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin * Q ^ 2) *
            T ^ 2 := by ring
    calc
      _ ≤ (Cacc * (Rout ^ (-2 * s) * Lout) / Lin) * mass +
          (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin) * tailValue ^ 2 :=
        henergyBound
      _ ≤ A * M ^ 2 + B * T ^ 2 := add_le_add hmassTerm htailTerm
      _ ≤ C * (M ^ 2 + T ^ 2) := by
        dsimp only [C]
        exact ndse_sum_coefficients_bound A B M T hA hB
  exact ⟨henergyFinite, henergyFinal⟩

/-- Caccioppoli controls the positive part from the local natural Dirichlet
weak equation on an arbitrary open set. -/
private theorem ndse_positive_part_uniform_energy_exists
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ x ∈ ball (0 : Space d) (2 * R) \ Ω, u x = 0) →
        (∀ L : ℝ, 0 < L →
          MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
        weightedTailNorm s u < ⊤ →
        (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) (2 * R)),
          energyForm (fun _ : ℝ => K0) 0 u
            (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
          (∀ x ∈ ball (0 : Space d) (4 * R), |u x| ≤ M) →
          (weightedTailNorm s u).toReal ≤ T →
          fractionalEnergy s (ball (0 : Space d) R) (ball 0 R)
            (fun x => levelPositivePart 0 (u x)) < ⊤ ∧
          (fractionalEnergy s (ball (0 : Space d) R) (ball 0 R)
            (fun x => levelPositivePart 0 (u x))).toReal ≤
            C * (M ^ 2 + T ^ 2) := by
  obtain ⟨Cacc, hCacc, hCaccioppoli⟩ :=
    publicWeak_zero_ballCutoff_positiveLevel_caccioppoli_sq_finiteTail
      hd hs0 hs1 lower upper hlower hupper
  obtain ⟨Ctail, hCtail, hTailComparisons⟩ :=
    weighted_tail_local_mass_and_tail_comparisons_exists hd hs0
  let Rout : ℝ := 2 * R
  let Lin : ℝ := R ^ (2 * s)
  let Lout : ℝ := Rout ^ (2 * s)
  let V : ℝ := (volume (ball (0 : Space d) Rout)).toReal
  let Q : ℝ := Ctail * max 1 (R ^ (2 * s)) * max 1 (R ^ (-(d : ℝ)))
  let A : ℝ := (Cacc * (Rout ^ (-2 * s) * Lout) / Lin) * V
  let B : ℝ := (Cacc * (Rout ^ ((d : ℝ) - 2 * s) * Lout) / Lin) * Q ^ 2
  let C : ℝ := 1 + A + B
  have hRout : 0 < Rout := by dsimp [Rout]; positivity
  have hLin : 0 < Lin := by dsimp [Lin]; exact Real.rpow_pos_of_pos hR _
  have hLout : 0 < Lout := by dsimp [Lout]; exact Real.rpow_pos_of_pos hRout _
  have hQ : 0 < Q := by
    dsimp [Q]
    positivity
  have hV : 0 ≤ V := by
    dsimp [V]
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K0 hK u hucont huzero huLocal huTail hform M T hM hT hMball hTtail
  have huAe : AEMeasurable u volume := hucont.measurable.aemeasurable
  obtain ⟨hUnitIntegrable, hUnitMass, hTailAt⟩ :=
    hTailComparisons u huAe huTail
  have hTailR := ndse_tail_budget hR hCtail u hTtail
    (fun ρ hρ hρ₁ => ⟨(hTailAt (0 : Space d) (by simp) ρ hρ hρ₁).1,
      (hTailAt (0 : Space d) (by simp) ρ hρ hρ₁).2.1⟩)
  let D : Set (Space d) := Ω ∩ ball (0 : Space d) Rout
  let Bouter : Set (Space d) := ball (0 : Space d) Rout
  let Binner : Set (Space d) := ball (0 : Space d) (Rout / 2)
  let Louter : ℝ := Rout ^ (2 * s)
  let Linner : ℝ := (Rout / 2) ^ (2 * s)
  let I : Set ℝ := Ioo (0 - Louter) 0
  let Ih : Set ℝ := Ioo (0 - Linner) 0
  let uST : SpaceTime d → ℝ := fun z => u z.2
  let mass : ℝ := ∫ x in Bouter, u x ^ 2
  let tailValue : ℝ :=
    (tail s (Rout / 2) (0 : Space d) uST 0).toReal
  let massNorm : ℝ≥0∞ :=
    eLpNorm (fun z : SpaceTime d => levelPositivePart 0 (uST z)) 2
      (volume.restrict (I ×ˢ Bouter))
  let tailFun : ℝ → ℝ := fun _ => tailValue
  let tailNorm : ℝ≥0∞ := eLpNorm tailFun 2 (volume.restrict I)
  let massTerm : ℝ≥0∞ :=
    ENNReal.ofReal (Rout ^ (-2 * s)) * massNorm ^ 2
  let tailTerm : ℝ≥0∞ :=
    ENNReal.ofReal (Rout ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2
  let rhs : ℝ≥0∞ := ENNReal.ofReal Cacc * (massTerm + tailTerm)
  have hLouter : 0 < Louter := by dsimp [Louter]; exact Real.rpow_pos_of_pos hRout _
  have hLinner : 0 < Linner := by
    dsimp [Linner]
    exact Real.rpow_pos_of_pos (by nlinarith [hRout]) _
  have hI : 0 - Louter < 0 := by linarith
  have hIlength : (0 : ℝ) - (0 - Louter) = Louter := by ring
  have hIhlength : (0 : ℝ) - (0 - Linner) = Linner := by ring
  have hRin : Rout / 2 = R := by dsimp [Rout]; ring
  have hBinner : Binner = ball (0 : Space d) R := by
    dsimp [Binner]
    rw [hRin]
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hDopen : IsOpen D := by
    dsimp [D]
    exact hΩ.inter isOpen_ball
  have hDbounded : Bornology.IsBounded D := by
    dsimp [D, Bouter]
    exact Metric.isBounded_ball.subset inter_subset_right
  have hformD : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) = 0 :=
    hform
  have hstationary :=
    natural_stationary_isWeakSolution_of_energyForm_eq_zero
      hd hs0 hs1 hlower hupper K0 hK u hucont huLocal huTail D hDopen hDbounded hformD
  have hweak : IsWeakSolution s (fun _ : ℝ => K0) I D uST 0 := by
    exact hstationary (0 - Louter) 0 hI
  have hzeroOuter :
      uST =ᵐ[volume.restrict (I ×ˢ (Bouter \ Ω))] 0 := by
    apply ae_restrict_of_forall_mem
    · exact measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet)
    · intro z hz
      rcases z with ⟨t, x⟩
      have hx : x ∈ Bouter \ Ω := hz.2
      have hx' : x ∈ ball (0 : Space d) (2 * R) \ Ω := by
        simpa only [Rout] using hx
      simp [uST, huzero x hx']
  have hmassLocal := huLocal Rout hRout
  have hmassLp : MemLp u 2 (volume.restrict Bouter) := hmassLocal.2.1
  have hmassST : MemLp uST 2 (volume.restrict (I ×ˢ Bouter)) := by
    rw [spacetime_restrict_eq_prod I Bouter]
    exact hmassLp.comp_snd (volume.restrict I)
  have hmassProductIntegrable :
      Integrable (fun z : SpaceTime d => (uST z) ^ 2)
        ((volume.restrict I).prod (volume.restrict Bouter)) := by
    simpa only [Real.norm_eq_abs, sq_abs, spacetime_restrict_eq_prod I Bouter] using
      hmassST.integrable_sq
  have hmassIntegrable : Integrable (fun x : Space d => u x ^ 2)
      (volume.restrict Bouter) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hmassLp.integrable_sq
  have hmassBound : mass ≤ V * M ^ 2 := by
    have hpoint : ∀ᵐ x ∂volume.restrict Bouter, u x ^ 2 ≤ M ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx4 : x ∈ ball (0 : Space d) (4 * R) :=
        ball_subset_ball (by dsimp [Rout]; nlinarith [hR]) hx
      have hxM := hMball x hx4
      have hsquare : |u x| ^ 2 ≤ M ^ 2 :=
        (sq_le_sq₀ (abs_nonneg (u x)) hM).2 hxM
      simpa only [sq_abs] using hsquare
    have hconst : Integrable (fun _ : Space d => M ^ 2)
        (volume.restrict Bouter) := integrableOn_const measure_ball_lt_top.ne
    calc
      mass ≤ ∫ x in Bouter, M ^ 2 := integral_mono_ae hmassIntegrable hconst hpoint
      _ = V * M ^ 2 := by
        dsimp [mass, V, Bouter]
        simp only [integral_const, smul_eq_mul,
          Measure.restrict_apply_univ, measureReal_def]
  have htailFinite : tail s (Rout / 2) 0 uST 0 < ⊤ := by
    rw [hRin]
    by_cases hRle : R ≤ 1
    · exact (hTailAt (0 : Space d) (by simp) R hR hRle).1
    · exact tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 huTail 0 R hR
  have htailReal : 0 ≤ tailValue := by dsimp [tailValue]; positivity
  have htailNormAsConst :
      (fun t : ℝ => (tail s (Rout / 2) 0 uST t).toReal) = tailFun := by
    funext t
    rfl
  have htailLp : MemLp tailFun 2 (volume.restrict I) := memLp_const tailValue
  have htailLpActual :
      MemLp (fun t => (tail s (Rout / 2) 0 uST t).toReal) 2
        (volume.restrict I) := by
    rw [htailNormAsConst]
    exact htailLp
  have hacc := hCaccioppoli 0 (0 : Space d) Rout hRout Ω hΩ
    (fun _ : ℝ => K0) hK uST hweak hzeroOuter htailLpActual 0 le_rfl
  have henergyPart :=
    (le_add_of_nonneg_left (show (0 : ℝ≥0∞) ≤ _ from bot_le)).trans hacc
  rw [htailNormAsConst] at henergyPart
  have henergyPart' :
      (∫⁻ t in Ih, fractionalEnergy s Binner Binner
        (fun x => levelPositivePart 0 (u x))) ≤ rhs := by
    simpa only [rhs, massTerm, tailTerm, massNorm, tailNorm, I, Ih, Bouter,
      Binner, Louter, Linner, Rout, uST, tailFun, mass, tailValue] using henergyPart
  obtain ⟨hmassNormFinite, htailNormFinite, hmassNormIdentity, htailNormIdentity⟩ :=
    ndse_stationary_norms u hucont hLout hmassST hmassProductIntegrable htailLp
  have htailValueBound : tailValue ≤ Q * T := by
    dsimp [tailValue]
    rw [hRin]
    exact hTailR
  have hResult := ndse_stationary_energy_budget d (s := s) hR hCacc hQ hV hT htailReal
    (E := fractionalEnergy s Binner Binner (fun x => levelPositivePart 0 (u x)))
    hmassBound htailValueBound hmassNormFinite htailNormFinite hmassNormIdentity
    htailNormIdentity henergyPart'
  simpa only [hBinner] using hResult

/-- A signed natural profile with local zero exterior data on any open domain
has a uniform regional energy bound on a smaller centered ball. -/
theorem natural_dirichlet_signed_uniform_regional_energy_bound_exists
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K0 : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ x ∈ ball (0 : Space d) (2 * R) \ Ω, u x = 0) →
        (∀ L : ℝ, 0 < L →
          MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u) →
        weightedTailNorm s u < ⊤ →
        (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) (2 * R)),
          energyForm (fun _ : ℝ => K0) 0 u
            (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ (M T : ℝ), 0 ≤ M → 0 ≤ T →
          (∀ x ∈ ball (0 : Space d) (4 * R), |u x| ≤ M) →
          (weightedTailNorm s u).toReal ≤ T →
          fractionalEnergy s (ball (0 : Space d) R) (ball 0 R) u < ⊤ ∧
          (fractionalEnergy s (ball (0 : Space d) R) (ball 0 R) u).toReal ≤
            C * (M ^ 2 + T ^ 2) := by
  obtain ⟨Cpos, hCpos, hpositive⟩ :=
    ndse_positive_part_uniform_energy_exists hd hs0 hs1 hlower hupper R hR
  refine ⟨4 * Cpos, mul_pos (by norm_num) hCpos, ?_⟩
  intro Ω hΩ K0 hK u hucont huzero huLocal huTail hform M T hM hT hMball hTtail
  have hpos := hpositive Ω hΩ K0 hK u hucont huzero huLocal huTail hform
    M T hM hT hMball hTtail
  let negU : Space d → ℝ := fun x => -u x
  have hnegCont : Continuous negU := hucont.neg
  have hcombo := natural_local_energy_linear_combination u u hucont hucont
    huLocal huLocal huTail huTail (-1) 0
  have hnegLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) negU := by
    simpa only [negU, neg_one_mul, zero_mul, add_zero] using hcombo.2.1
  have hnegTailEq : weightedTailNorm s negU = weightedTailNorm s u := by
    simp only [negU, weightedTailNorm, abs_neg]
  have hnegTail : weightedTailNorm s negU < ⊤ := by
    rw [hnegTailEq]
    exact huTail
  have hnegZero :
      ∀ x ∈ ball (0 : Space d) (2 * R) \ Ω, negU x = 0 := by
    intro x hx
    change -u x = 0
    rw [huzero x hx, neg_zero]
  let D : Set (Space d) := Ω ∩ ball (0 : Space d) (2 * R)
  have hDb : Bornology.IsBounded D :=
    Metric.isBounded_ball.subset inter_subset_right
  have hDm : MeasurableSet D := hΩ.measurableSet.inter measurableSet_ball
  have hnegForm : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K0) 0 negU
        (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    have hlin := natural_energyForm_linear_combination hd hs0 hK hlower hupper 0
      u u hucont hucont huLocal huLocal huTail huTail D hDb hDm p (-1) 0
    simpa only [negU, neg_one_mul, zero_mul, add_zero, hform p, mul_zero,
      neg_zero] using hlin
  have hnegM : ∀ x ∈ ball (0 : Space d) (4 * R), |negU x| ≤ M := by
    intro x hx
    simpa only [negU, abs_neg] using hMball x hx
  have hnegT : (weightedTailNorm s negU).toReal ≤ T := by
    rw [hnegTailEq]
    exact hTtail
  have hneg := hpositive Ω hΩ K0 hK negU hnegCont hnegZero hnegLocal hnegTail
    hnegForm M T hM hT hnegM hnegT
  let E : Set (Space d) := ball (0 : Space d) R
  let up : Space d → ℝ := fun x => levelPositivePart 0 (u x)
  let um : Space d → ℝ := fun x => levelPositivePart 0 (negU x)
  have hpFinite : fractionalEnergy s E E up < ⊤ := hpos.1
  have hmFinite : fractionalEnergy s E E um < ⊤ := hneg.1
  have hpBound : (fractionalEnergy s E E up).toReal ≤ Cpos * (M ^ 2 + T ^ 2) :=
    hpos.2
  have hmBound : (fractionalEnergy s E E um).toReal ≤ Cpos * (M ^ 2 + T ^ 2) :=
    hneg.2
  have hdecomp : (fun x => up x + (-1) * um x) = u := by
    funext x
    exact ndse_positive_negative_decomposition (u x)
  have hupMeas : Measurable up :=
    ((levelPositivePart_lipschitz 0).continuous.comp hucont).measurable
  have hmEnergy : fractionalEnergy s E E (fun x => (-1) * um x) =
      fractionalEnergy s E E um := by
    simpa only [neg_one_sq, ENNReal.ofReal_one, one_mul] using
      fractionalEnergy_smul s (-1) E E um
  have hsum := fractionalEnergy_add_le s E E
    (v := up) (w := fun x => (-1) * um x) hupMeas
  rw [hdecomp, hmEnergy] at hsum
  have htwoFinite : (2 : ℝ≥0∞) < ⊤ := by norm_num
  have hpTermFinite : 2 * fractionalEnergy s E E up < ⊤ :=
    ENNReal.mul_lt_top htwoFinite hpFinite
  have hmTermFinite : 2 * fractionalEnergy s E E um < ⊤ :=
    ENNReal.mul_lt_top htwoFinite hmFinite
  have hsumFinite : 2 * fractionalEnergy s E E up +
      2 * fractionalEnergy s E E um < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hpTermFinite, hmTermFinite⟩
  have huFinite : fractionalEnergy s E E u < ⊤ := hsum.trans_lt hsumFinite
  have hsumReal := ENNReal.toReal_mono hsumFinite.ne hsum
  have htwoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  simp only [ENNReal.toReal_add hpTermFinite.ne hmTermFinite.ne,
    ENNReal.toReal_mul, htwoReal] at hsumReal
  refine ⟨huFinite, ?_⟩
  calc
    (fractionalEnergy s E E u).toReal ≤
        2 * (fractionalEnergy s E E up).toReal +
          2 * (fractionalEnergy s E E um).toReal := hsumReal
    _ ≤ 2 * (Cpos * (M ^ 2 + T ^ 2)) +
        2 * (Cpos * (M ^ 2 + T ^ 2)) :=
      add_le_add (mul_le_mul_of_nonneg_left hpBound (by norm_num))
        (mul_le_mul_of_nonneg_left hmBound (by norm_num))
    _ = (4 * Cpos) * (M ^ 2 + T ^ 2) := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
