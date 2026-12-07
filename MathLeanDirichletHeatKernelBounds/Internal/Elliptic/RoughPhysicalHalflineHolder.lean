/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughUnitHalflineHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineRepresentativeDilation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalflineWeightedBudgetDilation
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.PhysicalRoughHalflineData
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The physical one-dimensional estimate for regional weak solutions with finite weighted mass. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal

private theorem physical_halfline_coefficient {s c R C A N W G F : ℝ}
    (hc : 0 < c) (hR : 0 < R) (hC : 0 ≤ C) (hW : 0 ≤ W) (hF : 0 ≤ F)
    (hN : N ≤ A * W) (hG : G ≤ (c * R) ^ (2 * s) * F) :
    (c * R) ^ (-s) * (C * (N + G)) ≤
      (c ^ (-s) * C * max A (c ^ (2 * s))) * R ^ (-s) * (W + R ^ (2 * s) * F) := by
  rw [Real.mul_rpow hc.le hR.le, mul_assoc] at hG
  have hRF := mul_nonneg (Real.rpow_nonneg hR.le (2 * s)) hF
  have hsum : N + G ≤ max A (c ^ (2 * s)) * (W + R ^ (2 * s) * F) := by
    rw [mul_add]
    exact add_le_add (hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW))
      (hG.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRF))
  rw [Real.mul_rpow hc.le hR.le]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hC)
    (mul_nonneg (Real.rpow_nonneg hc.le _) (Real.rpow_nonneg hR.le _))).trans_eq (by ring)

/-- Buffered full-cap identities give a representative of order `s` on the closed
observation interval. The physical source scales by `R^(2s)`. -/
theorem rough_forced_halfline_interval_holder_exists_of_buffered_tests {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      (∀ t, k (-t) = k t) →
      (∀ t : ℝ, t ≠ 0 →
        ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
        k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))) →
      ∀ R : ℝ, 0 < R → ∀ v g : ℝ → ℝ, AEMeasurable v (volume : Measure ℝ) →
      MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))) →
      (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 →
      MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (let I := Ioo (0 : ℝ) (2 * R)
       ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
        (∀ x, 0 ≤ φ x) →
        (∀ x ∉ Ioo (0 : ℝ) ((3 / 2 : ℝ) * R), φ x = 0) →
        IntegrableOn (fun z : ℝ × ℝ =>
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal)
          (Iᶜ ×ˢ Iᶜ)ᶜ volume →
        IntegrableOn (fun x => g x * φ x) I volume →
        (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
          ∫ t in I, g t * φ t) →
      ∃ w : ℝ → ℝ, ContinuousOn w (Ioo (-R) R) ∧
        v =ᵐ[volume.restrict (Ioo (-R) R)] w ∧ (∀ t ≤ 0, w t = 0) ∧
        ∀ x y : ℝ, x ∈ Icc 0 R → y ∈ Icc 0 R →
          |w x - w y| ≤ C * R ^ (-s) * (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
            R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) +
            R ^ (2 * s) * (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal) *
              |x - y| ^ s := by
  obtain ⟨Cu, hCu, unit⟩ := rough_unit_halfline_holder_representative_exists hs hs₁ hlower hupper
  let c : ℝ := 3 / 2
  have hc : 0 < c := by norm_num [c]
  let A := c⁻¹ * (1 + c) ^ (1 + 2 * s)
  have hA : 0 < A := mul_pos (inv_pos.mpr hc) (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨c ^ (-s) * Cu * max A (c ^ (2 * s)),
    mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) hCu) (hA.trans_le (le_max_left _ _)), ?_⟩
  intro k hk heven hell R hR v g hv hL2 henergy htail hzero hg hweak
  let a := c * R
  have ha : 0 < a := mul_pos hc hR
  let U (x : Space 1) := v (a * x 0)
  let Q := R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
    R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s))
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  obtain ⟨hfin, hmass⟩ := rough_halfline_weighted_budget_dilation hs hR hc hv hzero htail
  let K (x y : Space 1) := ENNReal.ofReal (a ^ (1 + 2 * s)) * k (a * x 0 - a * y 0)
  let G (x : Space 1) := a ^ (2 * s) * ((2 : ℝ)⁻¹ * g (a * x 0))
  obtain ⟨hK, htrans, hU, hEU, hUZ, hG, hgnorm, hform⟩ :=
    raw_forced_halfline_physical_to_unit_data_of_buffered_tests hs hR hlower hupper k hk heven hell
      v g hv hL2 henergy htail hzero hg hweak
  obtain ⟨W, hW, heq, hz, hp⟩ := unit K hK htrans U hU hEU hfin hUZ G hG hform
  obtain ⟨w, hw, hvw, hwz, hpair⟩ := halfline_holder_representative_dilation ha v W hW heq hz hp
  have hRsmall : Ioo (-R) R ⊆ Ioo (-a) a := by
    apply Ioo_subset_Ioo <;> dsimp [a, c] <;> linarith
  refine ⟨w, hw.mono hRsmall, ae_restrict_of_ae_restrict_of_subset hRsmall hvw, hwz, ?_⟩
  intro x y hx hy
  have hrad : (2 / 3 : ℝ) * a = R := by dsimp [a, c]; ring
  rw [hrad] at hpair
  have hcoef := physical_halfline_coefficient (s := s) (C := Cu) (A := A)
    hc hR hCu.le hQ ENNReal.toReal_nonneg hmass hgnorm
  exact (hpair x y hx hy).trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (abs_nonneg _)
    _))

/-- The original full-cap weak identity supplies the buffered tests used by the
physical estimate. The estimate proof only uses tests supported in `(0,3R/2)`. -/
theorem rough_forced_halfline_interval_holder_exists {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      (∀ t, k (-t) = k t) →
      (∀ t : ℝ, t ≠ 0 →
        ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
        k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))) →
      ∀ R : ℝ, 0 < R → ∀ v g : ℝ → ℝ, AEMeasurable v (volume : Measure ℝ) →
      MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))) →
      (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 →
      MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (let I := Ioo (0 : ℝ) (2 * R)
       ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
        (∀ x, 0 ≤ φ x) → (∀ x ∉ I, φ x = 0) →
        (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
          ∫ t in I, g t * φ t) →
      ∃ w : ℝ → ℝ, ContinuousOn w (Ioo (-R) R) ∧
        v =ᵐ[volume.restrict (Ioo (-R) R)] w ∧ (∀ t ≤ 0, w t = 0) ∧
        ∀ x y : ℝ, x ∈ Icc 0 R → y ∈ Icc 0 R →
          |w x - w y| ≤ C * R ^ (-s) * (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
            R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) +
            R ^ (2 * s) * (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal) *
              |x - y| ^ s := by
  obtain ⟨C, hC, hcore⟩ :=
    rough_forced_halfline_interval_holder_exists_of_buffered_tests hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro k hk heven hell R hR v g hv hL2 henergy htail hzero hg hweak
  apply hcore k hk heven hell R hR v g hv hL2 henergy htail hzero hg
  intro I φ hφ hE hpos hsup hpair hsource
  have hsmall : Ioo (0 : ℝ) ((3 / 2 : ℝ) * R) ⊆ Ioo (0 : ℝ) (2 * R) := by
    apply Ioo_subset_Ioo le_rfl
    nlinarith [hR]
  exact hweak φ hφ hE hpos (fun x hxI => hsup x (fun hxsmall => hxI (hsmall hxsmall)))

/-- The local weak formulation on every smaller cap supplies the exact buffered
full-cap identities consumed by the physical proof. -/
theorem rough_forced_halfline_interval_holder_exists_of_localized_tests
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      (∀ t, k (-t) = k t) →
      (∀ t : ℝ, t ≠ 0 →
        ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
        k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))) →
      ∀ R : ℝ, 0 < R → ∀ v g : ℝ → ℝ, AEMeasurable v (volume : Measure ℝ) →
      MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))) →
      (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 →
      MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (∀ r : ℝ, 0 < r → r < 2 * R →
        let J := Ioo (0 : ℝ) r
        ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
          (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
            ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
          (∀ x, 0 ≤ φ x) → (∀ x ∉ J, φ x = 0) →
          IntegrableOn (fun z : ℝ × ℝ =>
            (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal)
            (Jᶜ ×ˢ Jᶜ)ᶜ volume →
          IntegrableOn (fun x => g x * φ x) J volume →
          (∫ z : ℝ × ℝ in (Jᶜ ×ˢ Jᶜ)ᶜ,
            (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
            ∫ t in J, g t * φ t) →
      ∃ w : ℝ → ℝ, ContinuousOn w (Ioo (-R) R) ∧
        v =ᵐ[volume.restrict (Ioo (-R) R)] w ∧ (∀ t ≤ 0, w t = 0) ∧
        ∀ x y : ℝ, x ∈ Icc 0 R → y ∈ Icc 0 R →
          |w x - w y| ≤ C * R ^ (-s) * (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
            R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) +
            R ^ (2 * s) * (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal) *
              |x - y| ^ s := by
  obtain ⟨C, hC, hcore⟩ :=
    rough_forced_halfline_interval_holder_exists_of_buffered_tests hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro k hk heven hell R hR v g hv hL2 henergy htail hzero hg hweak
  apply hcore k hk heven hell R hR v g hv hL2 henergy htail hzero hg
  intro I φ hφ hE hpos hsup hpair hsource
  let J : Set ℝ := Ioo (0 : ℝ) ((3 / 2 : ℝ) * R)
  let A : Set (ℝ × ℝ) := (Iᶜ ×ˢ Iᶜ)ᶜ
  let B : Set (ℝ × ℝ) := (Jᶜ ×ˢ Jᶜ)ᶜ
  let pair (z : ℝ × ℝ) :=
    (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal
  have ha : 0 < (3 / 2 : ℝ) * R := by positivity
  have ha_lt : (3 / 2 : ℝ) * R < 2 * R := by nlinarith [hR]
  have hJI : J ⊆ I := Ioo_subset_Ioo le_rfl ha_lt.le
  have hBA : B ⊆ A := by
    intro z hz hout
    have hzI : z ∈ Iᶜ ×ˢ Iᶜ := hout
    exact hz ⟨fun hx => hzI.1 (hJI hx), fun hy => hzI.2 (hJI hy)⟩
  have hA : MeasurableSet A := (measurableSet_Ioo.compl.prod measurableSet_Ioo.compl).compl
  have hcut : (∫ z in A, pair z) = ∫ z in B, pair z := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hA hBA ?_
    intro z hz
    have hout : z ∈ Jᶜ ×ˢ Jᶜ := by
      simpa only [B, mem_compl_iff, not_not] using hz.2
    simp only [pair, hsup z.1 hout.1, hsup z.2 hout.2, sub_self, mul_zero, zero_mul]
  have hsourceCut : (∫ t in I, g t * φ t) = ∫ t in J, g t * φ t := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hJI ?_
    intro t ht
    rw [hsup t ht.2, mul_zero]
  have hlocal := hweak ((3 / 2 : ℝ) * R) ha ha_lt φ hφ hE hpos hsup
    (hpair.mono_set hBA) (hsource.mono_set hJI)
  calc
    (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
        (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
      ∫ z in B, pair z := hcut
    _ = ∫ t in J, g t * φ t := hlocal
    _ = ∫ t in I, g t * φ t := hsourceCut.symm

/-- For radii at most one, the unscaled forcing norm bounds the Hölder seminorm of the same
representative. -/
theorem rough_forced_halfline_interval_holder_le_one_exists {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      (∀ t, k (-t) = k t) →
      (∀ t : ℝ, t ≠ 0 →
        ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
        k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))) →
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ v g : ℝ → ℝ, AEMeasurable v (volume : Measure ℝ) →
      MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))) →
      (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 →
      MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (let I := Ioo (0 : ℝ) (2 * R)
       ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
        (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
          ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
        (∀ x, 0 ≤ φ x) → (∀ x ∉ I, φ x = 0) →
        (∫ z : ℝ × ℝ in (Iᶜ ×ˢ Iᶜ)ᶜ,
          (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
          ∫ t in I, g t * φ t) →
      ∃ w : ℝ → ℝ, ContinuousOn w (Ioo (-R) R) ∧
        v =ᵐ[volume.restrict (Ioo (-R) R)] w ∧ (∀ t ≤ 0, w t = 0) ∧
        ∀ x y : ℝ, x ∈ Icc 0 R → y ∈ Icc 0 R →
          |w x - w y| ≤ C * R ^ (-s) * (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
            R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) +
            (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal) *
              |x - y| ^ s := by
  obtain ⟨C, hC, hscale⟩ := rough_forced_halfline_interval_holder_exists hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro k hk heven hell R hR hR₁ v g hv hL2 henergy htail hz hg hweak
  obtain ⟨w, hw, hvw, hwz, hp⟩ := hscale k hk heven hell R hR v g hv hL2 henergy htail hz hg hweak
  refine ⟨w, hw, hvw, hwz, ?_⟩
  intro x y hx hy
  apply (hp x y hx hy).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
  apply add_le_add le_rfl
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (Real.rpow_le_one hR.le hR₁ (by positivity))

/-- For `R ≤ 1` the local weak formulation gives the estimate with an unscaled forcing norm. -/
theorem rough_forced_halfline_interval_holder_le_one_exists_of_localized_tests
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℝ → ℝ≥0∞), Measurable k →
      (∀ t, k (-t) = k t) →
      (∀ t : ℝ, t ≠ 0 →
        ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
        k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))) →
      ∀ R : ℝ, 0 < R → R ≤ 1 → ∀ v g : ℝ → ℝ, AEMeasurable v (volume : Measure ℝ) →
      MemLp v 2 (volume.restrict (Ioo (-(2 * R)) (2 * R))) →
      (∫⁻ z in Ioo (-(2 * R)) (2 * R) ×ˢ Ioo (-(2 * R)) (2 * R),
        ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
      (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ →
      v =ᵐ[volume.restrict (Iic 0)] 0 →
      MemLp g ⊤ (volume.restrict (Ioo 0 (2 * R))) →
      (∀ r : ℝ, 0 < r → r < 2 * R →
        let J := Ioo (0 : ℝ) r
        ∀ φ : ℝ → ℝ, MemLp φ 2 volume →
          (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
            ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
          (∀ x, 0 ≤ φ x) → (∀ x ∉ J, φ x = 0) →
          IntegrableOn (fun z : ℝ × ℝ =>
            (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal)
            (Jᶜ ×ˢ Jᶜ)ᶜ volume →
          IntegrableOn (fun x => g x * φ x) J volume →
          (∫ z : ℝ × ℝ in (Jᶜ ×ˢ Jᶜ)ᶜ,
            (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) =
            ∫ t in J, g t * φ t) →
      ∃ w : ℝ → ℝ, ContinuousOn w (Ioo (-R) R) ∧
        v =ᵐ[volume.restrict (Ioo (-R) R)] w ∧ (∀ t ≤ 0, w t = 0) ∧
        ∀ x y : ℝ, x ∈ Icc 0 R → y ∈ Icc 0 R →
          |w x - w y| ≤ C * R ^ (-s) * (R⁻¹ * (∫ t in Ioo 0 R, |v t|) +
            R ^ (2 * s) * (∫ t in Ici R, |v t| / |t| ^ (1 + 2 * s)) +
            (eLpNorm g ⊤ (volume.restrict (Ioo 0 (2 * R)))).toReal) *
              |x - y| ^ s := by
  obtain ⟨C, hC, hscale⟩ :=
    rough_forced_halfline_interval_holder_exists_of_localized_tests hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro k hk heven hell R hR hR₁ v g hv hL2 henergy htail hz hg hweak
  obtain ⟨w, hw, hvw, hwz, hp⟩ :=
    hscale k hk heven hell R hR v g hv hL2 henergy htail hz hg hweak
  refine ⟨w, hw, hvw, hwz, ?_⟩
  intro x y hx hy
  apply (hp x y hx hy).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC.le (Real.rpow_nonneg hR.le _))
  apply add_le_add le_rfl
  exact mul_le_of_le_one_left ENNReal.toReal_nonneg (Real.rpow_le_one hR.le hR₁ (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
