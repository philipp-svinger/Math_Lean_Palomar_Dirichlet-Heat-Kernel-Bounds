/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RegionalScalarBarrierClassification
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The normalized barrier for scalar regional weak solutions of a fixed kernel. -/

public section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

/-- For each scalar displacement kernel there is a unique normalized barrier that
classifies all regional weak solutions of growth below order `2s`. The power
bounds and Hölder bound use constants uniform in the kernel. The scalar coefficient
vanishes for growth below order `s`. -/
theorem exists_unique_canonical_scalar_barrier
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
      ∀ (k : ℝ → ℝ≥0∞) (_hk : Measurable k) (_heven : ∀ t, k (-t) = k t)
        (_hkBounds : ∀ t : ℝ, t ≠ 0 →
          ENNReal.ofReal (lower / |t| ^ (1 + 2 * s)) ≤ k t ∧
          k t ≤ ENNReal.ofReal (upper / |t| ^ (1 + 2 * s))),
        ∃! B : ℝ → ℝ,
          Continuous B ∧ B 1 = 1 ∧ (∀ t, 0 ≤ B t) ∧ (∀ t ≤ 0, B t = 0) ∧
          Monotone B ∧
          (∀ t > 0, c₀ * t ^ s ≤ B t ∧ B t ≤ C₀ * t ^ s) ∧
          (∀ x y, |B x - B y| ≤ C₀ * (dist x y) ^ s) ∧
          (∫⁻ t : ℝ, ENNReal.ofReal (|B t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ ∧
          (∀ R : ℝ, 0 < R →
            MemLp B 2 (volume.restrict (Ioo (-R) R)) ∧
            (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
              ENNReal.ofReal ((B z.1 - B z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤) ∧
          (∀ R : ℝ, 0 < R →
            ∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R),
              energyForm (fun (_ : ℝ) (x y : Space 1) => k (x 0 - y 0)) 0
                (fun x => B (x 0)) (Hs.toL2 s (p : Hs 1 s)) = 0) ∧
          ∀ (v : ℝ → ℝ) (β : ℝ) (_hβ₂ : β < 2 * s)
            (_hv : AEMeasurable v (volume : Measure ℝ))
            (_hlocal : ∀ R : ℝ, 0 < R →
              MemLp v 2 (volume.restrict (Ioo (-R) R)) ∧
              (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
                ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
            (_hzero : v =ᵐ[volume.restrict (Iic 0)] 0)
            (_hTail : (∫⁻ t : ℝ, ENNReal.ofReal (|v t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
            (_hweak : ∀ R : ℝ, 0 < R → ∀ φ : ℝ → ℝ,
              MemLp φ 2 volume →
              (∫⁻ z : ℝ × ℝ, ENNReal.ofReal
                ((φ z.1 - φ z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ →
              (∀ x, 0 ≤ φ x) → (∀ x ∉ Ioo 0 R, φ x = 0) →
              (∫ z : ℝ × ℝ in ((Ioo 0 R)ᶜ ×ˢ (Ioo 0 R)ᶜ)ᶜ,
                (v z.1 - v z.2) * (φ z.1 - φ z.2) * (k (z.1 - z.2)).toReal) = 0)
            (M : ℝ) (_hM : 0 ≤ M)
            (_hgrowth : ∀ᵐ x ∂volume.restrict {x : ℝ | 1 < |x|},
              |v x| ≤ M * (1 + |x| ^ β)),
            ∃ c : ℝ, (v =ᵐ[volume] (fun t => c * B t)) ∧ (β < s → c = 0) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hfactory⟩ :=
    exists_normalized_unique_natural_normal_barrier_uniform_dimension hs hs₁ hlower hupper
  refine ⟨c₀, C₀, hc₀, hC₀, ?_⟩
  intro k hk heven hkBounds
  let K₀ (x y : Space 1) := k (x 0 - y 0)
  let e (t : ℝ) : Space 1 := PiLp.single 2 (0 : Fin 1) t
  let ν : Space 1 := e 1
  have he : Isometry e := isometry_iff_dist_eq.mpr fun x y => PiLp.dist_single_same ..
  have hcoord (t : ℝ) : e t 0 = t := PiLp.single_eq_same ..
  have hν : ‖ν‖ = 1 := by simp [ν, e, PiLp.norm_single]
  have hInner (x : Space 1) : inner ℝ x ν = x 0 := by
    simp [ν, e, PiLp.inner_apply, PiLp.single_apply]
  obtain ⟨hK, htrans⟩ := one_dimensional_displacement_kernel k hk heven hkBounds
  obtain ⟨b, hb⟩ := hfactory 1 Nat.zero_lt_one K₀ hK htrans ν hν
  simp only [hInner] at hb
  obtain ⟨hbContinuous, hbNonneg, hbZero, hbMono, hbPower, hbHolder,
    hbTail, hbLocal, hbForm, hbOne, hbUnique⟩ := hb
  let B (t : ℝ) : ℝ := b (e t)
  have hBContinuous : Continuous B := by
    have h := hbContinuous.comp he.continuous
    change Continuous (fun t => B (e t 0)) at h
    simpa only [hcoord] using h
  have hBOne : B 1 = 1 := by
    change B (e 1 0) = 1 at hbOne
    simpa only [hcoord] using hbOne
  have hBNonneg (t : ℝ) : 0 ≤ B t := by
    have h : 0 ≤ B (e t 0) := hbNonneg (e t)
    simpa only [hcoord] using h
  have hBZero (t : ℝ) (ht : t ≤ 0) : B t = 0 := by
    have h : B (e t 0) = 0 := hbZero (e t) (by simpa only [hcoord] using ht)
    simpa only [hcoord] using h
  have hBMono : Monotone B := by
    intro x y hxy
    have h : B (e x 0) ≤ B (e y 0) :=
      hbMono (e x) (e y) (by simpa only [hcoord] using hxy)
    simpa only [hcoord] using h
  have hBPower (t : ℝ) (ht : 0 < t) : c₀ * t ^ s ≤ B t ∧ B t ≤ C₀ * t ^ s := by
    have h : c₀ * (e t 0) ^ s ≤ B (e t 0) ∧ B (e t 0) ≤ C₀ * (e t 0) ^ s :=
      hbPower (e t) (by simpa only [hcoord] using ht)
    simpa only [hcoord] using h
  have hBHolder (x y : ℝ) : |B x - B y| ≤ C₀ * (dist x y) ^ s := by
    have h : |B (e x 0) - B (e y 0)| ≤ C₀ * (dist (e x) (e y)) ^ s :=
      hbHolder (e x) (e y)
    simpa only [hcoord, he.dist_eq] using h
  have hBTail : (∫⁻ t : ℝ, ENNReal.ofReal (|B t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤ := by
    change weightedTailNorm s (fun x : Space 1 => B (x 0)) < ⊤ at hbTail
    rw [one_dimensional_weightedTailNorm_eq_scalar] at hbTail
    simpa only [PiLp.single_eq_same] using hbTail
  have hBLocal (R : ℝ) (hR : 0 < R) :
      MemLp B 2 (volume.restrict (Ioo (-R) R)) ∧
      (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
        ENNReal.ofReal ((B z.1 - B z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤ := by
    have h := (one_dimensional_memLocalEnergy_iff_scalar s R
      (fun x : Space 1 => B (x 0))).mp (hbLocal R hR)
    simpa only [PiLp.single_eq_same] using h
  have hBForm (R : ℝ) (hR : 0 < R)
      (p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R)) :
      energyForm (fun _ : ℝ => K₀) 0 (fun x => B (x 0)) (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    have hsub : {x : Space 1 | 0 < x 0} ∩ ball 0 R ⊆
        ball 0 R ∩ {x : Space 1 | 0 < inner ℝ x ν} := fun z hx => ⟨hx.2, by
          change 0 < inner ℝ z ν
          rw [hInner]; exact hx.1⟩
    have hcoe : (HsZero.mono s hsub p : Hs 1 s) = (p : Hs 1 s) := by
      unfold HsZero.mono
      exact Submodule.coe_inclusion _ p
    have h := hbForm R hR (HsZero.mono s hsub p)
    rw [hcoe] at h
    exact h
  have hIdentify (A : ℝ → ℝ) (hAc : Continuous A) (hAOne : A 1 = 1)
      (hAn : ∀ t, 0 ≤ A t) (hAz : ∀ t ≤ 0, A t = 0)
      (hAt : (∫⁻ t : ℝ, ENNReal.ofReal (|A t| / (1 + |t|) ^ (1 + 2 * s))) < ⊤)
      (hAl : ∀ R : ℝ, 0 < R →
        MemLp A 2 (volume.restrict (Ioo (-R) R)) ∧
        (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
          ENNReal.ofReal ((A z.1 - A z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ⊤)
      (hAf : ∀ R : ℝ, 0 < R →
        ∀ p : HsZero 1 s ({x : Space 1 | 0 < x 0} ∩ ball 0 R),
          energyForm (fun _ : ℝ => K₀) 0 (fun x => A (x 0))
            (Hs.toL2 s (p : Hs 1 s)) = 0) : A = B := by
    let U (x : Space 1) := A (x 0)
    have hUc : Continuous U :=
      hAc.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
    have hUl (R : ℝ) (hR : 0 < R) :
        MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) U := by
      apply (one_dimensional_memLocalEnergy_iff_scalar s R U).mpr
      simpa only [U, PiLp.single_eq_same] using hAl R hR
    have hUt : weightedTailNorm s U < ⊤ := by
      rw [one_dimensional_weightedTailNorm_eq_scalar]
      simpa only [U, PiLp.single_eq_same] using hAt
    have hUOne : U ν = 1 := by
      change A (e 1 0) = 1
      simpa only [hcoord] using hAOne
    let harmonic (D : Set (Space 1)) := ∀ R : ℝ, 0 < R → ∀ p : HsZero 1 s (D ∩ ball 0 R),
      energyForm (fun _ : ℝ => K₀) 0 U (Hs.toL2 s (p : Hs 1 s)) = 0
    have hform : harmonic {x : Space 1 | 0 < inner ℝ x ν} := by
      have hplane : {x : Space 1 | 0 < inner ℝ x ν} = {x : Space 1 | 0 < x 0} := by
        ext x
        change 0 < inner ℝ x ν ↔ 0 < x 0
        rw [hInner]
      rw [hplane]
      exact hAf
    have hUB : U = (fun x : Space 1 => B (x 0)) :=
      hbUnique U hUc (fun x => hAn (x 0)) (fun x hx => hAz (x 0) hx)
        hUl hUt hform hUOne
    funext t
    have h : A (e t 0) = B (e t 0) := congrFun hUB (e t)
    simpa only [hcoord] using h
  refine ⟨B, ⟨hBContinuous, hBOne, hBNonneg, hBZero, hBMono, hBPower, hBHolder,
    hBTail, hBLocal, hBForm, ?_⟩, ?_⟩
  · intro v β hβ₂ hv hlocal hzero hTail hweak M hM hgrowth
    obtain ⟨A, c, hAc, hAOne, hAn, hAz, hAt, hAl, hAf, hvc⟩ :=
      raw_regional_scalar_barrier_classification hs hs₁ hlower hupper hβ₂
        k hk heven hkBounds v hv hlocal hzero hTail hweak M hM hgrowth
    have hAB := hIdentify A hAc hAOne hAn hAz hAt hAl hAf
    rw [hAB] at hvc
    refine ⟨c, hvc, ?_⟩
    intro hβ
    have hvZero := raw_halfline_regional_subcritical_liouville hs hs₁ hlower hupper hβ
      k hk heven hkBounds v hv hlocal hTail hzero hweak M hM hgrowth
    have hcZero : (fun t => c * B t) = (fun _ : ℝ => (0 : ℝ)) :=
      Measure.eq_of_ae_eq (hvc.symm.trans hvZero) (continuous_const.mul hBContinuous)
        continuous_const
    have h : c * B 1 = 0 := congrFun hcZero 1
    simpa only [hBOne, mul_one] using h
  · intro A hA
    obtain ⟨hAc, hAOne, hAn, hAz, _, _, _, hAt, hAl, hAf, _⟩ := hA
    exact hIdentify A hAc hAOne hAn hAz hAt hAl hAf

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
