/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation
import Mathlib.Tactic.Ring

/-! Change of scale for the actual forced stationary weak pairing. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Set Metric
open scoped ENNReal

/-- Dilation of a stationary weak equation with integrable energy pairings. -/
theorem stationary_dilation_forced_equation_of_integrable
    {d : ℕ} {s : ℝ} (K₀ : Space d → Space d → ℝ≥0∞)
    (u : Space d → ℝ) (R : ℝ) (hR : 0 < R)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hpair : ∀ p : HsZero d s D,
      Integrable (energyIntegrand (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)))
        (volume : Measure (Space d × Space d)))
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D))
    (hEq : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let S := spatialAffine (0 : Space d) R hR O
    let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
    let v : Space d → ℝ := fun x => u (S x)
    ∀ q : HsZero d s (S ⁻¹' D),
      let w : Space d → ℝ := Hs.toL2 s (q : Hs d s)
      IntegrableOn (fun x => (R ^ (2 * s) * f (S x)) * w x) (S ⁻¹' D) ∧
        energyForm (fun _ : ℝ => Kᵣ) 0 v w =
          ∫ x in S ⁻¹' D, (R ^ (2 * s) * f (S x)) * w x := by
  intro O S Kᵣ v q w
  obtain ⟨p, hp⟩ := exists_hsZero_of_spatialAffine s 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    D (0 : Space d) R hR O q
  let P : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  let μ : Measure (Space d) := volume.restrict (S ⁻¹' D)
  have hpAE : (fun x => P (S x)) =ᵐ[volume] w := by
    simpa only [P, S, w, one_mul] using hp
  have hT : timeAffine 0 R s hR 0 = 0 := by
    simp only [timeAffine_apply, mul_zero, add_zero]
  have hEnergy : Integrable
      (energyIntegrand (fun _ : ℝ => K₀) (timeAffine 0 R s hR 0) u P)
      (volume : Measure (Space d × Space d)) := by
    rw [hT]
    exact hpair p
  have hScaledEnergy := energyForm_rescale_of_integrable (fun _ : ℝ => K₀) s 1 1
    u P 0 (0 : Space d) R hR O 0 hEnergy
  have hKernel : energyFormScaledKernel (fun _ : ℝ => K₀) s 0 (0 : Space d) R hR O =
      (fun _ : ℝ => Kᵣ) := rfl
  rw [hKernel, hT] at hScaledEnergy
  simp only [one_mul] at hScaledEnergy
  have hForm : energyForm (fun _ : ℝ => Kᵣ) 0 v w =
      R ^ (2 * s - (d : ℝ)) * (∫ x in D, f x * P x) := by
    rw [← energyForm_congr_ae (fun _ : ℝ => Kᵣ) 0
      (EventuallyEq.rfl : v =ᵐ[volume] v) hpAE]
    rw [show energyForm (fun _ : ℝ => K₀) 0 u P = ∫ x in D, f x * P x from hEq p] at hScaledEnergy
    exact hScaledEnergy
  let F : Space d → ℝ := fun x => f x * P x
  let e := S.toMeasurableEquiv
  have hMap : Measure.map e μ =
      ENNReal.ofReal ((R ^ d)⁻¹) • volume.restrict D :=
    spatialAffine_map_restrict (0 : Space d) R hR O D hD
  have hF : IntegrableOn F D := hf.integrable_mul ((Lp.memLp (Hs.toL2 s (p : Hs d s))).restrict D)
  have hMapped : Integrable F (Measure.map e μ) := by
    rw [hMap]
    exact hF.smul_measure ENNReal.ofReal_ne_top
  have hComp : Integrable (fun x => F (S x)) μ :=
    (integrable_map_equiv e F).mp hMapped
  have hSourceAE : (fun x => R ^ (2 * s) * F (S x)) =ᵐ[μ]
      (fun x => (R ^ (2 * s) * f (S x)) * w x) := by
    filter_upwards [ae_restrict_of_ae hpAE] with x hx
    simp only [F, hx, mul_assoc]
  have hSourceInt := ((hComp.const_mul (R ^ (2 * s))).congr hSourceAE)
  have hScaledSource : (∫ x in S ⁻¹' D, (R ^ (2 * s) * f (S x)) * w x) =
      R ^ (2 * s - (d : ℝ)) * (∫ x in D, f x * P x) := by
    change (∫ x, (R ^ (2 * s) * f (S x)) * w x ∂μ) = _
    rw [← integral_congr_ae hSourceAE, integral_const_mul]
    have hChange : (∫ x, F (S x) ∂μ) = (R ^ d)⁻¹ * ∫ x in D, F x := by
      change (∫ x, F (e x) ∂μ) = _
      rw [← integral_map_equiv e F, hMap, integral_smul_measure]
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hR.le _)), smul_eq_mul]
    rw [hChange, Real.rpow_sub hR, Real.rpow_natCast, div_eq_mul_inv, mul_assoc]
  exact ⟨hSourceInt, hForm.trans hScaledSource.symm⟩

/-- Positive dilation of the actual zero-exterior test space takes the
project-normalized source (f) to (R^{2s} f(R,\cdot)). Both integrals
are finite on their respective test supports. -/
theorem natural_stationary_dilation_forced_equation
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (u : Space d → ℝ) (huCont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) u)
    (huTail : weightedTailNorm s u < ⊤)
    (R : ℝ) (hR : 0 < R)
    (D : Set (Space d)) (hDb : Bornology.IsBounded D) (hD : MeasurableSet D)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D))
    (hEq : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let S := spatialAffine (0 : Space d) R hR O
    let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
    let v : Space d → ℝ := fun x => u (S x)
    ∀ q : HsZero d s (S ⁻¹' D),
      let w : Space d → ℝ := Hs.toL2 s (q : Hs d s)
      IntegrableOn (fun x => (R ^ (2 * s) * f (S x)) * w x) (S ⁻¹' D) ∧
        energyForm (fun _ : ℝ => Kᵣ) 0 v w =
          ∫ x in S ⁻¹' D, (R ^ (2 * s) * f (S x)) * w x := by
  exact stationary_dilation_forced_equation_of_integrable K₀ u R hR D hD
    (natural_local_energy_hsZero_pair_integrable hd hs hK hlower hupper
      0 u huCont huLocal huTail D hDb hD) f hf hEq

/-- The positive Jacobian factor has no effect on the essential supremum.
The dilation therefore scales the bounded source norm by (R^{2s}). -/
theorem natural_stationary_dilation_source_memLp_top
    {d : ℕ} (s R : ℝ) (hR : 0 < R) (D : Set (Space d)) (hD : MeasurableSet D)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict D)) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let S := spatialAffine (0 : Space d) R hR O
    let fᵣ : Space d → ℝ := fun x => R ^ (2 * s) * f (S x)
    MemLp fᵣ ⊤ (volume.restrict (S ⁻¹' D)) ∧
      (eLpNorm fᵣ ⊤ (volume.restrict (S ⁻¹' D))).toReal =
        R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict D)).toReal := by
  intro O S fᵣ
  let μ : Measure (Space d) := volume.restrict (S ⁻¹' D)
  let c := ENNReal.ofReal ((R ^ d)⁻¹)
  let A := R ^ (2 * s)
  have hA : 0 ≤ A := Real.rpow_nonneg hR.le _
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hR d))).ne'
  have hMap : Measure.map S μ = c • volume.restrict D :=
    spatialAffine_map_restrict (0 : Space d) R hR O D hD
  have hfMap : MemLp f ⊤ (Measure.map S μ) := by
    rw [hMap]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  have hS : AEMeasurable S μ := S.continuous.measurable.aemeasurable
  have hfComp := hfMap.comp_of_map hS
  have hNorm : eLpNorm (f ∘ S) ⊤ μ = eLpNorm f ⊤ (volume.restrict D) := by
    rw [← eLpNorm_map_measure hfMap.aestronglyMeasurable hS, hMap]
    simpa [one_div] using eLpNorm_smul_measure_of_ne_zero hc f ⊤ (volume.restrict D)
  refine ⟨hfComp.const_smul A, ?_⟩
  change (eLpNorm (A • (f ∘ S)) ⊤ μ).toReal =
    A * (eLpNorm f ⊤ (volume.restrict D)).toReal
  rw [eLpNorm_const_smul, hNorm, Real.eNorm_eq_ofReal hA,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hA]


end MathLeanDirichletHeatKernelBounds.Internal
