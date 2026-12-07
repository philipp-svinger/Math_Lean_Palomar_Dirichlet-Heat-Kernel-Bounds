/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalRelativeEnergyVariation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling

/-! Exact spatial scaling of literal relative quadratic energy increments.

Only the difference of the quadratic integrands is integrated. In particular,
no subtraction of potentially infinite individual energies occurs. The local
energy result produces the required integrability from a supported variation.
The kernel is the existing `energyFormScaledKernel`.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The active pair region is transported together with its spatial domain. -/
theorem spatialPairAffine_preimage_activeRegion
    (D : Set (Space d)) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) :
    spatialPairAffine x₀ R hR O ⁻¹' (Dᶜ ×ˢ Dᶜ)ᶜ =
      (((spatialAffine x₀ R hR O ⁻¹' D)ᶜ) ×ˢ
        ((spatialAffine x₀ R hR O ⁻¹' D)ᶜ))ᶜ := by
  ext z
  rfl

/-- Pointwise scaling acts on the literal difference, including zero amplitude. -/
theorem relativeEnergyIntegrand_spatialAffine
    (K : Kernel d) (s a : ℝ) (u v : Space d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ) (z : Space d × Space d) :
    energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * v (spatialAffine x₀ R hR O x))
        (fun x => a * v (spatialAffine x₀ R hR O x)) z -
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
        (fun x => a * u (spatialAffine x₀ R hR O x))
        (fun x => a * u (spatialAffine x₀ R hR O x)) z =
    (a ^ 2 * R ^ ((d : ℝ) + 2 * s)) *
      (energyIntegrand K (timeAffine t₀ R s hR t) v v
          (spatialPairAffine x₀ R hR O z) -
        energyIntegrand K (timeAffine t₀ R s hR t) u u
          (spatialPairAffine x₀ R hR O z)) := by
  rw [energyIntegrand_spatialAffine K s a a v v t₀ x₀ R hR O t z,
    energyIntegrand_spatialAffine K s a a u u t₀ x₀ R hR O t z]
  ring

/-- Global integrability of the physical difference suffices for genuine global
and active integrability after scaling, and for the exact active integral law.
There are no finite individual-energy or Sobolev hypotheses. -/
theorem relativeEnergy_spatialAffine_of_integrable
    (K : Kernel d) (s a : ℝ) (u v : Space d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hFi : Integrable (fun z =>
      energyIntegrand K (timeAffine t₀ R s hR t) v v z -
        energyIntegrand K (timeAffine t₀ R s hR t) u u z)
      (volume : Measure (Space d × Space d))) :
    let D' := spatialAffine x₀ R hR O ⁻¹' D
    let F := fun z => energyIntegrand K (timeAffine t₀ R s hR t) v v z -
      energyIntegrand K (timeAffine t₀ R s hR t) u u z
    let G := fun z =>
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => a * v (spatialAffine x₀ R hR O x))
          (fun x => a * v (spatialAffine x₀ R hR O x)) z -
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => a * u (spatialAffine x₀ R hR O x))
          (fun x => a * u (spatialAffine x₀ R hR O x)) z
    Integrable G (volume : Measure (Space d × Space d)) ∧
      Integrable G ((volume : Measure (Space d × Space d)).restrict (D'ᶜ ×ˢ D'ᶜ)ᶜ) ∧
      (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) =
        a ^ 2 * R ^ (2 * s - d) * ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z := by
  intro D' F G
  let P := spatialPairAffine x₀ R hR O
  let A := (Dᶜ ×ˢ Dᶜ)ᶜ
  let A' := (D'ᶜ ×ˢ D'ᶜ)ᶜ
  have hA : MeasurableSet A := (hD.compl.prod hD.compl).compl
  have hpre : P ⁻¹' A = A' :=
    spatialPairAffine_preimage_activeRegion D x₀ R hR O
  have hG : G = fun z => (a ^ 2 * R ^ ((d : ℝ) + 2 * s)) * F (P z) := by
    funext z
    exact relativeEnergyIntegrand_spatialAffine K s a u v t₀ x₀ R hR O t z
  have hmap : Integrable F
      (Measure.map P (volume : Measure (Space d × Space d))) := by
    rw [spatialPairAffine_map_volume]
    exact hFi.smul_measure ENNReal.ofReal_ne_top
  have hcomp : Integrable (fun z => F (P z))
      (volume : Measure (Space d × Space d)) :=
    (integrable_map_measure hmap.aestronglyMeasurable
      P.continuous.measurable.aemeasurable).1 hmap
  have hscaled : Integrable G (volume : Measure (Space d × Space d)) := by
    rw [hG]
    exact hcomp.const_mul (a ^ 2 * R ^ ((d : ℝ) + 2 * s))
  -- The existing restricted integral theorem asks for measurable, rather than
  -- merely AE measurable, data. Its measurable representative is used only
  -- here; both sides are then returned to the original literal difference.
  let Fm := hFi.aestronglyMeasurable.mk F
  have hFm : Measurable Fm := hFi.aestronglyMeasurable.measurable_mk
  have hFae : F =ᵐ[(volume : Measure (Space d × Space d))] Fm :=
    hFi.aestronglyMeasurable.ae_eq_mk
  have hFaeA : F =ᵐ[(volume : Measure (Space d × Space d)).restrict A] Fm :=
    ae_restrict_of_ae hFae
  have hpull := spatialPairAffine_ae_pull x₀ R hR O A hFaeA
  have hchange : (∫ z in A', F (P z)) =
      (R ^ (2 * d))⁻¹ * ∫ z in A, F z := by
    calc
      _ = ∫ z in P ⁻¹' A, F (P z) := by rw [hpre]
      _ = ∫ z in P ⁻¹' A, Fm (P z) := integral_congr_ae hpull
      _ = (R ^ (2 * d))⁻¹ * ∫ z in A, Fm z :=
        spatialPairAffine_integral_restrict x₀ R hR O A hA Fm hFm
      _ = _ := congrArg (fun q : ℝ => (R ^ (2 * d))⁻¹ * q)
        (integral_congr_ae hFaeA.symm)
  have he : R ^ ((d : ℝ) + 2 * s) * (R ^ (2 * d))⁻¹ =
      R ^ (2 * s - d) := by
    rw [← div_eq_mul_inv, ← Real.rpow_natCast, ← Real.rpow_sub hR]
    congr 1
    push_cast
    ring
  refine ⟨hscaled, hscaled.restrict, ?_⟩
  change (∫ z in A', G z) = a ^ 2 * R ^ (2 * s - d) * ∫ z in A, F z
  rw [hG, integral_const_mul, hchange]
  calc
    _ = a ^ 2 * (R ^ ((d : ℝ) + 2 * s) * (R ^ (2 * d))⁻¹) *
        (∫ z in A, F z) := by ring
    _ = _ := by rw [he]

/-- Zero amplitude needs no integrability of the physical difference, nor
measurability of the domain. Its scaled literal difference is identically zero. -/
theorem relativeEnergy_spatialAffine_zero
    (K : Kernel d) (s : ℝ) (u v : Space d → ℝ)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ) (D : Set (Space d)) :
    let D' := spatialAffine x₀ R hR O ⁻¹' D
    let G := fun z =>
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => (0 : ℝ) * v (spatialAffine x₀ R hR O x))
          (fun x => (0 : ℝ) * v (spatialAffine x₀ R hR O x)) z -
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => (0 : ℝ) * u (spatialAffine x₀ R hR O x))
          (fun x => (0 : ℝ) * u (spatialAffine x₀ R hR O x)) z
    Integrable G (volume : Measure (Space d × Space d)) ∧
      Integrable G ((volume : Measure (Space d × Space d)).restrict (D'ᶜ ×ˢ D'ᶜ)ᶜ) ∧
      (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) =
        (0 : ℝ) ^ 2 * R ^ (2 * s - d) *
          ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand K (timeAffine t₀ R s hR t) v v z -
              energyIntegrand K (timeAffine t₀ R s hR t) u u z := by
  intro D' G
  have hzero : G = (0 : Space d × Space d → ℝ) := by
    funext z
    simp only [G, zero_mul, sub_self, Pi.zero_apply]
  have hscaled : Integrable G (volume : Measure (Space d × Space d)) := by
    rw [hzero]
    exact integrable_zero _ _ _
  refine ⟨hscaled, hscaled.restrict, ?_⟩
  rw [hzero]
  simp only [Pi.zero_apply, integral_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul]

/-- Actual local energy and a supported `MemHs` variation produce the physical
relative increment's integrability. The preceding theorem then transports the
literal increment, without asking for a function space of the scaled solution
or of its scaled test. The scalar `c` and the amplitude `a` are arbitrary reals. -/
theorem localEnergy_relative_increment_spatialAffine
    {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (hutail : weightedTailNorm s u < ∞) (hw : MemHs s w)
    (hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0)
    (c a t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (t : ℝ) :
    let D' := spatialAffine x₀ R hR O ⁻¹' D
    let F := fun z =>
      energyIntegrand K (timeAffine t₀ R s hR t)
          (fun x => u x + c * w x) (fun x => u x + c * w x) z -
        energyIntegrand K (timeAffine t₀ R s hR t) u u z
    let G := fun z =>
      energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => a * (u (spatialAffine x₀ R hR O x) +
            c * w (spatialAffine x₀ R hR O x)))
          (fun x => a * (u (spatialAffine x₀ R hR O x) +
            c * w (spatialAffine x₀ R hR O x))) z -
        energyIntegrand (energyFormScaledKernel K s t₀ x₀ R hR O) t
          (fun x => a * u (spatialAffine x₀ R hR O x))
          (fun x => a * u (spatialAffine x₀ R hR O x)) z
    Integrable F (volume : Measure (Space d × Space d)) ∧
      Integrable F ((volume : Measure (Space d × Space d)).restrict (Dᶜ ×ˢ Dᶜ)ᶜ) ∧
      Integrable G (volume : Measure (Space d × Space d)) ∧
      Integrable G ((volume : Measure (Space d × Space d)).restrict (D'ᶜ ×ˢ D'ᶜ)ᶜ) ∧
      (∫ z in (D'ᶜ ×ˢ D'ᶜ)ᶜ, G z) =
        a ^ 2 * R ^ (2 * s - d) * ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, F z := by
  intro D' F G
  have hphysical := localEnergy_relative_increment hd hs hK hlower hupper
    (timeAffine t₀ R s hR t) D U hD hDmeas hU hDU δ hδ hsep
    u w hu hext hutail hw hwzero c
  have hscaled := relativeEnergy_spatialAffine_of_integrable K s a u
    (fun x => u x + c * w x) t₀ x₀ R hR O t D hDmeas hphysical.1
  exact ⟨hphysical.1, hphysical.2.1, hscaled⟩

end MathLeanDirichletHeatKernelBounds.Internal
