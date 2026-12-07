/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy

/-! Forced variations of the finite active interaction energy.

The active energy is unhalved, whereas `energyForm` and `hsEnergyForm`
use the half-form normalization. The arbitrary forcing coefficient `κ`
is retained in every functional and variation. These are fixed-domain
identities for actual interaction lifts, not a kernel convergence result. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- All forcing products are integrable using only the lift's interior L²
membership and the restricted L² representatives of the corrections. -/
theorem interactionLift_forcing_products_integrable
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (g : InteractionLift d s D) (f : Space d → ℝ)
    (hf : MemLp f 2 (volume.restrict D)) (w : HsZero d s D) (c : ℝ) :
    Integrable (fun x => f x * g x) (volume.restrict D) ∧
    Integrable (fun x => f x * Hs.toL2 s (w : Hs d s) x) (volume.restrict D) ∧
    Integrable (fun x => f x *
      (g x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x))
      (volume.restrict D) := by
  have hw : MemLp (Hs.toL2 s (w : Hs d s) : Space d → ℝ) 2
      (volume.restrict D) :=
    (Hs.memHs_rep s (w : Hs d s)).1.mono_measure Measure.restrict_le_self
  have hcw : MemLp
      (Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) : Space d → ℝ) 2
      (volume.restrict D) :=
    (Hs.memHs_rep s ((c • w : HsZero d s D) : Hs d s)).1.mono_measure
      Measure.restrict_le_self
  exact ⟨hf.integrable_mul g.localEnergy.2.1,
    hf.integrable_mul hw, hf.integrable_mul (g.localEnergy.2.1.add hcw)⟩

/-- The literal perturbed active energy is integrable. Neither the lift
nor its perturbation is required to be globally L². -/
theorem interactionLift_perturbed_activeEnergy_integrable
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (τ : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (g : InteractionLift d s D) (w : HsZero d s D) :
    Integrable (energyIntegrand K τ
      (fun x => g x + Hs.toL2 s (w : Hs d s) x)
      (fun x => g x + Hs.toL2 s (w : Hs d s) x))
      ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) := by
  let v : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  have hgg := interactionLift_activeEnergy_integrable hd hK hlower hupper τ D hD g
  have hgw := (interactionLift_pair_integrable hd hK hlower hupper τ g w).mono_measure
    (Measure.restrict_le_self (s := (Dᶜ ×ˢ Dᶜ)ᶜ))
  have hww := (energyIntegrand_integrable hd hK hlower hupper τ v v
    (Hs.memHs_rep s (w : Hs d s)) (Hs.memHs_rep s (w : Hs d s))).mono_measure
    (Measure.restrict_le_self (s := (Dᶜ ×ˢ Dᶜ)ᶜ))
  have hsum := hgg.add ((hgw.const_mul 2).add hww)
  apply hsum.congr
  filter_upwards with z
  change energyIntegrand K τ g g z +
    (2 * energyIntegrand K τ g v z + energyIntegrand K τ v v z) =
      energyIntegrand K τ (fun x => g x + v x) (fun x => g x + v x) z
  simp only [energyIntegrand]
  ring

private theorem interactionLift_forcing_integral_affine
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (g : InteractionLift d s D) (f : Space d → ℝ)
    (hf : MemLp f 2 (volume.restrict D)) (w : HsZero d s D) (c : ℝ) :
    (∫ x in D, f x *
      (g x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x)) =
    (∫ x in D, f x * g x) +
      c * ∫ x in D, f x * Hs.toL2 s (w : Hs d s) x := by
  obtain ⟨hfg, hfv, _⟩ := interactionLift_forcing_products_integrable g f hf w c
  have hrep :
      (Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => c * Hs.toL2 s (w : Hs d s) x) := by
    change (Hs.toL2 s (c • (w : Hs d s)) : Space d → ℝ) =ᵐ[volume] _
    rw [Hs.toL2_smul]
    filter_upwards [Lp.coeFn_smul c (Hs.toL2 s (w : Hs d s))] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hforcing :
      (∫ x in D, f x *
        (g x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x)) =
      (∫ x in D, f x * g x) +
        c * ∫ x in D, f x * Hs.toL2 s (w : Hs d s) x := by
    calc
      _ = ∫ x in D, (f x * g x + c * (f x * Hs.toL2 s (w : Hs d s) x)) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hrep] with x hx
        rw [hx]
        ring
      _ = _ := by
        rw [integral_add hfg (hfv.const_mul c), integral_const_mul]
  exact hforcing

/-- Exact forced increment of the actual unhalved active energy, with
arbitrary explicit forcing coefficient `κ`. Scalar multiplication of
representatives is used only almost everywhere. -/
theorem interactionLift_forced_activeEnergy_affine
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (τ : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (g : InteractionLift d s D) (f : Space d → ℝ)
    (hf : MemLp f 2 (volume.restrict D)) (w : HsZero d s D) (κ c : ℝ) :
    ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K τ
        (fun x => g x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x)
        (fun x => g x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x) z) -
      κ * ∫ x in D, f x *
        (g x + Hs.toL2 s ((c • w : HsZero d s D) : Hs d s) x)) =
    ((∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K τ g g z) -
      κ * ∫ x in D, f x * g x) +
      4 * c * energyForm K τ g (Hs.toL2 s (w : Hs d s)) +
      2 * c ^ 2 * hsEnergyForm K τ (w : Hs d s) (w : Hs d s) -
      κ * c * ∫ x in D, f x * Hs.toL2 s (w : Hs d s) x := by
  have hforcing := interactionLift_forcing_integral_affine g f hf w c
  have henergy := interactionLift_activeEnergy_affine hd hK hlower hupper τ D hD g (c • w)
  have hquad :
      hsEnergyForm K τ ((c • w : HsZero d s D) : Hs d s)
        ((c • w : HsZero d s D) : Hs d s) =
      c ^ 2 * hsEnergyForm K τ (w : Hs d s) (w : Hs d s) := by
    change hsEnergyForm K τ (c • (w : Hs d s)) (c • (w : Hs d s)) = _
    rw [hsEnergyForm_smul_left hd hK hlower hupper,
      hsEnergyForm_smul_right hd hK hlower hupper]
    ring
  simp only [henergy, hquad,
    interactionLift_smul_right hd hK hlower hupper τ c g w, hforcing]
  ring

/-- An actual competitor almost-minimum inequality implies the honest
quadratic variation inequality. No sign condition on `ε` is used. -/
theorem interactionLift_forced_variation_nonneg_of_almost_minimum
    {d : ℕ} {s lower upper : ℝ} {K : Kernel d}
    (hd : 0 < d) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (τ : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (g : InteractionLift d s D) (f : Space d → ℝ)
    (hf : MemLp f 2 (volume.restrict D)) (κ ε : ℝ)
    (hmin : ∀ z : HsZero d s D,
      ((∫ p in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K τ g g p) -
        κ * ∫ x in D, f x * g x) ≤
      ((∫ p in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K τ
          (fun x => g x + Hs.toL2 s (z : Hs d s) x)
          (fun x => g x + Hs.toL2 s (z : Hs d s) x) p) -
        κ * ∫ x in D, f x * (g x + Hs.toL2 s (z : Hs d s) x)) + ε)
    (w : HsZero d s D) :
    ∀ c : ℝ, 0 ≤ 4 * c * energyForm K τ g (Hs.toL2 s (w : Hs d s)) +
      2 * c ^ 2 * hsEnergyForm K τ (w : Hs d s) (w : Hs d s) -
      κ * c * (∫ x in D, f x * Hs.toL2 s (w : Hs d s) x) + ε := by
  intro c
  have h := hmin (c • w)
  rw [interactionLift_forced_activeEnergy_affine hd hK hlower hupper τ D hD g f hf w κ c]
    at h
  linarith only [h]

end MathLeanDirichletHeatKernelBounds.Internal
