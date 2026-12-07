/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! Physical scalar pairings for the exterior evolution of an actual lift. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem mixedLift_product_add
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f₀ f φ : X → ℝ)
    (h₀ : Integrable (fun z => f₀ z * φ z) μ)
    (hf : Integrable (fun z => f z * φ z) μ) :
    Integrable (fun z => (f₀ z + f z) * φ z) μ ∧
      (∫ z, (f₀ z + f z) * φ z ∂μ) =
        (∫ z, f₀ z * φ z ∂μ) + (∫ z, f z * φ z ∂μ) := by
  have he : (fun z => (f₀ z + f z) * φ z) =
      (fun z => f₀ z * φ z + f z * φ z) :=
    funext (fun z => add_mul (f₀ z) (f z) (φ z))
  rw [he]
  exact ⟨h₀.add hf, integral_add h₀ hf⟩

/-- A represented source functional on a smooth tensor has the literal scalar
pairing with the domain L² representative of the energy vector. -/
private theorem mixedLift_smoothTensor_domain_pair
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (hD : MeasurableSet D)
    (P : ParabolicEnergy d s D I →L[ℝ] ℝ) (f : SpaceTime d → ℝ)
    (hP : ∀ (Z : ParabolicEnergy d s D I) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => f z * φ z) (volume.restrict (I ×ˢ D)) ∧
      P Z = ∫ z in I ×ˢ D, f z * φ z)
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η)
    (v : HsZero d s D) :
    P (EnergyIntersection.smoothTensor (V := HsZero d s D)
      (parabolicEnergyInclusion d s D) I η hη hc v) =
        ∫ z in I ×ˢ D, f z * (η z.1 * HsZero.toL2Domain s D v z.2) := by
  have hrep := parabolicEnergy_smoothTensor_represents hD I v η hη hc
  have hp := (hP _ _ hrep).2
  have hsp : energyTestRep v =ᵐ[volume.restrict D]
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    (energyTestRep_spec hD v).1.filter_mono (ae_mono Measure.restrict_le_self)
  have hdom : (HsZero.toL2Domain s D v : Space d → ℝ) =ᵐ[volume.restrict D]
      (Hs.toL2 s (v : Hs d s) : Space d → ℝ) :=
    LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
  have he := (Measure.quasiMeasurePreserving_snd
    (μ := volume.restrict I) (ν := volume.restrict D)).ae_eq_comp
      (hsp.trans hdom.symm)
  refine hp.trans ?_
  apply integral_congr_ae
  rw [spacetime_restrict_eq_prod I D]
  filter_upwards [he] with z hz
  exact congrArg (fun x : ℝ => f z * (η z.1 * x)) hz

/-- Use the scalar lift functional in the weak equation on smooth tensors. -/
theorem mixedLift_tensor_derivative_pair
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)} (hD : MeasurableSet D)
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (hg gK : ℝ → Lp ℝ 2 (volume.restrict D))
    (gD : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (Pg : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ) (fg : SpaceTime d → ℝ)
    (hPg : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => fg z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      Pg Z = ∫ z in Ioo a b ×ˢ D, fg z * φ z)
    (hgd : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * ⟪hg t, HsZero.toL2Domain s D v⟫_ℝ) =
        (∫ t in Ioo a b, η t * (gD t v + ⟪gK t, HsZero.toL2Domain s D v⟫_ℝ)) +
        ∫ z in Ioo a b ×ˢ D, fg z * (η z.1 * HsZero.toL2Domain s D v z.2)) :
    ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
        (∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v) +
          Pg (EnergyIntersection.smoothTensor (V := HsZero d s D)
            (parabolicEnergyInclusion d s D) (Ioo a b) η hη.continuous hc v) := by
  intro η hη hc hi v
  have hpair := mixedLift_smoothTensor_domain_pair hD Pg fg hPg η hη.continuous hc v
  rw [hpair]
  simpa only [HilbertTriple.pivot_apply, hT, HsZero.toL2DomainCLM_apply,
    add_apply] using hgd η hη hc hi v

/-- Add the common source to the represented physical source. -/
theorem mixedLift_common_source_pair
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
    (f₀ f : SpaceTime d → ℝ)
    (hcommon : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => f₀ z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
        (∫ t in Ioo a b, ⟪k t, HsZero.toL2Domain s D (Z.val.1 t)⟫_ℝ) =
          ∫ z in Ioo a b ×ˢ D, f₀ z * φ z)
    (hsource : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      P Z = ∫ z in Ioo a b ×ˢ D, f z * φ z) :
    ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => (f₀ z + f z) * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
        (∫ t in Ioo a b, T.pivot (k t) (Z.val.1 t)) + P Z =
          ∫ z in Ioo a b ×ˢ D, (f₀ z + f z) * φ z := by
  intro Z φ hZ
  have hC := hcommon Z φ hZ
  have hF := hsource Z φ hZ
  have hsum := mixedLift_product_add (volume.restrict (Ioo a b ×ˢ D)) f₀ f φ hC.1 hF.1
  have hCeq : (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
      (∫ t in Ioo a b, T.pivot (k t) (Z.val.1 t)) =
        ∫ z in Ioo a b ×ˢ D, f₀ z * φ z := by
    simpa only [HilbertTriple.pivot_apply, hT, HsZero.toL2DomainCLM_apply] using hC.2
  exact ⟨hsum.1, (congrArg₂ (fun x y : ℝ => x + y) hCeq hF.2).trans hsum.2.symm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
