/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedAffineExistence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTimeFunctional
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineTensorPublic
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! Exterior evolution with strict mixed forcing and a represented common source.

The actual interaction functional of the original lift is constructed here,
and the canonical kernel form solves the zero-exterior correction equation.
The lift derivative is specialized to `L² V* + L¹ H`; the additional admissible
mixed component of a lift derivative remains a separate C4 obligation.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal InnerProductSpace

private theorem mixedExterior_product_add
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

/-- Exterior weak solvability with strict mixed forcing and an independently represented source.
The lift needs interior L² and interaction energy, with derivative in `L² V* + L¹ H`. The solution
preserves exterior values and the initial trace. -/
theorem mixedSource_exterior_representedCommon_exists_interval
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C_source : ℝ, 0 < C_source ∧
      ∀ (a b : ℝ), a < b → ∀ (D : Set (Space d)),
      IsOpen D → Bornology.IsBounded D →
      ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball 0 R ∧ b - a < R ^ (2 * s) ∧
      letI : NormedAddCommGroup (HsZero d s D) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
      ∀ (K : Kernel d) (lambda Lambda : ℝ)
        (_hK : IsEllipticKernel s lambda Lambda K)
        (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda),
      ∃ C_energy : ℝ, 0 < C_energy ∧
        ∀ (f : SpaceTime d → ℝ)
          (_hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
          (_hN : mixedLpNorm q r (Ioo a b) D f < ∞)
          (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (k : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hk : Integrable k (volume.restrict (Ioo a b)))
          (f₀ : SpaceTime d → ℝ)
          (_hf₀ : AEStronglyMeasurable f₀ (volume.restrict (Ioo a b ×ˢ D)))
          (_hcommon : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
            ParabolicEnergy.Represents Z φ →
            Integrable (fun z => f₀ z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
              (∫ t in Ioo a b, ⟪k t, HsZero.toL2Domain s D (Z.val.1 t)⟫_ℝ) =
                ∫ z in Ioo a b ×ˢ D, f₀ z * φ z)
          (h₀ : Lp ℝ 2 (volume.restrict D))
          (originalg : SpaceTime d → ℝ)
          (_hgm : AEStronglyMeasurable originalg
            (volume.restrict (Ioo a b ×ˢ univ)))
          (_hgL2 : MemLp originalg 2 (volume.restrict (Ioo a b ×ˢ D)))
          (_hgE : (∫⁻ t in Ioo a b,
            fractionalEnergy s D univ (fun x => originalg (t, x))) < ∞)
          (_hgtail : (∫⁻ t in Ioo a b,
            weightedTailNorm s (fun x => originalg (t, x))) < ∞)
          (hg : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hgc : ContinuousOn hg (Icc a b))
          (_hgsections : ∀ᵐ t ∂volume.restrict (Ioo a b),
            (hg t : Space d → ℝ) =ᵐ[volume.restrict D]
              (fun x => originalg (t, x)))
          (gD : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (gK : ℝ → Lp ℝ 2 (volume.restrict D))
          (_hgK : Integrable gK (volume.restrict (Ioo a b)))
          (_hgd : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η →
            HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
            -(∫ t in Ioo a b,
                deriv η t * ⟪hg t, HsZero.toL2Domain s D v⟫_ℝ) =
              ∫ t in Ioo a b, η t *
                (gD t v + ⟪gK t, HsZero.toL2Domain s D v⟫_ℝ)),
        ∃ (Ag : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
          (W : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
          (hw : ℝ → Lp ℝ 2 (volume.restrict D))
          (P : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
          (u : SpaceTime d → ℝ),
          (∀ᵐ t ∂volume.restrict (Ioo a b),
            (∀ v : HsZero d s D, Ag t v =
              energyForm K t (fun x => originalg (t, x))
                (Hs.toL2 s (v : Hs d s))) ∧
            (∀ v : HsZero d s D, Integrable
              (energyIntegrand K t (fun x => originalg (t, x))
                (Hs.toL2 s (v : Hs d s))) volume) ∧
            ‖Ag t‖ ≤ (Lambda / 2) *
              (fractionalEnergy s D univ (fun x => originalg (t, x))).toReal ^
                (1 / 2 : ℝ)) ∧
          ‖Ag‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal (Lambda / 2) ^ (2 : ℕ) *
            (∫⁻ t in Ioo a b, fractionalEnergy s D univ
              (fun x => originalg (t, x))) ∧
          (‖W‖ ^ 2 ≤ C_energy * (‖h₀ - hg a‖ ^ 2 + ‖F₀ - gD - Ag‖ ^ 2 +
            (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
            (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
              (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2) ∧
            ∀ t ∈ Icc a b, ‖hw t‖ ^ 2 ≤ C_energy *
              (‖h₀ - hg a‖ ^ 2 + ‖F₀ - gD - Ag‖ ^ 2 +
                (∫ τ in Ioo a b, ‖k τ - gK τ‖) ^ 2 +
                (C_source * R ^ ((d : ℝ) / 2 + 2 * s -
                  (d : ℝ) * invExponent r - 2 * s * invExponent q) *
                    (mixedLpNorm q r (Ioo a b) D f).toReal) ^ 2)) ∧
          ‖P‖ ≤ C_source * R ^ ((d : ℝ) / 2 + 2 * s -
            (d : ℝ) * invExponent r - 2 * s * invExponent q) *
              (mixedLpNorm q r (Ioo a b) D f).toReal ∧
          (∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
            ParabolicEnergy.Represents Z φ →
            Integrable (fun z => f z * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
            P Z = ∫ z in Ioo a b ×ˢ D, f z * φ z) ∧
          ContinuousOn hw (Icc a b) ∧
          hw =ᵐ[volume.restrict (Ioo a b)]
            (fun t => HsZero.toL2Domain s D (W t)) ∧
          ContinuousOn (fun t => hw t + hg t) (Icc a b) ∧
          hw a + hg a = h₀ ∧
          IsWeakSolution s K (Ioo a b) D u (fun z => f₀ z + f z) ∧
          (∀ t x, x ∉ D → u (t, x) = originalg (t, x)) ∧
          (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
            hm.toLp (fun x => u (t, x)) = hw t + hg t) ∧
          (∀ᵐ t ∂volume.restrict (Ioo a b),
            (fun x => u (t, x) - originalg (t, x)) =ᵐ[volume]
              (Hs.toL2 s (W t : Hs d s) : Space d → ℝ)) ∧
          (∀ g₀ : Space d → ℝ, ∀ hg₀ : MemLp g₀ 2 (volume.restrict D),
            hg₀.toLp g₀ = h₀ → ∀ E : Set (Space d), E ⊆ D →
            Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x)
              2 (volume.restrict E)) (𝓝[>] a) (𝓝 0)) := by
  have hd0 : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs.1) hd)
  obtain ⟨C_source, hC_source, hgeometry⟩ :=
    mixedSource_affine_correction_exists_interval hs hd q r hq hr hgap
  refine ⟨C_source, hC_source, ?_⟩
  intro a b hab D hD hbD
  obtain ⟨R, hR, hDB, htime, hform⟩ := hgeometry a b hab D hD.measurableSet hbD
  refine ⟨R, hR, hDB, htime, ?_⟩
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro K lambda Lambda hK hlambda hLambda
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd0 s hs.1 hs.2 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hd0 hs.1 hs.2 D hD hbD hK hlambda hLambda
  have hA : ∀ t v w, A.formOperator t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
    kernelEnergyForm_apply hd0 hs.1 hs.2 D hD hbD hK hlambda hLambda
  obtain ⟨C_energy, hC_energy, hdata⟩ := hform T A hT
  refine ⟨C_energy, hC_energy, ?_⟩
  intro f hf hN F₀ k hk f₀ hf₀ hcommon h₀ originalg hgm hgL2 hgE hgtail
    hg hgc hgsections gD gK hgK hgd
  obtain ⟨Ag, _, _, _, hAgRaw, hAgNorm⟩ := interactionLift_timeFunctional
    hd0 hK hlambda hLambda (Ioo a b) D originalg hgm hgL2 hgE
  have hAg := hAgRaw.mono (fun _ ht => And.intro ht.1 ht.2.1)
  have hgdT : ∀ η : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * T.pivot (hg t) v) =
        ∫ t in Ioo a b, η t * (gD t + T.pivot (gK t)) v := by
    intro η hη hc hi v
    simpa only [HilbertTriple.pivot_apply, hT, HsZero.toL2DomainCLM_apply,
      add_apply] using hgd η hη hc hi v
  obtain ⟨W, hw, P, hbounds, hPbound, hwc, hwae, hcont, hinit, hPpair, heq⟩ :=
    hdata f hf hN F₀ k hk h₀ hg hgc gD Ag gK hgK hgdT
  have hsource : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => (f₀ z + f z) * φ z)
        (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
        (∫ t in Ioo a b, T.pivot (k t) (Z.val.1 t)) + P Z =
          ∫ z in Ioo a b ×ˢ D, (f₀ z + f z) * φ z := by
    intro Z φ hZ
    have hC := hcommon Z φ hZ
    have hF := hPpair Z φ hZ
    have hsum := mixedExterior_product_add
      (volume.restrict (Ioo a b ×ˢ D)) f₀ f φ hC.1 hF.1
    have hCeq : (∫ t in Ioo a b, F₀ t (Z.val.1 t)) +
        (∫ t in Ioo a b, T.pivot (k t) (Z.val.1 t)) =
          ∫ z in Ioo a b ×ˢ D, f₀ z * φ z := by
      simpa only [HilbertTriple.pivot_apply, hT, HsZero.toL2DomainCLM_apply]
        using hC.2
    exact ⟨hsum.1,
      (congrArg₂ (fun x y : ℝ => x + y) hCeq hF.2).trans hsum.2.symm⟩
  have hexu := affineTensor_exists_public_representative hd0 hs.1 hs.2 hab
    D hD hbD K hK hlambda hLambda T hT A hA W hw hwc hwae
    originalg hgm hgE hgtail hg hgc hgsections Ag F₀ hAg k hk P
    (fun z => f₀ z + f z) (hf₀.add hf) hsource heq
  let u : SpaceTime d → ℝ := Classical.choose hexu
  have pu := Classical.choose_spec hexu
  have hwrep : hw =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (W t)) := by
    simpa only [hT, HsZero.toL2DomainCLM_apply] using hwae
  refine ⟨Ag, W, hw, P, u, hAgRaw, hAgNorm, hbounds, hPbound, hPpair,
    hwc, hwrep, hcont, hinit, pu.1, pu.2.1, pu.2.2.1, pu.2.2.2.1, ?_⟩
  intro g₀ hg₀ hg₀init E hED
  exact pu.2.2.2.2 g₀ hg₀ (hg₀init.trans hinit.symm) E hED

end MathLeanDirichletHeatKernelBounds.Internal.Variational
