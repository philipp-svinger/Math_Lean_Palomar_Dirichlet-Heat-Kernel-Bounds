/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRepresentedEnergyBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! The public common-source energy identity for the actual elliptic kernel. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- Construct the canonical triple and kernel form, and derive the physical
endpoint energy formula for an arbitrary public zero-exterior solution. The
common source is characterized through actual spatial L² pairings on all
energy tests, independently of any solution or desired endpoint identity. -/
theorem public_strictMixed_commonSource_energy_balance
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (hab : a < b) {D : Set (Space d)}
    {lambda Lambda : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u c f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u (fun z => c z + f z))
    (hz : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (hc : AEStronglyMeasurable c (volume.restrict (Ioo a b ×ˢ D))) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∀ (F₀ : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (k : ℝ → Lp ℝ 2 (volume.restrict D))
      (_hk : Integrable k (volume.restrict (Ioo a b)))
      (_hcommon : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (χ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W χ →
        Integrable (fun z => c z * χ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∫ t in Ioo a b, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
          (∫ t in Ioo a b, ⟪k t, HsZero.toL2Domain s D ((W.val.1 : ℝ → HsZero d s D) t)⟫_ℝ) =
            ∫ z in Ioo a b ×ˢ D, c z * χ z),
      ∃ (U : ParabolicEnergy d s D (Ioo a b))
        (h : ℝ → Lp ℝ 2 (volume.restrict D)),
        ParabolicEnergy.Represents U u ∧ ContinuousOn h (Icc a b) ∧
        h =ᵐ[volume.restrict (Ioo a b)]
          (fun t => HsZero.toL2Domain s D ((U.val.1 : ℝ → HsZero d s D) t)) ∧
        ∀ c₀ e : ℝ, c₀ ∈ Icc a b → e ∈ Icc a b → c₀ ≤ e →
          IntegrableOn (fun t => energyForm K t (fun x => u (t, x))
            (fun x => u (t, x))) (Ioo c₀ e) volume ∧
          Integrable (fun z => (c z + f z) * u z)
            (volume.restrict (Ioo c₀ e ×ˢ D)) ∧
          (1 / 2 : ℝ) * ‖h e‖ ^ 2 - (1 / 2 : ℝ) * ‖h c₀‖ ^ 2 +
              (∫ t in c₀..e, energyForm K t (fun x => u (t, x))
                (fun x => u (t, x))) =
            ∫ z in Ioo c₀ e ×ˢ D, (c z + f z) * u z := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  intro F₀ k hk hcommon
  have hdpos : 0 < d := by
    exact_mod_cast (show (0 : ℝ) < (d : ℝ) by linarith [hs.1, hd])
  have hD : IsOpen D := hu.2.1
  have hbD : Bornology.IsBounded D := hu.2.2.1
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hdpos s hs.1 hs.2 D hD
  have hT : T.inclusion = HsZero.toL2DomainCLM s D := rfl
  let A : MeasurableEnergyForm T :=
    kernelEnergyForm hdpos hs.1 hs.2 D hD hbD hK hlambda hLambda
  have hA : ∀ t v z, A.formOperator t v z =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (z : Hs d s)) := by
    intro t v z
    exact kernelEnergyForm_apply hdpos hs.1 hs.2 D hD hbD hK hlambda hLambda t v z
  have hcommonT : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (χ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W χ →
      Integrable (fun z => c z * χ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, F₀ t ((W.val.1 : ℝ → HsZero d s D) t)) +
        (∫ t in Ioo a b, T.pivot (k t) ((W.val.1 : ℝ → HsZero d s D) t)) =
          ∫ z in Ioo a b ×ˢ D, c z * χ z := by
    intro W χ hχ
    exact hcommon W χ hχ
  exact public_strictMixed_representedCommon_energy_balance hs hd q r hq hr hgap
    a b hab hu hz hf hN hc T hT A hA F₀ k hk hcommonT

end MathLeanDirichletHeatKernelBounds.Internal.Variational
