/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedUpperDualL1Order
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePotentialOrder

/-! Nonpositivity from the actual physical tensor inequality on nonnegative
tests, with nonpositive split sources and no lower kernel bound. The full
interaction-energy and genuine trace hypotheses remain explicit. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem orderedSubsolutionNonpos_scalar (p p₀ e g k : ℝ)
    (hbalance : p - p₀ + e ≤ g + k) (h₀ : p₀ = 0)
    (he : 0 ≤ e) (hg : g ≤ 0) (hk : k ≤ 0) : p ≤ 0 := by
  linarith only [hbalance, h₀, he, hg, hk]

private theorem orderedSubsolutionNonpos_interval {a b t : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    {f : ℝ → ℝ} (hf : f ≤ᵐ[volume.restrict (Ioo a b)] 0) :
    (∫ τ in a..t, f τ) ≤ 0 := by
  simp only [intervalIntegral.integral_of_le hat, integral_Ioc_eq_integral_Ioo]
  exact integral_nonpos_of_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl htb) hf)

private theorem orderedSubsolutionNonpos_spacetime {d : ℕ} (I : Set ℝ)
    (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)))
    (hsections : ∀ᵐ τ ∂volume.restrict I,
      (fun x => u (τ, x)) ≤ᵐ[volume.restrict D] 0) :
    u ≤ᵐ[volume.restrict (I ×ˢ D)] 0 := by
  have heq := hu.ae_eq_mk
  have hslices := ae_slices_of_ae_spacetime_restrict heq
  have hmk : ∀ᵐ τ ∂volume.restrict I,
      (fun x => hu.mk u (τ, x)) ≤ᵐ[volume.restrict D] 0 := by
    filter_upwards [hsections, hslices] with τ hτ heqτ
    filter_upwards [hτ, heqτ] with x hx heqx
    exact heqx ▸ hx
  have hprod : (hu.mk u) ≤ᵐ[volume.restrict (I ×ˢ D)] 0 := by
    have hp : (hu.mk u) ≤ᵐ[(volume.restrict I).prod (volume.restrict D)] 0 :=
      (Measure.ae_prod_iff_ae_ae
        (measurableSet_le hu.measurable_mk measurable_const)).mpr hmk
    exact (congrArg (fun μ : Measure (SpaceTime d) => (hu.mk u) ≤ᵐ[μ] 0)
      (spacetime_restrict_eq_prod I D)).mpr hp
  filter_upwards [heq, hprod] with z hz hn
  exact hz.symm ▸ hn

/-- An actual physical tensor inequality with nonpositive exterior values, initial
trace and split sources remains nonpositive at every trace time and almost
everywhere in the interior cylinder. No lower kernel bound is used. -/
theorem orderedPhysical_dualL1_nonpos_of_tensor_inequality
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (hL2 : MemLp u 2 ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (hEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    {K : Kernel d} {Lambda : ℝ}
    (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hGnonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (v : Hs d s)) → G τ v ≤ 0)
    (hknonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (k τ : Space d → ℝ) ≤ᵐ[volume.restrict D] 0)
    (hinitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D] 0)
    (hweak : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      (∀ x : ℝ, 0 ≤ η x) → ∀ v : HsZero d s D,
        (∀ᵐ x ∂volume.restrict D,
          0 ≤ ((energyTriple hd s hs0 hs1 D hD).inclusion v : Space d → ℝ) x) →
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) v) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep v)) ≤
        (∫ τ in Ioo a b, η τ * G τ v) +
          (∫ τ in Ioo a b, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D v))) :
    (∀ t ∈ Icc a b, (h t : Space d → ℝ) ≤ᵐ[volume.restrict D] 0) ∧
      u ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] 0 := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let I : Set ℝ := Ioo a b
  have hpositive := orderedTimeMollify_positivePart_dualL1_upper_form_balance_le_all_endpoints
    hd s a b hs0 hs1 hab D hD u hu hL2 hEnergy hTail hExterior h hcont htrace
    hLambda hKm hK G k hk hweak
  let P : ParabolicEnergy d s D I := Classical.choose hpositive
  have hFacts := Classical.choose_spec hpositive
  have hRep : ParabolicEnergy.Represents P (fun z => positivePart (u z)) := hFacts.1
  have hbalance := hFacts.2.2.2.2.2
  have hGsign : (fun τ => G τ (P.val.1 τ)) ≤ᵐ[volume.restrict I] 0 := by
    filter_upwards [hGnonpos, hRep.2] with τ hGτ hPτ
    apply hGτ (P.val.1 τ)
    filter_upwards [hPτ] with x hx
    exact hx.symm ▸ le_max_right (u (τ, x)) 0
  have hksign : (fun τ => inner ℝ (k τ) (positivePartL2 (h τ))) ≤ᵐ[
      volume.restrict I] 0 := by
    filter_upwards [hknonpos] with τ hτ
    exact l2_inner_positivePart_nonpos (k τ) (h τ) hτ
  have h₀ : positivePartPotential (h a) = 0 :=
    (positivePartPotential_eq_zero_iff (h a)).mpr hinitial
  have horder : ∀ t ∈ Icc a b, (h t : Space d → ℝ) ≤ᵐ[volume.restrict D] 0 := by
    intro t ht
    have hG := orderedSubsolutionNonpos_interval ht.1 ht.2 hGsign
    have hk' := orderedSubsolutionNonpos_interval ht.1 ht.2 hksign
    have hform : 0 ≤ ∫ τ in a..t,
        energyForm K τ (fun x => u (τ, x)) (fun x => positivePart (u (τ, x))) := by
      simp only [intervalIntegral.integral_of_le ht.1]
      exact integral_nonneg fun τ => energyForm_positivePart_nonneg K τ (fun x => u (τ, x))
    exact (positivePartPotential_le_zero_iff (h t)).mp
      (orderedSubsolutionNonpos_scalar _ _ _ _ _ (hbalance a t le_rfl ht.1 ht.2)
        h₀ hform hG hk')
  refine ⟨horder, ?_⟩
  apply orderedSubsolutionNonpos_spacetime (Ioo a b) D u
    (hu.mono_measure (Measure.restrict_mono
      (prod_mono_right (subset_univ D)) le_rfl))
  filter_upwards [htrace, ae_restrict_mem measurableSet_Ioo] with τ hτ hτI
  have hτorder := horder τ ⟨hτI.1.le, hτI.2.le⟩
  filter_upwards [hτ, hτorder] with x hx hn
  exact hx ▸ hn

end MathLeanDirichletHeatKernelBounds.Internal.Variational
