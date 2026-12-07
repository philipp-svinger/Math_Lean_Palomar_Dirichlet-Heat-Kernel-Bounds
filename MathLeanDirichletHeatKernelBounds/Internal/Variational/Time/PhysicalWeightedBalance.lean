/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Scalar weighted testing while retaining the physical spacetime source.
These are general balance lemmas; a PDE consumer must supply its actual
integrable densities and its proved endpoint balance. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped Interval

private theorem physicalSource_slice_integrable {d : ℕ}
    {J : Set ℝ} {D : Set (Space d)} {g : SpaceTime d → ℝ}
    (hg : Integrable g (volume.restrict (J ×ˢ D))) :
    IntegrableOn (fun t => ∫ x in D, g (t, x)) J volume := by
  have hg' : Integrable g ((volume.restrict J).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod J D]
    exact hg
  exact hg'.integral_prod_left

private theorem physicalSource_intervalIntegral_eq {d : ℕ}
    {c e : ℝ} {D : Set (Space d)} {g : SpaceTime d → ℝ}
    (hce : c ≤ e) (hg : Integrable g (volume.restrict (Ioo c e ×ˢ D))) :
    (∫ t in c..e, ∫ x in D, g (t, x)) = ∫ z in Ioo c e ×ˢ D, g z := by
  have hg' : Integrable g
      ((volume.restrict (Ioo c e)).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod (Ioo c e) D]
    exact hg
  rw [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo]
  exact (integral_prod g hg').symm.trans
    (by rw [spacetime_restrict_eq_prod (Ioo c e) D])

private theorem physicalSource_weighted_integral {d : ℕ}
    {c e : ℝ} {D : Set (Space d)} {g : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hce : c ≤ e)
    (hg : Integrable g (volume.restrict (Ioo c e ×ˢ D)))
    (η : ℝ → ℝ) (hη : Continuous η) :
    Integrable (fun z : SpaceTime d => η z.1 * g z)
        (volume.restrict (Ioo c e ×ˢ D)) ∧
      (∫ t in c..e, η t * ∫ x in D, g (t, x)) =
        ∫ z in Ioo c e ×ˢ D, η z.1 * g z := by
  obtain ⟨C, hC⟩ :=
    IsCompact.exists_bound_of_continuousOn isCompact_Icc hη.continuousOn
  have hηmeas : AEStronglyMeasurable (fun z : SpaceTime d => η z.1)
      (volume.restrict (Ioo c e ×ˢ D)) :=
    (hη.comp continuous_fst).aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hηbound : ∀ᵐ z ∂volume.restrict (Ioo c e ×ˢ D), ‖η z.1‖ ≤ C := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD)] with z hz
    exact hC z.1 ⟨hz.1.1.le, hz.1.2.le⟩
  have hweighted := hg.bdd_mul hηmeas hηbound
  refine ⟨hweighted, ?_⟩
  calc
    _ = ∫ t in c..e, ∫ x in D, η t * g (t, x) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact (integral_const_mul (η t) (fun x => g (t, x))).symm
    _ = _ := physicalSource_intervalIntegral_eq hce hweighted

private theorem physicalEnergy_primitive_rearrange (E₀ E₁ form source density : ℝ)
    (hbalance : E₁ - E₀ + form = source)
    (hdensity : density = source - form) : E₁ = E₀ + density := by
  linarith only [hbalance, hdensity]

/-- An actual integrable physical source and form density, together with their
proved endpoint balance, give absolute continuity and the full signed weighted
identity on every closed subinterval. No PDE testing assertion is assumed here. -/
theorem physicalEnergyBalance_weighted_identity {d : ℕ} {a b : ℝ}
    (hab : a ≤ b) (D : Set (Space d)) (hD : MeasurableSet D)
    (E F : ℝ → ℝ) (g : SpaceTime d → ℝ)
    (hF : IntegrableOn F (Ioo a b) volume)
    (hg : Integrable g (volume.restrict (Ioo a b ×ˢ D)))
    (hbalance : ∀ r t, a ≤ r → r ≤ t → t ≤ b →
      E t - E r + (∫ τ in r..t, F τ) = ∫ z in Ioo r t ×ˢ D, g z) :
    AbsolutelyContinuousOnInterval E a b ∧
      ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      ∀ η : ℝ → ℝ, ContDiff ℝ 1 η →
        IntervalIntegrable (fun t => η t * F t) volume c e ∧
        IntervalIntegrable (fun t => deriv η t * E t) volume c e ∧
        Integrable (fun z : SpaceTime d => η z.1 * g z)
          (volume.restrict (Ioo c e ×ˢ D)) ∧
        η e * E e - η c * E c + (∫ t in c..e, η t * F t) =
          (∫ t in c..e, deriv η t * E t) +
            ∫ z in Ioo c e ×ˢ D, η z.1 * g z := by
  let S : ℝ → ℝ := fun t => ∫ x in D, g (t, x)
  let ρ : ℝ → ℝ := fun t => S t - F t
  have hS : IntegrableOn S (Ioo a b) volume := physicalSource_slice_integrable hg
  have hprimitive : ∀ c e, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
      IntervalIntegrable ρ volume c e ∧
        ∀ t ∈ uIcc c e, E t = E c + ∫ τ in c..t, ρ τ := by
    intro c e hc he hce
    have hsub : Ioo c e ⊆ Ioo a b := fun _ ht =>
      ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
    have hSc : IntervalIntegrable S volume c e :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).mpr (hS.mono_set hsub)
    have hFc : IntervalIntegrable F volume c e :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).mpr (hF.mono_set hsub)
    refine ⟨hSc.sub hFc, ?_⟩
    intro t ht
    have ht' : t ∈ Icc c e := by simpa only [uIcc_of_le hce] using ht
    have hct : c ≤ t := ht'.1
    have htb : t ≤ b := ht'.2.trans he.2
    have hsubct : Ioo c t ⊆ Ioo a b := fun _ hτ =>
      ⟨lt_of_le_of_lt hc.1 hτ.1, lt_of_lt_of_le hτ.2 htb⟩
    have hSct : IntervalIntegrable S volume c t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hct).mpr (hS.mono_set hsubct)
    have hFct : IntervalIntegrable F volume c t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hct).mpr (hF.mono_set hsubct)
    have hgct := IntegrableOn.mono_set hg (Set.prod_mono hsubct Subset.rfl)
    have hsource := physicalSource_intervalIntegral_eq hct hgct
    have hdensity : (∫ τ in c..t, ρ τ) =
        (∫ z in Ioo c t ×ˢ D, g z) - ∫ τ in c..t, F τ := by
      exact (intervalIntegral.integral_sub hSct hFct).trans
        (congrArg (fun x : ℝ => x - ∫ τ in c..t, F τ) hsource)
    exact physicalEnergy_primitive_rearrange _ _ _ _ _
      (hbalance c t hc.1 hct htb) hdensity
  have hbase := hprimitive a b (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  refine ⟨energyBalance_absolutelyContinuous E ρ hbase.1 hbase.2, ?_⟩
  intro c e hc he hce η hη
  have hceData := hprimitive c e hc he hce
  have hweighted := energyBalance_weighted_identity E ρ hceData.1 hceData.2 η hη
  have hsub : Ioo c e ⊆ Ioo a b := fun _ ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hηS : IntervalIntegrable (fun t => η t * S t) volume c e :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).mpr
      (hS.mono_set hsub)).continuousOn_mul hη.continuous.continuousOn
  have hηF : IntervalIntegrable (fun t => η t * F t) volume c e :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hce).mpr
      (hF.mono_set hsub)).continuousOn_mul hη.continuous.continuousOn
  have hsource := physicalSource_weighted_integral hD hce
    (IntegrableOn.mono_set hg (Set.prod_mono hsub Subset.rfl)) η hη.continuous
  have hdensity : (∫ t in c..e, η t * ρ t) =
      (∫ z in Ioo c e ×ˢ D, η z.1 * g z) - ∫ t in c..e, η t * F t := by
    calc
      _ = ∫ t in c..e, (η t * S t - η t * F t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact mul_sub _ _ _
      _ = (∫ t in c..e, η t * S t) - ∫ t in c..e, η t * F t :=
        intervalIntegral.integral_sub hηS hηF
      _ = _ := congrArg (fun x : ℝ => x - ∫ t in c..e, η t * F t) hsource.2
  refine ⟨hηF, hweighted.1, hsource.1, ?_⟩
  linarith only [hweighted.2.2, hdensity]

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
