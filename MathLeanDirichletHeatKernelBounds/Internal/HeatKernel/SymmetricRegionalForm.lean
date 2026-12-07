/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Splitting a symmetric form with a spatially supported test. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

theorem integral_pair_regional_add_cross_of_symmetric
    {d : ℕ} (D : Set (Space d)) (hD : MeasurableSet D)
    (f : Space d × Space d → ℝ) (hInt : Integrable f volume)
    (hSymm : ∀ z, f z.swap = f z)
    (hSupport : ∀ z ∈ Dᶜ ×ˢ Dᶜ, f z = 0) :
    (∫ z, f z) = (∫ z in D ×ˢ D, f z) + 2 * (∫ z in D ×ˢ Dᶜ, f z) := by
  let μ : Measure (Space d × Space d) := volume
  have hSplit (S : Set (Space d)) (hS : MeasurableSet S) :
      (∫ z in S ×ˢ (univ : Set (Space d)), f z ∂μ) =
        (∫ z in S ×ˢ D, f z ∂μ) + ∫ z in S ×ˢ Dᶜ, f z ∂μ := by
    have hDis : Disjoint (S ×ˢ D) (S ×ˢ Dᶜ) :=
      Set.disjoint_left.mpr (fun _ hz hw => hw.2 hz.2)
    have hEq := setIntegral_union hDis (hS.prod hD.compl)
      (hInt.integrableOn : IntegrableOn f (S ×ˢ D) μ)
      (hInt.integrableOn : IntegrableOn f (S ×ˢ Dᶜ) μ)
    have hUnion : (S ×ˢ D) ∪ (S ×ˢ Dᶜ) = S ×ˢ univ := by
      ext z
      by_cases hz : z.2 ∈ D <;> simp [Set.mem_prod, hz]
    simpa only [hUnion] using hEq
  have hTop : (D ×ˢ (univ : Set (Space d)))ᶜ = Dᶜ ×ˢ univ := by
    ext z
    simp
  have hAll : (∫ z, f z ∂μ) = (∫ z in D ×ˢ univ, f z ∂μ) +
      ∫ z in Dᶜ ×ˢ univ, f z ∂μ := by
    rw [← hTop]
    exact (integral_add_compl (hD.prod MeasurableSet.univ) hInt).symm
  have hSwap : (fun z : Space d × Space d => f z.swap) = f := funext hSymm
  have hCross : (∫ z in Dᶜ ×ˢ D, f z ∂μ) = ∫ z in D ×ˢ Dᶜ, f z ∂μ := by
    rw [space_pair_restrict_eq_prod, space_pair_restrict_eq_prod]
    have h := integral_prod_swap (μ := (volume : Measure (Space d)).restrict D)
      (ν := (volume : Measure (Space d)).restrict Dᶜ) f
    simpa only [hSwap] using h
  have hZero : (∫ z in Dᶜ ×ˢ Dᶜ, f z ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (hD.compl.prod hD.compl)] with z hz
    simpa only [Pi.zero_apply] using hSupport z hz
  rw [hAll, hSplit D hD, hSplit Dᶜ hD.compl, hCross, hZero]
  ring

/-- An integrable symmetric form with its test supported in the set `D`
splits into the regional half-form and one oriented exterior term. -/
theorem energyForm_eq_regional_add_cross_of_symmetric
    {d : ℕ} (K : Kernel d) (t : ℝ)
    (hSymm : ∀ x y, K t x y = K t y x)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (u v : Space d → ℝ) (hv : ∀ x ∉ D, v x = 0)
    (hInt : Integrable (energyIntegrand K t u v) volume) :
    energyForm K t u v =
      (1 / 2 : ℝ) * (∫ z in D ×ˢ D, energyIntegrand K t u v z) +
        ∫ z in D ×ˢ Dᶜ, energyIntegrand K t u v z := by
  let f := energyIntegrand K t u v
  have hSwap (z : Space d × Space d) : f z.swap = f z := by
    change (u z.2 - u z.1) * (v z.2 - v z.1) * (K t z.2 z.1).toReal =
      (u z.1 - u z.2) * (v z.1 - v z.2) * (K t z.1 z.2).toReal
    rw [hSymm z.2 z.1]
    ring
  have hZero (z : Space d × Space d) (hz : z ∈ Dᶜ ×ˢ Dᶜ) : f z = 0 := by
    simp only [f, energyIntegrand, hv z.1 hz.1, hv z.2 hz.2, sub_self, mul_zero, zero_mul]
  have hSplit := integral_pair_regional_add_cross_of_symmetric D hD f hInt hSwap hZero
  have hForm : energyForm K t u v = (1 / 2 : ℝ) * ∫ z, f z :=
    congrArg ((1 / 2 : ℝ) * ·) (integral_space_pair_eq_iterated f hInt).symm
  rw [hForm, hSplit]
  ring

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
