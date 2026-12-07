/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvaluationWeakSolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionPositivity

/-! Continue the same physical weak solution via its canonical L² datum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

/-- A weak solution with the actual canonical spatial sections agrees
almost everywhere with the physical energy solution on any longer finite
interval. The continued solution uses the same kernel and datum. -/
theorem dirichlet_weak_evolution_continuation_exists
    {d : ℕ} (hd : 0 < d) {s lower upper a b T : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b) (hbT : b ≤ T)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    let μ := (volume : Measure (Space d)).restrict Ω
    let H := Lp ℝ 2 μ
    ∀ (w : SpaceTime d → ℝ) (f : H),
      IsWeakSolution s K (Ioo a b) Ω w 0 →
      (∀ z, z.2 ∉ Ω → w z = 0) →
      (∀ t, ∀ ht : t ∈ Ioo a b, (fun x => w (t, x)) =ᵐ[μ]
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a t ht.1.le f : Space d → ℝ)) →
      ∃ v : SpaceTime d → ℝ, IsWeakSolution s K (Ioo a T) Ω v 0 ∧
        (∀ z, z.2 ∉ Ω → v z = 0) ∧
        w =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] v ∧
        (∀ t, ∀ ht : t ∈ Ioo a T, (fun x => v (t, x)) =ᵐ[μ]
          (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
            a t ht.1.le f : Space d → ℝ)) ∧
        ∀ t ∈ Ioo a T, MemLp (fun x => v (t, x)) 2 μ ∧
          (eLpNorm (fun x => v (t, x)) 2 μ).toReal ≤ ‖f‖ := by
  intro μ H w f hw hwZero hwSec
  have haT := hab.trans_le hbT
  have hf := Lp.memLp f
  obtain ⟨v, h, hv, hvZero, _, _, hvSec, hEvo, hNorm, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ haT Ω hΩ hBounded hK hlower hupper f hf
  rw [Lp.toLp_coeFn f hf] at hEvo hNorm
  have hvSection (t : ℝ) (ht : t ∈ Ioo a T) :
      (fun x => v (t, x)) =ᵐ[μ]
        (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a t ht.1.le f : Space d → ℝ) := by
    have ht' : t ∈ Icc a T := Ioo_subset_Icc_self ht
    obtain ⟨hm, heq⟩ := hvSec t ht'
    have he := hm.coeFn_toLp
    rw [heq, hEvo t ht'] at he
    exact he.symm
  refine ⟨v, hv, (fun z hz => hvZero z.1 z.2 hz), ?_, hvSection, ?_⟩
  · have hMeas : AEStronglyMeasurable v
        (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) :=
      hv.2.2.2.1.mono_measure
        (Measure.restrict_mono_set _ (Set.prod_mono (Ioo_subset_Ioo le_rfl hbT) Subset.rfl))
    apply spacetime_ae_eq_of_ae_spatial_sections hw.2.2.2.1 hMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htT : t ∈ Ioo a T := ⟨ht.1, ht.2.trans_le hbT⟩
    have hEq : (fun x => w (t, x)) =ᵐ[μ] (fun x => v (t, x)) :=
      (hwSec t ht).trans (hvSection t htT).symm
    rw [Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hEq] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact hx hxΩ
    · exact (hwZero (t, x) hxΩ).trans (hvZero t x hxΩ).symm
  · intro t ht
    obtain ⟨hm, heq⟩ := hvSec t (Ioo_subset_Icc_self ht)
    refine ⟨hm, ?_⟩
    rw [← Lp.norm_toLp _ hm, heq]
    exact hNorm t (Ioo_subset_Icc_self ht)

/-- Nonnegative data and the actual spatial sections give a nonnegative
physical solution on the whole exterior-inclusive time cylinder. -/
theorem dirichlet_canonical_sections_nonnegative
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (f : Lp ℝ 2 (volume.restrict Ω))
    (hf : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ f x)
    (w : SpaceTime d → ℝ) (hw : IsWeakSolution s K (Ioo a b) Ω w 0)
    (hwZero : ∀ z, z.2 ∉ Ω → w z = 0)
    (hwSec : ∀ t, ∀ ht : t ∈ Ioo a b, (fun x => w (t, x)) =ᵐ[volume.restrict Ω]
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a t ht.1.le f : Space d → ℝ)) :
    ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ (univ : Set (Space d))), 0 ≤ w z := by
  let u (z : SpaceTime d) := max (w z) 0
  have hUMeas : AEStronglyMeasurable u
      (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hw.2.2.2.1
  have hEq : w =ᵐ[volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))] u := by
    apply spacetime_ae_eq_of_ae_spatial_sections hw.2.2.2.1 hUMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hEvo := dirichlet_evolution_nonnegative hd hs hs₁ hab Ω hΩ hBounded
      hK hlower hupper f hf t (Ioo_subset_Icc_self ht)
    have hPos : ∀ᵐ x ∂volume.restrict Ω, 0 ≤ w (t, x) := by
      filter_upwards [hEvo, hwSec t ht] with x hx he
      exact hx.trans_eq he.symm
    rw [Measure.restrict_univ]
    filter_upwards [(ae_restrict_iff' hΩ.measurableSet).mp hPos] with x hx
    by_cases hxΩ : x ∈ Ω
    · exact (max_eq_left (hx hxΩ)).symm
    · have hZero := hwZero (t, x) hxΩ
      change w (t, x) = max (w (t, x)) 0
      rw [hZero, max_self]
  filter_upwards [hEq] with z hz
  rw [hz]
  exact le_max_right _ _

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
