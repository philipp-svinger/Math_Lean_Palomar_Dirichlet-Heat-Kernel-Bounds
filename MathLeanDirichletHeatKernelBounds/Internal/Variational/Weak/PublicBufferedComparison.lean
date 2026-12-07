/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicFullInteractionNonpos
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBufferCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicOrderSubtraction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedDifferenceData

/-! Comparison in the original buffered public energy class, with genuine
continuous interior traces. The original functions need no full interaction
energy: cutting off beyond the buffer preserves the required inequality. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Nonpositivity of an actual buffered public homogeneous subsolution at every
continuous trace time and almost everywhere in the interior. Full interaction
energy is derived for a cutoff, never imposed on the original solution. -/
theorem weakSubsolution_zero_nonpos {d : ℕ} (hd : 0 < d)
    (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) {K : Kernel d} (u : SpaceTime d → ℝ)
    (hu : IsWeakSubsolution s K (Ioo a b) D u (fun _ => 0))
    (hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (hinitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D] 0)
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    (∀ t ∈ Icc a b, (h t : Space d → ℝ) ≤ᵐ[volume.restrict D] 0) ∧
      u ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] 0 := by
  classical
  obtain ⟨U, hU, hDU, hE⟩ := hu.2.2.2.2.2.2.2.1
  let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
  have hw := weakSubsolution_bufferCutoff hd hs0 hKm hK hΛ hu hU hDU hE hExterior
  have hD := hu.2.1
  have hDsub : D ⊆ U := subset_closure.trans hDU
  have hwInterior : ∀ t x, x ∈ D → w (t, x) = u (t, x) := by
    intro t x hx
    change (univ ×ˢ U).indicator u (t, x) = _
    exact indicator_of_mem (show (t, x) ∈ (univ : Set ℝ) ×ˢ U from
      ⟨mem_univ _, hDsub hx⟩) u
  have hwExterior : w ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    by_cases hzU : z.2 ∈ U
    · simpa only [w, indicator_of_mem (show z ∈ univ ×ˢ U from ⟨mem_univ _, hzU⟩)] using hz
    · simp only [w, indicator_of_notMem (show z ∉ univ ×ˢ U from fun h => hzU h.2), Pi.zero_apply,
        le_refl]
  have hwTrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => w (t, x)) := by
    filter_upwards [htrace] with t ht
    filter_upwards [ht, ae_restrict_mem hD.measurableSet] with x hx hxD
    exact hx.trans (hwInterior t x hxD).symm
  have hnonpos := weakSubsolution_zero_nonpos_of_fullInteraction hd s a b hs0 hs1
    hab D w hw.1 hw.2 hwExterior h hcont hwTrace hinitial hΛ hKm hK
  refine ⟨hnonpos.1, ?_⟩
  filter_upwards [hnonpos.2, ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet)] with z hz
    hzD
  rwa [hwInterior z.1 z.2 hzD.2] at hz

/-- Ordered initial, exterior and physical source data preserve order between
literal buffered public subsolutions and supersolutions with genuine continuous
interior traces. The actual source pairings are supplied by the public predicates;
no full interaction energy or common mixed exponent is added. -/
theorem weakSubSup_buffered_comparison {d : ℕ} (hd : 0 < d)
    (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) {K : Kernel d} (u v fᵤ fᵥ : SpaceTime d → ℝ)
    (hu : IsWeakSubsolution s K (Ioo a b) D u fᵤ)
    (hv : IsWeakSupersolution s K (Ioo a b) D v fᵥ)
    (hsource : fᵤ ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] fᵥ)
    (hExterior : u ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] v)
    (hᵤ hᵥ : ℝ → Lp ℝ 2 (volume.restrict D))
    (hᵤcont : ContinuousOn hᵤ (Icc a b)) (hᵥcont : ContinuousOn hᵥ (Icc a b))
    (hᵤtrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hᵤ t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (hᵥtrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (hᵥ t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (t, x)))
    (hinitial : (hᵤ a : Space d → ℝ) ≤ᵐ[volume.restrict D] (hᵥ a : Space d → ℝ))
    {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) :
    (∀ t ∈ Icc a b,
      (hᵤ t : Space d → ℝ) ≤ᵐ[volume.restrict D] (hᵥ t : Space d → ℝ)) ∧
      u ≤ᵐ[volume.restrict (Ioo a b ×ˢ D)] v := by
  have hsub := weakSubsolution_sub_supersolution_of_source_le hu hv hsource
  have htrace := orderedDifference_trace D u v hᵤ hᵥ hᵤcont hᵥcont hᵤtrace hᵥtrace
  have hExtDiff : (fun z => u z - v z) ≤ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [hExterior] with z hz
    exact sub_nonpos.mpr hz
  have hInitDiff : ((hᵤ a - hᵥ a : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) ≤ᵐ[
      volume.restrict D] 0 := by
    filter_upwards [hinitial, Lp.coeFn_sub (hᵤ a) (hᵥ a)] with x hx heq
    simpa only [heq, Pi.sub_apply, Pi.zero_apply] using sub_nonpos.mpr hx
  have hnonpos := weakSubsolution_zero_nonpos hd s a b hs0 hs1 hab D
    (fun z => u z - v z) hsub hExtDiff (fun t => hᵤ t - hᵥ t)
    htrace.1 htrace.2 hInitDiff hΛ hKm hK
  refine ⟨?_, ?_⟩
  · intro t ht
    filter_upwards [hnonpos.1 t ht, Lp.coeFn_sub (hᵤ t) (hᵥ t)] with x hx heq
    simp only [Pi.sub_apply] at heq
    exact sub_nonpos.mp (heq ▸ hx)
  · filter_upwards [hnonpos.2] with z hz
    exact sub_nonpos.mp hz

end MathLeanDirichletHeatKernelBounds.Internal.Variational
