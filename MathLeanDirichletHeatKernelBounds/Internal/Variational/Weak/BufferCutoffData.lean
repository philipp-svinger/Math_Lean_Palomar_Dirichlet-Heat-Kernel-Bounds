/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BufferedInteractionCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SeparatedTailSource

/-! Data carried by the literal spatial cutoff beyond an open buffer, and the
actual separated far-field source for arbitrary data with an integrated tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal

/-- Cutting off an arbitrary function beyond a buffer preserves its interior
values and product `L²` class, contracts its integrated weighted tail, and
recovers finite full interaction energy from the local buffered energy. -/
theorem bufferCutoff_data_of_localEnergy_tail {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {I : Set ℝ} {D U : Set (Space d)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hL2 : MemLp u 2 (volume.restrict (I ×ˢ D)))
    (hE : (∫⁻ t in I, fractionalEnergy s D U (fun x => u (t, x))) < ∞)
    (hTail : (∫⁻ t in I, weightedTailNorm s (fun x => u (t, x))) < ∞) :
    let w : SpaceTime d → ℝ := (univ ×ˢ U).indicator u
    AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧
      MemLp w 2 (volume.restrict (I ×ˢ D)) ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ∞ ∧
      (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ ∧
      (∀ t x, x ∈ D → w (t, x) = u (t, x)) := by
  classical
  let S : Set (SpaceTime d) := univ ×ˢ U
  let w : SpaceTime d → ℝ := S.indicator u
  change AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧
    MemLp w 2 (volume.restrict (I ×ˢ D)) ∧
    (∫⁻ t in I, fractionalEnergy s D univ (fun x => w (t, x))) < ∞ ∧
    (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ ∧
    (∀ t x, x ∈ D → w (t, x) = u (t, x))
  have hS : MeasurableSet S := MeasurableSet.univ.prod hU.measurableSet
  let Φ : SpaceTime d → ℝ := S.indicator (hu.mk u)
  have hΦ : Measurable Φ := hu.measurable_mk.indicator hS
  have hwEqΦ : w =ᵐ[volume.restrict (I ×ˢ univ)] Φ := by
    filter_upwards [hu.ae_eq_mk] with z hz
    by_cases hzS : z ∈ S
    · simpa only [w, Φ, Set.indicator_of_mem hzS] using hz
    · simp only [w, Φ, Set.indicator_of_notMem hzS]
  have hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) :=
    hΦ.aestronglyMeasurable.congr hwEqΦ.symm
  have hDsubset : D ⊆ U := subset_closure.trans hDU
  have hmemD : ∀ᵐ z ∂volume.restrict (I ×ˢ D), z.2 ∈ D := by
    have hset : I ×ˢ D ⊆ (univ : Set ℝ) ×ˢ D :=
      prod_mono (subset_univ I) Subset.rfl
    exact (ae_restrict_of_ae_restrict_of_subset hset
      (ae_restrict_mem (MeasurableSet.univ.prod hD.measurableSet))).mono
        fun _ hz => hz.2
  have hwEqD : w =ᵐ[volume.restrict (I ×ˢ D)] u := by
    filter_upwards [hmemD] with z hz
    have hzS : z ∈ S := ⟨mem_univ _, hDsubset hz⟩
    simp only [w, Set.indicator_of_mem hzS]
  have hfull := bufferCutoff_integratedInteractionEnergy hd hs hD hb hU hDU
    u hu hL2 hE
  have htailSlice (t : ℝ) :
      weightedTailNorm s (fun x => w (t, x)) ≤
        weightedTailNorm s (fun x => u (t, x)) := by
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ U
    · have hwx : w (t, x) = u (t, x) := by simp [w, S, hx]
      rw [hwx]
    · have hwx : w (t, x) = 0 := by simp [w, S, hx]
      rw [hwx]
      simp only [abs_zero, zero_div, ENNReal.ofReal_zero]
      exact bot_le
  have htailW :
      (∫⁻ t in I, weightedTailNorm s (fun x => w (t, x))) < ∞ := by
    apply lt_of_le_of_lt _ hTail
    exact lintegral_mono fun t => htailSlice t
  refine ⟨hw, ?_, hfull, htailW, ?_⟩
  · exact hL2.ae_eq hwEqD.symm
  · intro t x hx
    have hzS : (t, x) ∈ S := ⟨mem_univ _, hDsubset hx⟩
    simp only [w, Set.indicator_of_mem hzS]

/-- On separated open buffers, the actual exterior kernel source has an
`L¹`-in-time `L²(D)` representative. Its positive constant is selected from
the geometry before the interval, data, kernel, and upper coefficient. -/
theorem buffered_tailSource_bochnerL1
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (D U : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ) (K : Kernel d) (Λ : ℝ),
        Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2) →
        0 ≤ Λ →
        (∀ t x y, x ≠ y →
          K t x y ≤ ENNReal.ofReal
            (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) →
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        (∫⁻ t in I, weightedTailNorm s (fun y => u (t, y))) < ∞ →
        ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
          Integrable k (volume.restrict I) ∧
          (∀ᵐ t ∂volume.restrict I,
            (k t : Space d → ℝ) =ᵐ[volume.restrict D]
              fun x => ∫ y in Uᶜ, u (t, y) * (K t x y).toReal) ∧
          (∀ᵐ t ∂volume.restrict I, ∀ x ∈ D,
            IntegrableOn (fun y => u (t, y) * (K t x y).toReal) Uᶜ volume) ∧
          (∀ᵐ t ∂volume.restrict I,
            ‖k t‖ ≤ C * Λ * Real.sqrt (volume D).toReal *
              (weightedTailNorm s (fun y => u (t, y))).toReal) ∧
          (∫ t, ‖k t‖ ∂volume.restrict I) ≤
            C * Λ * Real.sqrt (volume D).toReal *
              (∫ t, (weightedTailNorm s (fun y => u (t, y))).toReal
                ∂volume.restrict I) := by
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hb hU hDU
  obtain ⟨C, hC, hsource⟩ := separatedTailSource_bochnerL1 hd s hs D U hb
    hD.measurableSet hU.measurableSet δ hδ hsep
  refine ⟨C, hC, ?_⟩
  intro I u K Λ hK hcoefficient_nonneg hupper hu hTail
  have hη : Measurable (fun _ : Space d => (1 : ℝ)) := measurable_const
  have hηbound : ∀ x ∈ D, ‖(fun _ : Space d => (1 : ℝ)) x‖ ≤ 1 := by
    intro x hx
    simp
  obtain ⟨k, hk, hrepresentation, habsolute, hnorm, hintegral⟩ :=
    hsource I u (fun _ => (1 : ℝ)) K Λ hη hηbound hK
      hcoefficient_nonneg hupper hu hTail
  refine ⟨k, hk, ?_, habsolute, hnorm, hintegral⟩
  filter_upwards [hrepresentation] with t ht
  simpa only [separatedTailSource, one_mul] using ht

end MathLeanDirichletHeatKernelBounds.Internal.Variational
