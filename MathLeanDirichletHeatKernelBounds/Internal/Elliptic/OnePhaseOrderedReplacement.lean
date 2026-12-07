/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseHarmonicReplacementL2
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionEulerOrder
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticComparison
import Mathlib.MeasureTheory.Function.L2Space

/-! An ordered harmonic replacement for a bounded one-phase minimum. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open Variational
open scoped ENNReal

private theorem hsZero_ball_mem_domain {d : ℕ} {s : ℝ}
    {B D : Set (Space d)} (hBD : B ⊆ D) (p : HsZero d s B) :
    (p : Hs d s) ∈ HsZero d s D := by
  let wfun : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hzeroD : wfun =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    exact ae_restrict_of_ae_restrict_of_subset
      (compl_subset_compl.mpr hBD)
      (HsZero.exterior_ae_zero s B p)
  apply Lp.ext
  exact (LpToLpRestrictCLM_coeFn ℝ Dᶜ
      (Hs.toL2 s (p : Hs d s))).trans
    (hzeroD.trans (Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := (volume : Measure (Space d)).restrict Dᶜ)).symm)

private theorem onePhase_minimizer_le_harmonic_on_ball
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (B : Set (Space d)) (hB : IsOpen B) (hbB : Bornology.IsBounded B)
    (hBD : B ⊆ D) (M : ℝ) (hM : 0 ≤ M)
    (u v : InteractionLift d s D)
    (hminimum : ∀ z : InteractionLift d s D,
      (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
          (u : Space d → ℝ) →
      (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u y) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t z z y) +
          M * (volume (D ∩ {x | 0 < z x})).toReal)
    (_huNonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x)
    (hext : (v : Space d → ℝ) =ᵐ[volume.restrict Bᶜ]
      (u : Space d → ℝ))
    (hharm : ∀ p : HsZero d s B,
      energyForm K t (v : Space d → ℝ)
        (Hs.toL2 s (p : Hs d s)) = 0) :
    (u : Space d → ℝ) ≤ᵐ[volume] (v : Space d → ℝ) := by
  have huB : MemLocalEnergy s B Set.univ (u : Space d → ℝ) :=
    u.localEnergy.mono hBD Set.Subset.rfl
  have hvB : MemLocalEnergy s B Set.univ (v : Space d → ℝ) :=
    v.localEnergy.mono hBD Set.Subset.rfl
  have hExterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Bᶜ,
      u x ≤ v x := by
    filter_upwards [hext.symm] with x hx
    exact le_of_eq hx
  let G_u : HsZero d s B →L[ℝ] ℝ := 0
  let G_v : HsZero d s B →L[ℝ] ℝ := 0
  have hSourceOrder : ∀ w : HsZero d s B,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) → G_u w ≤ G_v w := by
    intro w hw
    simp [G_u, G_v]
  have hrawSub := onePhase_interactionLift_minimizer_subsolution
    hd hs hs1 hK hlower hupper t D hD hbD M hM u hminimum
  have hSubsolution : ∀ w : HsZero d s B,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
      energyForm K t (u : Space d → ℝ) (energyTestRep w) ≤ G_u w := by
    intro w hw
    let wD : HsZero d s D :=
      ⟨(w : Hs d s), hsZero_ball_mem_domain hBD w⟩
    have hsource := hrawSub wD hw
    change energyForm K t (u : Space d → ℝ)
      (Hs.toL2 s (w : Hs d s)) ≤ 0 at hsource
    have htest := (energyTestRep_spec hB.measurableSet w).1
    calc
      energyForm K t (u : Space d → ℝ) (energyTestRep w) =
          energyForm K t (u : Space d → ℝ)
            (Hs.toL2 s (w : Hs d s)) :=
        energyForm_congr_ae K t Filter.EventuallyEq.rfl htest
      _ ≤ 0 := hsource
      _ = G_u w := by simp [G_u]
  have hSupersolution : ∀ w : HsZero d s B,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
      G_v w ≤ energyForm K t (v : Space d → ℝ) (energyTestRep w) := by
    intro w hw
    have htest := (energyTestRep_spec hB.measurableSet w).1
    calc
      G_v w ≤ 0 := by simp [G_v]
      _ = energyForm K t (v : Space d → ℝ)
          (Hs.toL2 s (w : Hs d s)) := (hharm w).symm
      _ = energyForm K t (v : Space d → ℝ) (energyTestRep w) :=
        (energyForm_congr_ae K t Filter.EventuallyEq.rfl htest).symm
  exact Variational.orderedElliptic_comparison hd hs B hB hbB hK hlower
    hupper t (u : Space d → ℝ) (v : Space d → ℝ) huB hvB hExterior
    G_u G_v hSourceOrder hSubsolution hSupersolution

private theorem harmonic_local_energy_le_one
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (B : Set (Space d))
    (hB : IsOpen B) (hbB : Bornology.IsBounded B)
    (v : Space d → ℝ)
    (hvB : MemLocalEnergy s B Set.univ v)
    (hExterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Bᶜ,
      v x ≤ 1)
    (hharm : ∀ p : HsZero d s B,
      energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0) :
    v ≤ᵐ[volume] (fun _ : Space d => (1 : ℝ)) := by
  let μ : Measure (Space d) := (volume : Measure (Space d)).restrict B
  let : IsFiniteMeasure μ :=
    (isFiniteMeasure_restrict).2 hbB.measure_lt_top.ne
  have honeLp : MemLp (fun _ : Space d => (1 : ℝ)) 2 μ := memLp_const 1
  have honeLocal : MemLocalEnergy s B Set.univ
      (fun _ : Space d => (1 : ℝ)) := by
    refine ⟨aemeasurable_const, ?_, ?_⟩
    · simpa only [μ] using honeLp
    · simp [fractionalEnergy]
  let G_v : HsZero d s B →L[ℝ] ℝ := 0
  let G_one : HsZero d s B →L[ℝ] ℝ := 0
  have hSourceOrder : ∀ w : HsZero d s B,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
      G_v w ≤ G_one w := by
    intro w hw
    simp [G_v, G_one]
  have hSubsolution : ∀ w : HsZero d s B,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
      energyForm K t v (energyTestRep w) ≤ G_v w := by
    intro w hw
    have htest := (energyTestRep_spec hB.measurableSet w).1
    calc
      energyForm K t v (energyTestRep w) =
          energyForm K t v (Hs.toL2 s (w : Hs d s)) :=
        energyForm_congr_ae K t Filter.EventuallyEq.rfl htest
      _ = 0 := hharm w
      _ ≤ G_v w := by simp [G_v]
  have hSupersolution : ∀ w : HsZero d s B,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (w : Hs d s) : Space d → ℝ) →
      G_one w ≤ energyForm K t (fun _ : Space d => (1 : ℝ))
        (energyTestRep w) := by
    intro w hw
    calc
      G_one w = 0 := by simp [G_one]
      _ ≤ energyForm K t (fun _ : Space d => (1 : ℝ))
          (energyTestRep w) := by simp [energyForm]
  exact Variational.orderedElliptic_comparison hd hs B hB hbB hK hlower
    hupper t v (fun _ : Space d => (1 : ℝ)) hvB honeLocal hExterior
    G_v G_one hSourceOrder hSubsolution hSupersolution

/-- An actual bounded one-phase minimum has a harmonic replacement ordered
between the datum and one, with the zero-set L² error bound. The constant is
chosen from `d`, `s`, and `lower` before the domain, ball, kernel, time, or
minimum. The zero-set measure factor is retained literally. -/
theorem onePhase_ordered_harmonic_replacement_l2_exists
    {d : ℕ} (hd : 0 < d) {s lower : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : ℝ) (K : Kernel d),
        IsEllipticKernel s lower upper K → lower ≤ upper →
        ∀ (t : ℝ) (D : Set (Space d)),
          IsOpen D → Bornology.IsBounded D →
          ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ D →
            ∀ (M : ℝ), 0 ≤ M →
              ∀ (u : InteractionLift d s D),
                (∀ᵐ x ∂(volume : Measure (Space d)),
                  0 ≤ u x ∧ u x ≤ 1) →
                (∀ z : InteractionLift d s D,
                  (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
                    (u : Space d → ℝ) →
                  (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u y) +
                      M * (volume (D ∩ {x | 0 < u x})).toReal ≤
                    (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t z z y) +
                      M * (volume (D ∩ {x | 0 < z x})).toReal) →
                ∃ v : InteractionLift d s D,
                  (v : Space d → ℝ) =ᵐ[volume.restrict (ball x₀ R)ᶜ]
                    (u : Space d → ℝ) ∧
                  (∀ p : HsZero d s (ball x₀ R),
                    energyForm K t (v : Space d → ℝ)
                      (Hs.toL2 s (p : Hs d s)) = 0) ∧
                  (u : Space d → ℝ) ≤ᵐ[volume] (v : Space d → ℝ) ∧
                  (0 : Space d → ℝ) ≤ᵐ[volume] (v : Space d → ℝ) ∧
                  (∀ᵐ x ∂(volume : Measure (Space d)), v x ≤ 1) ∧
                  Integrable (fun x => |u x - v x| ^ 2) volume ∧
                  (∫ x : Space d, |u x - v x| ^ 2) ≤
                    C * R ^ (2 * s) *
                      (M * (volume
                        (ball x₀ R ∩ {x | (u : Space d → ℝ) x = 0})).toReal) := by
  obtain ⟨C, hC, hfactory⟩ :=
    exists_interactionLift_harmonicReplacement_l2 hd hs hs1 hlower
  refine ⟨C, hC, ?_⟩
  intro upper K hK hupper t D hD hbD x₀ R hR hballD M hM u huRange hminimum
  have huNonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ u x :=
    huRange.mono fun x hx => hx.1
  have huLeOne : ∀ᵐ x ∂(volume : Measure (Space d)), u x ≤ 1 :=
    huRange.mono fun x hx => hx.2
  obtain ⟨v, w, hext, hdiff, hwD, hharm, hgapD, hgapB, hbudget,
      ⟨herrInt, herrBound, herrBulk⟩⟩ :=
    hfactory upper K hK hupper t D hD hbD x₀ R hR hballD M hM u
      huNonneg hminimum
  let B : Set (Space d) := ball x₀ R
  have hBD : B ⊆ D := hballD
  have hUV := onePhase_minimizer_le_harmonic_on_ball
    hd hs hs1 hK hlower hupper t D hD hbD B isOpen_ball isBounded_ball
    hBD M hM u v hminimum huNonneg hext hharm
  have hVnonneg : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x := by
    filter_upwards [huNonneg, hUV] with x hux hx
    exact hux.trans hx
  have hvB : MemLocalEnergy s B Set.univ (v : Space d → ℝ) :=
    v.localEnergy.mono hBD Set.Subset.rfl
  have hExteriorVone : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Bᶜ,
      v x ≤ 1 := by
    filter_upwards [hext, ae_restrict_of_ae huLeOne] with x hx hxone
    rw [hx]
    exact hxone
  have hVone := harmonic_local_energy_le_one hd hs hK hlower hupper t B
    isOpen_ball isBounded_ball (v : Space d → ℝ) hvB hExteriorVone hharm
  exact ⟨v, hext, hharm, hUV, hVnonneg, hVone, herrInt, herrBound⟩

end MathLeanDirichletHeatKernelBounds.Internal
