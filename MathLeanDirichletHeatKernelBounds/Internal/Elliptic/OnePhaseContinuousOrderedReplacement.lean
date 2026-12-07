/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseOrderedReplacement
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundedHarmonicContinuousRepresentative
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Topology.Order.Lattice

/-! A bounded one-phase minimum has a continuous ordered harmonic replacement on a ball, with an
L² error controlled by the zero-set measure. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric Variational
open scoped ENNReal

/-- An actual bounded one-phase minimum admits a continuous harmonic
replacement on the ball, ordered pointwise there and almost everywhere
globally, with the same-exterior condition and the zero-set L² error bound.
The constant is fixed from `d`, `s`, and `lower` before the upper ellipticity
bound, kernel, domain, ball, or minimum. -/
theorem onePhase_continuous_ordered_harmonic_replacement_l2_exists
    {d : ℕ} (hd : 0 < d) {s lower : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (upper : ℝ) (K0 : Space d → Space d → ℝ≥0∞),
        lower ≤ upper →
        IsEllipticKernel s lower upper (fun _ => K0) →
        (∀ x y a : Space d, K0 (x + a) (y + a) = K0 x y) →
        ∀ (D : Set (Space d)), IsOpen D → Bornology.IsBounded D →
          ∀ (x₀ : Space d) (R : ℝ), 0 < R → ball x₀ R ⊆ D →
            ∀ (M : ℝ), 0 ≤ M →
              ∀ (u : InteractionLift d s D),
                (∀ᵐ x ∂(volume : Measure (Space d)),
                  0 ≤ u x ∧ u x ≤ 1) →
                ContinuousOn (u : Space d → ℝ) D →
                (∀ z : InteractionLift d s D,
                  (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
                    (u : Space d → ℝ) →
                  (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
                    energyIntegrand (fun _ => K0) 0 u u y) +
                      M * (volume (D ∩ {x | 0 < (u : Space d → ℝ) x})).toReal ≤
                    (∫ y in (Dᶜ ×ˢ Dᶜ)ᶜ,
                      energyIntegrand (fun _ => K0) 0 z z y) +
                      M * (volume (D ∩ {x | 0 < (z : Space d → ℝ) x})).toReal) →
                ∃ v : InteractionLift d s (ball x₀ R),
                  (u : Space d → ℝ) ≤ᵐ[volume] (v : Space d → ℝ) ∧
                  (∀ᵐ x ∂(volume : Measure (Space d)),
                    0 ≤ v x ∧ v x ≤ 1) ∧
                  ContinuousOn (v : Space d → ℝ) (ball x₀ R) ∧
                  (∀ x ∈ ball x₀ R,
                    (u : Space d → ℝ) x ≤ v x ∧ 0 ≤ v x ∧ v x ≤ 1) ∧
                  (v : Space d → ℝ) =ᵐ[volume.restrict (ball x₀ R)ᶜ]
                    (u : Space d → ℝ) ∧
                  (∀ p : HsZero d s (ball x₀ R),
                    energyForm (fun _ => K0) 0 (v : Space d → ℝ)
                      (Hs.toL2 s (p : Hs d s)) = 0) ∧
                  Integrable (fun x =>
                    |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) volume ∧
                  (∫ x : Space d,
                    |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) ≤
                    C * R ^ (2 * s) *
                      (M * (volume
                        (ball x₀ R ∩
                          {x | (u : Space d → ℝ) x = 0})).toReal) := by
  classical
  obtain ⟨C, hC, hfactory⟩ :=
    onePhase_ordered_harmonic_replacement_l2_exists hd hs hs1 hlower
  refine ⟨C, hC, ?_⟩
  intro upper K0 hupper hK htrans D hD hbD x₀ R hR hballD M hM u huRange huCont hminimum
  obtain ⟨w, hwExterior, hwHarm, hUw, hwNonneg, hwLeOne,
      hwErrorIntegrable, hwErrorBound⟩ :=
    hfactory upper (fun _ => K0) hK hupper 0 D hD hbD x₀ R hR hballD M hM u
      huRange hminimum
  let B : Set (Space d) := ball x₀ R
  have hBD : B ⊆ D := hballD
  let wB : InteractionLift d s B :=
    ⟨(w : Space d → ℝ), w.localEnergy.mono hBD Set.Subset.rfl, w.tail⟩
  have hwRange : ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ (wB : Space d → ℝ) x ∧ (wB : Space d → ℝ) x ≤ 1 := by
    filter_upwards [hwNonneg, hwLeOne] with x hnonneg hleone
    exact ⟨hnonneg, hleone⟩
  obtain ⟨v, hvAE, hvCont, hvRange, hvExterior, hvHarm⟩ :=
    exists_bounded_harmonic_continuous_interactionLift
      hd hs hs1 hlower hupper K0 hK htrans B isOpen_ball wB hwRange hwHarm
  have hUleV : (u : Space d → ℝ) ≤ᵐ[volume] (v : Space d → ℝ) := by
    filter_upwards [hUw, hvAE] with x hxOrder hxRep
    change (v : Space d → ℝ) x = (wB : Space d → ℝ) x at hxRep
    rw [hxRep]
    exact hxOrder
  have hvBoundsAE : ∀ᵐ x ∂(volume : Measure (Space d)),
      0 ≤ v x ∧ v x ≤ 1 := by
    filter_upwards [hwNonneg, hwLeOne, hvAE] with x hnonneg hleone hrep
    change v x = wB x at hrep
    rw [hrep]
    exact ⟨hnonneg, hleone⟩
  have hBopen : IsOpen B := isOpen_ball
  have hBmeas : MeasurableSet B := hBopen.measurableSet
  have hUcontB : ContinuousOn (u : Space d → ℝ) B := huCont.mono hBD
  let μB : Measure B :=
    (volume : Measure (Space d)).comap (Subtype.val : B → Space d)
  let : μB.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap (volume : Measure (Space d))
      hBopen.isOpenEmbedding_subtypeVal
  let fu : B → ℝ := fun x => (u : Space d → ℝ) x.val
  let fv : B → ℝ := fun x => (v : Space d → ℝ) x.val
  have hfuCont : Continuous fu := by
    change Continuous (B.domRestrict (u : Space d → ℝ))
    exact hUcontB.domRestrict
  have hfvCont : Continuous fv := by
    change Continuous (B.domRestrict (v : Space d → ℝ))
    exact hvCont.domRestrict
  have hUleVsub : ∀ᵐ x : B ∂μB, fu x ≤ fv x := by
    have hUleVrestrict :
        ∀ᵐ x ∂(volume : Measure (Space d)).restrict B,
          (u : Space d → ℝ) x ≤ (v : Space d → ℝ) x :=
      ae_restrict_of_ae hUleV
    exact (ae_restrict_iff_subtype hBmeas).mp hUleVrestrict
  have hMinAE : (fun x : B => min (fu x) (fv x)) =ᵐ[μB] fu := by
    filter_upwards [hUleVsub] with x hx
    exact min_eq_left hx
  have hMinCont : Continuous (fun x : B => min (fu x) (fv x)) :=
    hfuCont.min hfvCont
  have hMinEq : (fun x : B => min (fu x) (fv x)) = fu :=
    Measure.eq_of_ae_eq (μ := μB) hMinAE hMinCont hfuCont
  have hUleVpoint : ∀ x ∈ B, (u : Space d → ℝ) x ≤ (v : Space d → ℝ) x := by
    intro x hx
    have hEq := congrFun hMinEq ⟨x, hx⟩
    change min ((u : Space d → ℝ) x) ((v : Space d → ℝ) x) =
      (u : Space d → ℝ) x at hEq
    calc
      (u : Space d → ℝ) x =
          min ((u : Space d → ℝ) x) ((v : Space d → ℝ) x) := hEq.symm
      _ ≤ (v : Space d → ℝ) x := min_le_right _ _
  have hPointwise : ∀ x ∈ B,
      (u : Space d → ℝ) x ≤ (v : Space d → ℝ) x ∧
        0 ≤ (v : Space d → ℝ) x ∧ (v : Space d → ℝ) x ≤ 1 := by
    intro x hx
    exact ⟨hUleVpoint x hx, hvRange x hx⟩
  have hExteriorVw : (v : Space d → ℝ) =ᵐ[volume.restrict Bᶜ]
      (wB : Space d → ℝ) := by
    filter_upwards [ae_restrict_mem hBmeas.compl] with x hx
    have hxnot : x ∉ B := by simpa only [Set.mem_compl_iff] using hx
    exact hvExterior x hxnot
  have hExteriorVu : (v : Space d → ℝ) =ᵐ[volume.restrict Bᶜ]
      (u : Space d → ℝ) := hExteriorVw.trans hwExterior
  have hErrorAE :
      (fun x : Space d =>
        |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) =ᵐ[volume]
      (fun x : Space d =>
        |(u : Space d → ℝ) x - (w : Space d → ℝ) x| ^ 2) := by
    filter_upwards [hvAE] with x hx
    change |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2 =
      |(u : Space d → ℝ) x - (wB : Space d → ℝ) x| ^ 2
    change (v : Space d → ℝ) x = (wB : Space d → ℝ) x at hx
    rw [hx]
  have hErrorIntegrable : Integrable (fun x : Space d =>
      |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) volume :=
    hwErrorIntegrable.congr hErrorAE.symm
  have hErrorBound :
      (∫ x : Space d,
        |(u : Space d → ℝ) x - (v : Space d → ℝ) x| ^ 2) ≤
        C * R ^ (2 * s) *
          (M * (volume (B ∩ {x | (u : Space d → ℝ) x = 0})).toReal) := by
    calc
      _ = ∫ x : Space d, |(u : Space d → ℝ) x - (w : Space d → ℝ) x| ^ 2 :=
        integral_congr_ae hErrorAE
      _ ≤ C * R ^ (2 * s) *
          (M * (volume (B ∩ {x | (u : Space d → ℝ) x = 0})).toReal) :=
        hwErrorBound
  exact ⟨v, hUleV, hvBoundsAE, hvCont, hPointwise, hExteriorVu, hvHarm,
    hErrorIntegrable, hErrorBound⟩

end MathLeanDirichletHeatKernelBounds.Internal
