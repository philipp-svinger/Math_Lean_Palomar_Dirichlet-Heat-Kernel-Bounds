/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Fatou estimates for the one-phase functional.

Concrete Fatou lower-semicontinuity prerequisites for the one-dimensional
one-phase direct method. The statements retain the literal positivity phase
and the literal active interaction set from the source functional.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {d : ℕ}

/-- The measure of the strict positivity phase is lower semicontinuous under
almost-everywhere pointwise convergence of measurable representatives. -/
theorem onePhase_positiveVolume_liminf
    (D : Set (Space d)) (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hD : MeasurableSet D)
    (hu : ∀ n, Measurable (u n)) (hv : Measurable v)
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    (volume : Measure (Space d)) (D ∩ {x | 0 < v x}) ≤
      liminf (fun n => (volume : Measure (Space d)) (D ∩ {x | 0 < u n x})) atTop := by
  let F : ℕ → Space d → ℝ≥0∞ := fun n =>
    (D ∩ {x | 0 < u n x}).indicator 1
  have hF : ∀ n, Measurable (F n) := by
    intro n
    dsimp [F]
    exact (measurable_indicator_const_iff 1).2
      (hD.inter (measurableSet_Ioi.preimage (hu n)))
  have htarget : MeasurableSet (D ∩ {x | 0 < v x}) :=
    hD.inter (measurableSet_Ioi.preimage hv)
  have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)),
      (D ∩ {x | 0 < v x}).indicator 1 x ≤ liminf (fun n => F n x) atTop := by
    filter_upwards [hae] with x hxconv
    by_cases hxD : x ∈ D
    · by_cases hvx : 0 < v x
      · have hevent : ∀ᶠ n : ℕ in atTop, 0 < u n x :=
          hxconv.eventually (lt_mem_nhds hvx)
        have hseq : Tendsto (fun n => F n x) atTop (𝓝 (1 : ℝ≥0∞)) := by
          apply tendsto_const_nhds.congr'
          filter_upwards [hevent] with n hn
          simp [F, hxD, hn]
        rw [hseq.liminf_eq]
        simp [hxD, hvx]
      · simp [hxD, hvx]
    · simp [hxD]
  have hfatou := lintegral_liminf_le (u := atTop)
    (μ := (volume : Measure (Space d))) hF
  have hlintegral := (lintegral_mono_ae hpoint).trans hfatou
  calc
    (volume : Measure (Space d)) (D ∩ {x | 0 < v x}) =
        ∫⁻ x, (D ∩ {x | 0 < v x}).indicator 1 x ∂(volume : Measure (Space d)) :=
      (lintegral_indicator_one htarget).symm
    _ ≤ liminf (fun n => ∫⁻ x, F n x ∂(volume : Measure (Space d))) atTop := hlintegral
    _ = liminf (fun n => (volume : Measure (Space d)) (D ∩ {x | 0 < u n x})) atTop := by
      congr 1
      funext n
      exact lintegral_indicator_one
        (hD.inter (measurableSet_Ioi.preimage (hu n)))

/-- The literal active-kernel interaction energy is lower semicontinuous under
almost-everywhere pointwise convergence. Ellipticity supplies measurability and
finiteness away from the null spatial diagonal; no finiteness assumption on the
energies is needed. -/
theorem onePhase_kernelInteractionEnergy_liminf_le_of_ae
    (hd : 0 < d) {s lower Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower Λ K) (t : ℝ) (D : Set (Space d))
    (u : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (u n) (volume : Measure (Space d)))
    (hae : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    (∫⁻ z in ((Dᶜ ×ˢ Dᶜ)ᶜ),
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2) * K t z.1 z.2
        ∂(volume : Measure (Space d × Space d))) ≤
      liminf (fun n => ∫⁻ z in ((Dᶜ ×ˢ Dᶜ)ᶜ),
        ENNReal.ofReal ((u n z.1 - u n z.2) ^ 2) * K t z.1 z.2
          ∂(volume : Measure (Space d × Space d))) atTop := by
  let F : ℕ → Space d × Space d → ℝ≥0∞ := fun n z =>
    ENNReal.ofReal ((u n z.1 - u n z.2) ^ 2) * K t z.1 z.2
  have hFmeas (n : ℕ) : AEMeasurable (F n)
      (volume : Measure (Space d × Space d)) := by
    let w : Space d → ℝ := (hu n).mk (u n)
    have hw₁ : Measurable (fun z : Space d × Space d => w z.1) :=
      (hu n).measurable_mk.comp measurable_fst
    have hw₂ : Measurable (fun z : Space d × Space d => w z.2) :=
      (hu n).measurable_mk.comp measurable_snd
    have hmeas : Measurable (fun z : Space d × Space d =>
        ENNReal.ofReal ((w z.1 - w z.2) ^ 2) * K t z.1 z.2) :=
      (ENNReal.measurable_ofReal.comp ((hw₁.sub hw₂).pow_const 2)).mul
        (kernel_measurable_fixedTime hK t)
    have heq : F n =ᵐ[(volume : Measure (Space d × Space d))]
        (fun z : Space d × Space d =>
          ENNReal.ofReal ((w z.1 - w z.2) ^ 2) * K t z.1 z.2) := by
      rw [space_pair_volume_eq_prod]
      filter_upwards [ae_pair_of_ae (hu n).ae_eq_mk (hu n).ae_eq_mk] with z hz
      simp [F, w, hz.1, hz.2]
    exact hmeas.aemeasurable.congr heq.symm
  have hF : ∀ n, AEMeasurable (F n)
      ((volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) :=
    fun n => (hFmeas n).restrict
  have haeTrue : (fun x : Space d =>
      Tendsto (fun n => u n x) atTop (𝓝 (v x))) =ᵐ[(volume : Measure (Space d))]
      (fun _ => True) := by
    filter_upwards [hae] with x hx
    exact propext ⟨fun _ => trivial, fun _ => hx⟩
  have hdiag : ∀ᵐ z ∂(volume : Measure (Space d × Space d)), z.1 ≠ z.2 := by
    rw [ae_iff]
    simpa [diagonal] using volume_diagonal_eq_zero hd
  have hdiagProd : ∀ᵐ z ∂(volume : Measure (Space d)).prod
      (volume : Measure (Space d)), z.1 ≠ z.2 := by
    rw [← space_pair_volume_eq_prod]
    exact hdiag
  have hpair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      Tendsto (fun n => F n z) atTop
        (𝓝 (ENNReal.ofReal ((v z.1 - v z.2) ^ 2) * K t z.1 z.2)) := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae haeTrue haeTrue, hdiagProd] with z hz hxy
    have hx : Tendsto (fun n => u n z.1) atTop (𝓝 (v z.1)) := hz.1.symm ▸ trivial
    have hy : Tendsto (fun n => u n z.2) atTop (𝓝 (v z.2)) := hz.2.symm ▸ trivial
    dsimp [F]
    exact ENNReal.Tendsto.mul
      (ENNReal.tendsto_ofReal ((hx.sub hy).pow 2))
      (Or.inr (kernel_ne_top_offDiagonal hK t hxy))
      tendsto_const_nhds
      (Or.inr ENNReal.ofReal_ne_top)
  have hpairA := ae_restrict_of_ae (s := ((Dᶜ ×ˢ Dᶜ)ᶜ)) hpair
  have hlimit : (fun z : Space d × Space d => liminf (fun n => F n z) atTop) =ᵐ[
      (volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)]
      (fun z => ENNReal.ofReal ((v z.1 - v z.2) ^ 2) * K t z.1 z.2) := by
    filter_upwards [hpairA] with z hz
    exact hz.liminf_eq
  have hfatou := lintegral_liminf_le' (u := atTop)
    (μ := (volume : Measure (Space d × Space d)).restrict ((Dᶜ ×ˢ Dᶜ)ᶜ)) hF
  rw [lintegral_congr_ae hlimit] at hfatou
  simpa only [F] using hfatou

end MathLeanDirichletHeatKernelBounds.Internal
