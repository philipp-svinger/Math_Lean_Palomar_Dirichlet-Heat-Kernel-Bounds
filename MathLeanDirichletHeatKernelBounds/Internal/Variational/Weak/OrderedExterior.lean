/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UpperKernelPairing

/-! Positive-part tests for ordered exterior values. The difference itself
need not belong to global L² or Hˢ; only the truncated difference does. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Interior L² and interaction energy become full Hˢ for a function which
vanishes almost everywhere outside the testing domain. -/
theorem memHs_of_interiorL2_interaction_zeroExterior {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (w : Space d → ℝ)
    (hL : MemLp w 2 (volume.restrict D))
    (hE : fractionalEnergy s D univ w < ∞)
    (hz : w =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ)) : MemHs s w := by
  classical
  have hp : MemLp (D.piecewise w 0) 2 volume :=
    MemLp.piecewise hD.nullMeasurableSet hL MemLp.zero
  have heq : D.piecewise w 0 =ᵐ[volume] w := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D
    · filter_upwards [ae_restrict_mem hD] with x hx
      simp only [piecewise_eq_of_mem D w 0 hx]
    · filter_upwards [ae_restrict_mem hD.compl, hz] with x hx hzx
      simp only [mem_compl_iff] at hx
      simp only [piecewise_eq_of_notMem D w 0 hx, Pi.zero_apply] at *
      exact hzx.symm
  refine ⟨hp.ae_eq heq, ?_⟩
  rw [← fractionalEnergy_zeroExterior_ae_eq_global s D hD w hz]
  exact hE

/-- The interaction energy of a difference has the usual quadratic bound.
Global Hˢ membership is unnecessary. -/
theorem localEnergy_difference_energy_le {d : ℕ} (s : ℝ) (D : Set (Space d))
    (u v : Space d → ℝ) (hu : MemLocalEnergy s D univ u)
    (hv : MemLocalEnergy s D univ v) :
    fractionalEnergy s D univ (fun x => u x - v x) ≤
      2 * fractionalEnergy s D univ u + 2 * fractionalEnergy s D univ v := by
  have hneg : fractionalEnergy s D univ (-v) = fractionalEnergy s D univ v := by
    unfold fractionalEnergy
    congr 1
    funext z
    simp only [Pi.neg_apply]
    congr 1
    ring
  have hum : AEMeasurable u volume := by simpa only [Measure.restrict_univ] using hu.1
  have hvm : AEMeasurable v volume := by simpa only [Measure.restrict_univ] using hv.1
  have h := fractionalEnergy_add_le_ae s D univ hum hvm.neg
  simpa only [sub_eq_add_neg, hneg, Pi.neg_apply] using h

/-- Ordered exterior values give a genuine zero-exterior positive-part test
with finite full energy. No global Sobolev or tail hypothesis is imposed on
the untruncated difference. -/
theorem orderedExterior_positivePart_memHs {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (u v : Space d → ℝ)
    (hu : MemLocalEnergy s D univ u) (hv : MemLocalEnergy s D univ v)
    (horder : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ v x) :
    MemHs s (fun x => positivePart (u x - v x)) ∧
      (fun x => positivePart (u x - v x)) =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ) ∧
      fractionalEnergy s univ univ (fun x => positivePart (u x - v x)) ≤
        2 * fractionalEnergy s D univ u + 2 * fractionalEnergy s D univ v := by
  let w : Space d → ℝ := fun x => positivePart (u x - v x)
  have hz : w =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ) := by
    filter_upwards [horder] with x hx
    exact max_eq_right (sub_nonpos.mpr hx)
  have hL : MemLp w 2 (volume.restrict D) :=
    positivePart_lipschitz.comp_memLp (by simp [positivePart]) (hu.2.1.sub hv.2.1)
  have hE : fractionalEnergy s D univ w ≤
      2 * fractionalEnergy s D univ u + 2 * fractionalEnergy s D univ v :=
    (fractionalEnergy_positivePart_le s D univ (fun x => u x - v x)).trans
      (localEnergy_difference_energy_le s D u v hu hv)
  have hfinite : fractionalEnergy s D univ w < ∞ := hE.trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hu.2.2,
      ENNReal.mul_lt_top (by norm_num) hv.2.2⟩)
  refine ⟨memHs_of_interiorL2_interaction_zeroExterior s D hD w hL hfinite hz, hz, ?_⟩
  rw [← fractionalEnergy_zeroExterior_ae_eq_global s D hD w hz]
  exact hE

/-- The actual positive part of an ordered difference is represented by a
zero-exterior graph vector. -/
theorem orderedExterior_positivePart_memHsZero {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (hD : MeasurableSet D) (u v : Space d → ℝ)
    (hu : MemLocalEnergy s D univ u) (hv : MemLocalEnergy s D univ v)
    (horder : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ v x) :
    ∃ w : HsZero d s D,
      (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart (u x - v x)) := by
  obtain ⟨hmem, hz, _⟩ := orderedExterior_positivePart_memHs s D hD u v hu hv horder
  exact ⟨HsZero.ofMemHs s D _ hmem hz, Hs.ofMemHs_ae s _ hmem⟩

/-- Absolute pair integrability identifies the public half-normalized form
with its product-volume integral, without ellipticity assumptions. -/
private theorem energyForm_eq_half_product_integral_of_integrable
    {d : ℕ} (K : Kernel d) (t : ℝ) (v w : Space d → ℝ)
    (hF : Integrable (energyIntegrand K t v w)
      (volume : Measure (Space d × Space d))) :
    energyForm K t v w = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t v w z := by
  unfold energyForm
  rw [integral_space_pair_eq_iterated _ hF]
  rfl

/-- For ordered exterior data, testing against their positive-part difference
is monotone for any measurable kernel with only the fractional upper bound.
The kernel values are ENNReal, so their real representatives are
nonnegative; symmetry and a lower ellipticity bound are not needed. -/
theorem positivePart_kernel_monotonicity {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ)
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (D : Set (Space d)) (hD : MeasurableSet D)
    (u v : Space d → ℝ) (hu : MemLocalEnergy s D univ u)
    (hv : MemLocalEnergy s D univ v)
    (horder : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ v x) :
    energyForm K t (fun x => positivePart (u x - v x))
        (fun x => positivePart (u x - v x)) ≤
      energyForm K t u (fun x => positivePart (u x - v x)) -
        energyForm K t v (fun x => positivePart (u x - v x)) := by
  let p : Space d → ℝ := fun x => positivePart (u x - v x)
  obtain ⟨hp, hpzero, _⟩ :=
    orderedExterior_positivePart_memHs s D hD u v hu hv horder
  have hpLp : MemLp p 2 (volume.restrict D) :=
    positivePart_lipschitz.comp_memLp (by simp [positivePart])
      (hu.2.1.sub hv.2.1)
  have hpEnergy : fractionalEnergy s D univ p ≤
      2 * fractionalEnergy s D univ u + 2 * fractionalEnergy s D univ v :=
    (fractionalEnergy_positivePart_le s D univ (fun x => u x - v x)).trans
      (localEnergy_difference_energy_le s D u v hu hv)
  have hpEnergyFinite : fractionalEnergy s D univ p < ∞ := hpEnergy.trans_lt
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hu.2.2,
      ENNReal.mul_lt_top (by norm_num) hv.2.2⟩)
  have hpLocal : MemLocalEnergy s D univ p := by
    refine ⟨?_, hpLp, hpEnergyFinite⟩
    simpa only [Measure.restrict_univ] using hp.1.aemeasurable
  have hpp : Integrable (energyIntegrand K t p p)
      (volume : Measure (Space d × Space d)) :=
    localEnergy_supported_pair_integrable_upper D hD hΛ t hKm hK p p
      hpLocal hp hpzero
  have hup : Integrable (energyIntegrand K t u p)
      (volume : Measure (Space d × Space d)) :=
    localEnergy_supported_pair_integrable_upper D hD hΛ t hKm hK u p
      hu hp hpzero
  have hvp : Integrable (energyIntegrand K t v p)
      (volume : Measure (Space d × Space d)) :=
    localEnergy_supported_pair_integrable_upper D hD hΛ t hKm hK v p
      hv hp hpzero
  have hpoint (z : Space d × Space d) :
      energyIntegrand K t p p z ≤
        energyIntegrand K t u p z - energyIntegrand K t v p z := by
    have hinc := positivePart_increment
      (u z.1 - v z.1) (u z.2 - v z.2)
    have hk : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
    have hweighted := mul_le_mul_of_nonneg_right hinc hk
    dsimp [energyIntegrand, p]
    convert hweighted using 1 <;> ring
  have hsub : Integrable
      (fun z : Space d × Space d => energyIntegrand K t u p z -
        energyIntegrand K t v p z)
      (volume : Measure (Space d × Space d)) := hup.sub hvp
  have hint :
      (∫ z : Space d × Space d, energyIntegrand K t p p z) ≤
        (∫ z, energyIntegrand K t u p z) -
          ∫ z, energyIntegrand K t v p z := by
    rw [← integral_sub hup hvp]
    exact integral_mono hpp hsub hpoint
  calc
    energyForm K t p p =
        (1 / 2 : ℝ) * ∫ z, energyIntegrand K t p p z :=
      energyForm_eq_half_product_integral_of_integrable K t p p hpp
    _ ≤ (1 / 2 : ℝ) *
        ((∫ z, energyIntegrand K t u p z) -
          ∫ z, energyIntegrand K t v p z) :=
      mul_le_mul_of_nonneg_left hint (by norm_num)
    _ = energyForm K t u p - energyForm K t v p := by
      rw [energyForm_eq_half_product_integral_of_integrable K t u p hup,
        energyForm_eq_half_product_integral_of_integrable K t v p hvp]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational
