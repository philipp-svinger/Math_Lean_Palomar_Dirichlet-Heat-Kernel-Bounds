/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Absolute supported pairings under the upper kernel bound alone.
These estimates apply to jump-truncated kernels as well as elliptic ones. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Pointwise Gagliardo domination, including the diagonal where both
increments vanish. No positive lower kernel bound is needed. -/
theorem upperKernel_energyIntegrand_abs_le {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ) (t : ℝ)
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (v w : Space d → ℝ) (z : Space d × Space d) :
    |energyIntegrand K t v w z| ≤
      Λ * |gagliardoDifference s v z * gagliardoDifference s w z| := by
  by_cases hz : z.1 = z.2
  · simp [energyIntegrand, hz, gagliardoDifference]
  have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hn _
  have hk : (K t z.1 z.2).toReal ≤ Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg hΛ hp.le) (hK _ _ hz)
  have hid : (v z.1 - v z.2) * (w z.1 - w z.2) =
      gagliardoDifference s v z * gagliardoDifference s w z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
    rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
        (‖z.1 - z.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; ring]
    simp only [gagliardoDifference]
    field_simp
  change |((v z.1 - v z.2) * (w z.1 - w z.2)) * (K t z.1 z.2).toReal| ≤ _
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hp.le,
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ |gagliardoDifference s v z * gagliardoDifference s w z| *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
        (Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) hp.le)
    _ = _ := by field_simp

/-- A finite-interaction function pairs absolutely with a supported Hˢ test
under measurability and the upper kernel bound. Symmetry and coercivity are
unnecessary for this absolute-integrability statement. -/
theorem localEnergy_supported_pair_integrable_upper
    {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (D : Set (Space d)) (hD : MeasurableSet D) (hΛ : 0 ≤ Λ) (t : ℝ)
    (hKm : Measurable (fun z : Space d × Space d => K t z.1 z.2))
    (hK : ∀ x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (u w : Space d → ℝ) (hu : MemLocalEnergy s D univ u) (hw : MemHs s w)
    (hwzero : w =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ)) :
    Integrable (energyIntegrand K t u w) (volume : Measure (Space d × Space d)) := by
  classical
  let S : Set (Space d × Space d) := energyInteraction D univ
  have hS : MeasurableSet S :=
    (MeasurableSet.univ.prod MeasurableSet.univ).diff (hD.compl.prod hD.compl)
  have hGu : MemLp (gagliardoDifference s u) 2 (volume.restrict S) :=
    memLp_gagliardo_localInteraction s D univ hu.1 hu.2.2
  have hGuI : MemLp (S.indicator (gagliardoDifference s u)) 2 volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hGu
  have hGw : MemLp (gagliardoDifference s w) 2 volume :=
    ((memHs_iff_memLp_gagliardo s w).mp hw).2
  have hum : AEStronglyMeasurable u volume := by
    simpa only [Measure.restrict_univ] using hu.1.aestronglyMeasurable
  have hm : AEStronglyMeasurable (energyIntegrand K t u w)
      (volume : Measure (Space d × Space d)) := by
    have hkm : AEStronglyMeasurable (fun z : Space d × Space d =>
        (K t z.1 z.2).toReal) volume := hKm.ennreal_toReal.aestronglyMeasurable
    rw [space_pair_volume_eq_prod] at hkm ⊢
    exact ((hum.comp_fst.sub hum.comp_snd).mul
      (hw.1.aestronglyMeasurable.comp_fst.sub hw.1.aestronglyMeasurable.comp_snd)).mul hkm
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)), x ∉ D → w x = 0 :=
    (ae_restrict_iff' hD.compl).mp hwzero
  have hpair : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      (z.1 ∉ D → w z.1 = 0) ∧ (z.2 ∉ D → w z.2 = 0) := by
    rw [space_pair_volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae hz).and
      (Measure.quasiMeasurePreserving_snd.ae hz)
  apply ((hGuI.integrable_mul hGw).abs.const_mul Λ).mono hm
  filter_upwards [hpair] with z hz
  simp only [Pi.mul_apply]
  by_cases hmem : z ∈ S
  · rw [indicator_of_mem hmem]
    simpa only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hΛ] using
      upperKernel_energyIntegrand_abs_le hΛ t hK u w z
  · have hout : z.1 ∉ D ∧ z.2 ∉ D := by
      simpa only [S, energyInteraction, mem_prod, mem_univ, Set.mem_sdiff,
        mem_compl_iff, true_and, not_not] using hmem
    have he : energyIntegrand K t u w z = 0 := by
      simp only [energyIntegrand, hz.1 hout.1, hz.2 hout.2, sub_self, mul_zero, zero_mul]
    rw [he, norm_zero]
    exact norm_nonneg _

end MathLeanDirichletHeatKernelBounds.Internal.Variational
