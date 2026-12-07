/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge

/-! Public test pairings from interaction energy, without global energy of the solution. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem interaction_spacetime_projections {d : ℕ} (I : Set ℝ) :
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) ∧
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
  have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict (I ×ˢ univ) =
      (volume.restrict I).prod (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [htriple, spacetime_restrict_eq_prod, Measure.restrict_univ, space_pair_volume_eq_prod]
  exact ⟨QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
    quasiMeasurePreserving_fst,
    QuasiMeasurePreserving.prodMap
      (MeasureTheory.QuasiMeasurePreserving.id _) quasiMeasurePreserving_snd⟩

/-- Integrated interaction energy is the squared L² size of the difference
field restricted to spatial pairs touching D. -/
theorem memLp_spacetime_interaction_gagliardo {d : ℕ} (s : ℝ) (I : Set ℝ)
    (D : Set (Space d)) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (hE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) < ∞) :
    MemLp (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2) 2
      (volume.restrict (I ×ˢ energyInteraction D univ)) := by
  have hp := interaction_spacetime_projections (d := d) I
  have hm : AEStronglyMeasurable (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2)
      (volume.restrict (I ×ˢ univ)) :=
    ((hu.comp_quasiMeasurePreserving hp.1).sub
      (hu.comp_quasiMeasurePreserving hp.2)).div₀
      (by fun_prop : Measurable (fun z : ℝ × Space d × Space d =>
        ‖z.2.1 - z.2.2‖ ^ ((d : ℝ) / 2 + s))).aestronglyMeasurable
  have hmr := hm.mono_measure (Measure.restrict_mono
    (prod_mono_right (subset_univ (energyInteraction D univ))) le_rfl)
  rw [memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hmr]
  norm_num only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hmeasure : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ energyInteraction D univ) =
      (volume.restrict I).prod ((volume : Measure (Space d × Space d)).restrict
        (energyInteraction D univ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have heq : (∫⁻ z : ℝ × Space d × Space d,
      ‖gagliardoDifference s (fun x => u (z.1, x)) z.2‖ₑ ^ (2 : ℕ)
        ∂volume.restrict (I ×ˢ energyInteraction D univ)) =
      ∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x)) := by
    rw [hmeasure]
    rw [lintegral_prod _ (by simpa only [hmeasure] using hmr.eNorm.pow_const 2)]
    apply lintegral_congr
    intro t
    unfold fractionalEnergy
    apply lintegral_congr
    intro z
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      sq_abs, gagliardoDifference_sq]
  exact heq ▸ hE

private theorem interaction_kernel_pair_abs_bound {d : ℕ} {s Λ : ℝ} {K : Kernel d}
    (hΛ : 0 ≤ Λ)
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (t : ℝ) (v w : Space d → ℝ) (z : Space d × Space d) :
    |(v z.1 - v z.2) * (w z.1 - w z.2) * (K t z.1 z.2).toReal| ≤
      Λ * |gagliardoDifference s v z * gagliardoDifference s w z| := by
  by_cases hz : z.1 = z.2
  · simp [hz, gagliardoDifference]
  have hn : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hp : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hn _
  have hhalf : 0 < ‖z.1 - z.2‖ ^ ((d : ℝ) / 2 + s) :=
    Real.rpow_pos_of_pos hn _
  have hk : (K t z.1 z.2).toReal ≤ Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) :=
    ENNReal.toReal_le_of_le_ofReal (div_nonneg hΛ hp.le) (hK t _ _ hz)
  have hid : (v z.1 - v z.2) * (w z.1 - w z.2) =
      gagliardoDifference s v z * gagliardoDifference s w z *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) := by
    rw [show ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) =
        (‖z.1 - z.2‖ ^ ((d : ℝ) / 2 + s)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; congr 1; ring]
    simp only [gagliardoDifference]
    field_simp
  rw [hid, abs_mul, abs_mul, abs_of_nonneg hp.le,
    abs_of_nonneg ENNReal.toReal_nonneg]
  calc
    _ ≤ |gagliardoDifference s v z * gagliardoDifference s w z| *
        ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) *
        (Λ / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
      mul_le_mul_of_nonneg_left hk (mul_nonneg (abs_nonneg _) hp.le)
    _ = _ := by field_simp

/-- Every public test pairs absolutely integrably with an actual path of
finite integrated D-interaction energy. Only the upper kernel bound is used. -/
theorem publicTest_interactionFullPair_integrable
    {d : ℕ} {s Λ : ℝ} {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u φ φt : SpaceTime d → ℝ}
    (hD : MeasurableSet D) (hΛ : 0 ≤ Λ)
    (hKm : Measurable (fun z : ℝ × Space d × Space d => K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (huE : (∫⁻ t in I, fractionalEnergy s D univ (fun x => u (t, x))) < ∞)
    (hφ : IsWeakTestFunction s I D φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)) := by
  let μ : Measure (ℝ × Space d × Space d) := volume.restrict (I ×ˢ univ)
  let C : Set (ℝ × Space d × Space d) := univ ×ˢ energyInteraction D univ
  have hS : MeasurableSet (energyInteraction D (univ : Set (Space d))) :=
    (MeasurableSet.univ.prod MeasurableSet.univ).diff (hD.compl.prod hD.compl)
  have hC : MeasurableSet C := MeasurableSet.univ.prod hS
  have hμC : μ.restrict C = volume.restrict (I ×ˢ energyInteraction D univ) := by
    rw [Measure.restrict_restrict hC]
    congr 1
    ext z
    simp only [C, mem_inter_iff, mem_prod, mem_univ, true_and, and_true]
    tauto
  have hGU := memLp_spacetime_interaction_gagliardo s I D u hu huE
  have hGUI : MemLp (C.indicator (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2)) 2 μ := by
    apply (memLp_indicator_iff_restrict hC.nullMeasurableSet).mpr
    rwa [hμC]
  have hGV := memLp_spacetime_gagliardo s I φ hφ.1.1.aestronglyMeasurable
    hφ.2.2.2.2
  have hp := interaction_spacetime_projections (d := d) I
  have hm := (((hu.comp_quasiMeasurePreserving hp.1).sub
    (hu.comp_quasiMeasurePreserving hp.2)).mul
    ((hφ.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving hp.1).sub
      (hφ.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving hp.2))).mul
        hKm.ennreal_toReal.aestronglyMeasurable
  have hzRestriction :
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)).restrict (univ ×ˢ Dᶜ) =
        volume.restrict (I ×ˢ Dᶜ) := by
    rw [Measure.restrict_restrict (MeasurableSet.univ.prod hD.compl)]
    congr 1
    ext z
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, and_true]
    tauto
  have hz : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      z.2 ∉ D → φ z = 0 := by
    have hr : φ =ᵐ[((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ univ)).restrict (univ ×ˢ Dᶜ)] 0 := by
      rw [hzRestriction]
      exact hφ.2.1
    have ha := (ae_restrict_iff' (MeasurableSet.univ.prod hD.compl)).mp hr
    filter_upwards [ha] with z ht
    intro hnot
    exact ht ⟨mem_univ z.1, hnot⟩
  have hprod := hGUI.integrable_mul hGV
  apply (hprod.abs.const_mul Λ).mono hm
  filter_upwards [hp.1.ae hz, hp.2.ae hz] with z hx hy
  change |(u (z.1, z.2.1) - u (z.1, z.2.2)) *
      (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal| ≤
    ‖Λ * |C.indicator (fun z : ℝ × Space d × Space d =>
      gagliardoDifference s (fun x => u (z.1, x)) z.2) z *
        gagliardoDifference s (fun x => φ (z.1, x)) z.2|‖
  by_cases hzC : z ∈ C
  · rw [indicator_of_mem hzC]
    simpa only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg hΛ] using
      interaction_kernel_pair_abs_bound (d := d) (s := s) (K := K) hΛ hK z.1
        (fun x => u (z.1, x)) (fun x => φ (z.1, x)) z.2
  · have hxy : z.2.1 ∉ D ∧ z.2.2 ∉ D := by
      simpa only [C, energyInteraction, mem_prod, mem_univ, mem_sdiff,
        mem_compl_iff, true_and, not_not] using hzC
    rw [hx hxy.1, hy hxy.2, sub_self, mul_zero, zero_mul]
    simp only [abs_zero]
    exact norm_nonneg _

end MathLeanDirichletHeatKernelBounds.Internal.Variational
