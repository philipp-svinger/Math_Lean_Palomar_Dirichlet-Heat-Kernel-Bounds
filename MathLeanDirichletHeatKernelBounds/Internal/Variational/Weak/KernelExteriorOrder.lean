/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.InteractionTimePairing

/-! Increasing exterior values decreases the kernel form against nonnegative
zero-exterior tests. The original physical pairings remain integrable inputs. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory MeasureTheory.Measure Set Filter
open MathLeanDirichletHeatKernelBounds.Internal

private theorem exteriorOrder_scalar {α : Type*} (D : Set α)
    (u v φ : α → ℝ) (x y : α)
    (hux : x ∈ D → u x = v x) (huy : y ∈ D → u y = v y)
    (hox : x ∉ D → u x ≤ v x) (hoy : y ∉ D → u y ≤ v y)
    (hφx : 0 ≤ φ x) (hφy : 0 ≤ φ y)
    (hzx : x ∉ D → φ x = 0) (hzy : y ∉ D → φ y = 0) :
    (v x - v y) * (φ x - φ y) ≤ (u x - u y) * (φ x - φ y) := by
  by_cases hx : x ∈ D
  · by_cases hy : y ∈ D
    · rw [hux hx, huy hy]
    · rw [hux hx, hzy hy, sub_zero]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left (hoy hy) _) hφx
  · by_cases hy : y ∈ D
    · rw [huy hy, hzx hx, zero_sub]
      exact mul_le_mul_of_nonpos_right (sub_le_sub_right (hox hx) _) (neg_nonpos.mpr hφy)
    · simp only [hzx hx, hzy hy, sub_self, mul_zero, le_refl]

private theorem exteriorOrder_time_projections {d : ℕ} (I : Set ℝ) :
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.1))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) ∧
    QuasiMeasurePreserving (fun z : ℝ × Space d × Space d => (z.1, z.2.2))
      (volume.restrict (I ×ˢ univ)) (volume.restrict (I ×ˢ univ)) := by
  have htriple : (volume : Measure (ℝ × Space d × Space d)).restrict
      (I ×ˢ univ) = (volume.restrict I).prod
        (volume : Measure (Space d × Space d)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [htriple, spacetime_restrict_eq_prod, Measure.restrict_univ,
    space_pair_volume_eq_prod]
  exact ⟨QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      Measure.quasiMeasurePreserving_fst,
    QuasiMeasurePreserving.prodMap (MeasureTheory.QuasiMeasurePreserving.id _)
      Measure.quasiMeasurePreserving_snd⟩

/-- For actual integrable spacetime pairings, equal interior and larger exterior
values decrease the time-integrated form against any nonnegative supported test.
No kernel symmetry, lower bound or pointwise choice of representatives is used. -/
theorem time_energyForm_le_of_exterior_le {d : ℕ}
    (I : Set ℝ) (hI : MeasurableSet I) (D : Set (Space d)) (hD : MeasurableSet D)
    (K : Kernel d) (u v φ : SpaceTime d → ℝ)
    (hinterior : u =ᵐ[volume.restrict (I ×ˢ D)] v)
    (hexterior : u ≤ᵐ[volume.restrict (I ×ˢ Dᶜ)] v)
    (hφ : (0 : SpaceTime d → ℝ) ≤ᵐ[volume.restrict (I ×ˢ univ)] φ)
    (hφzero : φ =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0)
    (huInt : Integrable (fun z : ℝ × Space d × Space d =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ)))
    (hvInt : Integrable (fun z : ℝ × Space d × Space d =>
      (v (z.1, z.2.1) - v (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal)
      (volume.restrict (I ×ˢ univ))) :
    (∫ t in I, energyForm K t (fun x => v (t, x)) (fun x => φ (t, x))) ≤
      ∫ t in I, energyForm K t (fun x => u (t, x)) (fun x => φ (t, x)) := by
  have hi := (ae_restrict_iff' (hI.prod hD)).mp hinterior
  have ho := (ae_restrict_iff' (hI.prod hD.compl)).mp hexterior
  have hz := (ae_restrict_iff' (hI.prod hD.compl)).mp hφzero
  have hpoint : ∀ᵐ z ∂volume.restrict (I ×ˢ (univ : Set (Space d))),
      (z.2 ∈ D → u z = v z) ∧ (z.2 ∉ D → u z ≤ v z) ∧
        0 ≤ φ z ∧ (z.2 ∉ D → φ z = 0) := by
    filter_upwards [ae_restrict_of_ae hi, ae_restrict_of_ae ho,
      ae_restrict_of_ae hz, hφ, ae_restrict_mem (hI.prod MeasurableSet.univ)]
      with z hi ho hz hp ht
    exact ⟨fun hx => hi ⟨ht.1, hx⟩, fun hx => ho ⟨ht.1, hx⟩,
      hp, fun hx => hz ⟨ht.1, hx⟩⟩
  have hproj := exteriorOrder_time_projections (d := d) I
  have hpair : (fun z : ℝ × Space d × Space d =>
      (v (z.1, z.2.1) - v (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal) ≤ᵐ[
      volume.restrict (I ×ˢ univ)] (fun z =>
      (u (z.1, z.2.1) - u (z.1, z.2.2)) *
        (φ (z.1, z.2.1) - φ (z.1, z.2.2)) * (K z.1 z.2.1 z.2.2).toReal) := by
    filter_upwards [hproj.1.ae hpoint, hproj.2.ae hpoint] with z hx hy
    exact mul_le_mul_of_nonneg_right
      (exteriorOrder_scalar D (fun x => u (z.1, x)) (fun x => v (z.1, x))
        (fun x => φ (z.1, x)) z.2.1 z.2.2 hx.1 hy.1 hx.2.1 hy.2.1
        hx.2.2.1 hy.2.2.1 hx.2.2.2 hy.2.2.2) ENNReal.toReal_nonneg
  rw [(energyForm_integrable_of_fullPair hvInt).2,
    (energyForm_integrable_of_fullPair huInt).2]
  exact mul_le_mul_of_nonneg_left (integral_mono_ae hvInt huInt hpair) (by norm_num)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
