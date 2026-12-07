/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Integral.Prod

/-! Product volume, null diagonals, and transport of almost-everywhere assertions. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

variable {d : ℕ}

/-- Space-time volume is the time/spatial product measure. -/
theorem spacetime_volume_eq_prod :
    (volume : Measure (SpaceTime d)) = (volume : Measure ℝ).prod (volume : Measure (Space d)) :=
  MeasureTheory.Measure.volume_eq_prod ℝ (Space d)

/-- Spatial pair volume is the product of the two measures used in iterated integrals. -/
theorem space_pair_volume_eq_prod :
    (volume : Measure (Space d × Space d)) =
      (volume : Measure (Space d)).prod (volume : Measure (Space d)) :=
  MeasureTheory.Measure.volume_eq_prod (Space d) (Space d)

/-- The diagonal is null in positive Euclidean dimension. -/
theorem volume_diagonal_eq_zero (hd : 0 < d) :
    (volume : Measure (Space d × Space d)) (diagonal (Space d)) = 0 := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  rw [space_pair_volume_eq_prod, Measure.prod_apply measurableSet_diagonal]
  simp [diagonal]

/-- The spatial diagonal remains null after adjoining an unrestricted time variable. -/
theorem spacetime_volume_diagonal_eq_zero (hd : 0 < d) :
    (volume : Measure (ℝ × (Space d × Space d)))
      (Set.univ ×ˢ diagonal (Space d)) = 0 := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, volume_diagonal_eq_zero hd]
  simp

/-- Lift two spatial a.e. equalities to a product, without bounding either factor. -/
theorem ae_pair_of_ae {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f f' : α → γ} {g g' : β → δ}
    (hf : f =ᵐ[μ] f') (hg : g =ᵐ[ν] g') :
    ∀ᵐ z ∂μ.prod ν, f z.1 = f' z.1 ∧ g z.2 = g' z.2 := by
  have hf' := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae_eq_comp hf
  have hg' := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae_eq_comp hg
  filter_upwards [hf', hg'] with z hz₁ hz₂
  exact ⟨hz₁, hz₂⟩

/-- A spacetime a.e. assertion holds on spatial slices for almost every time. -/
theorem ae_slices_of_ae_spacetime {p : SpaceTime d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (SpaceTime d)), p z) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂(volume : Measure (Space d)), p (t, x) := by
  rw [spacetime_volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

/-- Open and terminal-half-open time intervals give the same restricted volume. -/
theorem volume_restrict_Ioo_eq_Ioc (a b : ℝ) :
    (volume : Measure ℝ).restrict (Ioo a b) =
      (volume : Measure ℝ).restrict (Ioc a b) := by
  exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- The endpoint equivalence also holds for space-time cylinders with a measurable spatial set. -/
theorem spacetime_volume_restrict_Ioo_eq_Ioc (a b : ℝ) (D : Set (Space d)) :
    (volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D) =
      (volume : Measure (SpaceTime d)).restrict (Ioc a b ×ˢ D) := by
  rw [spacetime_volume_eq_prod]
  exact Measure.restrict_congr_set
    (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc (Filter.Eventually.of_forall fun _ => Iff.rfl))

/-- Restricted product volume agrees with the product of restricted spatial volumes. -/
theorem space_pair_restrict_eq_prod (D U : Set (Space d)) :
    (volume : Measure (Space d × Space d)).restrict (D ×ˢ U) =
      ((volume : Measure (Space d)).restrict D).prod
        ((volume : Measure (Space d)).restrict U) := by
  rw [space_pair_volume_eq_prod, Measure.prod_restrict]

/-- Restricted space-time volume agrees with the product of restricted time and space volumes. -/
theorem spacetime_restrict_eq_prod (I : Set ℝ) (D : Set (Space d)) :
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ D) =
      ((volume : Measure ℝ).restrict I).prod
        ((volume : Measure (Space d)).restrict D) := by
  rw [spacetime_volume_eq_prod, Measure.prod_restrict]

/-- Triple spacetime volume is the time measure times spatial pair volume. -/
theorem spacetime_pair_volume_eq_prod :
    (volume : Measure (ℝ × (Space d × Space d))) =
      (volume : Measure ℝ).prod
        ((volume : Measure (Space d)).prod (volume : Measure (Space d))) := by
  rw [Measure.volume_eq_prod, space_pair_volume_eq_prod]

/-- A time restriction and two spatial restrictions factor as an iterated product. -/
theorem spacetime_pair_restrict_eq_prod (I : Set ℝ) (D U : Set (Space d)) :
    (volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ (D ×ˢ U)) =
      ((volume : Measure ℝ).restrict I).prod
        (((volume : Measure (Space d)).restrict D).prod
          ((volume : Measure (Space d)).restrict U)) := by
  rw [spacetime_pair_volume_eq_prod,
    ← Measure.prod_restrict I (D ×ˢ U), ← Measure.prod_restrict D U]

/-- A.e. equalities on two restricted spatial factors lift to their restricted pair. -/
theorem ae_pair_of_ae_restrict {D U : Set (Space d)}
    {α β : Type*} {f f' : Space d → α} {g g' : Space d → β}
    (hf : f =ᵐ[(volume : Measure (Space d)).restrict D] f')
    (hg : g =ᵐ[(volume : Measure (Space d)).restrict U] g') :
    ∀ᵐ z ∂(volume : Measure (Space d × Space d)).restrict (D ×ˢ U),
      f z.1 = f' z.1 ∧ g z.2 = g' z.2 := by
  rw [space_pair_restrict_eq_prod]
  exact ae_pair_of_ae hf hg

/-- A.e. spacetime equality yields spatial slice equality for a.e. restricted time. -/
theorem ae_slices_of_ae_spacetime_restrict {I : Set ℝ} {D : Set (Space d)}
    {p : SpaceTime d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ D), p z) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, p (t, x) := by
  rw [spacetime_restrict_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

/-- A spatial-pair a.e. assertion lifts through an unrestricted time factor. -/
theorem ae_spacetime_pair_of_ae_pair {p : Space d × Space d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Space d × Space d)), p z) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Space d × Space d))), p z.2 := by
  rw [spacetime_pair_volume_eq_prod]
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- Reassociate triple product volume by the canonical measurable equivalence. -/
theorem spatial_triple_prodAssoc_measurePreserving :
    MeasurePreserving (MeasurableEquiv.prodAssoc :
      (ℝ × Space d) × Space d ≃ᵐ ℝ × (Space d × Space d))
      (((volume : Measure ℝ).prod (volume : Measure (Space d))).prod
        (volume : Measure (Space d)))
      ((volume : Measure ℝ).prod
        ((volume : Measure (Space d)).prod (volume : Measure (Space d)))) :=
  MeasureTheory.measurePreserving_prodAssoc _ _ _

/-- Tonelli for the spatial product volume used by `fractionalEnergy`. -/
theorem lintegral_space_pair_eq_iterated (F : Space d × Space d → ℝ≥0∞)
    (hF : AEMeasurable F (volume : Measure (Space d × Space d))) :
    (∫⁻ z, F z ∂(volume : Measure (Space d × Space d))) =
      ∫⁻ x, ∫⁻ y, F (x, y) ∂(volume : Measure (Space d))
        ∂(volume : Measure (Space d)) := by
  rw [space_pair_volume_eq_prod] at hF ⊢
  exact MeasureTheory.lintegral_prod F hF

/-- Fubini for integrable spatial pair functions and public iterated integrals. -/
theorem integral_space_pair_eq_iterated (F : Space d × Space d → ℝ)
    (hF : Integrable F (volume : Measure (Space d × Space d))) :
    (∫ z, F z ∂(volume : Measure (Space d × Space d))) =
      ∫ x, ∫ y, F (x, y) ∂(volume : Measure (Space d))
        ∂(volume : Measure (Space d)) := by
  rw [space_pair_volume_eq_prod] at hF ⊢
  exact MeasureTheory.integral_prod F hF

/-- A spatial-pair a.e. assertion also lifts through restricted time and space. -/
theorem ae_spacetime_pair_of_ae_pair_restrict {I : Set ℝ} {D U : Set (Space d)}
    {p : Space d × Space d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Space d × Space d)).restrict (D ×ˢ U), p z) :
    ∀ᵐ z ∂(volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ (D ×ˢ U)),
      p z.2 := by
  rw [spacetime_pair_restrict_eq_prod, ← space_pair_restrict_eq_prod D U]
  exact Measure.quasiMeasurePreserving_snd.ae h

/-- Two spatial representatives give the same bilinear difference expression a.e. -/
theorem ae_pair_difference_product {v v' w w' : Space d → ℝ}
    (hv : v =ᵐ[(volume : Measure (Space d))] v')
    (hw : w =ᵐ[(volume : Measure (Space d))] w') :
    (fun z : Space d × Space d ↦ (v z.1 - v z.2) * (w z.1 - w z.2))
      =ᵐ[(volume : Measure (Space d × Space d))]
    (fun z ↦ (v' z.1 - v' z.2) * (w' z.1 - w' z.2)) := by
  rw [space_pair_volume_eq_prod]
  filter_upwards [ae_pair_of_ae hv hv, ae_pair_of_ae hw hw] with z hz hwz
  rw [hz.1, hz.2, hwz.1, hwz.2]

/-- The bilinear difference expression remains a.e. equal with an arbitrary time kernel. -/
theorem ae_spacetime_pair_difference_product {v v' w w' : Space d → ℝ}
    (K : ℝ → Space d → Space d → ℝ)
    (hv : v =ᵐ[(volume : Measure (Space d))] v')
    (hw : w =ᵐ[(volume : Measure (Space d))] w') :
    (fun z : ℝ × (Space d × Space d) ↦
      (v z.2.1 - v z.2.2) * (w z.2.1 - w z.2.2) * K z.1 z.2.1 z.2.2)
      =ᵐ[(volume : Measure (ℝ × (Space d × Space d)))]
    (fun z ↦
      (v' z.2.1 - v' z.2.2) * (w' z.2.1 - w' z.2.2) * K z.1 z.2.1 z.2.2) := by
  filter_upwards [ae_spacetime_pair_of_ae_pair (ae_pair_difference_product hv hw)]
    with z hz
  rw [hz]

/-- Restricted a.e. representatives give the same bilinear difference on `D × D`. -/
theorem ae_pair_difference_product_restrict {D : Set (Space d)}
    {v v' w w' : Space d → ℝ}
    (hv : v =ᵐ[(volume : Measure (Space d)).restrict D] v')
    (hw : w =ᵐ[(volume : Measure (Space d)).restrict D] w') :
    (fun z : Space d × Space d ↦ (v z.1 - v z.2) * (w z.1 - w z.2))
      =ᵐ[(volume : Measure (Space d × Space d)).restrict (D ×ˢ D)]
    (fun z ↦ (v' z.1 - v' z.2) * (w' z.1 - w' z.2)) := by
  filter_upwards [ae_pair_of_ae_restrict hv hv,
    ae_pair_of_ae_restrict hw hw] with z hz hwz
  rw [hz.1, hz.2, hwz.1, hwz.2]

/-- The restricted bilinear difference identity lifts to any restricted time interval. -/
theorem ae_spacetime_pair_difference_product_restrict {I : Set ℝ} {D : Set (Space d)}
    {v v' w w' : Space d → ℝ} (K : ℝ → Space d → Space d → ℝ)
    (hv : v =ᵐ[(volume : Measure (Space d)).restrict D] v')
    (hw : w =ᵐ[(volume : Measure (Space d)).restrict D] w') :
    (fun z : ℝ × (Space d × Space d) ↦
      (v z.2.1 - v z.2.2) * (w z.2.1 - w z.2.2) * K z.1 z.2.1 z.2.2)
      =ᵐ[(volume : Measure (ℝ × (Space d × Space d))).restrict (I ×ˢ (D ×ˢ D))]
    (fun z ↦
      (v' z.2.1 - v' z.2.2) * (w' z.2.1 - w' z.2.2) * K z.1 z.2.1 z.2.2) := by
  filter_upwards [ae_spacetime_pair_of_ae_pair_restrict
    (I := I) (ae_pair_difference_product_restrict hv hw)] with z hz
  rw [hz]

end MathLeanDirichletHeatKernelBounds.Internal
