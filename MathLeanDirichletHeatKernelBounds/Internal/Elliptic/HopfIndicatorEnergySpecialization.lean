/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfIndicatorEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicEnergyRecovery
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Physical initial-scale energy of the Hopf indicator barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The indicator barrier has the full initial-interval energy budget needed
for freezing at the parent radius. Its regional energy on the doubled ball
is controlled by the energy of its actual zero-exterior correction. -/
theorem hopf_exterior_ball_barrier_energy_of_solution
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (x₀ y₀ : Space d) (R : ℝ), 0 < R → 4 * R ≤ dist y₀ x₀ →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let B := ball y₀ R
      let B₂ := ball x₀ (2 * R)
      let g := B.indicator (fun _ => (1 : ℝ))
      ∀ (φ : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
        let w : SpaceTime d → ℝ := fun z => φ z - g z.2
        IsWeakSolution s K I D φ 0 →
        (∀ t x, x ∉ D → φ (t, x) = g x) →
        (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) →
        ContinuousOn H (Icc a t₀) → H a = 0 →
        (∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x)) →
        (∀ᵐ t ∂volume.restrict I, MemLocalEnergy s B₂ B₂ (fun x => φ (t, x))) ∧
        (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => φ (t, x))) ≤ ENNReal.ofReal (C * R ^ d) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        (∀ t ∈ Icc a t₀, ‖H t‖ ^ 2 +
          (∫⁻ τ in I, fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤ C * R ^ d) := by
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos
    (measure_ball_pos volume (0 : Space d) zero_lt_one).ne' measure_ball_ne_top
  have hUpper : 0 < upper := hlower.trans_le hupper
  let C := (2 + 2 / lower) * (upper * V) * V
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ t₀ x₀ y₀ R hR hSep K hK a I D B B₂ g φ H w hφ hφExt hRange hH hH₀ hRep
  have ha : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  have hD : IsOpen D := hΩ.inter isOpen_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hsep (x : Space d) (hx : x ∈ D) (y : Space d) (hy : y ∈ B) : R ≤ ‖x - y‖ := by
    have h := (dist_triangle y₀ y x₀).trans (add_le_add le_rfl (dist_triangle y x x₀))
    have hY : dist y₀ y < R := by rw [dist_comm]; exact mem_ball.mp hy
    have hX := mem_ball.mp hx.2
    rw [← dist_eq_norm, dist_comm x y]
    linarith only [h, hY, hX, hSep, hR]
  have hgZero (x : Space d) (hx : x ∈ B₂) : g x = 0 := by
    apply indicator_of_notMem _ _
    intro hxB
    have h := dist_triangle y₀ x x₀
    have hX := mem_ball.mp hx
    have hY : dist y₀ x < R := by rw [dist_comm]; exact mem_ball.mp hxB
    linarith only [h, hX, hY, hSep, hR]
  let F : SpaceTime d → ℝ := fun z => ∫ y in B, (K z.1 z.2 y).toReal
  obtain ⟨hw, hwExt, hF⟩ := exterior_indicator_subtraction_isWeakSolution
    hd hs hs₁ D B hD measurableSet_ball hDb isBounded_ball hR hsep K hK hlower hupper φ hφ hφExt
  have hwAE : w =ᵐ[volume.restrict (I ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet.compl)]
      with z hz
    exact hwExt z.1 z.2 hz.2
  have hDB : D ⊆ B₂ := inter_subset_right.trans (ball_subset_ball (by linarith only [hR]))
  have hwEq (t : ℝ) : (fun x => w (t, x)) =ᵐ[volume.restrict B₂] fun x => φ (t, x) := by
    filter_upwards [ae_restrict_mem (measurableSet_ball : MeasurableSet B₂)] with x hx
    change φ (t, x) - g x = φ (t, x)
    rw [hgZero x hx, sub_zero]
  have hwRep : ∀ᵐ t ∂volume.restrict I,
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => w (t, x) := by
    filter_upwards [hRep] with t ht
    exact ht.trans
      (ae_restrict_of_ae_restrict_of_subset hDB (hwEq t).symm)
  have hBvol : (volume B).toReal = R ^ d * V := by
    change (volume (ball y₀ R)).toReal = _
    rw [Measure.addHaar_ball_of_pos volume y₀ hR, finrank_euclideanSpace, Fintype.card_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le _)]
    rfl
  let M := (upper * V) * R ^ (-(2 * s))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hMscale : upper / R ^ ((d : ℝ) + 2 * s) * (volume B).toReal = M := by
    rw [hBvol, Real.rpow_add hR, Real.rpow_natCast]
    dsimp only [M]
    rw [Real.rpow_neg hR.le]
    field_simp [hR.ne', (Real.rpow_pos_of_pos hR (2 * s)).ne']
  have hProduct : ∀ᵐ z ∂volume.restrict (I ×ˢ D), F z * w z ≤ M := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hD.measurableSet)] with z hz
    have hF₀ : 0 ≤ F z := integral_nonneg (fun _ => ENNReal.toReal_nonneg)
    have hFle : F z ≤ M := by
      have h := exteriorIndicator_signedKernelSource_abs_bound hd hs measurableSet_ball
        (isBounded_ball : Bornology.IsBounded B) R hR hsep hK hlower hupper z.1 z.2 hz.2
      change |-F z| ≤ _ at h
      rwa [abs_neg, abs_of_nonneg hF₀, hMscale] at h
    have hwle : w z ≤ 1 := by
      change φ z - g z.2 ≤ 1
      rw [hgZero z.2 (hDB hz.2), sub_zero]
      exact (hRange z).2
    exact (mul_le_mul_of_nonneg_left hwle hF₀).trans_eq (mul_one _) |>.trans hFle
  obtain ⟨hWenergy, hBound⟩ := zeroExterior_energy_le_of_bounded_source_product
    hd hs hs₁ ha K hK hlower hupper w F hw hwAE hF H hH hH₀ hwRep hM hProduct
  have hVolume : volume.real (I ×ˢ D) ≤ V * R ^ ((d : ℝ) + 2 * s) :=
    centeredCylinder_volume_real_upper hd s t₀ R x₀ hR Ω
  have hScale (t : ℝ) (ht : t ∈ Icc a t₀) :
      ‖H t‖ ^ 2 + (∫⁻ τ in I,
        fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤ C * R ^ d := by
    calc
      _ ≤ (2 + 2 / lower) * M * volume.real (I ×ˢ D) := hBound t ht
      _ ≤ (2 + 2 / lower) * M * (V * R ^ ((d : ℝ) + 2 * s)) :=
        mul_le_mul_of_nonneg_left hVolume (by positivity)
      _ = C * R ^ d := by
        dsimp only [M, C]
        rw [Real.rpow_add hR, Real.rpow_natCast, Real.rpow_neg hR.le]
        field_simp [(Real.rpow_pos_of_pos hR (2 * s)).ne']
  have hRegion (t : ℝ) :
      fractionalEnergy s B₂ B₂ (fun x => φ (t, x)) ≤
        fractionalEnergy s univ univ (fun x => w (t, x)) := by
    rw [← fractionalEnergy_congr_ae_restrict s B₂ B₂ (hwEq t)]
    exact fractionalEnergy_mono s _ (subset_univ _) (subset_univ _)
  have hWclass := publicZeroExterior_energyClass hd hs hw hwAE
  obtain ⟨Y, hY⟩ := hWclass
  have hLocal : ∀ᵐ t ∂volume.restrict I, MemLocalEnergy s B₂ B₂ (fun x => φ (t, x)) := by
    filter_upwards [hY] with t ht
    have hMem := Hs.memHs_rep s (Y t : Hs d s)
    have hMemφ : MemLp (fun x => φ (t, x)) 2 (volume.restrict B₂) :=
      ((hMem.1.ae_eq ht).restrict B₂).ae_eq (hwEq t)
    exact ⟨hMemφ.aestronglyMeasurable.aemeasurable, hMemφ,
      (hRegion t).trans_lt ((fractionalEnergy_congr_ae s univ univ ht) ▸ hMem.2)⟩
  have hTotal : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
      ENNReal.ofReal (C * R ^ d) := by
    have hFin : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≠ ∞ :=
      hWenergy.ne
    calc
      _ = ENNReal.ofReal (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))).toReal :=
        (ENNReal.ofReal_toReal hFin).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        ((le_add_of_nonneg_left (sq_nonneg ‖H t₀‖)).trans (hScale t₀ ⟨ha.le, le_rfl⟩))
  exact ⟨hLocal, (lintegral_mono hRegion).trans hTotal, hWenergy, hScale⟩

/-- Construct the actual barrier with its full parent-radius energy bound. -/
theorem hopf_exterior_ball_barrier_energy_le
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (t₀ : ℝ) (x₀ y₀ : Space d) (R : ℝ), 0 < R → 4 * R ≤ dist y₀ x₀ →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      let a := t₀ - R ^ (2 * s)
      let I := backwardInterval s t₀ R
      let D := Ω ∩ ball x₀ R
      let B := ball y₀ R
      let B₂ := ball x₀ (2 * R)
      let g := B.indicator (fun _ => (1 : ℝ))
      ∃ (φ : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
        let w : SpaceTime d → ℝ := fun z => φ z - g z.2
        IsWeakSolution s K I D φ 0 ∧
        (∀ t x, x ∉ D → φ (t, x) = g x) ∧ (∀ x, φ (a, x) = g x) ∧
        (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) ∧
        (∀ t x, x ∈ B₂ \ D → φ (t, x) = 0) ∧
        ContinuousOn H (Icc a t₀) ∧ H a = 0 ∧
        (∀ t ∈ Icc a t₀, (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => φ (t, x)) ∧
        (∫⁻ t in I, fractionalEnergy s D univ (fun x => φ (t, x))) < ∞ ∧
        (∀ᵐ t ∂volume.restrict I, MemLocalEnergy s B₂ B₂ (fun x => φ (t, x))) ∧
        (∫⁻ t in I, fractionalEnergy s B₂ B₂ (fun x => φ (t, x))) ≤ ENNReal.ofReal (C * R ^ d) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        (∀ t ∈ Icc a t₀, ‖H t‖ ^ 2 +
          (∫⁻ τ in I, fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤ C * R ^ d) := by
  obtain ⟨C, hC, hEnergy⟩ :=
    hopf_exterior_ball_barrier_energy_of_solution hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ t₀ x₀ y₀ R hR hSep K hK a I D B B₂ g
  obtain ⟨φ, H, hφ, hExt, hInit, hRange, hZero, hH, hH₀, hTrace, hE, _, _⟩ :=
    hopf_exterior_ball_barrier_exists hd hs hs₁ hlower hupper Ω hΩ t₀ x₀ y₀ hR hSep K hK
  have hTraceI : ∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict D]
      fun x => φ (t, x) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with t ht
    exact hTrace t (Ioo_subset_Icc_self ht)
  exact ⟨φ, H, hφ, hExt, hInit, hRange, hZero, hH, hH₀, hTrace, hE,
    hEnergy Ω hΩ t₀ x₀ y₀ R hR hSep K hK φ H hφ hExt hRange hH hH₀ hTraceI⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
