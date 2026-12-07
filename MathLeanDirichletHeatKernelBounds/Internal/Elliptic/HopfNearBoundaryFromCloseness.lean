/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfBarrierHarnack
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfHarnackGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfClosenessHarnackTransfer
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The final weak-Harnack step with the literal cap-integral freezing error. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The exact L¹ closeness on the radius (2m) cap and the frozen interior
lower ball yield the original solution's normal depth lower bound. The
homogeneous variable barrier is available through the time buffer needed
by weak Harnack. Both the comparison with the original solution and the
closeness estimate use its restriction to the original backward interval. -/
theorem hopf_near_boundary_lower_of_actual_barrier_closeness_exists
    {d : ℕ} (hd : 0 < d) {s σ lower upper η cFrozen CError : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hη : 0 < η) (hFrozen : 0 < cFrozen) :
    ∃ C cVol : ℝ, 0 < C ∧ 0 < cVol ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (t₀ : ℝ) (z x : Space d), x ∈ Ω →
      ∀ {R m : ℝ}, 0 < R → 0 < m → m ≤ R / 4 →
        boundaryDistance Ω x = m → dist x z = m →
        CError * (2 : ℝ) ^ ((d : ℝ) + 3 * s) * R ^ σ ≤ cFrozen * cVol / 2 →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      let I := backwardInterval s t₀ R
      let J := backwardInterval s t₀ (R / 2)
      let E := Ω ∩ ball z R
      let P := centeredCylinder s Ω t₀ z (2 * m)
      ∀ (φ φ₀ u U : SpaceTime d → ℝ) (V : Set (SpaceTime d)) (c : ℝ), 0 < c →
        IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s))) E φ 0 →
        (∀ w, 0 ≤ φ w ∧ φ w ≤ 1) →
        (∀ᵐ w ∂volume.restrict (J ×ˢ ball x (η * m)),
          cFrozen * R ^ (-s) * m ^ s ≤ φ₀ w) →
        IntegrableOn (fun w => φ w - φ₀ w) P volume →
        (∫ w in P, |φ w - φ₀ w|) ≤ CError * R ^ (-s + σ) * (2 * m) ^ ((d : ℝ) + 3 * s) →
        (fun w => c * φ w) ≤ᵐ[volume.restrict (I ×ˢ univ)] u →
        (t₀, x) ∈ V → I ×ˢ E ⊆ V → IsContinuousRepresentativeOn V u U →
        C * c * R ^ (-s) * m ^ s ≤ U (t₀, x) := by
  obtain ⟨k, cVol, hk, hcVol, hGeom⟩ := hopf_harnack_geometry_of_normal_depth_exists hd hs hη
  obtain ⟨cH, hcH, hHarnack⟩ :=
    hopf_point_lower_of_homogeneous_barrier_early_mass hd hs hs₁ hlower hupper
  let L := (cFrozen * cVol / 2) / k ^ ((d : ℝ) + 2 * s)
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨cH * L, cVol, mul_pos hcH hL, hcVol, ?_⟩
  intro Ω hΩ hΩc t₀ z x hx R m hR hm hmR hDepth hDist hCoeff K hK I J E P φ φ₀ u U
    V c hc hφ hRange hLow hDefectInt hDefect hOrder hTarget hV hU
  let r := k * m
  let T := r ^ (2 * s)
  let t₁ := t₀ - T / 2
  let I₁ := Ioo (t₁ - T) (t₁ + T)
  let B := ball x (16 * r / 7)
  let Q := Ioo (t₁ + T * (-1 / 2 - (1 / 2 : ℝ) / 2))
      (t₁ + T * (-1 / 2 + (1 / 2 : ℝ) / 2)) ×ˢ ball x (r * (1 / 2 : ℝ) / 2)
  let A := Ioo (t₁ + T * (1 / 2 - (1 / 4 : ℝ) / 2)) t₀ ×ˢ ball x (r * (1 / 4 : ℝ) / 2)
  obtain ⟨hI₁, hBE, hQf, hQP, hA, hQVol⟩ := hGeom Ω hΩ hΩc t₀ z x hx hm hmR hDepth hDist
  have hr : 0 < r := mul_pos hk hm
  have hP : P ⊆ I ×ˢ E := centeredCylinder_mono hs (by positivity) (by linarith only [hmR, hR])
  have hQAE : Q ⊆ Ioo (t₀ - R ^ (2 * s)) (t₀ + R ^ (2 * s)) ×ˢ univ :=
    hQP.trans (hP.trans (prod_mono (Ioo_subset_Ioo le_rfl
      (le_add_of_nonneg_right (Real.rpow_nonneg hR.le _))) (subset_univ E)))
  have hQfin : (volume : Measure (SpaceTime d)) Q ≠ ∞ :=
    ne_top_of_le_ne_top (centeredCylinder_volume_ne_top hd s t₀ (2 * m) z (by positivity) Ω)
      (measure_mono hQP)
  have hQmeas : MeasurableSet Q := measurableSet_Ioo.prod measurableSet_ball
  have hQphi : IntegrableOn φ Q volume := by
    apply (integrableOn_const hQfin (C := (1 : ℝ))).mono'
      (hφ.2.2.2.1.mono_measure (Measure.restrict_mono hQAE le_rfl))
    exact Eventually.of_forall fun w => (Real.norm_eq_abs _).symm ▸
      (abs_of_nonneg (hRange w).1).trans_le (hRange w).2
  let C' := CError * (2 : ℝ) ^ ((d : ℝ) + 3 * s)
  have hInput : (∫ w in P, |φ w - φ₀ w|) ≤
      C' * R ^ (-s + σ) * m ^ ((d : ℝ) + 3 * s) := hDefect.trans_eq (by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hm.le]
        dsimp only [C']
        ring)
  have hSmall := hopf_closeness_scaled_error_smallness (d := d) (s := s) (σ := σ)
    (c₂ := cFrozen) (cA := cVol) (C := C') hR hm hCoeff
  let f := cFrozen * R ^ (-s) * m ^ s
  let W := cVol * m ^ ((d : ℝ) + 2 * s)
  have hf : 0 < f := by dsimp only [f]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  obtain ⟨hMass, _⟩ := hopf_closeness_positive_early_mass volume Q P Q hQmeas
    Subset.rfl hQP φ φ φ₀ 1 f W _ one_pos hf hW hQfin hQVol.ge
    (Eventually.of_forall fun w => (one_mul (φ w)).le)
    (ae_restrict_of_ae_restrict_of_subset hQf hLow) hQphi hDefectInt hInput hSmall
  let M := (L * R ^ (-s)) * m ^ s
  have hM : 0 < M := by dsimp only [M]; positivity
  have hScaled : M * r ^ ((d : ℝ) + 2 * s) ≤ ∫ w in Q, φ w := by
    refine le_trans ?_ hMass
    rw [one_mul]
    apply le_of_eq
    dsimp only [M, r, L, f, W]
    rw [Real.mul_rpow hk.le hm.le]
    field_simp [(Real.rpow_pos_of_pos hk ((d : ℝ) + 2 * s)).ne']
  have hWeak := IsWeakSolution.restrict s K _ I₁ E B φ 0 hφ isOpen_Ioo hI₁ isOpen_ball hBE
  have hAI : A ⊆ I ×ˢ E := hA.trans (prod_mono Subset.rfl hBE)
  have hAorder := ae_restrict_of_ae_restrict_of_subset
    (hAI.trans (prod_mono Subset.rfl (subset_univ E))) hOrder
  have hLower := hHarnack t₀ x r hr K hK φ u U V M c hM hc hWeak hRange hScaled
    hAorder hTarget (hAI.trans hV) hU
  calc
    _ = cH * c * M := by dsimp only [M]; ring
    _ ≤ _ := hLower

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
