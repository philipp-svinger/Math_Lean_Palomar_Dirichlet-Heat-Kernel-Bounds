/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackSharpMorrey
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpBoundaryGlobalKernel
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicPatchFit
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CompactHolderGluing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation

/-! The sharp growth and Morrey input obtained from the proved order-`s` regularity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology
open Variational.Applications

/-- The sharp Hölder estimate and its zero boundary trace give a structural
order-`s` height on the physical half ball over the buffered time interval. -/
theorem boundary_harnack_sharp_height_from_unit_data_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C : ℝ, 0 < C ∧
    let J := Ioo (-1 : ℝ) 0
    let B := Ω ∩ ball (0 : Space d) 1
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper (J ×ˢ univ) K →
    ∀ (u f : SpaceTime d → ℝ),
      let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
      let F := mixedLpNorm q r J B f
      IsWeakSolution s K J B u f →
      u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
      M < ∞ → F < ∞ →
      ∀ᵐ z ∂volume.restrict (backwardInterval s 0 (3 / 4) ×ˢ ball (0 : Space d) (1 / 2)),
        |u z| ≤ C * (M.toReal + F.toReal) * boundaryDistance Ω z.2 ^ s := by
  obtain ⟨C, hC, hSharp⟩ := sharp_boundary_holder_on_inner_patch_under_global_kernel_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω hΩ
    (η := 3 / 4) (by norm_num) (by norm_num)
  let D := 1 + (4 : ℝ) ^ s
  have hD₁ : 1 ≤ D := le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _)
  have hD₄ : (4 : ℝ) ^ s ≤ D := le_add_of_nonneg_left zero_le_one
  refine ⟨D * C, mul_pos (zero_lt_one.trans_le hD₁) hC, ?_⟩
  intro J B K hK hKH u f M F hu hZero hM hF
  let N := M.toReal + F.toReal
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨v, hv, _, hNorm, hTrace⟩ := hSharp K hK hKH u f hu hZero hM hF
  let S := cylinder s Ω (3 / 4)
  let I := backwardInterval s 0 (3 / 4)
  have hFin : parabolicHolderNorm s s (closure S) v ≠ ∞ :=
    (hNorm.trans_lt ENNReal.ofReal_lt_top).ne
  have hBound := parabolicHolder_pointwise_of_finite s s (closure S) v hFin
  have hNorm' : (parabolicHolderNorm s s (closure S) v).toReal ≤ C * N :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hN))
  have hHeight (z : SpaceTime d) (ht : z.1 ∈ I) (hx : z.2 ∈ Ω)
      (hxB : z.2 ∈ ball (0 : Space d) (1 / 2)) :
      |v z| ≤ (D * C) * N * boundaryDistance Ω z.2 ^ s := by
    have hz : z ∈ S := ⟨by simpa only [I, backwardInterval, zero_sub] using ht,
      hx, ball_subset_ball (by norm_num) hxB⟩
    have hdist := boundaryDistance_pos hΩ.1 hΩc hx
    have hdp := Real.rpow_pos_of_pos hdist s
    by_cases hDeep : (1 / 4 : ℝ) ≤ boundaryDistance Ω z.2
    · have hOne : 1 ≤ (4 : ℝ) ^ s * boundaryDistance Ω z.2 ^ s := by
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hdist.le]
        exact Real.one_le_rpow (by linarith only [hDeep]) hs.le
      calc
        |v z| ≤ C * N := (hBound.1 z (subset_closure hz)).trans hNorm'
        _ ≤ (C * N) * ((4 : ℝ) ^ s * boundaryDistance Ω z.2 ^ s) :=
          le_mul_of_one_le_right (mul_nonneg hC.le hN) hOne
        _ ≤ (C * N) * (D * boundaryDistance Ω z.2 ^ s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD₄ hdp.le) (mul_nonneg hC.le hN)
        _ = _ := by ring
    · obtain ⟨y, hy, hxy⟩ := exists_nearest_frontier hx hΩc
      have hyBall : y ∈ ball (0 : Space d) (3 / 4) := by
        apply mem_ball.mpr
        refine (dist_triangle y z.2 0).trans_lt ?_
        rw [dist_comm y z.2, ← hxy]
        linarith only [mem_ball.mp hxB, lt_of_not_ge hDeep]
      have hyClosure : y ∈ closure (Ω ∩ ball (0 : Space d) (3 / 4)) := by
        exact closure_inter_open_subset_closure_inter isOpen_ball ⟨frontier_subset_closure hy,
          hyBall⟩
      have hw : (z.1, y) ∈ closure S := by
        rw [show S = Ioo (-((3 / 4 : ℝ) ^ (2 * s))) 0 ×ˢ (Ω ∩ ball 0 (3 / 4)) from rfl,
          closure_prod_eq]
        exact ⟨subset_closure hz.1, hyClosure⟩
      have hDiff := parabolicHolder_difference_of_finite s s hs hs _ v hFin (subset_closure hz) hw
      have hNormDist : ‖z.2 - y‖ = boundaryDistance Ω z.2 :=
        (dist_eq_norm _ _).symm.trans hxy.symm
      have hβpos : s / (2 * s) ≠ 0 := (div_pos hs (by positivity)).ne'
      simp only [hTrace (z.1, y) hw hy, sub_zero, sub_self, abs_zero,
        Real.zero_rpow hβpos, zero_add, hNormDist] at hDiff
      calc
        |v z| ≤ (parabolicHolderNorm s s (closure S) v).toReal * boundaryDistance Ω z.2 ^ s := hDiff
        _ ≤ (C * N) * boundaryDistance Ω z.2 ^ s := mul_le_mul_of_nonneg_right hNorm' hdp.le
        _ ≤ D * (C * N) * boundaryDistance Ω z.2 ^ s :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (mul_nonneg hC.le hN) hD₁) hdp.le
        _ = _ := by ring
  have hI : I ⊆ J := Ioo_subset_Ioo (by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) (by positivity : 0 <
      2 * s)
    linarith only [h]) le_rfl
  let E := I ×ˢ (ball (0 : Space d) (1 / 2) \ Ω)
  have hEmeas : MeasurableSet E := measurableSet_Ioo.prod (measurableSet_ball.diff
    hΩ.1.measurableSet)
  have hSmeas : MeasurableSet S := measurableSet_Ioo.prod (hΩ.1.measurableSet.inter
    measurableSet_ball)
  have hEZero := ae_restrict_of_ae_restrict_of_subset
    (Set.prod_mono hI (Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤
      1))))
    hZero
  apply (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_ball)).2
  filter_upwards [(ae_restrict_iff' hSmeas).1 hv.2, (ae_restrict_iff' hEmeas).1 hEZero]
    with z hInside hOutside hz
  by_cases h : z.2 ∈ Ω
  · rw [hInside ⟨by simpa only [I, backwardInterval, zero_sub] using hz.1,
      h, ball_subset_ball (by norm_num) hz.2⟩]
    exact hHeight z hz.1 h hz.2
  · have hzero : u z = 0 := hOutside ⟨hz.1, hz.2, h⟩
    rw [hzero, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hD₁) hC.le) hN)
      (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)

/-- The exact sharp Morrey input for the endpoint frozen quotient iteration. -/
theorem boundary_harnack_sharp_morrey_of_unit_data_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ Cm Rsharp : ℝ, 0 < Cm ∧ 0 < Rsharp ∧ Rsharp ≤ 1 / 16 ∧
    let J := Ioo (-1 : ℝ) 0
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper (J ×ˢ univ) K →
    ∀ (t₀ : ℝ) (x₀ : Space d), (t₀, x₀) ∈ cylinder s Ω (1 / 8) →
    ∀ (u f : SpaceTime d → ℝ),
      let B := Ω ∩ ball (0 : Space d) 1
      let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
      let F := mixedLpNorm q r J B f
      IsWeakSolution s K J B u f →
      u =ᵐ[volume.restrict (J ×ˢ (ball (0 : Space d) 1 \ Ω))] 0 →
      M < ∞ → F < ∞ →
      ∀ R : ℝ, 0 < R → R ≤ Rsharp →
        let I := backwardInterval s t₀ R
        let E := Ω ∩ ball x₀ R
        IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ E) volume ∧
        morreyExcess s σ Ω t₀ x₀ R u ≤ Cm * (M.toReal + F.toReal) * R ^ ((d : ℝ) + 2 * s) := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  obtain ⟨Ch, hCh, hHeight⟩ := boundary_harnack_sharp_height_from_unit_data_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hq hr hGap Ω hΩ hΩc
  obtain ⟨Cm, Rm, hCm, hRm, hMorrey⟩ := boundary_harnack_sharp_morrey_initial_excess_exists
    hd hs hs₁ ⟨hα, hαs.trans hs₁⟩ hσ hσs hΩ hΩc
  obtain ⟨Rf, hRf, hFit⟩ := centered_cylinders_fit_inside_origin_patch_exists
    (d := d) (a := 1 / 8) (b := 3 / 4) hs (by norm_num) (by norm_num)
  let Rsharp := min (1 / 16 : ℝ) (min Rm Rf)
  have hRsharp : 0 < Rsharp := lt_min (by norm_num) (lt_min hRm hRf)
  refine ⟨Cm * (Ch + 1), Rsharp, mul_pos hCm (by positivity), hRsharp, min_le_left _ _, ?_⟩
  intro J K hK hKH t₀ x₀ hz u f B M F hu hZero hM hF R hR hRR I E
  let N := M.toReal + F.toReal
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hRRm : R ≤ Rm := hRR.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRRf : R ≤ Rf := hRR.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAmbient : (t₀, x₀) ∈ cylinder s (univ : Set (Space d)) (1 / 8) :=
    ⟨hz.1, mem_univ _, hz.2.2⟩
  have hIfit := (hFit t₀ x₀ hAmbient R hR hRRf).1
  have hIJ : I ⊆ J := hIfit.trans (Ioo_subset_Ioo (by
    have h := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) hs₂
    linarith only [h]) le_rfl)
  have hLocal := ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIfit le_rfl)
    (hHeight K hK hKH u f hu hZero hM hF)
  have hGlobal : ∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M.toReal :=
    ae_restrict_of_ae_restrict_of_subset (Set.prod_mono hIJ (subset_univ _))
    (Interior.ae_abs_le_eLpNorm_top_toReal (volume.restrict (J ×ˢ univ)) u hM)
  have hMeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hu.2.2.2.1.mono_measure (Measure.restrict_mono (Set.prod_mono hIJ le_rfl) le_rfl)
  obtain ⟨hInt, _, hBound⟩ := hMorrey t₀ x₀ ⟨subset_closure hz.2.1, hz.2.2⟩ R hR hRRm
    u (Ch * N) M.toReal (mul_nonneg hCh.le hN) ENNReal.toReal_nonneg hMeas hGlobal hLocal
  refine ⟨hInt, hBound.trans ?_⟩
  have hData : Ch * N + M.toReal ≤ (Ch + 1) * N := by
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (le_add_of_nonneg_right ENNReal.toReal_nonneg)
  calc
    _ ≤ Cm * ((Ch + 1) * N) * R ^ ((d : ℝ) + 2 * s) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hData hCm.le)
        (Real.rpow_nonneg hR.le _)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
