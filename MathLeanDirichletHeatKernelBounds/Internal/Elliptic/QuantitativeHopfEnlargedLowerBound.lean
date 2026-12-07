/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfEnlargedNearBoundary
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfCompactSlab
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfSeed
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedOriginalDataWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! The solution-independent denominator bound used in boundary Harnack. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The lower-bound constant depends on the normalized data only through
the prescribed earlier value and its depth. It is selected before the
kernel and solution, as required for the boundary Harnack denominator. -/
theorem quantitative_hopf_lower_bound_on_enlarged_patch_exists
    {d : ℕ} {s α σ lower upper η : ℝ}
    (hη : 0 < η) (hη₅₈ : η ≤ 5 / 8)
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (h₀ : (0 : Space d) ∈ frontier Ω)
    {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let a := -((3 / 4 : ℝ) ^ (2 * s))
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      IsHolderKernelOn s σ upper (cylinder s univ 1) K →
    ∀ (u f U : SpaceTime d → ℝ),
      IsWeakSolution s K J D u f →
      u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
      eLpNorm u 2 (volume.restrict (cylinder s Ω 1)) +
        tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f ≤ 1 →
      (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
      (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
      IsContinuousRepresentativeOn (cylinder s univ 1) u U →
      ∀ x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 2), boundaryDistance Ω x₀ = δ →
        c₀ ≤ U (a, x₀) →
        ∀ z ∈ cylinder s Ω η, C * boundaryDistance Ω z.2 ^ s ≤ U z := by
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  have hOrigin : (0 : Space d) ∈ Ωᶜ := (hΩ.1.frontier_eq ▸ h₀).2
  have hΩc : Ωᶜ.Nonempty := ⟨0, hOrigin⟩
  obtain ⟨R, Cnear, hR, hCnear, hGapT, hNear⟩ := hopf_depth_lower_from_enlarged_donor_slab_exists
    hη hη₅₈ hs hs₁ hds hα hαs hσ hσs hlower hupper Ω hΩ h₀
  obtain ⟨w₀, r₀, hw₀, hr₀, hSeed⟩ := quantitative_hopf_seed_rectangle_exists
    hs hs₁ hds hα hαs hσ hσs hlower hupper hp hq hr hGap Ω hΩ h₀ hc₀ hδ
  let a := -((3 / 4 : ℝ) ^ (2 * s))
  let τ : ℝ := 7 / 8
  let j := -(τ ^ (2 * s))
  let b := -(η ^ (2 * s)) - R ^ (2 * s)
  have hja : j < a := neg_lt_neg (Real.rpow_lt_rpow (by norm_num) (by norm_num [τ]) hs₂)
  have hab : a < b := by dsimp only [a, b]; linarith only [hGapT]
  have hb : b < 0 := (sub_lt_self _ (Real.rpow_pos_of_pos hR _)).trans
    (neg_lt_zero.mpr (Real.rpow_pos_of_pos hη _))
  let rTarget := min (R / 8) (1 / 16)
  have hrTarget : 0 < rTarget := lt_min (div_pos hR (by norm_num)) (by norm_num)
  have hr1 : rTarget ≤ R / 8 := min_le_left _ _
  have hr2 : rTarget ≤ 1 / 16 := min_le_right _ _
  obtain ⟨L, hL, hSlab⟩ := nonnegative_solution_quantitative_lower_on_interior_slab_exists
    hs hs₁ hds hlower hupper hp.le hq hr hGap Ω hja hab hb hw₀ hr₀ hrTarget
  let c := L * (c₀ / 2)
  have hc : 0 < c := mul_pos hL (half_pos hc₀)
  have hτ₁ : τ < 1 := by norm_num [τ]
  have hτ₀ : 0 < τ := by norm_num [τ]
  have hj : -1 < j := neg_lt_neg (Real.rpow_lt_one hτ₀.le hτ₁ hs₂)
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  obtain ⟨Cw, hCw, hWeighted⟩ := Interior.publicWeak_buffered_weightedTail_original_L2_bound
    hd hs hs₁ hds q r hq hr hGap' lower upper hlower hupper
  refine ⟨min (Cnear * c) c, lt_min (mul_pos hCnear hc) hc, ?_⟩
  intro J B D a' K hK hKH u f U hu hZero hData hf₀ hu₀ hU x₀ hx₀ hx₀δ hPoint
  have hT : tailTimeNorm p J s (1 / 2) 0 u < ∞ :=
    ((le_add_of_nonneg_left zero_le).trans
      ((le_add_of_nonneg_right zero_le).trans hData)).trans_lt ENNReal.one_lt_top
  have hF : mixedLpNorm q r J D f < ∞ :=
    ((le_add_of_nonneg_left zero_le).trans hData).trans_lt ENNReal.one_lt_top
  have hW : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict (Ioo j 0)) < ∞ := by
    have h := hWeighted τ (by norm_num [τ]) hτ₁ p hp.le Ω hΩ.1 K hK u f hu hZero hF hT
    obtain ⟨hEq, _⟩ := unit_weak_l2_norm_eq_and_finite Ω hΩ.1 K u f hu hZero
    rw [hEq] at h
    simpa only [j, backwardInterval, zero_sub] using
      (h.trans (mul_le_mul' le_rfl hData)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.one_lt_top)
  obtain ⟨hSeedFit, hSeedPos⟩ := hSeed K hK hKH u f U hu hZero hData hU
    x₀ hx₀ hx₀δ hPoint
  have hSlab' := hSlab (Ioo_subset_Ioo hj.le le_rfl) K hK u f U hu hF hf₀ hu₀
    (by simpa only [cylinder, univ_inter, Real.one_rpow, J, B] using hU)
    hW x₀ (c₀ / 2) (half_pos hc₀) hSeedFit hSeedPos
  have hBall (x : Space d) (hx : x ∈ closedBall (0 : Space d) (7 / 8))
      (hDepth : R / 4 ≤ boundaryDistance Ω x) : ball x rTarget ⊆ D := by
    have hxΩ : x ∈ Ω := by
      by_contra hNot
      have hPos : 0 < boundaryDistance Ω x := (div_pos hR (by norm_num)).trans_le hDepth
      exact hPos.ne' (boundaryDistance_zero_of_compl hNot)
    intro y hy
    refine ⟨(ball_boundaryDistance_subset hxΩ hΩ.1 hΩc)
      (ball_subset_ball (by linarith only [hr1, hDepth, hR]) hy), ?_⟩
    exact mem_ball.mpr ((dist_triangle y x 0).trans_lt (by
      linarith only [mem_ball.mp hy, mem_closedBall.mp hx, hr2]))
  let E := closedBall (0 : Space d) (7 / 8) ∩ {x | R ≤ boundaryDistance Ω x}
  have hEmeas : MeasurableSet E := measurableSet_closedBall.inter
    (isClosed_le continuous_const (continuous_infDist_pt Ωᶜ)).measurableSet
  have hS : Ico b 0 ×ˢ E ⊆ cylinder s univ 1 := by
    intro z hz
    have ht : -1 < z.1 := hj.trans ((hja.trans hab).trans_le hz.1.1)
    refine ⟨⟨by simpa only [Real.one_rpow] using ht, hz.1.2⟩, mem_univ _, ?_⟩
    exact closedBall_subset_ball (by norm_num) hz.2.1
  have hDonor : ∀ᵐ z ∂volume.restrict (Ico b 0 ×ˢ E), c ≤ u z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hS hU.2,
      ae_restrict_mem (measurableSet_Ico.prod hEmeas)] with z he hz
    have hDepth : R / 4 ≤ boundaryDistance Ω z.2 :=
      (by linarith only [hR] : R / 4 ≤ R).trans hz.2.2
    exact (hSlab' z.1 hz.1 z.2 (hBall z.2 hz.2.1 hDepth)).trans_eq he.symm
  intro z hz
  let e := boundaryDistance Ω z.2 ^ s
  have he : 0 ≤ e := Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _
  by_cases hDepth : boundaryDistance Ω z.2 ≤ R / 4
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) he).trans
      (hNear K hK hKH u f U hu hf₀ hu₀ hU c hc hDonor z hz hDepth)
  · have hDz : boundaryDistance Ω z.2 ≤ dist z.2 (0 : Space d) := infDist_le_dist_of_mem hOrigin
    have hPatch : z.2 ∈ ball (0 : Space d) η := hz.2.2
    have he1 : e ≤ 1 := Real.rpow_le_one (boundaryDistance_nonneg Ω z.2)
      (hDz.trans ((mem_ball.mp hPatch).le.trans (hη₅₈.trans (by norm_num)))) hs.le
    have hxE : z.2 ∈ closedBall (0 : Space d) (7 / 8) :=
      closedBall_subset_closedBall (hη₅₈.trans (by norm_num)) (ball_subset_closedBall hPatch)
    have ht : z.1 ∈ Ico b 0 := by
      have hzt : -(η ^ (2 * s)) < z.1 := hz.1.1
      exact ⟨(sub_le_self _ (Real.rpow_nonneg hR.le _)).trans hzt.le, hz.1.2⟩
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) he).trans
      (mul_le_of_le_one_right hc.le he1)).trans
      (hSlab' z.1 ht z.2 (hBall z.2 hxE (le_of_not_ge hDepth)))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
