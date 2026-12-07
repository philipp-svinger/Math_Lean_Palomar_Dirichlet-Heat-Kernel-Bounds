/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfDonorRegularity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools

/-! A normalized pointwise donor value gives a uniform structural seed
rectangle by the fixed-scale interior Hölder estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem hopf_seed_rectangle_from_center_height
    {d : ℕ} {s a c₀ H w₀ r₀ : ℝ} {x₀ : Space d} (hs : 0 < s) (hH : 0 < H)
    (hc₀ : 0 < c₀) (hw₀ : 0 < w₀) (hr₀ : 0 < r₀)
    (hw₀Cap : w₀ ≤ (c₀ / (4 * H)) ^ ((1 / 2 : ℝ)⁻¹))
    (hr₀Cap : r₀ ≤ (c₀ / (4 * H)) ^ (s⁻¹))
    {A : Set (SpaceTime d)} {U : SpaceTime d → ℝ}
    (hNorm : parabolicHolderNorm s s A U ≤ ENNReal.ofReal H)
    (hRect : Ioo (a - w₀) (a + w₀) ×ˢ ball x₀ r₀ ⊆ A)
    (hPoint : c₀ ≤ U (a, x₀)) :
    ∀ z ∈ Ioo (a - w₀) (a + w₀) ×ˢ ball x₀ r₀, c₀ / 2 ≤ U z := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  let ε := c₀ / (4 * H)
  have hε : 0 ≤ ε := div_nonneg hc₀.le (by positivity)
  have hCenterA : (a, x₀) ∈ A :=
    hRect ⟨⟨sub_lt_self a hw₀, lt_add_of_pos_right a hw₀⟩, mem_ball_self hr₀⟩
  have hNormFinite := (hNorm.trans_lt ENNReal.ofReal_lt_top).ne
  have hNormReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm
  rw [ENNReal.toReal_ofReal hH.le] at hNormReal
  have hDiff := parabolicHolder_difference_of_finite s s hs hs A U hNormFinite
    (hRect ⟨ht, hx⟩) hCenterA
  have hRatio : s / (2 * s) = (1 / 2 : ℝ) := by field_simp [hs.ne']
  rw [hRatio] at hDiff
  have hTimeAbs : |t - a| ≤ w₀ := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hTimeSmall : |t - a| ^ (1 / 2 : ℝ) ≤ ε :=
    (Real.rpow_le_rpow (abs_nonneg _) (hTimeAbs.trans hw₀Cap) (by norm_num)).trans_eq
      (Real.rpow_inv_rpow hε (by norm_num : (1 / 2 : ℝ) ≠ 0))
  have hSpaceNorm : ‖x - x₀‖ ≤ r₀ := by
    simpa only [← dist_eq_norm] using (mem_ball.mp hx).le
  have hSpaceSmall : ‖x - x₀‖ ^ s ≤ ε :=
    (Real.rpow_le_rpow (norm_nonneg _) (hSpaceNorm.trans hr₀Cap) hs.le).trans_eq
      (Real.rpow_inv_rpow hε hs.ne')
  have hMetric := add_le_add hTimeSmall hSpaceSmall
  have hHalf : H * (ε + ε) = c₀ / 2 := by dsimp [ε]; field_simp [hH.ne']; ring
  have hDiffHalf := hDiff.trans (mul_le_mul_of_nonneg_right hNormReal (by dsimp; positivity))
  have hSmall := (hDiffHalf.trans (mul_le_mul_of_nonneg_left hMetric hH.le)).trans_eq hHalf
  linarith only [hPoint, (abs_le.mp hSmall).1]

/-- A normalized earlier value at a fixed positive depth gives a uniform
space-time neighborhood on which the actual representative remains at least
half as large. The neighborhood is chosen before the kernel, solution,
forcing, representative, or donor center. -/
theorem quantitative_hopf_seed_rectangle_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (h₀ : (0 : Space d) ∈ frontier Ω)
    {c₀ δ : ℝ} (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ w₀ r₀ : ℝ, 0 < w₀ ∧ 0 < r₀ ∧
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
          IsContinuousRepresentativeOn (cylinder s univ 1) u U →
          ∀ x₀ : Space d, x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 2) →
            boundaryDistance Ω x₀ = δ → c₀ ≤ U (a, x₀) →
            ball x₀ r₀ ⊆ D ∧
              ∀ z ∈ Ioo (a - w₀) (a + w₀) ×ˢ ball x₀ r₀, c₀ / 2 ≤ U z := by
  have hs₂ : 0 < 2 * s := by positivity
  let a : ℝ := -((3 / 4 : ℝ) ^ (2 * s))
  let τ : ℝ := 7 / 8
  have hτ₁ : τ < 1 := by norm_num [τ]
  have hDepthTime : a + τ ^ (2 * s) > 0 := by
    have hpow : (3 / 4 : ℝ) ^ (2 * s) < (7 / 8 : ℝ) ^ (2 * s) :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hs₂
    dsimp [a, τ]
    linarith
  have hNegA : 0 < -a := by
    simpa only [a, neg_neg] using Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (2 * s)
  let margin : ℝ := min (a + τ ^ (2 * s)) (-a)
  have hmargin : 0 < margin := lt_min hDepthTime hNegA
  let Rcap : ℝ := (margin / 2) ^ ((2 * s)⁻¹)
  have hRcap : 0 < Rcap := by
    dsimp [Rcap]
    exact Real.rpow_pos_of_pos (by positivity) _
  let R : ℝ := min δ (min (1 / 4 : ℝ) Rcap)
  have hR : 0 < R := lt_min hδ (lt_min (by norm_num) hRcap)
  have hRδ : R ≤ δ := min_le_left _ _
  have hRquarter : R ≤ 1 / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hRcapBound : R ≤ Rcap :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hRpow : R ^ (2 * s) ≤ margin / 2 := by
    calc
      R ^ (2 * s) ≤ Rcap ^ (2 * s) :=
        Real.rpow_le_rpow (le_of_lt hR) hRcapBound (by positivity)
      _ = margin / 2 := by
        dsimp [Rcap]
        exact Real.rpow_inv_rpow (by positivity) (by positivity)
  have hRpowLeft : R ^ (2 * s) ≤ (a + τ ^ (2 * s)) / 2 := by
    have hm : margin ≤ a + τ ^ (2 * s) := min_le_left _ _
    linarith
  have hRpowRight : R ^ (2 * s) ≤ (-a) / 2 := by
    have hm : margin ≤ -a := min_le_right _ _
    linarith
  have hR₁ : R ≤ 1 := hRquarter.trans (by norm_num)
  let rHalf : ℝ := R * (1 / 2)
  have hrHalf : 0 < rHalf := by
    dsimp [rHalf]
    positivity
  have hrHalfR : rHalf ≤ R := by
    dsimp [rHalf]
    linarith
  have hrHalfPow : rHalf ^ (2 * s) ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow (le_of_lt hrHalf) hrHalfR (by positivity)
  let η : ℝ := rHalf ^ (2 * s) / 4
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hηle : η ≤ R ^ (2 * s) / 4 := by
    dsimp [η]
    linarith [hrHalfPow]
  let tSeed : ℝ := a + η
  have htSeed : tSeed < 0 := by
    have hηbound : η ≤ (-a) / 8 := by linarith
    dsimp [tSeed]
    linarith
  have hParentLower : 0 - τ ^ (2 * s) ≤ tSeed - R ^ (2 * s) := by
    dsimp [tSeed]
    linarith [hRpowLeft, hη, hDepthTime]
  have hParent : backwardInterval s tSeed R ⊆ backwardInterval s 0 τ :=
    backwardInterval_subset hParentLower htSeed.le
  have hτpow : τ ^ (2 * s) ≤ 1 := Real.rpow_le_one (by norm_num [τ]) hτ₁.le hs₂.le
  have hParentToUnit : backwardInterval s 0 τ ⊆ Ioo (-(1 : ℝ) ^ (2 * s)) 0 := by
    change Ioo (0 - τ ^ (2 * s)) 0 ⊆ Ioo (-(1 : ℝ) ^ (2 * s)) 0
    apply Ioo_subset_Ioo
    · rw [Real.one_rpow, zero_sub]
      exact neg_le_neg hτpow
    · exact le_rfl
  have hHalfToFull : backwardInterval s tSeed rHalf ⊆ backwardInterval s tSeed R :=
    backwardInterval_subset (sub_le_sub_left hrHalfPow _) le_rfl
  obtain ⟨H, hH, hRegularity⟩ :=
    quantitative_hopf_donor_regularity_exists
      hs hs₁ hds hα hαs hσ hσs hlower hupper hp hq hr hGap R τ hR hR₁
      (by norm_num [τ]) hτ₁
  let ε : ℝ := c₀ / (4 * H)
  have hε : 0 < ε := by
    dsimp [ε]
    exact div_pos hc₀ (by positivity)
  let wCap : ℝ := ε ^ ((1 / 2 : ℝ)⁻¹)
  let rCapSeed : ℝ := ε ^ (s⁻¹)
  have hwCap : 0 < wCap := by
    dsimp [wCap]
    exact Real.rpow_pos_of_pos hε _
  have hrCapSeed : 0 < rCapSeed := by
    dsimp [rCapSeed]
    exact Real.rpow_pos_of_pos hε _
  let w₀ : ℝ := min (η / 2) wCap
  let r₀ : ℝ := min (R / 4) rCapSeed
  have hw₀ : 0 < w₀ := lt_min (by positivity) hwCap
  have hr₀ : 0 < r₀ := lt_min (by positivity) hrCapSeed
  have hw₀η : w₀ ≤ η / 2 := min_le_left _ _
  have hw₀Cap : w₀ ≤ wCap := min_le_right _ _
  have hr₀R : r₀ ≤ R / 4 := min_le_left _ _
  have hr₀Cap : r₀ ≤ rCapSeed := min_le_right _ _
  have hRhoTime : Ioo (a - w₀) (a + w₀) ⊆ backwardInterval s tSeed rHalf := by
    change Ioo (a - w₀) (a + w₀) ⊆ Ioo (tSeed - rHalf ^ (2 * s)) tSeed
    apply Ioo_subset_Ioo
    · dsimp [tSeed, η] at hw₀η ⊢
      nlinarith
    · dsimp [tSeed, η] at hw₀η ⊢
      linarith
  have hSeedTimeUnit : Ioo (a - w₀) (a + w₀) ⊆ Ioo (-(1 : ℝ) ^ (2 * s)) 0 :=
    hRhoTime.trans (hHalfToFull.trans (hParent.trans hParentToUnit))
  refine ⟨w₀, r₀, hw₀, hr₀, ?_⟩
  intro J B D a' K hK hKH u f U hu hZero hData hRep x₀ hx₀ hx₀δ hPoint
  have hBallHalf : ball x₀ r₀ ⊆ univ ∩ ball x₀ rHalf := by
    refine fun x hx => ⟨mem_univ _, ?_⟩
    exact (ball_subset_ball (by dsimp [rHalf]; linarith [hr₀R])) hx
  have hSeedRectangleCentered :
      Ioo (a - w₀) (a + w₀) ×ˢ ball x₀ r₀ ⊆
        centeredCylinder s univ tSeed x₀ rHalf := by
    change Ioo (a - w₀) (a + w₀) ×ˢ ball x₀ r₀ ⊆
      backwardInterval s tSeed rHalf ×ˢ (univ ∩ ball x₀ rHalf)
    exact Set.prod_mono hRhoTime hBallHalf
  have hSeedRectangleClosure :
      Ioo (a - w₀) (a + w₀) ×ˢ ball x₀ r₀ ⊆
        closure (centeredCylinder s univ tSeed x₀ rHalf) :=
    hSeedRectangleCentered.trans subset_closure
  change c₀ ≤ U (a, x₀) at hPoint
  have hOrigin : (0 : Space d) ∈ Ωᶜ := (hΩ.1.frontier_eq ▸ h₀).2
  have hΩc : Ωᶜ.Nonempty := ⟨0, hOrigin⟩
  have hBallΩ : ball x₀ R ⊆ Ω := by
    have hRadius : R ≤ boundaryDistance Ω x₀ := by rw [hx₀δ]; exact hRδ
    exact (ball_subset_ball hRadius).trans (ball_boundaryDistance_subset hx₀.1 hΩ.1 hΩc)
  have hBallUnit : ball x₀ R ⊆ ball (0 : Space d) 1 := by
    intro y hy
    apply mem_ball.mpr
    have htri := dist_triangle y x₀ (0 : Space d)
    have hyx : dist y x₀ < R := mem_ball.mp hy
    have hx₀dist : dist x₀ (0 : Space d) < 1 / 2 := mem_ball.mp hx₀.2
    linarith [htri, hRquarter]
  have hBallParent : ball x₀ R ⊆ Ω ∩ ball (0 : Space d) 1 := by
    intro y hy
    exact ⟨hBallΩ hy, hBallUnit hy⟩
  have hx₀Unit : x₀ ∈ ball (0 : Space d) 1 :=
    ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hx₀.2
  have hParentCyl : centeredCylinder s univ tSeed x₀ R ⊆ cylinder s univ 1 :=
    Set.prod_mono (hParent.trans hParentToUnit) (inter_subset_inter_right _ hBallUnit)
  have hLocalHolder : IsHolderKernelOn s σ upper (centeredCylinder s univ tSeed x₀ R) K :=
    fun t x y hx hy => hKH t x y (hParentCyl hx) (hParentCyl hy)
  have hNorm := hRegularity Ω hΩ tSeed x₀ hx₀Unit hBallParent hParent
    K hK hLocalHolder u f U hu hZero hData hRep
  have hInnerBall : ball x₀ r₀ ⊆ ball x₀ R := ball_subset_ball (by linarith only [hR, hr₀R])
  refine ⟨hInnerBall.trans hBallParent, ?_⟩
  apply hopf_seed_rectangle_from_center_height hs hH hc₀ hw₀ hr₀ hw₀Cap hr₀Cap hNorm ?_ hPoint
  exact subset_inter hSeedRectangleClosure
    (Set.prod_mono hSeedTimeUnit
      (fun x hx => ⟨mem_univ x, hBallUnit (hInnerBall hx)⟩))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
