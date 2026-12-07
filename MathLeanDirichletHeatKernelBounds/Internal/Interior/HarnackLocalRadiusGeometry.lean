/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteCylinderCover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative geometry for the local-radius step in the full-Harnack
argument, Kassmann2024-v2-main.tex:1177--1191. This is only the geometry leaf:
it does not assert a PDE bound or the completed radius recurrence.

The compact box is the closure of S_rho. Every covering cylinder has radius
R/4, matching PhysicalL1TailLocalBound, and every enlarged weak parent lies
strictly inside S_sigma. Both R and R^(2s) satisfy the gap bounds.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Set Metric

/-- The scale and exponent precede the two radii (and hence all PDE data).
The explicit polynomial radius has both a spatial and an actual time buffer.
There is no lower bound on s other than positivity. -/
theorem harnack_local_radius_scale_exists (s : ℝ) (hs : 0 < s) :
    ∃ c beta : ℝ, 0 < c ∧ 1 ≤ beta ∧ 1 ≤ beta * (2 * s) ∧
      ∀ rho sigma : ℝ, (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 →
        let R := c * (sigma - rho) ^ beta
        0 < R ∧ R ≤ (sigma - rho) / 128 ∧
          R ^ (2 * s) ≤ (sigma - rho) / 128 := by
  let e : ℝ := 2 * s
  let c : ℝ := min (1 / 128 : ℝ) ((1 / 128 : ℝ) ^ e⁻¹)
  let beta : ℝ := max 1 e⁻¹
  have he : 0 < e := by dsimp only [e]; positivity
  have hc : 0 < c := lt_min (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hcsmall : c ≤ (1 / 128 : ℝ) := min_le_left _ _
  have hcpow : c ^ e ≤ (1 / 128 : ℝ) := by
    have h := Real.rpow_le_rpow hc.le (min_le_right (1 / 128 : ℝ)
      ((1 / 128 : ℝ) ^ e⁻¹)) he.le
    simpa only [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 128) he.ne'] using h
  have hbeta : 1 ≤ beta := le_max_left _ _
  have hbetae : 1 ≤ beta * e := by
    have h := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) e⁻¹) he.le
    simpa only [inv_mul_cancel₀ he.ne'] using h
  refine ⟨c, beta, hc, hbeta, hbetae, ?_⟩
  intro rho sigma hrho hrs hsigma
  dsimp only
  have hg : 0 < sigma - rho := sub_pos.mpr hrs
  have hg1 : sigma - rho ≤ 1 := by linarith only [hrho, hsigma]
  have hgpow : (sigma - rho) ^ beta ≤ sigma - rho := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hg hg1 hbeta
  have hgpowtime : (sigma - rho) ^ (beta * e) ≤ sigma - rho := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hg hg1 hbetae
  refine ⟨mul_pos hc (Real.rpow_pos_of_pos hg _), ?_, ?_⟩
  · calc
      c * (sigma - rho) ^ beta ≤ (1 / 128 : ℝ) * (sigma - rho) :=
        mul_le_mul hcsmall hgpow (Real.rpow_nonneg hg.le _) (by norm_num)
      _ = (sigma - rho) / 128 := by ring
  · change (c * (sigma - rho) ^ beta) ^ e ≤ _
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hg.le _), ← Real.rpow_mul hg.le]
    calc
      c ^ e * (sigma - rho) ^ (beta * e) ≤
          (1 / 128 : ℝ) * (sigma - rho) :=
        mul_le_mul hcpow hgpowtime (Real.rpow_nonneg hg.le _) (by norm_num)
      _ = (sigma - rho) / 128 := by ring

/-- For any radius satisfying the two true gap bounds, finitely many open
quarter-radius cylinders cover the closed inner box. Their enlarged weak
parents stay in the open outer box; their centers stay in the closed inner
spatial ball, as required by BufferedTailSplit. No value or norm of u is used.
-/
theorem harnack_local_radius_finite_cover
    {d : ℕ} (s rho sigma R : ℝ) (hs : 0 < s)
    (hrs : rho < sigma) (hR : 0 < R)
    (hRspace : R ≤ (sigma - rho) / 128)
    (hRtime : R ^ (2 * s) ≤ (sigma - rho) / 128) :
    ∃ C : Finset (ℝ × Space d),
      (∀ c ∈ C, ‖c.2‖ ≤ rho / 4) ∧
      (∀ c ∈ C, backwardInterval s c.1 R ⊆
        Ioo (-(1 / 2 : ℝ) - sigma / 16) (-(1 / 2 : ℝ) + sigma / 16)) ∧
      (∀ c ∈ C, ball c.2 (16 * R / 7) ⊆ ball (0 : Space d) (sigma / 4)) ∧
      (Icc (-(1 / 2 : ℝ) - rho / 16) (-(1 / 2 : ℝ) + rho / 16) ×ˢ
        closedBall (0 : Space d) (rho / 4)) ⊆
        ⋃ c ∈ C, centeredCylinder s (Set.univ : Set (Space d)) c.1 c.2 (R / 4) := by
  classical
  let K : Set (SpaceTime d) :=
    Icc (-(1 / 2 : ℝ) - rho / 16) (-(1 / 2 : ℝ) + rho / 16) ×ˢ
      closedBall (0 : Space d) (rho / 4)
  let depth : ℝ := (R / 4) ^ (2 * s)
  have hdepth : 0 < depth := Real.rpow_pos_of_pos (by positivity) _
  have hdepthR : depth ≤ R ^ (2 * s) :=
    Real.rpow_le_rpow (by positivity) (by linarith only [hR]) (by positivity)
  let center : K → ℝ × Space d := fun z => (z.val.1 + depth / 2, z.val.2)
  let U : K → Set (SpaceTime d) := fun z =>
    centeredCylinder s (Set.univ : Set (Space d)) (center z).1 (center z).2 (R / 4)
  have hUopen : ∀ z : K, IsOpen (U z) := by
    intro z
    change IsOpen (backwardInterval s (center z).1 (R / 4) ×ˢ
      (Set.univ ∩ ball (center z).2 (R / 4)))
    exact isOpen_Ioo.prod (isOpen_univ.inter isOpen_ball)
  have hKcompact : IsCompact K :=
    isCompact_Icc.prod (isCompact_closedBall (0 : Space d) (rho / 4))
  have hcover : K ⊆ ⋃ z : K, U z := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨⟨z, hz⟩, ?_⟩
    change (z.1 + depth / 2 - depth < z.1 ∧ z.1 < z.1 + depth / 2) ∧
      z.2 ∈ Set.univ ∩ ball z.2 (R / 4)
    exact ⟨⟨by linarith only [hdepth], by linarith only [hdepth]⟩,
      ⟨Set.mem_univ _, Metric.mem_ball_self (by positivity)⟩⟩
  obtain ⟨F, hF⟩ := hKcompact.elim_finite_subcover U hUopen hcover
  let C : Finset (ℝ × Space d) := F.image center
  have hcenterNorm (z : K) : ‖(center z).2‖ ≤ rho / 4 := by
    simpa only [center, Metric.mem_closedBall, dist_zero_right] using z.property.2
  have hparentTime (z : K) : backwardInterval s (center z).1 R ⊆
      Ioo (-(1 / 2 : ℝ) - sigma / 16) (-(1 / 2 : ℝ) + sigma / 16) := by
    intro t ht
    have hzlo := z.property.1.1
    have hzhi := z.property.1.2
    change z.val.1 + depth / 2 - R ^ (2 * s) < t ∧
      t < z.val.1 + depth / 2 at ht
    constructor
    · linarith only [ht.1, hzlo, hdepth, hRtime, hrs]
    · linarith only [ht.2, hzhi, hdepthR, hRtime, hrs]
  have hparentSpace (z : K) :
      ball (center z).2 (16 * R / 7) ⊆ ball (0 : Space d) (sigma / 4) := by
    intro y hy
    have htri := dist_triangle y (center z).2 (0 : Space d)
    have hyc : dist y (center z).2 < 16 * R / 7 := Metric.mem_ball.mp hy
    have hcz : dist (center z).2 0 ≤ rho / 4 := by
      simpa only [dist_zero_right] using hcenterNorm z
    apply Metric.mem_ball.mpr
    linarith only [htri, hyc, hcz, hRspace, hrs]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    exact hcenterNorm z
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    exact hparentTime z
  · intro c hc
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    exact hparentSpace z
  · intro z hz
    rcases Set.mem_iUnion₂.mp (hF hz) with ⟨i, hi, hzi⟩
    exact Set.mem_iUnion₂.mpr ⟨center i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hzi⟩

/-- The data-only polynomial choice and the compact cover together, with no
externally supplied radius or containment premise. This is the geometry
producer to consume before choosing a kernel or a solution. -/
theorem harnack_local_radius_cover_exists {d : ℕ} (s : ℝ) (hs : 0 < s) :
    ∃ c beta : ℝ, 0 < c ∧ 1 ≤ beta ∧ 1 ≤ beta * (2 * s) ∧
      ∀ rho sigma : ℝ, (1 / 2 : ℝ) ≤ rho → rho < sigma → sigma ≤ 1 →
        let R := c * (sigma - rho) ^ beta
        0 < R ∧ R ≤ (sigma - rho) / 128 ∧
          R ^ (2 * s) ≤ (sigma - rho) / 128 ∧
          ∃ C : Finset (ℝ × Space d),
            (∀ a ∈ C, ‖a.2‖ ≤ rho / 4) ∧
            (∀ a ∈ C, backwardInterval s a.1 R ⊆
              Ioo (-(1 / 2 : ℝ) - sigma / 16) (-(1 / 2 : ℝ) + sigma / 16)) ∧
            (∀ a ∈ C, ball a.2 (16 * R / 7) ⊆ ball (0 : Space d) (sigma / 4)) ∧
            (Icc (-(1 / 2 : ℝ) - rho / 16) (-(1 / 2 : ℝ) + rho / 16) ×ˢ
              closedBall (0 : Space d) (rho / 4)) ⊆
              ⋃ a ∈ C, centeredCylinder s (Set.univ : Set (Space d)) a.1 a.2 (R / 4) := by
  obtain ⟨c, beta, hc, hbeta, hbetae, hscale⟩ := harnack_local_radius_scale_exists s hs
  refine ⟨c, beta, hc, hbeta, hbetae, ?_⟩
  intro rho sigma hrho hrs hsigma
  obtain ⟨hR, hRx, hRt⟩ := hscale rho sigma hrho hrs hsigma
  exact ⟨hR, hRx, hRt,
    harnack_local_radius_finite_cover s rho sigma _ hs hrs hR hRx hRt⟩

/-- All outer boxes used by the radius step lie in the fixed positive-mass
past box and in the fixed tail time interval. In particular the geometry
never requests nonnegativity at a time outside the original (-1,1). -/
theorem harnack_local_outer_box_buffers {d : ℕ} {sigma : ℝ} (hsigma : sigma ≤ 1) :
    (Ioo (-(1 / 2 : ℝ) - sigma / 16) (-(1 / 2 : ℝ) + sigma / 16) ×ˢ
      ball (0 : Space d) (sigma / 4)) ⊆
      (Ioo (-(19 / 20 : ℝ)) (-(1 / 20 : ℝ)) ×ˢ ball (0 : Space d) (9 / 20 : ℝ)) ∧
    Ioo (-(1 / 2 : ℝ) - sigma / 16) (-(1 / 2 : ℝ) + sigma / 16) ⊆
      Ioo (-(11 / 16 : ℝ)) (-(5 / 16 : ℝ)) := by
  constructor
  · intro z hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith only [hz.1.1, hsigma]
    · linarith only [hz.1.2, hsigma]
    · exact Metric.ball_subset_ball (by linarith only [hsigma]) hz.2
  · intro t ht
    exact ⟨by linarith only [ht.1, hsigma], by linarith only [ht.2, hsigma]⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
