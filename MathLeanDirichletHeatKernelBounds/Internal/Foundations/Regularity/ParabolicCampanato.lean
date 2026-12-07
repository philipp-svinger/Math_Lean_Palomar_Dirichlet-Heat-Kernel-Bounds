/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CampanatoMeans
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderDifferentiation

/-! Comparison of Campanato means at distinct centers. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Topology

variable {d : ℕ}

/-- Two cylinder means are compared through a common enlarged domain cylinder.
The lower density is required at both small cylinders, and the oscillation is
the genuine unnormalized integral on the common cylinder. -/
theorem campanato_two_center_mean_bound
    (hd : 0 < d) (s : ℝ) (D : Set (Space d))
    (t₁ t₂ T : ℝ) (x₁ x₂ X : Space d) (u : SpaceTime d → ℝ)
    (r R c M β : ℝ) (hr : 0 < r) (hR : 0 < R) (hc : 0 < c)
    (h₁ : centeredCylinder s D t₁ x₁ r ⊆ centeredCylinder s D T X R)
    (h₂ : centeredCylinder s D t₂ x₂ r ⊆ centeredCylinder s D T X R)
    (hu : IntegrableOn u (centeredCylinder s D T X R) volume)
    (hlower₁ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r))
    (hlower₂ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ r))
    (hosc : (∫ z in centeredCylinder s D T X R,
      |u z - cylinderAverage s D T X R u| ∂volume) ≤
        M * R ^ (d + 2 * s + β)) :
    c * r ^ (d + 2 * s) *
      |cylinderAverage s D t₁ x₁ r u - cylinderAverage s D t₂ x₂ r u| ≤
        2 * (M * R ^ (d + 2 * s + β)) := by
  let m := cylinderAverage s D T X R u
  have hp : 0 < c * r ^ (d + 2 * s) :=
    mul_pos hc (Real.rpow_pos_of_pos hr _)
  have hv₁ : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₁ x₁ r) ≠ 0 := by
    intro hz
    have : (volume : Measure (SpaceTime d)).real
        (centeredCylinder s D t₁ x₁ r) = 0 := by simp [measureReal_def, hz]
    linarith
  have hv₂ : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t₂ x₂ r) ≠ 0 := by
    intro hz
    have : (volume : Measure (SpaceTime d)).real
        (centeredCylinder s D t₂ x₂ r) = 0 := by simp [measureReal_def, hz]
    linarith
  have hfin₁ := centeredCylinder_volume_ne_top hd s t₁ r x₁ hr D
  have hfin₂ := centeredCylinder_volume_ne_top hd s t₂ r x₂ hr D
  have hfinR := centeredCylinder_volume_ne_top hd s T R X hR D
  have hcommon := cylinderMeanOscillation_mul_volume s D T X R hfinR u
  have hcommon' : (volume : Measure (SpaceTime d)).real
      (centeredCylinder s D T X R) *
      (⨍ z in centeredCylinder s D T X R,
        |u z - (⨍ y in centeredCylinder s D T X R, u y)| ∂volume) ≤
        M * R ^ (d + 2 * s + β) := by
    simpa [cylinderMeanOscillation, cylinderAverage] using hcommon.le.trans hosc
  have hsmall₁ := nested_average_difference_le_oscillation volume
    (centeredCylinder s D t₁ x₁ r) (centeredCylinder s D T X R)
    h₁ hv₁ hfin₁ hfinR u hu
  have hsmall₂ := nested_average_difference_le_oscillation volume
    (centeredCylinder s D t₂ x₂ r) (centeredCylinder s D T X R)
    h₂ hv₂ hfin₂ hfinR u hu
  have hb₁ : c * r ^ (d + 2 * s) *
      |cylinderAverage s D t₁ x₁ r u - m| ≤
        M * R ^ (d + 2 * s + β) :=
    (mul_le_mul_of_nonneg_right hlower₁ (abs_nonneg _)).trans
      (hsmall₁.trans hcommon')
  have hb₂ : c * r ^ (d + 2 * s) *
      |m - cylinderAverage s D t₂ x₂ r u| ≤
        M * R ^ (d + 2 * s + β) := by
    have h := (mul_le_mul_of_nonneg_right hlower₂ (abs_nonneg _)).trans
      (hsmall₂.trans hcommon')
    simpa [m, cylinderAverage, abs_sub_comm] using h
  have htri : |cylinderAverage s D t₁ x₁ r u -
      cylinderAverage s D t₂ x₂ r u| ≤
      |cylinderAverage s D t₁ x₁ r u - m| +
      |m - cylinderAverage s D t₂ x₂ r u| := by
    simpa only [sub_add_sub_cancel] using
      abs_add_le (cylinderAverage s D t₁ x₁ r u - m) (m - cylinderAverage s D t₂ x₂ r u)
  have hsum := add_le_add hb₁ hb₂
  have := (mul_le_mul_of_nonneg_left htri hp.le).trans (by
    convert hsum using 1; ring)
  linarith

/-- Pass the two-center estimate to pointwise limits of cylinder means using their all-radius
Campanato bounds. -/
theorem campanato_two_center_limit_bound
    (hd : 0 < d) (s : ℝ) (D : Set (Space d))
    (t₁ t₂ T : ℝ) (x₁ x₂ X : Space d) (u : SpaceTime d → ℝ)
    (r R c M β C f₁ f₂ : ℝ) (hr : 0 < r) (hR : 0 < R) (hc : 0 < c)
    (h₁ : centeredCylinder s D t₁ x₁ r ⊆ centeredCylinder s D T X R)
    (h₂ : centeredCylinder s D t₂ x₂ r ⊆ centeredCylinder s D T X R)
    (hu : IntegrableOn u (centeredCylinder s D T X R) volume)
    (hlower₁ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r))
    (hlower₂ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ r))
    (hosc : (∫ z in centeredCylinder s D T X R,
      |u z - cylinderAverage s D T X R u| ∂volume) ≤
        M * R ^ (d + 2 * s + β))
    (happrox₁ : |f₁ - cylinderAverage s D t₁ x₁ r u| ≤ C * r ^ β)
    (happrox₂ : |f₂ - cylinderAverage s D t₂ x₂ r u| ≤ C * r ^ β) :
    c * r ^ (d + 2 * s) * |f₁ - f₂| ≤
      2 * (c * r ^ (d + 2 * s) * (C * r ^ β)) +
        2 * (M * R ^ (d + 2 * s + β)) := by
  have hp : 0 ≤ c * r ^ (d + 2 * s) :=
    (mul_pos hc (Real.rpow_pos_of_pos hr _)).le
  have hmeans := campanato_two_center_mean_bound hd s D t₁ t₂ T x₁ x₂ X u
    r R c M β hr hR hc h₁ h₂ hu hlower₁ hlower₂ hosc
  have htri : |f₁ - f₂| ≤
      |f₁ - cylinderAverage s D t₁ x₁ r u| +
      |cylinderAverage s D t₁ x₁ r u - cylinderAverage s D t₂ x₂ r u| +
      |cylinderAverage s D t₂ x₂ r u - f₂| := by
    have h := abs_add_le
      ((f₁ - cylinderAverage s D t₁ x₁ r u) +
        (cylinderAverage s D t₁ x₁ r u - cylinderAverage s D t₂ x₂ r u))
      (cylinderAverage s D t₂ x₂ r u - f₂)
    have h' := abs_add_le (f₁ - cylinderAverage s D t₁ x₁ r u)
      (cylinderAverage s D t₁ x₁ r u - cylinderAverage s D t₂ x₂ r u)
    convert h.trans (add_le_add h' (le_refl |cylinderAverage s D t₂ x₂ r u - f₂|))
      using 1; ring_nf
  have happrox₂' : |cylinderAverage s D t₂ x₂ r u - f₂| ≤ C * r ^ β := by
    simpa only [abs_sub_comm] using happrox₂
  have hmul := mul_le_mul_of_nonneg_left htri hp
  have hmul₁ := mul_le_mul_of_nonneg_left happrox₁ hp
  have hmul₂ := mul_le_mul_of_nonneg_left happrox₂' hp
  nlinarith

/-- With an enlargement factor fixed by the geometry, the two-center
comparison has the expected `r ^ β` scale. -/
theorem campanato_two_center_holder_bound
    (hd : 0 < d) (s : ℝ) (D : Set (Space d))
    (t₁ t₂ T : ℝ) (x₁ x₂ X : Space d) (u : SpaceTime d → ℝ)
    (r κ c M β C f₁ f₂ : ℝ) (hr : 0 < r) (hκ : 0 < κ) (hc : 0 < c)
    (h₁ : centeredCylinder s D t₁ x₁ r ⊆ centeredCylinder s D T X (κ * r))
    (h₂ : centeredCylinder s D t₂ x₂ r ⊆ centeredCylinder s D T X (κ * r))
    (hu : IntegrableOn u (centeredCylinder s D T X (κ * r)) volume)
    (hlower₁ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₁ x₁ r))
    (hlower₂ : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t₂ x₂ r))
    (hosc : (∫ z in centeredCylinder s D T X (κ * r),
      |u z - cylinderAverage s D T X (κ * r) u| ∂volume) ≤
        M * (κ * r) ^ (d + 2 * s + β))
    (happrox₁ : |f₁ - cylinderAverage s D t₁ x₁ r u| ≤ C * r ^ β)
    (happrox₂ : |f₂ - cylinderAverage s D t₂ x₂ r u| ≤ C * r ^ β) :
    |f₁ - f₂| ≤ (2 * C + 2 * M * κ ^ (d + 2 * s + β) / c) * r ^ β := by
  have hp : 0 < c * r ^ (d + 2 * s) :=
    mul_pos hc (Real.rpow_pos_of_pos hr _)
  have h := campanato_two_center_limit_bound hd s D t₁ t₂ T x₁ x₂ X u
    r (κ * r) c M β C f₁ f₂ hr (mul_pos hκ hr) hc h₁ h₂ hu
    hlower₁ hlower₂ hosc happrox₁ happrox₂
  have hpow : (κ * r) ^ (d + 2 * s + β) =
      κ ^ (d + 2 * s + β) * (r ^ (d + 2 * s) * r ^ β) := by
    rw [Real.mul_rpow hκ.le hr.le, Real.rpow_add hr]
  rw [hpow] at h
  have heq : c * r ^ (d + 2 * s) *
      ((2 * C + 2 * M * κ ^ (d + 2 * s + β) / c) * r ^ β) =
      2 * (c * r ^ (d + 2 * s) * (C * r ^ β)) +
        2 * (M * (κ ^ (d + 2 * s + β) *
          (r ^ (d + 2 * s) * r ^ β))) := by
    field_simp
  rw [← heq] at h
  exact (mul_le_mul_iff_right₀ hp).1 h

/-- The base-radius average is controlled by the actual L¹ size; this is
the term needed for a full Hölder norm, including the supremum part. -/
theorem campanato_base_mean_bound
    (hd : 0 < d) (s : ℝ) (D : Set (Space d))
    (t : ℝ) (x : Space d) (u : SpaceTime d → ℝ)
    (R c N : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hu : IntegrableOn u (centeredCylinder s D t x R) volume)
    (hlower : c * R ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x R))
    (hsize : (∫ z in centeredCylinder s D t x R, |u z| ∂volume) ≤ N) :
    c * R ^ (d + 2 * s) * |cylinderAverage s D t x R u| ≤ N := by
  let Q := centeredCylinder s D t x R
  let μ : Measure (SpaceTime d) := volume.restrict Q
  have hp : 0 < c * R ^ (d + 2 * s) :=
    mul_pos hc (Real.rpow_pos_of_pos hR _)
  have hv : (volume : Measure (SpaceTime d)) Q ≠ 0 := by
    intro hz
    have : (volume : Measure (SpaceTime d)).real Q = 0 := by
      simp [measureReal_def, hz]
    linarith
  have hfin := centeredCylinder_volume_ne_top hd s t R x hR D
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have : NeZero μ := ⟨by
    intro hz
    have : μ Set.univ = 0 := by rw [hz]; simp
    exact hv (by simpa [μ] using this)⟩
  have havg := abs_average_sub_le_average_abs μ u hu 0
  have hmul : (volume : Measure (SpaceTime d)).real Q *
      |cylinderAverage s D t x R u| ≤
      ∫ z in Q, |u z| ∂volume := by
    have hm := measure_smul_average μ (fun z => |u z|)
    have hnonneg : 0 ≤ (volume : Measure (SpaceTime d)).real Q := measureReal_nonneg
    have ht := mul_le_mul_of_nonneg_left havg hnonneg
    have ht' : (volume : Measure (SpaceTime d)).real Q *
        |cylinderAverage s D t x R u| ≤
        (volume : Measure (SpaceTime d)).real Q *
          (⨍ z in Q, |u z| ∂volume) := by
      simpa [μ, Q, cylinderAverage] using ht
    have hm' : (volume : Measure (SpaceTime d)).real Q *
        (⨍ z in Q, |u z| ∂volume) = ∫ z in Q, |u z| ∂volume := by
      simpa [μ, Q, smul_eq_mul] using hm
    exact ht'.trans_eq hm'
  exact (mul_le_mul_of_nonneg_right hlower (abs_nonneg _)).trans
    (hmul.trans hsize)

/-- A uniform all-radius approximation rate and one L¹ bound yield a
uniform supremum bound on the candidate representative. -/
theorem campanato_uniform_sup_bound
    (hd : 0 < d) (s : ℝ) (D : Set (Space d))
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ) (f : A → ℝ)
    (R c N E : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume)
    (hlower : ∀ z : A, c * R ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real
        (centeredCylinder s D z.val.1 z.val.2 R))
    (hsize : ∀ z : A,
      (∫ w in centeredCylinder s D z.val.1 z.val.2 R, |u w| ∂volume) ≤ N)
    (hrate : ∀ z : A,
      |f z - cylinderAverage s D z.val.1 z.val.2 R u| ≤ E) :
    ∀ z : A, c * R ^ (d + 2 * s) * |f z| ≤
      c * R ^ (d + 2 * s) * E + N := by
  intro z
  have hp : 0 ≤ c * R ^ (d + 2 * s) :=
    (mul_pos hc (Real.rpow_pos_of_pos hR _)).le
  have hbase := campanato_base_mean_bound hd s D z.val.1 z.val.2 u
    R c N hR hc (hu z) (hlower z) (hsize z)
  have htri : |f z| ≤
      |f z - cylinderAverage s D z.val.1 z.val.2 R u| +
      |cylinderAverage s D z.val.1 z.val.2 R u| := by
    simpa only [sub_add_cancel] using
      abs_add_le (f z - cylinderAverage s D z.val.1 z.val.2 R u)
        (cylinderAverage s D z.val.1 z.val.2 R u)
  have hmul := mul_le_mul_of_nonneg_left htri hp
  have herr := mul_le_mul_of_nonneg_left (hrate z) hp
  nlinarith

/-- Pointwise supremum and Hölder quotient estimates control the public
full parabolic norm, including the zero-denominator summand. -/
theorem parabolicHolderNorm_le_of_pointwise_bounds
    (s β : ℝ) (A : Set (SpaceTime d)) (v : SpaceTime d → ℝ)
    (S H : ℝ) (hS : ∀ z ∈ A, |v z| ≤ S)
    (hH : ∀ z ∈ A, ∀ w ∈ A,
      |v z - v w| ≤ H *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) :
    parabolicHolderNorm s β A v ≤ ENNReal.ofReal S + ENNReal.ofReal H := by
  unfold parabolicHolderNorm
  apply add_le_add
  · apply iSup_le
    intro z
    exact ENNReal.ofReal_le_ofReal (hS z z.property)
  · apply iSup_le
    intro z
    apply iSup_le
    intro w
    let δ := |z.val.1 - w.val.1| ^ (β / (2 * s)) +
      ‖z.val.2 - w.val.2‖ ^ β
    have h := hH z.val z.property w.val w.property
    by_cases hδ : δ = 0
    · have hzero : |v z.val - v w.val| = 0 := by
        have : |v z.val - v w.val| ≤ 0 := by simpa [δ, hδ] using h
        exact le_antisymm this (abs_nonneg _)
      simp [δ, hδ, hzero]
    · have hδpos : 0 < δ := by
        have hδnonneg : 0 ≤ δ := by
          dsimp [δ]
          exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _)
        exact lt_of_le_of_ne hδnonneg (Ne.symm hδ)
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ hδpos).2 h

/-- A quantitative parabolic Hölder difference estimate implies ordinary
continuity on the region, without assuming a representative in advance. -/
theorem continuousOn_of_parabolicHolder_bound
    (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (A : Set (SpaceTime d)) (v : SpaceTime d → ℝ)
    (H : ℝ) (hH : 0 ≤ H)
    (hbound : ∀ z ∈ A, ∀ w ∈ A,
      |v z - v w| ≤ H *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) :
    ContinuousOn v A := by
  apply Metric.continuousOn_iff.mpr
  intro z hz ε hε
  let gap (w : SpaceTime d) :=
    |w.1 - z.1| ^ (β / (2 * s)) + ‖w.2 - z.2‖ ^ β
  have htime : 0 < β / (2 * s) := div_pos hβ (by positivity)
  have hgap : ContinuousAt gap z := by
    have ht : Continuous (fun w : SpaceTime d =>
        |w.1 - z.1| ^ (β / (2 * s))) :=
      ((continuous_fst.sub continuous_const).abs).rpow_const
        (fun _ => Or.inr htime.le)
    have hx : Continuous (fun w : SpaceTime d => ‖w.2 - z.2‖ ^ β) :=
      ((continuous_snd.sub continuous_const).norm).rpow_const
        (fun _ => Or.inr hβ.le)
    exact (ht.add hx).continuousAt
  have hgapzero : gap z = 0 := by
    simp [gap, Real.zero_rpow htime.ne', Real.zero_rpow hβ.ne']
  have hη : 0 < ε / (H + 1) := div_pos hε (by linarith)
  obtain ⟨η, hηpos, hηbound⟩ := (Metric.continuousAt_iff.mp hgap)
    (ε / (H + 1)) hη
  refine ⟨η, hηpos, ?_⟩
  intro w hw hdist
  have hgaplt : gap w < ε / (H + 1) := by
    have := hηbound hdist
    rw [hgapzero, Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hdiff := hbound w hw z hz
  rw [Real.dist_eq]
  change |v w - v z| < ε
  have hmul : H * gap w < ε := by
    have hgnonneg : 0 ≤ gap w := by
      dsimp [gap]
      exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hH1 : 0 < H + 1 := by linarith
    have h := mul_lt_mul_of_pos_left hgaplt hH1
    have heq : (H + 1) * (ε / (H + 1)) = ε := by field_simp
    rw [heq] at h
    nlinarith
  exact lt_of_le_of_lt hdiff (by simpa [gap] using hmul)

/-- A pair of distinct space-time points has a comparison radius controlled
by the parabolic Hölder separation, with no metric claim for `s < 1/2`. -/
theorem campanato_pair_scale (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (z w : SpaceTime d) (hzw : z ≠ w) :
    ∃ r : ℝ, 0 < r ∧ |z.1 - w.1| ≤ r ^ (2 * s) ∧
      ‖z.2 - w.2‖ ≤ r ∧
      r ^ β ≤ |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β := by
  let rt := |z.1 - w.1| ^ (2 * s)⁻¹
  let rx := ‖z.2 - w.2‖
  let r := max rt rx
  have hp : 0 < 2 * s := by positivity
  have hrt0 : 0 ≤ rt := Real.rpow_nonneg (abs_nonneg _) _
  have hrx0 : 0 ≤ rx := norm_nonneg _
  have hrpos : 0 < r := by
    by_contra hn
    have hrt : rt = 0 := le_antisymm ((le_max_left rt rx).trans (le_of_not_gt hn)) hrt0
    have hrx : rx = 0 := le_antisymm ((le_max_right rt rx).trans (le_of_not_gt hn)) hrx0
    have ht : z.1 = w.1 := by
      have htime : |z.1 - w.1| = 0 := by
        calc
          _ = rt ^ (2 * s) := (Real.rpow_inv_rpow (abs_nonneg _) hp.ne').symm
          _ = 0 := by simp [hrt, Real.zero_rpow hp.ne']
      exact sub_eq_zero.mp (abs_eq_zero.mp htime)
    have hx : z.2 = w.2 := sub_eq_zero.mp (norm_eq_zero.mp hrx)
    exact hzw (Prod.ext ht hx)
  refine ⟨r, hrpos, ?_, le_max_right _ _, ?_⟩
  · have h := Real.rpow_le_rpow hrt0 (le_max_left rt rx) hp.le
    change rt ^ (2 * s) ≤ r ^ (2 * s) at h
    rw [show rt ^ (2 * s) = |z.1 - w.1| by
      exact Real.rpow_inv_rpow (abs_nonneg _) hp.ne'] at h
    exact h
  · have hrtβ : rt ^ β = |z.1 - w.1| ^ (β / (2 * s)) := by
      dsimp [rt]
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    rw [show r ^ β = max (rt ^ β) (rx ^ β) by
      exact Real.rpow_max hrt0 hrx0 hβ.le]
    rw [hrtβ]
    exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg hrx0 _))
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))

/-- Extend a locally constructed candidate off its region of centers. -/
noncomputable def campanatoCandidateExtension (A : Set (SpaceTime d))
    (f : A → ℝ) : SpaceTime d → ℝ := by
  classical
  exact fun z => if h : z ∈ A then f ⟨z, h⟩ else 0

theorem campanatoCandidateExtension_apply (A : Set (SpaceTime d))
    (f : A → ℝ) (z : SpaceTime d) (hz : z ∈ A) :
    campanatoCandidateExtension A f z = f ⟨z, hz⟩ := by
  simp [campanatoCandidateExtension, hz]

/-- Anisotropic L¹ differentiation identifies the Campanato representative with the original
function almost everywhere on the buffered region. -/
theorem campanato_candidate_ae_eq_buffered
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (hD : MeasurableSet D)
    (Tlo Thi a b ρ R r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀)
    (htpast : Tlo + r₀ ^ (2 * s) < a) (htfuture : b < Thi)
    (hspace : ρ + r₀ < R)
    (K A : Set (SpaceTime d)) (hK : MeasurableSet K)
    (hKfin : (volume : Measure (SpaceTime d)) K ≠ ∞)
    (hKtime₁ : ∀ z ∈ K, a ≤ z.1)
    (hKtime₂ : ∀ z ∈ K, z.1 ≤ b)
    (hKspace : ∀ z ∈ K, dist z.2 X ≤ ρ)
    (hKdomain : ∀ z ∈ K, z.2 ∈ D)
    (hKA : K ⊆ A)
    (θ : ℝ≥0∞) (hθpos : θ ≠ 0) (hθfin : θ ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ K,
      θ * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (hu : IntegrableOn u (Ioo Tlo Thi ×ˢ (D ∩ ball X R)) volume)
    (f : A → ℝ) (E β R₀ : ℝ) (hβ : 0 < β) (hR₀ : 0 < R₀)
    (hrate : ∀ z : A, ∀ r, 0 < r → r ≤ R₀ →
      |f z - cylinderAverage s D z.val.1 z.val.2 r u| ≤ E * r ^ β) :
    u =ᵐ[volume.restrict K] campanatoCandidateExtension A f := by
  let v : SpaceTime d → ℝ := campanatoCandidateExtension A f
  have hpow : Tendsto (fun r : ℝ => r ^ β) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    exact hid.rpow_const_nhds_zero hβ
  have hE : Tendsto (fun r : ℝ => E * r ^ β) (𝓝[>] 0) (𝓝 0) := by
    simpa using hpow.const_mul E
  have huniform : ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ z ∈ K, |cylinderAverage s D z.1 z.2 r u - v z| ≤ ε := by
    intro ε hε
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have hrsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r < R₀ :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (eventually_lt_nhds hR₀)
    have hEsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, E * r ^ β < ε :=
      hE.eventually (eventually_lt_nhds hε)
    filter_upwards [hrpos, hrsmall, hEsmall] with r hr hrR hEr z hz
    have hzA := hKA hz
    have h := hrate ⟨z, hzA⟩ r hr hrR.le
    have hv : v z = f ⟨z, hzA⟩ := by simp [v, campanatoCandidateExtension, hzA]
    rw [hv]
    exact le_of_lt (lt_of_le_of_lt (by simpa only [abs_sub_comm] using h) hEr)
  exact cylinderAverage_uniformLimit_ae_eq_buffered hd s hs D hD
    Tlo Thi a b ρ R r₀ X hr₀ htpast htfuture hspace K hK hKfin
    hKtime₁ hKtime₂ hKspace hKdomain θ hθpos hθfin hden
    u hmu hu v huniform

private theorem campanato_extension_nearby_bound
    (hd : 0 < d) (s β : ℝ) (hs : 0 < s) (hβ : 0 < β)
    (D : Set (Space d)) (A₀ A : Set (SpaceTime d)) (hA₀A : A₀ ⊆ A)
    (u : SpaceTime d → ℝ) (f : A → ℝ)
    (R c C₀ C₁ M G η : ℝ) (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hM : 0 ≤ M)
    (hC₁rate : 2 * C₀ + 2 * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c ≤ C₁)
    (hpair : ∀ z w : A₀,
      z ≠ w →
      (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
        ‖z.val.2 - w.val.2‖ ^ β) < η →
      ∃ r : ℝ, 0 < r ∧ cylinderEnlargementFactor s * r ≤ R ∧
        |z.val.1 - w.val.1| ≤ r ^ (2 * s) ∧
        ‖z.val.2 - w.val.2‖ ≤ r ∧
        (max z.val.1 w.val.1, z.val.2) ∈ A ∧
        r ^ β ≤ G *
          (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
            ‖z.val.2 - w.val.2‖ ^ β))
    (hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume)
    (hlower : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      c * r ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 r))
    (hosc : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 r,
        |u w - cylinderAverage s D z.val.1 z.val.2 r u| ∂volume) ≤
          M * r ^ (d + 2 * s + β))
    (hrate' : ∀ (z : A) (r : ℝ), 0 < r → r ≤ R →
      |f z - cylinderAverage s D z.val.1 z.val.2 r u| ≤ C₀ * M * r ^ β) :
    ∀ z ∈ A₀, ∀ w ∈ A₀,
      (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) < η →
      |campanatoCandidateExtension A f z - campanatoCandidateExtension A f w| ≤ C₁ * M * G *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) := by
  intro z hz w hw hnear
  let δ := |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β
  by_cases hzw : z = w
  · subst w
    have htime : 0 < β / (2 * s) := div_pos hβ (by positivity)
    simp [Real.zero_rpow htime.ne', Real.zero_rpow hβ.ne']
  obtain ⟨r, hr, hrR, ht, hx, hcommon, hrδ⟩ :=
    hpair ⟨z, hz⟩ ⟨w, hw⟩ (by
      intro heq
      exact hzw (congrArg Subtype.val heq)) hnear
  have hk := (cylinderEnlargementFactor_bounds hs).1
  have hrR' : r ≤ R := by
    have : r ≤ cylinderEnlargementFactor s * r := by nlinarith
    exact this.trans hrR
  have hκr : 0 < cylinderEnlargementFactor s * r :=
    mul_pos (by linarith) hr
  have hcommonInt : IntegrableOn u
      (centeredCylinder s D (max z.1 w.1) z.2
        (cylinderEnlargementFactor s * r)) volume :=
    (hu ⟨(max z.1 w.1, z.2), hcommon⟩).mono_set
      (centeredCylinder_mono hs hκr hrR)
  have hsub := centeredCylinder_nearby_union_subset (D := D) hs hr ht hx
  have hnearBound := campanato_two_center_holder_bound hd s D
    z.1 w.1 (max z.1 w.1) z.2 w.2 z.2 u
    r (cylinderEnlargementFactor s) c M β (C₀ * M)
    (f ⟨z, hA₀A hz⟩) (f ⟨w, hA₀A hw⟩) hr (by linarith) hc
    (fun _ h => hsub (Or.inl h)) (fun _ h => hsub (Or.inr h))
    hcommonInt (hlower ⟨z, hA₀A hz⟩ r hr hrR')
    (hlower ⟨w, hA₀A hw⟩ r hr hrR')
    (hosc ⟨(max z.1 w.1, z.2), hcommon⟩
      (cylinderEnlargementFactor s * r) hκr hrR)
    (hrate' ⟨z, hA₀A hz⟩ r hr hrR')
    (hrate' ⟨w, hA₀A hw⟩ r hr hrR')
  change |campanatoCandidateExtension A f z -
    campanatoCandidateExtension A f w| ≤ C₁ * M * G * δ
  rw [campanatoCandidateExtension_apply A f z (hA₀A hz),
    campanatoCandidateExtension_apply A f w (hA₀A hw)]
  have hcoef : 0 ≤ C₁ * M := mul_nonneg hC₁ hM
  have hcoef' :
      2 * (C₀ * M) +
        2 * M * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c ≤
          C₁ * M := by
    have := mul_le_mul_of_nonneg_right hC₁rate hM
    convert this using 1; ring
  have hpow : 0 ≤ r ^ β := Real.rpow_nonneg hr.le _
  have hnear' : |f ⟨z, hA₀A hz⟩ - f ⟨w, hA₀A hw⟩| ≤
      C₁ * M * r ^ β :=
    hnearBound.trans (mul_le_mul_of_nonneg_right hcoef' hpow)
  have hchain : C₁ * M * r ^ β ≤ C₁ * M * (G * δ) :=
    mul_le_mul_of_nonneg_left hrδ hcoef
  simpa [mul_assoc] using hnear'.trans hchain

/-- Quantitative embedding from uniform C6 oscillation on a center region.
The pair-radius hypothesis records the target geometry and its margin: every
near pair admits a common enlarged cylinder, with its radius controlled by
the parabolic Hölder separation. The fixed constants `C₀`, `C₁`, `G`, and
`η` are chosen before the data `u`, `M`, and `N`. -/
theorem parabolicCampanato_representative
    (hd : 0 < d) (s β : ℝ) (hs : 0 < s)
    (hβ : 0 < β) (_hβone : β < 1) (_hβs : β < 2 * s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (Tlo Thi a b ρ Rbox r₀ : ℝ) (X : Space d)
    (hr₀ : 0 < r₀) (htpast : Tlo + r₀ ^ (2 * s) < a)
    (htfuture : b < Thi) (hspace : ρ + r₀ < Rbox)
    (A₀ A L : Set (SpaceTime d)) (_hA₀open : IsOpen A₀)
    (hA₀meas : MeasurableSet A₀)
    (hA₀fin : (volume : Measure (SpaceTime d)) A₀ ≠ ∞)
    (hA₀time₁ : ∀ z ∈ A₀, a ≤ z.1)
    (hA₀time₂ : ∀ z ∈ A₀, z.1 ≤ b)
    (hA₀space : ∀ z ∈ A₀, dist z.2 X ≤ ρ)
    (hA₀domain : ∀ z ∈ A₀, z.2 ∈ D)
    (hA₀A : A₀ ⊆ A)
    (θdensity : ℝ≥0∞) (hθdensitypos : θdensity ≠ 0)
    (hθdensityfin : θdensity ≠ ∞)
    (hden : ∀ r : ℝ, 0 < r → r < r₀ → ∀ z ∈ A₀,
      θdensity * (ENNReal.ofReal (r ^ (d + 2 * s)) *
        (volume : Measure (Space d)) (ball 0 1)) ≤
          (volume : Measure (SpaceTime d))
            (centeredCylinder s D z.1 z.2 r))
    (θ R c C₀ C₁ G η : ℝ)
    (hθ : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R) (hc : 0 < c)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (_hG : 0 ≤ G) (hη : 0 < η)
    (hC₀rate :
      (((1 / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
        1 / (c * θ ^ (d + 2 * s))) / θ ^ β) ≤ C₀)
    (hC₁rate : 2 * C₀ +
      2 * cylinderEnlargementFactor s ^ (d + 2 * s + β) / c ≤ C₁)
    (hL : ∀ z : A, centeredCylinder s D z.val.1 z.val.2 R ⊆ L)
    (hpair : ∀ z w : A₀,
      z ≠ w →
      (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
        ‖z.val.2 - w.val.2‖ ^ β) < η →
      ∃ r : ℝ, 0 < r ∧ cylinderEnlargementFactor s * r ≤ R ∧
        |z.val.1 - w.val.1| ≤ r ^ (2 * s) ∧
        ‖z.val.2 - w.val.2‖ ≤ r ∧
        (max z.val.1 w.val.1, z.val.2) ∈ A ∧
        r ^ β ≤ G *
          (|z.val.1 - w.val.1| ^ (β / (2 * s)) +
            ‖z.val.2 - w.val.2‖ ^ β))
    (u : SpaceTime d → ℝ) (hmu : Measurable u)
    (huRect : IntegrableOn u (Ioo Tlo Thi ×ˢ (D ∩ ball X Rbox)) volume)
    (huL : IntegrableOn u L volume)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hlower : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      c * r ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 r))
    (hosc : ∀ z : A, ∀ r, 0 < r → r ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 r,
        |u w - cylinderAverage s D z.val.1 z.val.2 r u| ∂volume) ≤
          M * r ^ (d + 2 * s + β))
    (hsize : (∫ w in L, |u w| ∂volume) ≤ N) :
    ∃ v : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn A₀ u v ∧
      (∀ z ∈ A₀, ∀ w ∈ A₀,
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) < η →
        |v z - v w| ≤ C₁ * M * G *
          (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β)) ∧
      parabolicHolderNorm s β A₀ v ≤
        ENNReal.ofReal (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) +
        ENNReal.ofReal
          (max (C₁ * M * G)
            (2 * (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) / η)) := by
  have hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume :=
    fun z => huL.mono_set (hL z)
  obtain ⟨f, _, hrate⟩ := campanato_geometric_means_limit
    hd s hs D A u θ R c M β hθ hθ1 hR hc hM hβ hu hlower hosc
  let v := campanatoCandidateExtension A f
  let S : ℝ := C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))
  let H : ℝ := max (C₁ * M * G) (2 * S / η)
  have hrall := campanato_geometric_limit_all_radii
    hd s hs D A u θ R c M β hθ hθ1 hR hc hM hβ hu hlower hosc f hrate
  have hrate' (z : A) (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      |f z - cylinderAverage s D z.val.1 z.val.2 r u| ≤ C₀ * M * r ^ β := by
    have h := hrall z r hr hrR
    rw [Real.div_rpow hr.le hθ.le] at h
    have hfactor :
        (((M / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
          M / (c * θ ^ (d + 2 * s))) / θ ^ β) =
        M * (((1 / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
          1 / (c * θ ^ (d + 2 * s))) / θ ^ β) := by ring
    have hcoef := mul_le_mul_of_nonneg_left hC₀rate hM
    have hpow : 0 ≤ r ^ β := Real.rpow_nonneg hr.le _
    have hcoef' := mul_le_mul_of_nonneg_right hcoef hpow
    calc
      _ ≤ (((M / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
          M / (c * θ ^ (d + 2 * s))) / θ ^ β) * r ^ β := by
        calc
          _ ≤ ((M / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
              M / (c * θ ^ (d + 2 * s))) * (r ^ β / θ ^ β) := h
          _ = _ := by ring
      _ = (M * (((1 / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
          1 / (c * θ ^ (d + 2 * s))) / θ ^ β)) * r ^ β := by rw [hfactor]
      _ ≤ C₀ * M * r ^ β := by nlinarith
  have hsizeQ (z : A) :
      (∫ w in centeredCylinder s D z.val.1 z.val.2 R, |u w| ∂volume) ≤ N :=
    (setIntegral_mono_set huL.abs
      (Filter.Eventually.of_forall fun w => abs_nonneg (u w))
      (hL z).eventuallySubset).trans hsize
  have hsupWeighted := campanato_uniform_sup_bound hd s D A u f R c N
    (C₀ * M * R ^ β) hR hc hu
    (fun z => hlower z R hR le_rfl) hsizeQ
    (fun z => hrate' z R hR le_rfl)
  have hQ : 0 < c * R ^ (d + 2 * s) :=
    mul_pos hc (Real.rpow_pos_of_pos hR _)
  have hS : 0 ≤ S := by
    dsimp [S]
    positivity
  have hsup (z : A) : |f z| ≤ S := by
    have h := hsupWeighted z
    have heq : c * R ^ (d + 2 * s) * S =
        c * R ^ (d + 2 * s) * (C₀ * M * R ^ β) + N := by
      dsimp [S]
      field_simp
    rw [← heq] at h
    exact (mul_le_mul_iff_right₀ hQ).1 h
  have hsup₀ : ∀ z ∈ A₀, |v z| ≤ S := by
    intro z hz
    change |campanatoCandidateExtension A f z| ≤ S
    rw [campanatoCandidateExtension_apply A f z (hA₀A hz)]
    exact hsup ⟨z, hA₀A hz⟩
  have hHnonneg : 0 ≤ H := by
    dsimp [H]
    exact le_max_of_le_right (div_nonneg (mul_nonneg (by norm_num) hS) hη.le)
  have hnearPoint := campanato_extension_nearby_bound hd s β hs hβ D A₀ A hA₀A u f
    R c C₀ C₁ M G η hc hC₁ hM hC₁rate hpair hu hlower hosc hrate'
  have hdiff : ∀ z ∈ A₀, ∀ w ∈ A₀,
      |v z - v w| ≤ H *
        (|z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β) := by
    intro z hz w hw
    let δ := |z.1 - w.1| ^ (β / (2 * s)) + ‖z.2 - w.2‖ ^ β
    have hδnonneg : 0 ≤ δ := by
      dsimp [δ]
      exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)
    by_cases hzw : z = w
    · subst w
      have htime : 0 < β / (2 * s) := div_pos hβ (by positivity)
      simp [Real.zero_rpow htime.ne', Real.zero_rpow hβ.ne']
    by_cases hnear : δ < η
    · have hnear' := hnearPoint z hz w hw hnear
      have hh : C₁ * M * G ≤ H := le_max_left _ _
      exact hnear'.trans (mul_le_mul_of_nonneg_right hh hδnonneg)
    · have hfar : η ≤ δ := le_of_not_gt hnear
      have hzsup := hsup₀ z hz
      have hwsup := hsup₀ w hw
      have htri : |v z - v w| ≤ |v z| + |v w| := by
        convert abs_add_le (v z) (-v w) using 1; simp
      have htwice : |v z - v w| ≤ 2 * S := by linarith
      have hfarCoeff : 0 ≤ 2 * S / η := div_nonneg (by positivity) hη.le
      have hfarBound : 2 * S ≤ (2 * S / η) * δ := by
        calc
          2 * S = (2 * S / η) * η := by field_simp
          _ ≤ (2 * S / η) * δ :=
            mul_le_mul_of_nonneg_left hfar hfarCoeff
      have hh : 2 * S / η ≤ H := le_max_right _ _
      exact htwice.trans (hfarBound.trans
        (mul_le_mul_of_nonneg_right hh hδnonneg))
  have hcont := continuousOn_of_parabolicHolder_bound s β hs hβ A₀ v H
    hHnonneg hdiff
  have hae := campanato_candidate_ae_eq_buffered hd s hs D hD
    Tlo Thi a b ρ Rbox r₀ X hr₀ htpast htfuture hspace
    A₀ A hA₀meas hA₀fin hA₀time₁ hA₀time₂ hA₀space hA₀domain hA₀A
    θdensity hθdensitypos hθdensityfin hden u hmu huRect f
    (C₀ * M) β R hβ hR hrate'
  refine ⟨v, ⟨hcont, hae⟩, hnearPoint, ?_⟩
  simpa [S, H, v] using
    parabolicHolderNorm_le_of_pointwise_bounds s β A₀ v S H hsup₀ hdiff

/-- The continuous representative furnished by the embedding is unique on
the specified open region, even among representatives constructed otherwise. -/
theorem campanato_representative_unique
    (A : Set (SpaceTime d)) (hA : IsOpen A) (u v w : SpaceTime d → ℝ)
    (hv : IsContinuousRepresentativeOn A u v)
    (hw : IsContinuousRepresentativeOn A u w) : Set.EqOn v w A := by
  exact Measure.eqOn_open_of_ae_eq (hv.2.symm.trans hw.2) hA hv.1 hw.1

/-- The explicit supremum-plus-seminorm bound has the usual scale form.
The coefficient involves only the density, exponent and geometric margins;
in particular it is fixed before the oscillation and L¹ sizes. -/
theorem campanato_full_norm_scale_bound
    (s β R c C₀ C₁ G η : ℝ)
    (hR : 0 < R) (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁) (hG : 0 ≤ G) (hη : 0 < η)
    (M N : ℝ) (hM : 0 ≤ M) (hN : 0 ≤ N) :
    ENNReal.ofReal (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) +
      ENNReal.ofReal (max (C₁ * M * G)
        (2 * (C₀ * M * R ^ β + N / (c * R ^ (d + 2 * s))) / η)) ≤
    ENNReal.ofReal
      (((C₀ + 1 / c) + C₁ * G + 2 * (C₀ + 1 / c) * R ^ β / η) *
        (R ^ (-(d + 2 * s)) * N + M * R ^ β) * (1 + R ^ (-β))) := by
  let p := R ^ β
  let q := R ^ (d + 2 * s)
  let K := C₀ + 1 / c
  let B := N / q + M * p
  let S := C₀ * M * p + N / (c * q)
  let F := C₁ * G + 2 * K * p / η
  have hp : 0 < p := Real.rpow_pos_of_pos hR _
  have hq : 0 < q := Real.rpow_pos_of_pos hR _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hSB : S ≤ K * B := by
    have h₁ := mul_nonneg hC₀ (div_nonneg hN hq.le)
    have h₂ := mul_nonneg (div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hc.le)
      (mul_nonneg hM hp.le)
    dsimp [S, K, B]
    dsimp [p, q] at h₁ h₂ ⊢
    nlinarith [show N / (c * R ^ (d + 2 * s)) =
      (1 / c) * (N / R ^ (d + 2 * s)) by ring]
  have hMB : M ≤ B / p := by
    apply (le_div_iff₀ hp).2
    dsimp [B]
    exact le_add_of_nonneg_left (div_nonneg hN hq.le)
  have hnear : C₁ * M * G ≤ (C₁ * G) * (B / p) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hMB (mul_nonneg hC₁ hG)
  have hfar : 2 * S / η ≤ (2 * K * p / η) * (B / p) := by
    have h := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hSB (show (0 : ℝ) ≤ 2 by norm_num)) hη.le
    convert h using 1; field_simp
  have hmax : max (C₁ * M * G) (2 * S / η) ≤ F * (B / p) := by
    apply max_le
    · exact hnear.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (by positivity)) (by positivity))
    · exact hfar.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (mul_nonneg hC₁ hG)) (by positivity))
  have htotal : S + max (C₁ * M * G) (2 * S / η) ≤
      (K + F) * B * (1 + p⁻¹) := by
    calc
      _ ≤ K * B + F * (B / p) := add_le_add hSB hmax
      _ ≤ (K + F) * B * (1 + p⁻¹) := by
        have := mul_nonneg (mul_nonneg hK hB) (inv_nonneg.mpr hp.le)
        have := mul_nonneg hF hB
        simp only [div_eq_mul_inv] at *
        nlinarith
  rw [← ENNReal.ofReal_add hS (le_trans
    (mul_nonneg (mul_nonneg hC₁ hM) hG) (le_max_left _ _))]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.rpow_neg hR.le (d + 2 * s), Real.rpow_neg hR.le β]
  simpa [S, K, F, B, p, q, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc, add_assoc] using htotal

end MathLeanDirichletHeatKernelBounds.Internal
