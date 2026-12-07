/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration

/-! Cauchy construction for means on shrinking domain cylinders. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal

variable {d : ℕ}

/-- The basic Campanato estimate for nested means, directly from the
unnormalized L¹ oscillation and the lower density of the smaller cylinder. -/
theorem campanato_nested_mean_bound
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (t : ℝ) (x : Space d) (u : SpaceTime d → ℝ)
    (r R c M β : ℝ) (hr : 0 < r) (hrR : r ≤ R) (hc : 0 < c)
    (hu : IntegrableOn u (centeredCylinder s D t x R) volume)
    (hlower : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x r))
    (hosc : (∫ z in centeredCylinder s D t x R,
      |u z - cylinderAverage s D t x R u| ∂volume) ≤
        M * R ^ (d + 2 * s + β)) :
    c * r ^ (d + 2 * s) *
      |cylinderAverage s D t x r u - cylinderAverage s D t x R u| ≤
        M * R ^ (d + 2 * s + β) := by
  have hR : 0 < R := hr.trans_le hrR
  have hvpos : 0 < (volume : Measure (SpaceTime d)).real
      (centeredCylinder s D t x r) :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hr _)) hlower
  have hrpos : (volume : Measure (SpaceTime d))
      (centeredCylinder s D t x r) ≠ 0 := by
    intro hz
    simp [measureReal_def, hz] at hvpos
  have h := cylinderAverage_difference_le_oscillation s D t x r R hs hr hrR u
    hrpos (centeredCylinder_volume_ne_top hd s t r x hr D)
    (centeredCylinder_volume_ne_top hd s t R x hR D) hu
  rw [cylinderMeanOscillation_mul_volume s D t x R
    (centeredCylinder_volume_ne_top hd s t R x hR D) u] at h
  exact (mul_le_mul_of_nonneg_right hlower (abs_nonneg _)).trans (h.trans hosc)

/-- Adjacent geometric means have an increment of order `R ^ β`.
The coefficient also covers `M = 0`. -/
theorem campanato_neighbor_mean_bound
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (t : ℝ) (x : Space d) (u : SpaceTime d → ℝ)
    (θ R c M β : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hc : 0 < c) (_hM : 0 ≤ M)
    (hu : IntegrableOn u (centeredCylinder s D t x R) volume)
    (hlower : c * (θ * R) ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x (θ * R)))
    (hosc : (∫ z in centeredCylinder s D t x R,
      |u z - cylinderAverage s D t x R u| ∂volume) ≤
        M * R ^ (d + 2 * s + β)) :
    |cylinderAverage s D t x (θ * R) u - cylinderAverage s D t x R u| ≤
      (M / (c * θ ^ (d + 2 * s))) * R ^ β := by
  have hr : 0 < θ * R := mul_pos hθ hR
  have hrR : θ * R ≤ R := by nlinarith
  have h := campanato_nested_mean_bound hd s hs D t x u (θ * R) R c M β
    hr hrR hc hu hlower hosc
  have hpθ : 0 < θ ^ (d + 2 * s) := Real.rpow_pos_of_pos hθ _
  have hpR : 0 < R ^ (d + 2 * s) := Real.rpow_pos_of_pos hR _
  have heq : c * (θ * R) ^ (d + 2 * s) *
      ((M / (c * θ ^ (d + 2 * s))) * R ^ β) =
        M * R ^ (d + 2 * s + β) := by
    rw [Real.mul_rpow hθ.le hR.le]
    calc
      _ = M * (R ^ (d + 2 * s) * R ^ β) := by
        field_simp
      _ = _ := by rw [← Real.rpow_add hR]
  rw [← heq] at h
  exact (mul_le_mul_iff_right₀ (mul_pos hc (Real.rpow_pos_of_pos hr _))).1 h

/-- Any radius in one geometric bracket has the same mean-comparison
constant as its smaller endpoint. -/
theorem campanato_bracket_mean_bound
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (t : ℝ) (x : Space d) (u : SpaceTime d → ℝ)
    (θ r R c M β : ℝ) (hθ : 0 < θ) (_hθ1 : θ < 1)
    (hR : 0 < R) (hc : 0 < c)
    (hsmall : θ * R ≤ r) (hrR : r ≤ R)
    (hu : IntegrableOn u (centeredCylinder s D t x R) volume)
    (hlower : c * r ^ (d + 2 * s) ≤
      (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x r))
    (hosc : (∫ z in centeredCylinder s D t x R,
      |u z - cylinderAverage s D t x R u| ∂volume) ≤
        M * R ^ (d + 2 * s + β)) :
    |cylinderAverage s D t x r u - cylinderAverage s D t x R u| ≤
      (M / (c * θ ^ (d + 2 * s))) * R ^ β := by
  have hr : 0 < r := (mul_pos hθ hR).trans_le hsmall
  have h := campanato_nested_mean_bound hd s hs D t x u r R c M β
    hr hrR hc hu hlower hosc
  have hpow : (θ * R) ^ (d + 2 * s) ≤ r ^ (d + 2 * s) :=
    Real.rpow_le_rpow (mul_pos hθ hR).le hsmall (by positivity)
  have h' : c * (θ * R) ^ (d + 2 * s) *
      |cylinderAverage s D t x r u - cylinderAverage s D t x R u| ≤
        M * R ^ (d + 2 * s + β) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hc.le)
      (abs_nonneg _)).trans h
  have hpθ : 0 < θ ^ (d + 2 * s) := Real.rpow_pos_of_pos hθ _
  have heq : c * (θ * R) ^ (d + 2 * s) *
      ((M / (c * θ ^ (d + 2 * s))) * R ^ β) =
        M * R ^ (d + 2 * s + β) := by
    rw [Real.mul_rpow hθ.le hR.le]
    calc
      _ = M * (R ^ (d + 2 * s) * R ^ β) := by field_simp
      _ = _ := by rw [← Real.rpow_add hR]
  rw [← heq] at h'
  exact (mul_le_mul_iff_right₀
    (mul_pos hc (Real.rpow_pos_of_pos (mul_pos hθ hR) _))).1 h'

/-- If the Campanato oscillation constant vanishes, all nested cylinder
means already equal the base-radius mean. -/
theorem campanato_zero_oscillation_means_eq
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (t : ℝ) (x : Space d) (u : SpaceTime d → ℝ)
    (R c β : ℝ) (_hR : 0 < R) (hc : 0 < c)
    (hu : IntegrableOn u (centeredCylinder s D t x R) volume)
    (hlower : ∀ r, 0 < r → r ≤ R →
      c * r ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real (centeredCylinder s D t x r))
    (hosc : (∫ z in centeredCylinder s D t x R,
      |u z - cylinderAverage s D t x R u| ∂volume) ≤ 0) :
    ∀ r, 0 < r → r ≤ R →
      cylinderAverage s D t x r u = cylinderAverage s D t x R u := by
  intro r hr hrR
  have h := campanato_nested_mean_bound hd s hs D t x u r R c 0 β
    hr hrR hc hu (hlower r hr hrR) (by simpa using hosc)
  have hcoef : 0 < c * r ^ (d + 2 * s) :=
    mul_pos hc (Real.rpow_pos_of_pos hr _)
  have hzero : c * r ^ (d + 2 * s) *
      |cylinderAverage s D t x r u - cylinderAverage s D t x R u| ≤
        c * r ^ (d + 2 * s) * 0 := by simpa using h
  have habs := (mul_le_mul_iff_right₀ hcoef).1 hzero
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm habs (abs_nonneg _)))

/-- A single summable-increment limit, with a bound uniform in any
parameter for which the same increment constant is available. -/
theorem campanato_mean_sequence_limit {ι : Type*} (a : ι → ℕ → ℝ)
    (q K : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hK : 0 ≤ K)
    (hinc : ∀ z n, |a z (n + 1) - a z n| ≤ K * q ^ n) :
    ∃ f : ι → ℝ, (∀ z, Tendsto (a z) atTop (nhds (f z))) ∧
      ∀ z n, |f z - a z n| ≤ K * q ^ n / (1 - q) := by
  have h : ∀ z, ∃ L : ℝ, Tendsto (a z) atTop (nhds L) ∧
      ∀ n, |a z n - L| ≤ K * q ^ n / (1 - q) := by
    intro z
    exact geometric_increment_limit q K (a z) hq0 hq1 hK (hinc z)
  let f (z : ι) : ℝ := (h z).choose
  refine ⟨f, (fun z => (h z).choose_spec.1), ?_⟩
  intro z n
  simpa only [f, abs_sub_comm] using (h z).choose_spec.2 n

/-- Geometric scaling of a positive radius. -/
private theorem campanato_radius_power {θ R β : ℝ} (hθ : 0 < θ) (hR : 0 < R)
    (n : ℕ) :
    (θ ^ n * R) ^ β = (θ ^ β) ^ n * R ^ β := by
  rw [Real.mul_rpow (pow_nonneg hθ.le n) hR.le,
    ← Real.rpow_natCast_mul hθ.le, ← Real.rpow_mul_natCast hθ.le]
  congr 1
  ring_nf

/-- The same limit works at every center with a uniform geometric rate, even when the oscillation
constant vanishes. -/
theorem campanato_geometric_means_limit
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (θ R c M β : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hc : 0 < c) (hM : 0 ≤ M) (hβ : 0 < β)
    (hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume)
    (hlower : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      c * ρ ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 ρ))
    (hosc : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 ρ,
        |u w - cylinderAverage s D z.val.1 z.val.2 ρ u| ∂volume) ≤
          M * ρ ^ (d + 2 * s + β)) :
    ∃ f : A → ℝ,
      (∀ z : A, Tendsto
        (fun n => cylinderAverage s D z.val.1 z.val.2 (θ ^ n * R) u)
        atTop (nhds (f z))) ∧
      ∀ z : A, ∀ n : ℕ,
        |f z - cylinderAverage s D z.val.1 z.val.2 (θ ^ n * R) u| ≤
          ((M / (c * θ ^ (d + 2 * s))) * R ^ β) *
            (θ ^ β) ^ n / (1 - θ ^ β) := by
  let a (z : A) (n : ℕ) :=
    cylinderAverage s D z.val.1 z.val.2 (θ ^ n * R) u
  let q := θ ^ β
  let K := (M / (c * θ ^ (d + 2 * s))) * R ^ β
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos hθ _).le
  have hq1 : q < 1 := Real.rpow_lt_one hθ.le hθ1 hβ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hinc : ∀ z : A, ∀ n, |a z (n + 1) - a z n| ≤ K * q ^ n := by
    intro z n
    have hρ : 0 < θ ^ n * R := mul_pos (pow_pos hθ _) hR
    have hρR : θ ^ n * R ≤ R :=
      mul_le_of_le_one_left hR.le (pow_le_one₀ hθ.le hθ1.le)
    have hstep := campanato_neighbor_mean_bound hd s hs D z.val.1 z.val.2 u
      θ (θ ^ n * R) c M β hθ hθ1 hρ hc hM
      ((hu z).mono_set (centeredCylinder_mono hs hρ hρR))
      (hlower z (θ * (θ ^ n * R)) (mul_pos hθ hρ)
        ((mul_le_of_le_one_left hρ.le hθ1.le).trans hρR))
      (hosc z (θ ^ n * R) hρ hρR)
    rw [campanato_radius_power hθ hR n] at hstep
    simpa [a, K, q, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hstep
  obtain ⟨f, hf, hrate⟩ :=
    campanato_mean_sequence_limit a q K hq0 hq1 hK hinc
  exact ⟨f, hf, hrate⟩

/-- The limit selected by the geometric construction approximates the
mean at every admissible radius, with one constant for all centers. -/
theorem campanato_geometric_limit_all_radii
    (hd : 0 < d) (s : ℝ) (hs : 0 < s) (D : Set (Space d))
    (A : Set (SpaceTime d)) (u : SpaceTime d → ℝ)
    (θ R c M β : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hR : 0 < R) (hc : 0 < c) (hM : 0 ≤ M) (hβ : 0 < β)
    (hu : ∀ z : A, IntegrableOn u
      (centeredCylinder s D z.val.1 z.val.2 R) volume)
    (hlower : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      c * ρ ^ (d + 2 * s) ≤
        (volume : Measure (SpaceTime d)).real
          (centeredCylinder s D z.val.1 z.val.2 ρ))
    (hosc : ∀ z : A, ∀ ρ, 0 < ρ → ρ ≤ R →
      (∫ w in centeredCylinder s D z.val.1 z.val.2 ρ,
        |u w - cylinderAverage s D z.val.1 z.val.2 ρ u| ∂volume) ≤
          M * ρ ^ (d + 2 * s + β))
    (f : A → ℝ)
    (hrate : ∀ z : A, ∀ n : ℕ,
      |f z - cylinderAverage s D z.val.1 z.val.2 (θ ^ n * R) u| ≤
        ((M / (c * θ ^ (d + 2 * s))) * R ^ β) *
          (θ ^ β) ^ n / (1 - θ ^ β)) :
    ∀ z : A, ∀ r, 0 < r → r ≤ R →
      |f z - cylinderAverage s D z.val.1 z.val.2 r u| ≤
        ((M / (c * θ ^ (d + 2 * s))) / (1 - θ ^ β) +
          M / (c * θ ^ (d + 2 * s))) * (r / θ) ^ β := by
  intro z r hr hrR
  obtain ⟨n, hrq, hqr, hqR⟩ :=
    exists_geometric_radius_bracket hθ hθ1 hr hrR
  let q := θ ^ n * R
  let K := M / (c * θ ^ (d + 2 * s))
  have hq : 0 < q := mul_pos (pow_pos hθ _) hR
  have hsmall : θ * q ≤ r := by
    have := (le_div_iff₀ hθ).1 hqr
    simpa [q, mul_assoc, mul_comm, mul_left_comm] using this
  have hqint : IntegrableOn u (centeredCylinder s D z.val.1 z.val.2 q) volume :=
    (hu z).mono_set (centeredCylinder_mono hs hq hqR)
  have hbr := campanato_bracket_mean_bound hd s hs D z.val.1 z.val.2 u
    θ r q c M β hθ hθ1 hq hc hsmall hrq hqint
    (hlower z r hr hrR) (hosc z q hq hqR)
  have hlim : |f z - cylinderAverage s D z.val.1 z.val.2 q u| ≤
      K * q ^ β / (1 - θ ^ β) := by
    change |f z - cylinderAverage s D z.val.1 z.val.2 (θ ^ n * R) u| ≤
      K * (θ ^ n * R) ^ β / (1 - θ ^ β)
    rw [campanato_radius_power hθ hR n]
    simpa [K, mul_assoc, mul_comm, mul_left_comm] using hrate z n
  have hqpow : q ^ β ≤ (r / θ) ^ β :=
    Real.rpow_le_rpow hq.le hqr hβ.le
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hden : 0 < 1 - θ ^ β := sub_pos.mpr
    (Real.rpow_lt_one hθ.le hθ1 hβ)
  calc
    _ ≤ |f z - cylinderAverage s D z.val.1 z.val.2 q u| +
        |cylinderAverage s D z.val.1 z.val.2 q u -
          cylinderAverage s D z.val.1 z.val.2 r u| := by
      convert abs_add_le (f z - cylinderAverage s D z.val.1 z.val.2 q u)
        (cylinderAverage s D z.val.1 z.val.2 q u -
          cylinderAverage s D z.val.1 z.val.2 r u) using 1; ring_nf
    _ ≤ K * q ^ β / (1 - θ ^ β) + K * q ^ β := by
      exact add_le_add hlim (by simpa [K, abs_sub_comm] using hbr)
    _ = (K / (1 - θ ^ β) + K) * q ^ β := by ring
    _ ≤ (K / (1 - θ ^ β) + K) * (r / θ) ^ β := by
      exact mul_le_mul_of_nonneg_left hqpow
        (add_nonneg (div_nonneg hK hden.le) hK)
    _ = _ := rfl

/-- Two candidate values with vanishing errors against the same cylinder
means coincide. This gives compatibility on overlaps and independence of
the geometric sequence used to construct the limit. -/
theorem campanato_radius_limit_unique
    (s : ℝ) (D : Set (Space d)) (t : ℝ) (x : Space d)
    (u : SpaceTime d → ℝ) (R β C₁ C₂ f g : ℝ)
    (hR : 0 < R) (hβ : 0 < β) (_hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hf : ∀ r, 0 < r → r ≤ R →
      |f - cylinderAverage s D t x r u| ≤ C₁ * r ^ β)
    (hg : ∀ r, 0 < r → r ≤ R →
      |g - cylinderAverage s D t x r u| ≤ C₂ * r ^ β) :
    f = g := by
  let r (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n * R
  have hr : ∀ n, 0 < r n := fun n =>
    mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _) hR
  have hrR : ∀ n, r n ≤ R := fun n =>
    mul_le_of_le_one_left hR.le
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1))
  have hq0 : 0 ≤ (1 / 2 : ℝ) ^ β :=
    (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : (1 / 2 : ℝ) ^ β < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hpow : Tendsto (fun n => (r n) ^ β) atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (R ^ β)
    have h' : Tendsto (fun n => ((1 / 2 : ℝ) ^ β) ^ n * R ^ β)
        atTop (nhds 0) := by simpa using h
    convert h' using 1
    ext n
    exact campanato_radius_power (by norm_num : (0 : ℝ) < 1 / 2) hR n
  have hzero : Tendsto (fun n => (C₁ + C₂) * (r n) ^ β)
      atTop (nhds 0) := by
    simpa using (hpow.const_mul (C₁ + C₂))
  have hbound : ∀ n, |f - g| ≤ (C₁ + C₂) * (r n) ^ β := by
    intro n
    calc
      _ ≤ |f - cylinderAverage s D t x (r n) u| +
          |g - cylinderAverage s D t x (r n) u| := by
        have heq : (f - cylinderAverage s D t x (r n) u) +
            (cylinderAverage s D t x (r n) u - g) = f - g := by ring
        rw [← heq]
        simpa only [abs_sub_comm (cylinderAverage s D t x (r n) u) g] using
          abs_add_le (f - cylinderAverage s D t x (r n) u)
            (cylinderAverage s D t x (r n) u - g)
      _ ≤ C₁ * (r n) ^ β + C₂ * (r n) ^ β :=
        add_le_add (hf (r n) (hr n) (hrR n)) (hg (r n) (hr n) (hrR n))
      _ = _ := by ring
  have hle : |f - g| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hzero
      (Filter.Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))

/-- Limits on overlapping regions agree whenever both have a uniform
all-radius Campanato rate, even if their geometric sequences differ. -/
theorem campanato_limits_compatible_on_overlap
    (s : ℝ) (D : Set (Space d)) (t : ℝ) (x : Space d)
    (u : SpaceTime d → ℝ) (R₁ R₂ β θ₁ θ₂ C₁ C₂ f g : ℝ)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hβ : 0 < β)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hf : ∀ r, 0 < r → r ≤ R₁ →
      |f - cylinderAverage s D t x r u| ≤ C₁ * (r / θ₁) ^ β)
    (hg : ∀ r, 0 < r → r ≤ R₂ →
      |g - cylinderAverage s D t x r u| ≤ C₂ * (r / θ₂) ^ β) :
    f = g := by
  have hR : 0 < min R₁ R₂ := lt_min hR₁ hR₂
  have hθpow₁ : 0 < θ₁ ^ β := Real.rpow_pos_of_pos hθ₁ _
  have hθpow₂ : 0 < θ₂ ^ β := Real.rpow_pos_of_pos hθ₂ _
  apply campanato_radius_limit_unique s D t x u (min R₁ R₂) β
    (C₁ / θ₁ ^ β) (C₂ / θ₂ ^ β) f g hR hβ
    (div_nonneg hC₁ hθpow₁.le) (div_nonneg hC₂ hθpow₂.le)
  · intro r hr hrR
    have h := hf r hr (hrR.trans (min_le_left R₁ R₂))
    rw [Real.div_rpow hr.le hθ₁.le] at h
    convert h using 1; ring
  · intro r hr hrR
    have h := hg r hr (hrR.trans (min_le_right R₁ R₂))
    rw [Real.div_rpow hr.le hθ₂.le] at h
    convert h using 1; ring

/-- The explicit geometric rate is uniform in the center variable. -/
theorem campanato_uniform_convergence_of_rate {ι : Type*}
    (a : ι → ℕ → ℝ) (f : ι → ℝ) (q K : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (_hK : 0 ≤ K)
    (hrate : ∀ z n, |f z - a z n| ≤ K * q ^ n / (1 - q)) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → ∀ z,
      |f z - a z n| < ε := by
  intro ε hε
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim : Tendsto (fun n : ℕ => K * q ^ n / (1 - q)) atTop (nhds 0) := by
    simpa using ((hpow.const_mul K).div_const (1 - q))
  obtain ⟨N, hN⟩ := (eventually_atTop.1
    (hlim.eventually (eventually_lt_nhds hε)))
  exact ⟨N, fun n hn z => lt_of_le_of_lt (hrate z n) (hN n hn)⟩

end MathLeanDirichletHeatKernelBounds.Internal
