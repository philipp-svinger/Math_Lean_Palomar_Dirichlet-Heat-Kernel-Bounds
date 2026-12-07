/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.GeometricIteration
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Spatial L¹ Campanato estimates for an actual continuous function.
The proof uses fully contained balls, dyadic means, continuity at the center,
and comparison through a common enlarged ball. -/

public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- Balls used below lie in the original integrability region. -/
private theorem spatial_campanato_ball_subset (x : Space d)
    (hx : x ∈ ball 0 (1 / 2 : ℝ)) {r : ℝ} (hr : r ≤ 1 / 4) :
    ball x r ⊆ ball 0 1 := by
  apply ball_subset_ball'
  have hdist : dist x 0 < (1 / 2 : ℝ) := hx
  linarith

/-- Continuity identifies the limit of the genuine shrinking-ball means.
No differentiation theorem or chosen representative is involved. -/
theorem spatial_ball_average_tendsto_of_continuousAt
    (f : Space d → ℝ) (x : Space d) (hf : ContinuousAt f x)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hlim : Tendsto r atTop (nhds 0))
    (hint : ∀ n, IntegrableOn f (ball x (r n)) volume) :
    Tendsto (fun n => ⨍ z in ball x (r n), f z ∂volume)
      atTop (nhds (f x)) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.1 hf (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (eventually_lt_nhds hδ))
  refine ⟨N, fun n hn => ?_⟩
  let μ : Measure (Space d) := volume.restrict (ball x (r n))
  have hv := ball_volume_pos_finite x (hr n)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hv.2.ne
  have : NeZero μ := ⟨by
    intro hz
    have hh : μ univ = 0 := by rw [hz]; simp
    exact hv.1.ne' (by simpa [μ] using hh)⟩
  have hμ : 0 < μ.real univ :=
    ENNReal.toReal_pos (by simpa [μ] using hv.1.ne') (measure_ne_top μ univ)
  have hi : Integrable f μ := hint n
  have habs := abs_average_sub_le_average_abs μ f hi (f x)
  have hbound : (∫ z, |f z - f x| ∂μ) ≤ μ.real univ * (ε / 2) := by
    calc
      _ ≤ ∫ _ : Space d, ε / 2 ∂μ := by
        apply integral_mono_ae (hi.sub (integrable_const _)).abs (integrable_const _)
        apply (ae_restrict_iff' measurableSet_ball).2
        exact ae_of_all _ (fun z hz => (by
          have hh := hfδ (lt_trans hz (hN n hn))
          simpa only [Real.dist_eq, Pi.sub_apply] using hh.le))
      _ = _ := by simp only [integral_const, smul_eq_mul]
  have havg : (⨍ z, |f z - f x| ∂μ) ≤ ε / 2 := by
    rw [average_eq, smul_eq_mul]
    calc
      _ ≤ (μ.real univ)⁻¹ * (μ.real univ * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hμ.le)
      _ = _ := by field_simp [ne_of_gt hμ]
  have hfinal := habs.trans havg
  change |(⨍ z in ball x (r n), f z ∂volume) - f x| < ε
  exact lt_of_le_of_lt hfinal (by linarith)

/-- Nested spatial means with the actual larger-ball L¹ oscillation.
The power and volume coefficient remain explicit. -/
theorem spatial_campanato_nested_means
    (hd : 0 < d) (f : Space d → ℝ) (x X : Space d)
    (r R M β : ℝ) (hr : 0 < r) (hR : 0 < R)
    (hsub : ball x r ⊆ ball X R)
    (hi : IntegrableOn f (ball X R) volume)
    (hosc : (∫ z in ball X R, |f z - (⨍ w in ball X R, f w ∂volume)| ∂volume)
      ≤ M * R ^ ((d : ℝ) + β)) :
    (r ^ d * (volume : Measure (Space d)).real (ball 0 1)) *
      |(⨍ z in ball x r, f z ∂volume) - (⨍ z in ball X R, f z ∂volume)|
      ≤ M * R ^ ((d : ℝ) + β) := by
  have hv := ball_volume_pos_finite x hr
  have hvR := ball_volume_pos_finite X hR
  have h := nested_average_difference_le_oscillation volume
    (ball x r) (ball X R) hsub hv.1.ne' hv.2.ne hvR.2.ne f hi
  have : IsFiniteMeasure (volume.restrict (ball X R) : Measure (Space d)) :=
    isFiniteMeasure_restrict.mpr hvR.2.ne
  have heq : (volume : Measure (Space d)).real (ball X R) *
      (⨍ z in ball X R, |f z - (⨍ w in ball X R, f w ∂volume)| ∂volume) =
      ∫ z in ball X R, |f z - (⨍ w in ball X R, f w ∂volume)| ∂volume := by
    simpa [smul_eq_mul] using
      (measure_smul_average (volume.restrict (ball X R))
        (fun z => |f z - (⨍ w in ball X R, f w ∂volume)|))
  rw [heq, ball_volume_real_eq_radius_pow hd x hr] at h
  exact h.trans hosc

/-- A dyadic step for literal ball means. -/
private theorem spatial_campanato_dyadic_step
    (hd : 0 < d) (f : Space d → ℝ) (x : Space d)
    (r M β : ℝ) (hr : 0 < r)
    (hi : IntegrableOn f (ball x r) volume)
    (hosc : (∫ z in ball x r, |f z - (⨍ w in ball x r, f w ∂volume)| ∂volume)
      ≤ M * r ^ ((d : ℝ) + β)) :
    |(⨍ z in ball x ((1 / 2 : ℝ) * r), f z ∂volume) -
      (⨍ z in ball x r, f z ∂volume)| ≤
      (M / ((volume : Measure (Space d)).real (ball 0 1) * (1 / 2 : ℝ) ^ d)) *
        r ^ β := by
  let V := (volume : Measure (Space d)).real (ball 0 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hhalf : 0 < (1 / 2 : ℝ) ^ d := pow_pos (by norm_num) _
  have hrd : 0 < r ^ d := pow_pos hr _
  have h := spatial_campanato_nested_means hd f x x ((1 / 2 : ℝ) * r) r M β
    (by positivity) hr (ball_subset_ball (by linarith)) hi hosc
  have heq : (((1 / 2 : ℝ) * r) ^ d * V) *
      ((M / (V * (1 / 2 : ℝ) ^ d)) * r ^ β) = M * r ^ ((d : ℝ) + β) := by
    rw [Real.rpow_add hr, Real.rpow_natCast, mul_pow]
    field_simp [ne_of_gt hV, ne_of_gt hhalf]
  change (((1 / 2 : ℝ) * r) ^ d * V) * _ ≤ _ at h
  rw [← heq] at h
  exact (mul_le_mul_iff_right₀ (mul_pos (pow_pos (by positivity) _) hV)).1 h

/-- The actual continuous value differs from each admissible mean by the
summed dyadic errors. In particular this also holds when `M = 0`. -/
theorem spatial_campanato_value_mean_bound
    (hd : 0 < d) (β : ℝ) (hβ : 0 < β)
    (f : Space d → ℝ) (hf : ContinuousOn f (ball 0 1))
    (hi : IntegrableOn f (ball 0 1) volume)
    (M : ℝ) (hM : 0 ≤ M)
    (hosc : ∀ x ∈ ball (0 : Space d) (1 / 2 : ℝ), ∀ r : ℝ,
      0 < r → r ≤ 1 / 4 →
      (∫ z in ball x r, |f z - (⨍ w in ball x r, f w ∂volume)| ∂volume)
        ≤ M * r ^ ((d : ℝ) + β))
    (x : Space d) (hx : x ∈ ball 0 (1 / 2 : ℝ))
    (R : ℝ) (hR : 0 < R) (hRsmall : R ≤ 1 / 4) :
    |f x - (⨍ z in ball x R, f z ∂volume)| ≤
      (M / ((volume : Measure (Space d)).real (ball 0 1) * (1 / 2 : ℝ) ^ d)) *
        R ^ β / (1 - (1 / 2 : ℝ) ^ β) := by
  let r : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * R
  let a : ℕ → ℝ := fun n => ⨍ z in ball x (r n), f z ∂volume
  let q : ℝ := (1 / 2 : ℝ) ^ β
  let K : ℝ := M / ((volume : Measure (Space d)).real (ball 0 1) *
    (1 / 2 : ℝ) ^ d) * R ^ β
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq1 : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr : ∀ n, 0 < r n := fun n => mul_pos (pow_pos (by norm_num) _) hR
  have hrR : ∀ n, r n ≤ R := fun n =>
    mul_le_of_le_one_left hR.le
      (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hint : ∀ n, IntegrableOn f (ball x (r n)) volume := fun n =>
    hi.mono_set (spatial_campanato_ball_subset x hx ((hrR n).trans hRsmall))
  have hscale : ∀ n, (r n) ^ β = q ^ n * R ^ β := by
    intro n
    dsimp [r, q]
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hR.le,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring_nf
  have hinc : ∀ n, |a (n + 1) - a n| ≤ K * q ^ n := by
    intro n
    have hh := spatial_campanato_dyadic_step hd f x (r n) M β (hr n)
      (hint n) (hosc x hx (r n) (hr n) ((hrR n).trans hRsmall))
    rw [hscale n] at hh
    simpa [a, r, K, pow_succ, mul_comm, mul_left_comm, mul_assoc] using hh
  obtain ⟨L, hL, hrate⟩ := geometric_increment_limit q K a hq0 hq1 hK hinc
  have hx1 : x ∈ ball (0 : Space d) 1 :=
    (ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)) hx
  have hcont : ContinuousAt f x := hf.continuousAt (isOpen_ball.mem_nhds hx1)
  have hrlim : Tendsto r atTop (nhds 0) := by
    simpa [r] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const R
  have htrue := spatial_ball_average_tendsto_of_continuousAt f x hcont r hr hrlim hint
  have heq : L = f x := tendsto_nhds_unique hL htrue
  have hh := hrate 0
  rw [heq] at hh
  simpa [a, r, K, q, abs_sub_comm] using hh

/-- Generic spatial L¹ Campanato-to-Hölder leaf. The constant is chosen
before the function and its oscillation coefficient. All means are literal
integral averages, and the conclusion uses the supplied continuous function.
This is not a PDE oscillation producer or the full BLS Besov embedding. -/
theorem spatial_campanato_holder_exists
    (hd : 0 < d) (β : ℝ) (hβ : 0 < β) (_hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Space d → ℝ,
      ContinuousOn f (ball 0 1) → IntegrableOn f (ball 0 1) volume →
      ∀ M : ℝ, 0 ≤ M →
      (∀ x ∈ ball (0 : Space d) (1 / 2 : ℝ), ∀ r : ℝ,
        0 < r → r ≤ 1 / 4 →
        (∫ z in ball x r, |f z - (⨍ w in ball x r, f w ∂volume)| ∂volume)
          ≤ M * r ^ ((d : ℝ) + β)) →
      ∀ x ∈ ball (0 : Space d) (1 / 4 : ℝ),
      ∀ y ∈ ball (0 : Space d) (1 / 4 : ℝ),
        ‖x - y‖ ≤ 1 / 32 → |f x - f y| ≤ C * M * ‖x - y‖ ^ β := by
  let V : ℝ := (volume : Measure (Space d)).real (ball 0 1)
  let A : ℝ := 1 / (V * (1 / 2 : ℝ) ^ d) / (1 - (1 / 2 : ℝ) ^ β)
  let B : ℝ := (4 : ℝ) ^ ((d : ℝ) + β) / V
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hden : 0 < 1 - (1 / 2 : ℝ) ^ β :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨2 * A + 2 * B, by positivity, ?_⟩
  intro f hf hi M hM hosc x hx y hy hxy
  by_cases heq : x = y
  · subst y
    simp [Real.zero_rpow hβ.ne']
  let r : ℝ := ‖x - y‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  have hrsmall : r ≤ 1 / 32 := hxy
  have h4r : 0 < 4 * r := by positivity
  have h4small : 4 * r ≤ 1 / 4 := by linarith
  have hxhalf : x ∈ ball (0 : Space d) (1 / 2 : ℝ) :=
    (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hx
  have hyhalf : y ∈ ball (0 : Space d) (1 / 2 : ℝ) :=
    (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)) hy
  have hrquarter : r ≤ 1 / 4 := by linarith
  let ax : ℝ := ⨍ z in ball x r, f z ∂volume
  let ay : ℝ := ⨍ z in ball y r, f z ∂volume
  let b : ℝ := ⨍ z in ball x (4 * r), f z ∂volume
  have hxmean : |f x - ax| ≤ A * M * r ^ β := by
    have hh := spatial_campanato_value_mean_bound hd β hβ f hf hi M hM hosc
      x hxhalf r hr hrquarter
    convert hh using 1; dsimp [ax, A, V]; ring
  have hymean : |f y - ay| ≤ A * M * r ^ β := by
    have hh := spatial_campanato_value_mean_bound hd β hβ f hf hi M hM hosc
      y hyhalf r hr hrquarter
    convert hh using 1; dsimp [ay, A, V]; ring
  have hicommon : IntegrableOn f (ball x (4 * r)) volume :=
    hi.mono_set (spatial_campanato_ball_subset x hxhalf h4small)
  have hoscommon := hosc x hxhalf (4 * r) h4r h4small
  have hsubx : ball x r ⊆ ball x (4 * r) := ball_subset_ball (by linarith)
  have hsuby : ball y r ⊆ ball x (4 * r) := by
    apply ball_subset_ball'
    have hdist : dist y x = r := by
      change ‖y - x‖ = ‖x - y‖
      exact norm_sub_rev y x
    rw [hdist]
    linarith
  have hcoeff : 0 < r ^ d * V := mul_pos (pow_pos hr _) hV
  have hfactor : (r ^ d * V) * (B * M * r ^ β) =
      M * (4 * r) ^ ((d : ℝ) + β) := by
    dsimp [B]
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hr.le,
      Real.rpow_add hr, Real.rpow_natCast]
    field_simp [ne_of_gt hV]
  have hxcommon : |ax - b| ≤ B * M * r ^ β := by
    have hh := spatial_campanato_nested_means hd f x x r (4 * r) M β
      hr h4r hsubx hicommon hoscommon
    change (r ^ d * V) * |ax - b| ≤ _ at hh
    rw [← hfactor] at hh
    exact (mul_le_mul_iff_right₀ hcoeff).1 hh
  have hycommon : |ay - b| ≤ B * M * r ^ β := by
    have hh := spatial_campanato_nested_means hd f y x r (4 * r) M β
      hr h4r hsuby hicommon hoscommon
    change (r ^ d * V) * |ay - b| ≤ _ at hh
    rw [← hfactor] at hh
    exact (mul_le_mul_iff_right₀ hcoeff).1 hh
  have htri : |f x - f y| ≤ |f x - ax| + |ax - b| + |ay - b| + |f y - ay| := by
    calc
      _ = |((f x - ax) + (ax - b)) + ((b - ay) + (ay - f y))| := by
        congr 1
        ring
      _ ≤ |(f x - ax) + (ax - b)| + |(b - ay) + (ay - f y)| := abs_add_le _ _
      _ ≤ (|f x - ax| + |ax - b|) + (|b - ay| + |ay - f y|) :=
        add_le_add (abs_add_le _ _) (abs_add_le _ _)
      _ = _ := by rw [abs_sub_comm b ay, abs_sub_comm ay (f y)]; ring
  calc
    |f x - f y| ≤ |f x - ax| + |ax - b| + |ay - b| + |f y - ay| := htri
    _ ≤ A * M * r ^ β + B * M * r ^ β + B * M * r ^ β + A * M * r ^ β :=
      add_le_add (add_le_add (add_le_add hxmean hxcommon) hycommon) hymean
    _ = (2 * A + 2 * B) * M * ‖x - y‖ ^ β := by dsimp [r]; ring

end MathLeanDirichletHeatKernelBounds.Internal
