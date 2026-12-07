/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Finite annular decompositions of the public nonlocal tails. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set
open scoped ENNReal

variable {d : ℕ}

/-- The geometric annulus at index `j`. -/
def tailShell (x₀ : Space d) (r θ : ℝ) (j : ℕ) : Set (Space d) :=
  ball x₀ (θ ^ (j + 1) * r) \ ball x₀ (θ ^ j * r)

/-- The nonnegative mass of one annulus with the public tail kernel. -/
def tailShellIntegral (s : ℝ) (x₀ : Space d) (r θ : ℝ) (j : ℕ)
    (u : SpaceTime d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in tailShell x₀ r θ j,
    ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))

/-- The weighted mass of one annulus with the modified-tail kernel. -/
def modifiedTailShellIntegral (s σ : ℝ) (B : Set (Space d))
    (x₀ : Space d) (r θ : ℝ) (j : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in B ∩ tailShell x₀ r θ j,
    ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))

/-- The actual volume-normalized average of the absolute value on an annulus. -/
def tailShellAverage (x₀ : Space d) (r θ : ℝ) (j : ℕ)
    (u : SpaceTime d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  (∫⁻ y in tailShell x₀ r θ j, ENNReal.ofReal |u (t, y)|) /
    (volume : Measure (Space d)) (tailShell x₀ r θ j)

/-- Temporal Lᵖ norm of the public tail on the stated interval. -/
def tailTimeNorm (p : ℝ≥0∞) (I : Set ℝ) (s R : ℝ)
    (x₀ : Space d) (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => tail s R x₀ u t) p (volume.restrict I)

/-- Temporal Lᵖ norm of a true annular average. -/
def tailShellAverageTimeNorm (p : ℝ≥0∞) (I : Set ℝ)
    (x₀ : Space d) (r θ : ℝ) (j : ℕ)
    (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  eLpNorm (tailShellAverage x₀ r θ j u) p (volume.restrict I)

/-- Temporal Lᵖ norm of the modified tail on the same interval. -/
def modifiedTailTimeNorm (p : ℝ≥0∞) (I : Set ℝ) (s σ : ℝ)
    (B : Set (Space d)) (R : ℝ) (x₀ : Space d)
    (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun t => modifiedTail s σ B R x₀ u t) p (volume.restrict I)

/-- The last, possibly incomplete ordinary annulus. -/
def tailResidualIntegral (s : ℝ) (x₀ : Space d) (r θ R : ℝ) (N : ℕ)
    (u : SpaceTime d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in ball x₀ R \ ball x₀ (θ ^ N * r),
    ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))

/-- The last, possibly incomplete modified-tail annulus. -/
def modifiedTailResidualIntegral (s σ : ℝ) (B : Set (Space d))
    (x₀ : Space d) (r θ R : ℝ) (N : ℕ)
    (u : SpaceTime d → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in B ∩ (ball x₀ R \ ball x₀ (θ ^ N * r)),
    ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))

/-- Temporal norm of the remaining ordinary annular integral. -/
def tailResidualTimeNorm (p : ℝ≥0∞) (I : Set ℝ) (s : ℝ)
    (x₀ : Space d) (r θ R : ℝ) (N : ℕ) (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  eLpNorm (tailResidualIntegral s x₀ r θ R N u) p (volume.restrict I)

/-- Temporal norm of the remaining modified annular integral. -/
def modifiedTailResidualTimeNorm (p : ℝ≥0∞) (I : Set ℝ) (s σ : ℝ)
    (B : Set (Space d)) (x₀ : Space d) (r θ R : ℝ) (N : ℕ)
    (u : SpaceTime d → ℝ) : ℝ≥0∞ :=
  eLpNorm (modifiedTailResidualIntegral s σ B x₀ r θ R N u)
    p (volume.restrict I)

theorem measurable_tailResidualIntegral_time (s : ℝ) (x₀ : Space d)
    (r θ R : ℝ) (N : ℕ) {u : SpaceTime d → ℝ} (hu : Measurable u) :
    Measurable (tailResidualIntegral s x₀ r θ R N u) := by
  have hden : Measurable (fun z : SpaceTime d =>
      ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s)) := by fun_prop
  have hinner : Measurable (fun z : SpaceTime d =>
      ENNReal.ofReal (|u z| / ‖z.2 - x₀‖ ^ ((d : ℝ) + 2 * s))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu).div hden)
  exact Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d)).restrict
      (ball x₀ R \ ball x₀ (θ ^ N * r))) hinner

theorem measurable_modifiedTailResidualIntegral_time (s σ : ℝ)
    (B : Set (Space d)) (x₀ : Space d) (r θ R : ℝ) (N : ℕ)
    {u : SpaceTime d → ℝ} (hu : Measurable u) :
    Measurable (modifiedTailResidualIntegral s σ B x₀ r θ R N u) := by
  have hpow : Measurable (fun z : SpaceTime d =>
      ‖z.2 - x₀‖ ^ (-(d : ℝ) - 2 * s + σ)) := by fun_prop
  have hinner : Measurable (fun z : SpaceTime d =>
      ENNReal.ofReal (|u z| * ‖z.2 - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) :=
    ENNReal.measurable_ofReal.comp
      ((continuous_abs.measurable.comp hu).mul hpow)
  exact Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d)).restrict
      (B ∩ (ball x₀ R \ ball x₀ (θ ^ N * r)))) hinner

/-- Joint measurability gives measurable annular averages in time. -/
theorem measurable_tailShellAverage_time (x₀ : Space d) (r θ : ℝ) (j : ℕ)
    {u : SpaceTime d → ℝ} (hu : Measurable u) :
    Measurable (tailShellAverage x₀ r θ j u) := by
  have hinner : Measurable (fun z : SpaceTime d => ENNReal.ofReal |u z|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hu)
  have hmass := Measurable.lintegral_prod_right'
    (ν := (volume : Measure (Space d)).restrict (tailShell x₀ r θ j)) hinner
  exact hmass.div_const _

private theorem tailShell_inner_pos {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (j : ℕ) : 0 < θ ^ j * r := by positivity

private theorem tailShell_radii_lt {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (j : ℕ) : θ ^ j * r < θ ^ (j + 1) * r := by
  apply mul_lt_mul_of_pos_right _ hr
  rw [pow_succ]
  exact lt_mul_of_one_lt_right (pow_pos (by linarith : 0 < θ) _) hθ

/-- A genuine annular average reconstructs its mass, also for infinite mass. -/
theorem tailShellAverage_mul_volume (hd : 0 < d) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) (j : ℕ)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    tailShellAverage x₀ r θ j u t *
      (volume : Measure (Space d)) (tailShell x₀ r θ j) =
      ∫⁻ y in tailShell x₀ r θ j, ENNReal.ofReal |u (t, y)| := by
  have hi := tailShell_inner_pos hr hθ j
  have hlt := tailShell_radii_lt hr hθ j
  have hreal := annulus_volume_real_eq hd x₀ hi hlt.le
  have hpow : (θ ^ j * r) ^ d < (θ ^ (j + 1) * r) ^ d :=
    pow_lt_pow_left₀ hlt hi.le (Nat.ne_of_gt hd)
  have hpos : 0 < (volume : Measure (Space d)).real (tailShell x₀ r θ j) := by
    rw [tailShell, hreal]
    exact mul_pos (sub_pos.mpr hpow) (unit_ball_volume_real_pos hd)
  have hmeasure : (volume : Measure (Space d)) (tailShell x₀ r θ j) ≠ 0 := by
    intro h
    simp [Measure.real_def, h] at hpos
  have hfinite : (volume : Measure (Space d)) (tailShell x₀ r θ j) ≠ ∞ := by
    have hle : (volume : Measure (Space d)) (tailShell x₀ r θ j) ≤
        (volume : Measure (Space d)) (ball x₀ (θ ^ (j + 1) * r)) :=
      measure_mono sdiff_subset
    exact (lt_of_le_of_lt hle measure_ball_lt_top).ne
  exact ENNReal.div_mul_cancel hmeasure hfinite

private theorem annular_kernel_integral_le_mass (a : ℝ) (ha : 0 ≤ a)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (j : ℕ) (A : Set (Space d)) (hA : MeasurableSet A)
    (hAshell : A ⊆ tailShell x₀ r θ j)
    (u : SpaceTime d → ℝ) (t : ℝ) :
    (∫⁻ y in A, ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-a))) ≤
      ENNReal.ofReal ((θ ^ j * r) ^ (-a)) *
        (∫⁻ y in A, ENNReal.ofReal |u (t, y)|) := by
  have hi := tailShell_inner_pos hr hθ j
  rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hA] with y hy
  have hy' := hAshell hy
  have hdist : θ ^ j * r ≤ ‖y - x₀‖ := by
    have hn : ¬ ‖y - x₀‖ < θ ^ j * r := by
      simpa only [tailShell, mem_sdiff, mem_ball, dist_eq_norm] using hy'.2
    exact le_of_not_gt hn
  have hpow : ‖y - x₀‖ ^ (-a) ≤ (θ ^ j * r) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos hi hdist (neg_nonpos.mpr ha)
  have hreal := mul_le_mul_of_nonneg_left hpow (abs_nonneg (u (t, y)))
  rw [mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by simpa only [mul_comm] using hreal)

/-- Each ordinary annulus is controlled by its actual average and the
dimensional volume of the annulus. -/
theorem tailShellIntegral_le_average (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (j : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) :
    tailShellIntegral s x₀ r θ j u t ≤
      ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
        (volume : Measure (Space d)) (tailShell x₀ r θ j) *
          tailShellAverage x₀ r θ j u t := by
  have ha : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have hbase := annular_kernel_integral_le_mass ((d : ℝ) + 2 * s) ha
    x₀ hr hθ j (tailShell x₀ r θ j) (measurableSet_ball.diff measurableSet_ball)
    (Subset.rfl) u t
  have hpoint (y : Space d) (hy : y ∈ tailShell x₀ r θ j) :
      ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s)) =
        ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) := by
    have hi := tailShell_inner_pos hr hθ j
    have hdist : 0 < ‖y - x₀‖ := by
      have hn : ¬ ‖y - x₀‖ < θ ^ j * r := by
        simpa only [tailShell, mem_sdiff, mem_ball, dist_eq_norm] using hy.2
      exact lt_of_lt_of_le hi (le_of_not_gt hn)
    congr 1
    rw [Real.rpow_neg hdist.le]
    ring
  have heq : tailShellIntegral s x₀ r θ j u t =
      ∫⁻ y in tailShell x₀ r θ j,
        ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-((d : ℝ) + 2 * s))) := by
    unfold tailShellIntegral
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
    exact hpoint y hy
  rw [heq]
  calc
    _ ≤ _ := hbase
    _ = ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
        ((volume : Measure (Space d)) (tailShell x₀ r θ j) *
          tailShellAverage x₀ r θ j u t) := by
          rw [← tailShellAverage_mul_volume hd x₀ hr hθ j u t]
          ac_rfl
    _ = _ := by ac_rfl

private theorem ball_geometric_mono (x₀ : Space d) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : 1 ≤ θ) (j : ℕ) :
    ball x₀ (θ ^ j * r) ⊆ ball x₀ (θ ^ (j + 1) * r) := by
  apply ball_subset_ball
  gcongr
  exact Nat.le_succ j

private theorem geometric_shell_coefficient (a : ℝ) (r θ : ℝ)
    (hr : 0 < r) (hθ : 0 < θ) (j : ℕ) :
    r ^ a * (θ ^ j * r) ^ (-((d : ℝ) + a)) *
        (θ ^ (j + 1) * r) ^ d =
      θ ^ (d : ℝ) * θ ^ (-(a * (j : ℝ))) := by
  have hj : 0 < θ ^ j := pow_pos hθ _
  have hbase : 0 < θ ^ j * r := mul_pos hj hr
  have houter : θ ^ (j + 1) * r = θ * (θ ^ j * r) := by
    rw [pow_succ]
    ring
  rw [houter, ← Real.rpow_natCast (θ * (θ ^ j * r)) d,
    Real.mul_rpow (le_of_lt hθ) (le_of_lt hbase),
    show -((d : ℝ) + a) = -(d : ℝ) + -a by ring,
    Real.rpow_add hbase, Real.rpow_neg hbase.le,
    Real.rpow_neg hbase.le]
  have hbasepow : (θ ^ j * r) ^ (d : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos hbase _).ne'
  have hsplit : (θ ^ j * r) ^ a = (θ ^ j) ^ a * r ^ a :=
    Real.mul_rpow hj.le hr.le
  rw [hsplit]
  have htheta : (θ ^ j) ^ a ≠ 0 :=
    (Real.rpow_pos_of_pos hj _).ne'
  have hrpow : r ^ a ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
  rw [show -(a * (j : ℝ)) = (j : ℝ) * -a by ring,
    Real.rpow_mul hθ.le, Real.rpow_natCast θ j, Real.rpow_neg hj.le]
  field_simp

/-- Annular volume converts a kernel of order `d+a` to weight `θ^(-aj)`. -/
theorem annular_coefficient_le (hd : 0 < d) (a : ℝ)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) (j : ℕ) :
    ENNReal.ofReal (r ^ a) *
        ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + a))) *
          (volume : Measure (Space d)) (tailShell x₀ r θ j) ≤
      ENNReal.ofReal (θ ^ (-(a * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) := by
  have hi := tailShell_inner_pos hr hθ j
  have ho : 0 < θ ^ (j + 1) * r := by positivity
  have hvolume : (volume : Measure (Space d)) (tailShell x₀ r θ j) ≤
      ENNReal.ofReal ((θ ^ (j + 1) * r) ^ d) *
        (volume : Measure (Space d)) (ball 0 1) := by
    exact annulus_volume_le_radius_pow hd x₀ (θ ^ j * r) ho
  calc
    _ ≤ ENNReal.ofReal (r ^ a) *
        ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + a))) *
          (ENNReal.ofReal ((θ ^ (j + 1) * r) ^ d) *
            (volume : Measure (Space d)) (ball 0 1)) := by
              gcongr
    _ = _ := by
      have hreal := geometric_shell_coefficient (d := d) a r θ hr (by linarith) j
      have h1 : 0 ≤ r ^ a := (Real.rpow_pos_of_pos hr _).le
      have h2 : 0 ≤ (θ ^ j * r) ^ (-((d : ℝ) + a)) :=
        (Real.rpow_pos_of_pos hi _).le
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h1,
        ← ENNReal.ofReal_mul (mul_nonneg h1 h2), hreal,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith : 0 ≤ θ) _)]
      ac_rfl

/-- Ordinary-tail specialization of the geometric annular coefficient. -/
theorem tail_shell_coefficient_le (hd : 0 < d) (s : ℝ) (_hs : 0 < s)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) (j : ℕ) :
    ENNReal.ofReal (r ^ (2 * s)) *
        ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
          (volume : Measure (Space d)) (tailShell x₀ r θ j) ≤
      ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) :=
  annular_coefficient_le hd (2 * s) x₀ hr hθ j

/-- Exact splitting of a nonnegative integral into a geometric finite family of
annuli and the remaining exterior. -/
theorem lintegral_geometric_annuli (x₀ : Space d) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ) (f : Space d → ℝ≥0∞) :
    ∫⁻ y in (ball x₀ r)ᶜ, f y =
      (∑ j ∈ Finset.range N, ∫⁻ y in tailShell x₀ r θ j, f y) +
        ∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ, f y := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit :
        (∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ ∩ ball x₀ (θ ^ (N + 1) * r), f y) +
          (∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ \ ball x₀ (θ ^ (N + 1) * r), f y) =
          ∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ, f y :=
      lintegral_inter_add_sdiff f _ measurableSet_ball
    have hsubset := ball_geometric_mono x₀ hr hθ N
    have hleft : (ball x₀ (θ ^ N * r))ᶜ ∩ ball x₀ (θ ^ (N + 1) * r) =
        tailShell x₀ r θ N := by
      ext y; simp only [tailShell, mem_inter_iff, mem_compl_iff, mem_sdiff]
      tauto
    have hright : (ball x₀ (θ ^ N * r))ᶜ \ ball x₀ (θ ^ (N + 1) * r) =
        (ball x₀ (θ ^ (N + 1) * r))ᶜ := by
      ext y; simp only [mem_sdiff, mem_compl_iff]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨fun hy => h (hsubset hy), h⟩
    rw [hleft, hright] at hsplit
    rw [ih, ← hsplit, Finset.sum_range_succ]
    ac_rfl

/-- A nongeometric outer cutoff leaves one explicitly identified residual annulus. -/
theorem lintegral_geometric_annuli_residual (x₀ : Space d) {r θ R : ℝ}
    (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ) (hR : θ ^ N * r ≤ R)
    (f : Space d → ℝ≥0∞) :
    ∫⁻ y in (ball x₀ r)ᶜ, f y =
      (∑ j ∈ Finset.range N, ∫⁻ y in tailShell x₀ r θ j, f y) +
        (∫⁻ y in ball x₀ R \ ball x₀ (θ ^ N * r), f y) +
          ∫⁻ y in (ball x₀ R)ᶜ, f y := by
  rw [lintegral_geometric_annuli x₀ hr hθ N]
  have hsplit :
      (∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ ∩ ball x₀ R, f y) +
        (∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ \ ball x₀ R, f y) =
          ∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ, f y :=
    lintegral_inter_add_sdiff f _ measurableSet_ball
  have hleft : (ball x₀ (θ ^ N * r))ᶜ ∩ ball x₀ R =
      ball x₀ R \ ball x₀ (θ ^ N * r) := by
    ext y; simp only [mem_inter_iff, mem_compl_iff, mem_sdiff]; tauto
  have hright : (ball x₀ (θ ^ N * r))ᶜ \ ball x₀ R = (ball x₀ R)ᶜ := by
    ext y; simp only [mem_sdiff, mem_compl_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun hy => h ((ball_subset_ball hR) hy), h⟩
  rw [hleft, hright] at hsplit
  rw [← hsplit]
  ac_rfl

/-- Restriction to a measurable spatial cutoff commutes with the finite split. -/
theorem lintegral_geometric_annuli_inter (B : Set (Space d)) (hB : MeasurableSet B)
    (x₀ : Space d)
    {r θ : ℝ} (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ)
    (f : Space d → ℝ≥0∞) :
    ∫⁻ y in B \ ball x₀ r, f y =
      (∑ j ∈ Finset.range N, ∫⁻ y in B ∩ tailShell x₀ r θ j, f y) +
        ∫⁻ y in B \ ball x₀ (θ ^ N * r), f y := by
  let g : Space d → ℝ≥0∞ := B.indicator f
  have hrestrict (A : Set (Space d)) :
      ∫⁻ y in A, g y = ∫⁻ y in B ∩ A, f y := by
    exact setLIntegral_indicator hB f
  have hsplit := lintegral_geometric_annuli x₀ hr hθ N g
  simp_rw [hrestrict] at hsplit
  simpa only [Set.sdiff_eq] using hsplit

/-- A cutoff region also admits a nongeometric final annulus. -/
theorem lintegral_geometric_annuli_inter_residual (B : Set (Space d))
    (hB : MeasurableSet B) (x₀ : Space d) {r θ R : ℝ}
    (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ) (hR : θ ^ N * r ≤ R)
    (f : Space d → ℝ≥0∞) :
    ∫⁻ y in B \ ball x₀ r, f y =
      (∑ j ∈ Finset.range N, ∫⁻ y in B ∩ tailShell x₀ r θ j, f y) +
        (∫⁻ y in B ∩ (ball x₀ R \ ball x₀ (θ ^ N * r)), f y) +
          ∫⁻ y in B \ ball x₀ R, f y := by
  let g : Space d → ℝ≥0∞ := B.indicator f
  have hrestrict (A : Set (Space d)) :
      ∫⁻ y in A, g y = ∫⁻ y in B ∩ A, f y :=
    setLIntegral_indicator hB f
  have hsplit := lintegral_geometric_annuli_residual x₀ hr hθ N hR g
  simp_rw [hrestrict] at hsplit
  simpa only [Set.sdiff_eq] using hsplit

/-- The public tail has an exact annular decomposition before kernel comparison. -/
theorem tail_eq_geometric_shells (s : ℝ) (x₀ : Space d) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s r x₀ u t =
      ENNReal.ofReal (r ^ (2 * s)) *
        (∑ j ∈ Finset.range N, tailShellIntegral s x₀ r θ j u t) +
      ENNReal.ofReal (r ^ (2 * s)) *
        (∫⁻ y in (ball x₀ (θ ^ N * r))ᶜ,
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
  unfold tail
  rw [lintegral_geometric_annuli x₀ hr hθ N]
  rw [mul_add]
  rfl

/-- The residual annulus for an arbitrary outer radius appears explicitly. -/
theorem tail_eq_geometric_shells_residual (s : ℝ) (x₀ : Space d)
    {r θ R : ℝ} (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ)
    (hR : θ ^ N * r ≤ R) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s r x₀ u t =
      ENNReal.ofReal (r ^ (2 * s)) *
        (∑ j ∈ Finset.range N, tailShellIntegral s x₀ r θ j u t) +
      ENNReal.ofReal (r ^ (2 * s)) *
        (∫⁻ y in ball x₀ R \ ball x₀ (θ ^ N * r),
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) +
      ENNReal.ofReal (r ^ (2 * s)) *
        (∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) := by
  unfold tail
  rw [lintegral_geometric_annuli_residual x₀ hr hθ N hR]
  rw [mul_add, mul_add]
  rfl

/-- The modified tail has the same exact finite decomposition on its cutoff set. -/
theorem modifiedTail_eq_geometric_shells (s σ : ℝ) (B : Set (Space d))
    (hB : MeasurableSet B) (x₀ : Space d) {r θ : ℝ}
    (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B r x₀ u t =
      ENNReal.ofReal (r ^ (2 * s - σ)) *
        (∑ j ∈ Finset.range N, modifiedTailShellIntegral s σ B x₀ r θ j u t) +
      ENNReal.ofReal (r ^ (2 * s - σ)) *
        (∫⁻ y in B \ ball x₀ (θ ^ N * r),
          ENNReal.ofReal (|u (t, y)| *
            ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) := by
  unfold modifiedTail
  rw [lintegral_geometric_annuli_inter B hB x₀ hr hθ N]
  rw [mul_add]
  rfl

/-- Exact modified-tail splitting with an arbitrary outer cutoff. -/
theorem modifiedTail_eq_geometric_shells_residual (s σ : ℝ)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ R : ℝ} (hr : 0 ≤ r) (hθ : 1 ≤ θ) (N : ℕ)
    (hR : θ ^ N * r ≤ R) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B r x₀ u t =
      ENNReal.ofReal (r ^ (2 * s - σ)) *
        (∑ j ∈ Finset.range N, modifiedTailShellIntegral s σ B x₀ r θ j u t) +
      ENNReal.ofReal (r ^ (2 * s - σ)) *
        (∫⁻ y in B ∩ (ball x₀ R \ ball x₀ (θ ^ N * r)),
          ENNReal.ofReal (|u (t, y)| *
            ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) +
      ENNReal.ofReal (r ^ (2 * s - σ)) *
        (∫⁻ y in B \ ball x₀ R,
          ENNReal.ofReal (|u (t, y)| *
            ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) := by
  unfold modifiedTail
  rw [lintegral_geometric_annuli_inter_residual B hB x₀ hr hθ N hR]
  rw [mul_add, mul_add]
  rfl

private theorem tail_far_rescale (s r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    ENNReal.ofReal (r ^ (2 * s)) *
        (∫⁻ y in (ball x₀ R)ᶜ,
          ENNReal.ofReal (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) =
      ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t := by
  have hpow : (r / R) ^ (2 * s) * R ^ (2 * s) = r ^ (2 * s) := by
    rw [Real.div_rpow hr.le hR.le]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'
  rw [tail, ← mul_assoc, ← ENNReal.ofReal_mul
    (Real.rpow_nonneg (div_nonneg hr.le hR.le) _), hpow]

/-- Finite annular tail bound with true annular averages and a pure far tail.
All quantities are extended nonnegative, so no hidden finiteness assumption is used. -/
theorem tail_le_geometric_annular_averages (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s r x₀ u t ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverage x₀ r θ j u t) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) *
          tail s (θ ^ N * r) x₀ u t := by
  rw [tail_eq_geometric_shells s x₀ hr.le hθ.le N u t,
    Finset.mul_sum]
  have hR : 0 < θ ^ N * r := by positivity
  rw [tail_far_rescale s r (θ ^ N * r) hr hR x₀ u t]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  calc
    ENNReal.ofReal (r ^ (2 * s)) * tailShellIntegral s x₀ r θ j u t ≤
      ENNReal.ofReal (r ^ (2 * s)) *
        (ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
          (volume : Measure (Space d)) (tailShell x₀ r θ j) *
            tailShellAverage x₀ r θ j u t) := by
              gcongr
              exact tailShellIntegral_le_average hd s hs x₀ hr hθ j u t
    _ ≤ _ := by
      calc
        _ = (ENNReal.ofReal (r ^ (2 * s)) *
            ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
              (volume : Measure (Space d)) (tailShell x₀ r θ j)) *
                tailShellAverage x₀ r θ j u t := by ac_rfl
        _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (tail_shell_coefficient_le hd s hs x₀ hr hθ j) (by simp)

/-- A modified-tail annulus is controlled by the same annular average, with
the kernel order lowered by `σ`. -/
theorem modifiedTailShellIntegral_le_average (hd : 0 < d) (s σ : ℝ)
    (hs : 0 < s) (_hσ : 0 ≤ σ) (hσs : σ < s)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (j : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTailShellIntegral s σ B x₀ r θ j u t ≤
      ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + (2 * s - σ)))) *
        (volume : Measure (Space d)) (tailShell x₀ r θ j) *
          tailShellAverage x₀ r θ j u t := by
  have ha : 0 ≤ (d : ℝ) + (2 * s - σ) := by
    have : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
    linarith
  have hAshell : B ∩ tailShell x₀ r θ j ⊆ tailShell x₀ r θ j := inter_subset_right
  have hbase := annular_kernel_integral_le_mass ((d : ℝ) + (2 * s - σ)) ha
    x₀ hr hθ j (B ∩ tailShell x₀ r θ j)
    (hB.inter (measurableSet_ball.diff measurableSet_ball)) hAshell u t
  have heq : modifiedTailShellIntegral s σ B x₀ r θ j u t =
      ∫⁻ y in B ∩ tailShell x₀ r θ j,
        ENNReal.ofReal (|u (t, y)| * ‖y - x₀‖ ^ (-((d : ℝ) + (2 * s - σ)))) := by
    unfold modifiedTailShellIntegral
    have he : -(d : ℝ) - 2 * s + σ = -((d : ℝ) + (2 * s - σ)) := by ring
    rw [he]
  rw [heq]
  calc
    _ ≤ ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + (2 * s - σ)))) *
      (∫⁻ y in B ∩ tailShell x₀ r θ j, ENNReal.ofReal |u (t, y)|) := hbase
    _ ≤ ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + (2 * s - σ)))) *
      (∫⁻ y in tailShell x₀ r θ j, ENNReal.ofReal |u (t, y)|) := by
        gcongr
    _ = _ := by
      rw [← tailShellAverage_mul_volume hd x₀ hr hθ j u t]
      ac_rfl

private theorem modifiedTail_far_rescale (s σ r R : ℝ) (hr : 0 < r) (hR : 0 < R)
    (B : Set (Space d)) (x₀ : Space d) (u : SpaceTime d → ℝ) (t : ℝ) :
    ENNReal.ofReal (r ^ (2 * s - σ)) *
        (∫⁻ y in B \ ball x₀ R,
          ENNReal.ofReal (|u (t, y)| *
            ‖y - x₀‖ ^ (-(d : ℝ) - 2 * s + σ))) =
      ENNReal.ofReal ((r / R) ^ (2 * s - σ)) *
        modifiedTail s σ B R x₀ u t := by
  have hpow : (r / R) ^ (2 * s - σ) * R ^ (2 * s - σ) = r ^ (2 * s - σ) := by
    rw [Real.div_rpow hr.le hR.le]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR _).ne'
  rw [modifiedTail, ← mul_assoc, ← ENNReal.ofReal_mul
    (Real.rpow_nonneg (div_nonneg hr.le hR.le) _), hpow]

/-- The modified-tail weights are `θ^(-(2s-σ)j)` on the same annular averages. -/
theorem modifiedTail_le_geometric_annular_averages (hd : 0 < d)
    (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B r x₀ u t ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverage x₀ r θ j u t) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)) *
          modifiedTail s σ B (θ ^ N * r) x₀ u t := by
  rw [modifiedTail_eq_geometric_shells s σ B hB x₀ hr.le hθ.le N u t,
    Finset.mul_sum]
  have hR : 0 < θ ^ N * r := by positivity
  rw [modifiedTail_far_rescale s σ r (θ ^ N * r) hr hR B x₀ u t]
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  calc
    ENNReal.ofReal (r ^ (2 * s - σ)) *
        modifiedTailShellIntegral s σ B x₀ r θ j u t ≤
      ENNReal.ofReal (r ^ (2 * s - σ)) *
        (ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + (2 * s - σ)))) *
          (volume : Measure (Space d)) (tailShell x₀ r θ j) *
            tailShellAverage x₀ r θ j u t) := by
              gcongr
              exact modifiedTailShellIntegral_le_average hd s σ hs hσ hσs B hB x₀ hr hθ j u t
    _ ≤ _ := by
      calc
        _ = (ENNReal.ofReal (r ^ (2 * s - σ)) *
            ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + (2 * s - σ)))) *
              (volume : Measure (Space d)) (tailShell x₀ r θ j)) *
                tailShellAverage x₀ r θ j u t := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (annular_coefficient_le hd (2 * s - σ) x₀ hr hθ j) (by simp)

/-- General outer radius: the final annulus is retained explicitly and the
far term is still the public tail at that outer radius. -/
theorem tail_le_geometric_annular_averages_residual (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (x₀ : Space d)
    {r θ R : ℝ} (hr : 0 < r) (hθ : 1 < θ) (N : ℕ)
    (hR : θ ^ N * r ≤ R) (u : SpaceTime d → ℝ) (t : ℝ) :
    tail s r x₀ u t ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverage x₀ r θ j u t) +
        ENNReal.ofReal (r ^ (2 * s)) * tailResidualIntegral s x₀ r θ R N u t +
          ENNReal.ofReal ((r / R) ^ (2 * s)) * tail s R x₀ u t := by
  have hRpos : 0 < R := lt_of_lt_of_le (tailShell_inner_pos hr hθ N) hR
  rw [tail_eq_geometric_shells_residual s x₀ hr.le hθ.le N hR u t,
    Finset.mul_sum, ← tailResidualIntegral]
  rw [tail_far_rescale s r R hr hRpos x₀ u t]
  apply add_le_add_left
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  calc
    ENNReal.ofReal (r ^ (2 * s)) * tailShellIntegral s x₀ r θ j u t ≤
      ENNReal.ofReal (r ^ (2 * s)) *
        (ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
          (volume : Measure (Space d)) (tailShell x₀ r θ j) *
            tailShellAverage x₀ r θ j u t) := by
              gcongr
              exact tailShellIntegral_le_average hd s hs x₀ hr hθ j u t
    _ ≤ _ := by
      calc
        _ = (ENNReal.ofReal (r ^ (2 * s)) *
            ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + 2 * s))) *
              (volume : Measure (Space d)) (tailShell x₀ r θ j)) *
                tailShellAverage x₀ r θ j u t := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (tail_shell_coefficient_le hd s hs x₀ hr hθ j) (by simp)

/-- Modified-tail version of the general-radius residual annulus. -/
theorem modifiedTail_le_geometric_annular_averages_residual (hd : 0 < d)
    (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ R : ℝ} (hr : 0 < r) (hθ : 1 < θ) (N : ℕ)
    (hR : θ ^ N * r ≤ R) (u : SpaceTime d → ℝ) (t : ℝ) :
    modifiedTail s σ B r x₀ u t ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverage x₀ r θ j u t) +
        ENNReal.ofReal (r ^ (2 * s - σ)) *
          modifiedTailResidualIntegral s σ B x₀ r θ R N u t +
          ENNReal.ofReal ((r / R) ^ (2 * s - σ)) *
            modifiedTail s σ B R x₀ u t := by
  have hRpos : 0 < R := lt_of_lt_of_le (tailShell_inner_pos hr hθ N) hR
  rw [modifiedTail_eq_geometric_shells_residual s σ B hB x₀ hr.le hθ.le N hR u t,
    Finset.mul_sum, ← modifiedTailResidualIntegral]
  rw [modifiedTail_far_rescale s σ r R hr hRpos B x₀ u t]
  apply add_le_add_left
  apply add_le_add_left
  apply Finset.sum_le_sum
  intro j hj
  calc
    ENNReal.ofReal (r ^ (2 * s - σ)) *
        modifiedTailShellIntegral s σ B x₀ r θ j u t ≤
      ENNReal.ofReal (r ^ (2 * s - σ)) *
        (ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + (2 * s - σ)))) *
          (volume : Measure (Space d)) (tailShell x₀ r θ j) *
            tailShellAverage x₀ r θ j u t) := by
              gcongr
              exact modifiedTailShellIntegral_le_average hd s σ hs hσ hσs B hB x₀ hr hθ j u t
    _ ≤ _ := by
      calc
        _ = (ENNReal.ofReal (r ^ (2 * s - σ)) *
            ENNReal.ofReal ((θ ^ j * r) ^ (-((d : ℝ) + (2 * s - σ)))) *
              (volume : Measure (Space d)) (tailShell x₀ r θ j)) *
                tailShellAverage x₀ r θ j u t := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (annular_coefficient_le hd (2 * s - σ) x₀ hr hθ j) (by simp)

private theorem eLpNorm_finite_annular_bound (p : ℝ≥0∞) (hp : 1 ≤ p)
    (I : Set ℝ) (N : ℕ) (F G : ℝ → ℝ≥0∞)
    (A : ℕ → ℝ → ℝ≥0∞) (w : ℕ → ℝ≥0∞) (c : ℝ≥0∞)
    (hF : Measurable F) (hA : ∀ j, Measurable (A j))
    (hG : Measurable G) (hw : ∀ j, w j ≠ ∞) (hc : c ≠ ∞)
    (hbound : ∀ t, F t ≤ (∑ j ∈ Finset.range N, w j * A j t) + c * G t) :
    eLpNorm F p (volume.restrict I) ≤
      (∑ j ∈ Finset.range N,
        w j * eLpNorm (A j) p (volume.restrict I)) +
        c * eLpNorm G p (volume.restrict I) := by
  have hm : eLpNorm F p (volume.restrict I) ≤
      eLpNorm (fun t => (∑ j ∈ Finset.range N, w j * A j t) + c * G t)
        p (volume.restrict I) := by
    apply eLpNorm_mono_eNorm hF.aestronglyMeasurable
    intro t
    simpa only [eNorm_eq_self] using hbound t
  calc
    _ ≤ eLpNorm (fun t => (∑ j ∈ Finset.range N, w j * A j t) + c * G t)
        p (volume.restrict I) := hm
    _ ≤ eLpNorm (fun t => ∑ j ∈ Finset.range N, w j * A j t)
          p (volume.restrict I) +
        eLpNorm (fun t => c * G t) p (volume.restrict I) :=
      eLpNorm_add_le hp
    _ ≤ (∑ j ∈ Finset.range N,
        eLpNorm (fun t => w j * A j t) p (volume.restrict I)) +
        eLpNorm (fun t => c * G t) p (volume.restrict I) := by
          have hfun : (∑ j ∈ Finset.range N, fun t => w j * A j t) =
              (fun t => ∑ j ∈ Finset.range N, w j * A j t) := by
            funext t
            simp
          rw [← hfun]
          exact add_le_add_left
            (eLpNorm_sum_le (p := p) (μ := volume.restrict I)
              (f := fun j t => w j * A j t) (s := Finset.range N) hp) _
    _ = _ := by
      rw [eLpNorm_ennreal_const_mul _ p c hc G hG.aestronglyMeasurable]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact eLpNorm_ennreal_const_mul _ p (w j) (hw j) (A j)
        (hA j).aestronglyMeasurable

private theorem eLpNorm_finite_annular_residual_bound
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ) (N : ℕ)
    (F H G : ℝ → ℝ≥0∞) (A : ℕ → ℝ → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (k c : ℝ≥0∞)
    (hF : Measurable F) (hA : ∀ j, Measurable (A j))
    (hH : Measurable H) (hG : Measurable G)
    (hw : ∀ j, w j ≠ ∞) (hk : k ≠ ∞) (hc : c ≠ ∞)
    (hbound : ∀ t, F t ≤
      (∑ j ∈ Finset.range N, w j * A j t) + k * H t + c * G t) :
    eLpNorm F p (volume.restrict I) ≤
      (∑ j ∈ Finset.range N,
        w j * eLpNorm (A j) p (volume.restrict I)) +
        k * eLpNorm H p (volume.restrict I) +
          c * eLpNorm G p (volume.restrict I) := by
  have h := eLpNorm_finite_annular_bound p hp I N
    F (fun t => k * H t + c * G t) A w 1 hF hA
    ((measurable_const.mul hH).add (measurable_const.mul hG)) hw (by simp)
    (by intro t; simpa only [one_mul, add_assoc] using hbound t)
  have htri : eLpNorm (fun t => k * H t + c * G t)
      p (volume.restrict I) ≤
      k * eLpNorm H p (volume.restrict I) +
        c * eLpNorm G p (volume.restrict I) := by
    calc
      _ ≤ eLpNorm (fun t => k * H t) p (volume.restrict I) +
          eLpNorm (fun t => c * G t) p (volume.restrict I) :=
        eLpNorm_add_le hp
      _ = _ := by
        rw [eLpNorm_ennreal_const_mul _ p k hk H hH.aestronglyMeasurable,
          eLpNorm_ennreal_const_mul _ p c hc G hG.aestronglyMeasurable]
  have h' : eLpNorm F p (volume.restrict I) ≤
      (∑ j ∈ Finset.range N,
        w j * eLpNorm (A j) p (volume.restrict I)) +
          eLpNorm (fun t => k * H t + c * G t) p (volume.restrict I) := by
    simpa only [one_mul] using h
  simpa only [add_assoc] using h'.trans (add_le_add_right htri _)

/-- Finite Minkowski on one common interval preserves the temporal Lᵖ tail,
including the essential-supremum endpoint. -/
theorem tailTimeNorm_le_geometric_annular_averages (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    tailTimeNorm p I s r x₀ u ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j u) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) *
          tailTimeNorm p I s (θ ^ N * r) x₀ u := by
  have hweight (j : ℕ) :
      ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ := by finiteness
  have hfar : ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  simpa only [tailTimeNorm, tailShellAverageTimeNorm] using
    eLpNorm_finite_annular_bound p hp I N
      (fun t => tail s r x₀ u t)
      (fun t => tail s (θ ^ N * r) x₀ u t)
      (fun j => tailShellAverage x₀ r θ j u)
      (fun j => ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)))
      (ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)))
      (measurable_tail_time s r x₀ hu)
      (fun j => measurable_tailShellAverage_time x₀ r θ j hu)
      (measurable_tail_time s (θ ^ N * r) x₀ hu)
      hweight hfar
      (fun t => tail_le_geometric_annular_averages hd s hs x₀ hr hθ N u t)

/-- Intermediate-scale essential L∞ control is supplied separately. The far
tail remains an Lᵖ norm; this theorem contains no Lᵖ-to-L∞ inference. -/
theorem tailTimeNorm_le_of_intermediate_Linfty (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (I : Set ℝ) (_hI : (volume : Measure ℝ) I < ∞)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (M : ℕ → ℝ≥0∞)
    (hM : ∀ j ∈ Finset.range N,
      tailShellAverageTimeNorm ∞ I x₀ r θ j u ≤ M j) :
    tailTimeNorm p I s r x₀ u ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              (M j * ((volume : Measure ℝ) I ^ (1 / p.toReal)))) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) *
          tailTimeNorm p I s (θ ^ N * r) x₀ u := by
  have hbase := tailTimeNorm_le_geometric_annular_averages
    hd s hs p hp I x₀ hr hθ N u hu
  refine hbase.trans (add_le_add_left ?_ _)
  apply Finset.sum_le_sum
  intro j hj
  have hemb : tailShellAverageTimeNorm p I x₀ r θ j u ≤
      tailShellAverageTimeNorm ∞ I x₀ r θ j u *
        ((volume : Measure ℝ) I ^ (1 / p.toReal)) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := p) (q := ∞) le_top
      ((measurable_tailShellAverage_time x₀ r θ j hu).aestronglyMeasurable
        (μ := (volume : Measure ℝ).restrict I))
    simpa only [tailShellAverageTimeNorm, Measure.restrict_apply_univ,
      ENNReal.toReal_top, one_div, div_zero, sub_zero] using h
  have hmean : tailShellAverageTimeNorm p I x₀ r θ j u ≤
      M j * ((volume : Measure ℝ) I ^ (1 / p.toReal)) := by
    exact hemb.trans (mul_le_mul_of_nonneg_right (hM j hj) (by simp))
  exact mul_le_mul_of_nonneg_left hmean (by simp)

/-- The same finite Minkowski argument gives the modified-tail weights
`θ^(-(2s-σ)j)` on the stated common interval. -/
theorem modifiedTailTimeNorm_le_geometric_annular_averages (hd : 0 < d)
    (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (hu : Measurable u) :
    modifiedTailTimeNorm p I s σ B r x₀ u ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j u) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)) *
          modifiedTailTimeNorm p I s σ B (θ ^ N * r) x₀ u := by
  have hweight (j : ℕ) :
      ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ := by finiteness
  have hfar : ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  simpa only [modifiedTailTimeNorm, tailShellAverageTimeNorm] using
    eLpNorm_finite_annular_bound p hp I N
      (fun t => modifiedTail s σ B r x₀ u t)
      (fun t => modifiedTail s σ B (θ ^ N * r) x₀ u t)
      (fun j => tailShellAverage x₀ r θ j u)
      (fun j => ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)))
      (ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)))
      (measurable_modifiedTail_time s σ B r x₀ hu)
      (fun j => measurable_tailShellAverage_time x₀ r θ j hu)
      (measurable_modifiedTail_time s σ B (θ ^ N * r) x₀ hu)
      hweight hfar
      (fun t => modifiedTail_le_geometric_annular_averages
        hd s σ hs hσ hσs B hB x₀ hr hθ N u t)

/-- General-radius Lᵖ decomposition, with a separate norm for the residual
annulus and the public far-tail Lᵖ norm. -/
theorem tailTimeNorm_le_geometric_annular_averages_residual (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (x₀ : Space d) {r θ R : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (hR : θ ^ N * r ≤ R)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    tailTimeNorm p I s r x₀ u ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j u) +
        ENNReal.ofReal (r ^ (2 * s)) *
          tailResidualTimeNorm p I s x₀ r θ R N u +
          ENNReal.ofReal ((r / R) ^ (2 * s)) * tailTimeNorm p I s R x₀ u := by
  have hweight (j : ℕ) :
      ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ := by finiteness
  simpa only [tailTimeNorm, tailShellAverageTimeNorm, tailResidualTimeNorm] using
    eLpNorm_finite_annular_residual_bound p hp I N
      (fun t => tail s r x₀ u t)
      (tailResidualIntegral s x₀ r θ R N u)
      (fun t => tail s R x₀ u t)
      (fun j => tailShellAverage x₀ r θ j u)
      (fun j => ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)))
      (ENNReal.ofReal (r ^ (2 * s)))
      (ENNReal.ofReal ((r / R) ^ (2 * s)))
      (measurable_tail_time s r x₀ hu)
      (fun j => measurable_tailShellAverage_time x₀ r θ j hu)
      (measurable_tailResidualIntegral_time s x₀ r θ R N hu)
      (measurable_tail_time s R x₀ hu)
      hweight ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun t => tail_le_geometric_annular_averages_residual
        hd s hs x₀ hr hθ N hR u t)

/-- Modified-tail general-radius Lᵖ decomposition on the same interval. -/
theorem modifiedTailTimeNorm_le_geometric_annular_averages_residual (hd : 0 < d)
    (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ R : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (hR : θ ^ N * r ≤ R)
    (u : SpaceTime d → ℝ) (hu : Measurable u) :
    modifiedTailTimeNorm p I s σ B r x₀ u ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j u) +
        ENNReal.ofReal (r ^ (2 * s - σ)) *
          modifiedTailResidualTimeNorm p I s σ B x₀ r θ R N u +
          ENNReal.ofReal ((r / R) ^ (2 * s - σ)) *
            modifiedTailTimeNorm p I s σ B R x₀ u := by
  have hweight (j : ℕ) :
      ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ := by finiteness
  simpa only [modifiedTailTimeNorm, tailShellAverageTimeNorm,
    modifiedTailResidualTimeNorm] using
    eLpNorm_finite_annular_residual_bound p hp I N
      (fun t => modifiedTail s σ B r x₀ u t)
      (modifiedTailResidualIntegral s σ B x₀ r θ R N u)
      (fun t => modifiedTail s σ B R x₀ u t)
      (fun j => tailShellAverage x₀ r θ j u)
      (fun j => ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)))
      (ENNReal.ofReal (r ^ (2 * s - σ)))
      (ENNReal.ofReal ((r / R) ^ (2 * s - σ)))
      (measurable_modifiedTail_time s σ B r x₀ hu)
      (fun j => measurable_tailShellAverage_time x₀ r θ j hu)
      (measurable_modifiedTailResidualIntegral_time s σ B x₀ r θ R N hu)
      (measurable_modifiedTail_time s σ B R x₀ hu)
      hweight ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      (fun t => modifiedTail_le_geometric_annular_averages_residual
        hd s σ hs hσ hσs B hB x₀ hr hθ N hR u t)

/-- Subtracting a specified time-dependent spatial constant produces an
explicit extra far-tail term. -/
theorem tail_sub_timeConstant_le_geometric_annular_averages (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) (N : ℕ)
    (u : SpaceTime d → ℝ) (c : ℝ → ℝ) (hu : Measurable u) (t : ℝ) :
    tail s r x₀ (fun z => u z - c z.1) t ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverage x₀ r θ j (fun z => u z - c z.1) t) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) *
          (tail s (θ ^ N * r) x₀ u t +
            tail s (θ ^ N * r) x₀ (fun z => c z.1) t) := by
  have hgeom := tail_le_geometric_annular_averages hd s hs x₀ hr hθ N
    (fun z => u z - c z.1) t
  have hslice : Measurable (fun y : Space d => u (t, y)) := by fun_prop
  have hfar : tail s (θ ^ N * r) x₀ (fun z => u z - c z.1) t ≤
      tail s (θ ^ N * r) x₀ u t +
        tail s (θ ^ N * r) x₀ (fun z => c z.1) t := by
    have h := tail_add_le s (θ ^ N * r) x₀ t hslice
      (u := u) (v := fun z => -c z.1)
    have hneg : tail s (θ ^ N * r) x₀ (fun z => -c z.1) t =
        tail s (θ ^ N * r) x₀ (fun z => c z.1) t := by
      unfold tail
      congr 1
      apply lintegral_congr
      intro y
      simp only [abs_neg]
    simpa only [sub_eq_add_neg, hneg] using h
  exact hgeom.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hfar (by simp)) _)

/-- The Lᵖ far tail stays an Lᵖ quantity after subtracting a time-dependent
spatial constant; its own constant-tail norm is displayed separately. -/
theorem tailTimeNorm_sub_timeConstant_le_geometric_annular_averages (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (hu : Measurable u)
    (c : ℝ → ℝ) (hc : Measurable c) :
    tailTimeNorm p I s r x₀ (fun z => u z - c z.1) ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j (fun z => u z - c z.1)) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) *
          (tailTimeNorm p I s (θ ^ N * r) x₀ u +
            tailTimeNorm p I s (θ ^ N * r) x₀ (fun z => c z.1)) := by
  have hshift : Measurable (fun z : SpaceTime d => u z - c z.1) := by fun_prop
  have hF := measurable_tail_time s r x₀ hshift
  have hG := measurable_tail_time s (θ ^ N * r) x₀ hu
  have hC : Measurable (fun t => tail s (θ ^ N * r) x₀ (fun z => c z.1) t) :=
    measurable_tail_time s (θ ^ N * r) x₀ (by fun_prop)
  have hpoint (t : ℝ) :=
    tail_sub_timeConstant_le_geometric_annular_averages
      hd s hs x₀ hr hθ N u c hu t
  have hweight (j : ℕ) :
      ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ := by finiteness
  have hfar : ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hbound := eLpNorm_finite_annular_bound p hp I N
    (fun t => tail s r x₀ (fun z => u z - c z.1) t)
    (fun t => tail s (θ ^ N * r) x₀ u t +
      tail s (θ ^ N * r) x₀ (fun z => c z.1) t)
    (fun j => tailShellAverage x₀ r θ j (fun z => u z - c z.1))
    (fun j => ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
      (ENNReal.ofReal (θ ^ (d : ℝ)) *
        (volume : Measure (Space d)) (ball 0 1)))
    (ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)))
    hF (fun j => measurable_tailShellAverage_time x₀ r θ j hshift)
    (hG.add hC) hweight hfar hpoint
  have htriangle : eLpNorm (fun t => tail s (θ ^ N * r) x₀ u t +
      tail s (θ ^ N * r) x₀ (fun z => c z.1) t)
        p (volume.restrict I) ≤
      tailTimeNorm p I s (θ ^ N * r) x₀ u +
        tailTimeNorm p I s (θ ^ N * r) x₀ (fun z => c z.1) := by
    exact eLpNorm_add_le hp
  simpa only [tailTimeNorm, tailShellAverageTimeNorm] using hbound.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left htriangle (by simp)) _)

/-- A fixed scalar is the constant-in-time specialization. -/
theorem tailTimeNorm_sub_fixedConstant_le_geometric_annular_averages (hd : 0 < d)
    (s : ℝ) (hs : 0 < s) (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (x₀ : Space d) {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ)
    (N : ℕ) (u : SpaceTime d → ℝ) (hu : Measurable u) (c : ℝ) :
    tailTimeNorm p I s r x₀ (fun z => u z - c) ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-(2 * s * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j (fun z => u z - c)) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s)) *
          (tailTimeNorm p I s (θ ^ N * r) x₀ u +
            tailTimeNorm p I s (θ ^ N * r) x₀ (fun _ => c)) := by
  simpa only using tailTimeNorm_sub_timeConstant_le_geometric_annular_averages
    hd s hs p hp I x₀ hr hθ N u hu (fun _ => c) measurable_const

/-- The constant-tail term has the expected absolute-value factor at each time. -/
theorem tail_timeConstant (s R : ℝ) (x₀ : Space d) (c : ℝ → ℝ) (t : ℝ) :
    tail s R x₀ (fun z => c z.1) t =
      ENNReal.ofReal |c t| * tail s R x₀ (fun _ => 1) t := by
  have heq : tail s R x₀ (fun z => c z.1) t =
      tail s R x₀ (fun _ => c t) t := rfl
  rw [heq]
  simpa only [mul_one] using tail_smul s R (c t) x₀ (fun _ => 1) t

theorem modifiedTail_timeConstant (s σ : ℝ) (B : Set (Space d))
    (R : ℝ) (x₀ : Space d) (c : ℝ → ℝ) (t : ℝ) :
    modifiedTail s σ B R x₀ (fun z => c z.1) t =
      ENNReal.ofReal |c t| * modifiedTail s σ B R x₀ (fun _ => 1) t := by
  have heq : modifiedTail s σ B R x₀ (fun z => c z.1) t =
      modifiedTail s σ B R x₀ (fun _ => c t) t := rfl
  rw [heq]
  simpa only [mul_one] using modifiedTail_smul s σ (c t) B R x₀ (fun _ => 1) t

/-- Modified-tail subtraction keeps the constant contribution in the far
modified tail. -/
theorem modifiedTail_sub_timeConstant_le_geometric_annular_averages (hd : 0 < d)
    (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) (N : ℕ)
    (u : SpaceTime d → ℝ) (c : ℝ → ℝ) (hu : Measurable u) (t : ℝ) :
    modifiedTail s σ B r x₀ (fun z => u z - c z.1) t ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverage x₀ r θ j (fun z => u z - c z.1) t) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)) *
          (modifiedTail s σ B (θ ^ N * r) x₀ u t +
            modifiedTail s σ B (θ ^ N * r) x₀ (fun z => c z.1) t) := by
  have hgeom := modifiedTail_le_geometric_annular_averages
    hd s σ hs hσ hσs B hB x₀ hr hθ N (fun z => u z - c z.1) t
  have hslice : Measurable (fun y : Space d => u (t, y)) := by fun_prop
  have hfar : modifiedTail s σ B (θ ^ N * r) x₀ (fun z => u z - c z.1) t ≤
      modifiedTail s σ B (θ ^ N * r) x₀ u t +
        modifiedTail s σ B (θ ^ N * r) x₀ (fun z => c z.1) t := by
    have h := modifiedTail_add_le s σ B (θ ^ N * r) x₀ t hslice
      (u := u) (v := fun z => -c z.1)
    have hneg : modifiedTail s σ B (θ ^ N * r) x₀ (fun z => -c z.1) t =
        modifiedTail s σ B (θ ^ N * r) x₀ (fun z => c z.1) t := by
      unfold modifiedTail
      congr 1
      apply lintegral_congr
      intro y
      simp only [abs_neg]
    simpa only [sub_eq_add_neg, hneg] using h
  exact hgeom.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hfar (by simp)) _)

/-- Temporal Lᵖ version of the modified-tail constant subtraction. -/
theorem modifiedTailTimeNorm_sub_timeConstant_le_geometric_annular_averages (hd : 0 < d)
    (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) (N : ℕ)
    (u : SpaceTime d → ℝ) (hu : Measurable u)
    (c : ℝ → ℝ) (hc : Measurable c) :
    modifiedTailTimeNorm p I s σ B r x₀ (fun z => u z - c z.1) ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j (fun z => u z - c z.1)) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)) *
          (modifiedTailTimeNorm p I s σ B (θ ^ N * r) x₀ u +
            modifiedTailTimeNorm p I s σ B (θ ^ N * r) x₀ (fun z => c z.1)) := by
  have hshift : Measurable (fun z : SpaceTime d => u z - c z.1) := by fun_prop
  have hF := measurable_modifiedTail_time s σ B r x₀ hshift
  have hG := measurable_modifiedTail_time s σ B (θ ^ N * r) x₀ hu
  have hC : Measurable (fun t => modifiedTail s σ B (θ ^ N * r) x₀ (fun z => c z.1) t) :=
    measurable_modifiedTail_time s σ B (θ ^ N * r) x₀ (by fun_prop)
  have hweight (j : ℕ) :
      ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
        (ENNReal.ofReal (θ ^ (d : ℝ)) *
          (volume : Measure (Space d)) (ball 0 1)) ≠ ∞ := by finiteness
  have hfar : ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)) ≠ ∞ :=
    ENNReal.ofReal_ne_top
  have hbound := eLpNorm_finite_annular_bound p hp I N
    (fun t => modifiedTail s σ B r x₀ (fun z => u z - c z.1) t)
    (fun t => modifiedTail s σ B (θ ^ N * r) x₀ u t +
      modifiedTail s σ B (θ ^ N * r) x₀ (fun z => c z.1) t)
    (fun j => tailShellAverage x₀ r θ j (fun z => u z - c z.1))
    (fun j => ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
      (ENNReal.ofReal (θ ^ (d : ℝ)) *
        (volume : Measure (Space d)) (ball 0 1)))
    (ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)))
    hF (fun j => measurable_tailShellAverage_time x₀ r θ j hshift)
    (hG.add hC) hweight hfar
    (fun t => modifiedTail_sub_timeConstant_le_geometric_annular_averages
      hd s σ hs hσ hσs B hB x₀ hr hθ N u c hu t)
  have htriangle : eLpNorm (fun t => modifiedTail s σ B (θ ^ N * r) x₀ u t +
      modifiedTail s σ B (θ ^ N * r) x₀ (fun z => c z.1) t)
        p (volume.restrict I) ≤
      modifiedTailTimeNorm p I s σ B (θ ^ N * r) x₀ u +
        modifiedTailTimeNorm p I s σ B (θ ^ N * r) x₀ (fun z => c z.1) := by
    exact eLpNorm_add_le hp
  simpa only [modifiedTailTimeNorm, tailShellAverageTimeNorm] using
    hbound.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left htriangle (by simp)) _)

theorem modifiedTailTimeNorm_sub_fixedConstant_le_geometric_annular_averages
    (hd : 0 < d) (s σ : ℝ) (hs : 0 < s) (hσ : 0 ≤ σ) (hσs : σ < s)
    (p : ℝ≥0∞) (hp : 1 ≤ p) (I : Set ℝ)
    (B : Set (Space d)) (hB : MeasurableSet B) (x₀ : Space d)
    {r θ : ℝ} (hr : 0 < r) (hθ : 1 < θ) (N : ℕ)
    (u : SpaceTime d → ℝ) (hu : Measurable u) (c : ℝ) :
    modifiedTailTimeNorm p I s σ B r x₀ (fun z => u z - c) ≤
      (∑ j ∈ Finset.range N,
        ENNReal.ofReal (θ ^ (-((2 * s - σ) * (j : ℝ)))) *
          (ENNReal.ofReal (θ ^ (d : ℝ)) *
            (volume : Measure (Space d)) (ball 0 1)) *
              tailShellAverageTimeNorm p I x₀ r θ j (fun z => u z - c)) +
        ENNReal.ofReal ((r / (θ ^ N * r)) ^ (2 * s - σ)) *
          (modifiedTailTimeNorm p I s σ B (θ ^ N * r) x₀ u +
            modifiedTailTimeNorm p I s σ B (θ ^ N * r) x₀ (fun _ => c)) := by
  simpa only using modifiedTailTimeNorm_sub_timeConstant_le_geometric_annular_averages
    hd s σ hs hσ hσs p hp I B hB x₀ hr hθ N u hu (fun _ => c) measurable_const

end MathLeanDirichletHeatKernelBounds.Internal
