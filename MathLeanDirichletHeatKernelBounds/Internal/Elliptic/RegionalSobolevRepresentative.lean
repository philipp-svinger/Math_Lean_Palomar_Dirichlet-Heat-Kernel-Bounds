/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.FractionalPoincare
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OneDimensionalSourceCoordinates
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SpatialCampanatoLinear
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.SpatialCampanatoHolder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local Hölder representatives from one finite regional fractional energy. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {d : ℕ}

/-- The coefficient in the linear oscillation estimate on subballs. -/
private noncomputable def regionalOscillationBudget (d : ℕ) (s : ℝ) (E : ℝ≥0∞) : ℝ :=
  let V := (volume : Measure (Space d)).real (ball 0 1)
  V ^ (1 / 2 : ℝ) * Real.sqrt (((2 : ℝ) ^ ((d : ℝ) + 2 * s) / V) * E.toReal)

private theorem regionalOscillationBudget_nonneg (d : ℕ) (s : ℝ) (E : ℝ≥0∞) :
    0 ≤ regionalOscillationBudget d s E := by
  unfold regionalOscillationBudget
  exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.sqrt_nonneg _)

private theorem regional_ball_l1_oscillation (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {U : Set (Space d)} {f : Space d → ℝ} (hf : MemLocalEnergy s U U f)
    (x : Space d) {r : ℝ} (hr : 0 < r) (hsub : ball x r ⊆ U) :
    (∫ z in ball x r, |f z - (⨍ w in ball x r, f w)|) ≤
      regionalOscillationBudget d s (fractionalEnergy s U U f) *
        r ^ ((d : ℝ) + (s - (d : ℝ) / 2)) := by
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let P := (2 : ℝ) ^ ((d : ℝ) + 2 * s) / V
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hμ : volume.restrict (ball x r) ≤ volume.restrict U :=
    Measure.restrict_mono hsub le_rfl
  have hf2 := hf.2.1.mono_measure hμ
  have hEr := fractionalEnergy_mono s f hsub hsub
  have hEU : fractionalEnergy s U U f < ∞ := hf.2.2
  have hlocal : MemLocalEnergy s (ball x r) (ball x r) f :=
    ⟨hf2.aestronglyMeasurable.aemeasurable, hf2, hEr.trans_lt hEU⟩
  let A := Real.sqrt (P * (fractionalEnergy s U U f).toReal)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = P * (fractionalEnergy s U U f).toReal :=
    Real.sq_sqrt (mul_nonneg hP ENNReal.toReal_nonneg)
  have hosc :
      (∫ z in ball x r, (f z - (⨍ w in ball x r, f w)) ^ 2) ≤
        A ^ 2 * r ^ ((d : ℝ) + 2 * (s - (d : ℝ) / 2)) := by
    have hp := poincare_mean_ball hd hs x hr f hlocal
    have hE := ENNReal.toReal_mono hEU.ne hEr
    rw [hA2, show (d : ℝ) + 2 * (s - (d : ℝ) / 2) = 2 * s by ring]
    calc
      _ ≤ P * r ^ (2 * s) * (fractionalEnergy s (ball x r) (ball x r) f).toReal := hp
      _ ≤ P * r ^ (2 * s) * (fractionalEnergy s U U f).toReal :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hP (Real.rpow_nonneg hr.le _))
      _ = _ := by ring
  exact spatial_l1_oscillation_le_of_quadratic hd x hr hA f hf2 hosc

private theorem ball_ae_closedBall_of_posDim (hd : 0 < d) (x : Space d) (r : ℝ) :
    ball x r =ᵐ[(volume : Measure (Space d))] closedBall x r := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  have htop : (volume : Measure (Space d)) (closedBall x r) < ∞ := by
    calc
      (volume : Measure (Space d)) (closedBall x r) ≤
          (volume : Measure (Space d)) (ball x (r + 1)) :=
        measure_mono (closedBall_subset_ball (by linarith : r < r + 1))
      _ < ∞ := measure_ball_lt_top
  exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (by rw [Measure.addHaar_closedBall_eq_addHaar_ball
      (volume : Measure (Space d)) x r])
    measurableSet_ball.nullMeasurableSet htop.ne

/-- Lebesgue differentiation along shrinking open dyadic balls. -/
private theorem ae_tendsto_dyadic_openBall_average
    (hd : 0 < d) {R : ℝ} (hR : 0 < R) (f : Space d → ℝ)
    (hf : Integrable f volume) :
    ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto
        (fun n : ℕ => ⨍ y in ball x ((1 / 2 : ℝ) ^ n * R), f y ∂volume)
        atTop (𝓝 (f x)) := by
  let : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let δ : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * R
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ, zero_mul] using
      hpow.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => R) atTop (𝓝 R))
  have hδ : Tendsto δ atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hδ0, Filter.Eventually.of_forall fun n => ?_⟩
    change 0 < δ n
    exact mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) hR
  have hLoc : LocallyIntegrable f (volume : Measure (Space d)) :=
    hf.locallyIntegrable
  have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average
    (μ := (volume : Measure (Space d))) (f := f) hLoc (1 : ℝ)
  have hclosed :
      ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto
          (fun n : ℕ => ⨍ y in closedBall x (δ n), f y ∂volume)
          atTop (𝓝 (f x)) := by
    filter_upwards [hdiff] with x hx
    apply hx (fun _ : ℕ => x) δ hδ
    filter_upwards with n
    simp only [Metric.mem_closedBall, dist_self, one_mul]
    exact (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) n) hR).le
  filter_upwards [hclosed] with x hx
  have hseq :
      (fun n : ℕ => ⨍ y in ball x (δ n), f y ∂volume) =ᶠ[atTop]
        (fun n : ℕ => ⨍ y in closedBall x (δ n), f y ∂volume) := by
    filter_upwards with n
    exact setAverage_congr (ball_ae_closedBall_of_posDim hd x (δ n))
  exact Tendsto.congr' hseq.symm hx

/-- The dyadic mean comparison requires convergence to the value at the center.
Lebesgue differentiation supplies that convergence almost everywhere. -/
private theorem dyadic_value_mean_bound
    {d : ℕ} (hd : 0 < d) {β : ℝ} (hβ : 0 < β)
    (f : Space d → ℝ) (x : Space d)
    (R L : ℝ) (hR : 0 < R) (hL : 0 ≤ L) (hi : IntegrableOn f (ball x R) volume)
    (hOsc : ∀ r : ℝ, 0 < r → r ≤ R →
      (∫ y in ball x r, |f y - (⨍ z in ball x r, f z)|) ≤ L * r ^ ((d : ℝ) + β))
    (hTrue : Tendsto (fun n : ℕ => ⨍ y in ball x ((1 / 2 : ℝ) ^ n * R), f y)
      atTop (𝓝 (f x))) :
    |f x - (⨍ y in ball x R, f y)| ≤
      (L / (((volume : Measure (Space d)).real (ball (0 : Space d) 1)) * (1 / 2 : ℝ) ^ d)) *
        R ^ β / (1 - (1 / 2 : ℝ) ^ β) := by
  let V := (volume : Measure (Space d)).real (ball (0 : Space d) 1)
  have hV : 0 < V := unit_ball_volume_real_pos hd
  let r (n : ℕ) := (1 / 2 : ℝ) ^ n * R
  let a (n : ℕ) := ⨍ y in ball x (r n), f y
  let q := (1 / 2 : ℝ) ^ β
  let P := L / (V * (1 / 2 : ℝ) ^ d) * R ^ β
  have hq₀ : 0 ≤ q := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hq₁ : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hβ
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hr (n : ℕ) : 0 < r n := mul_pos (pow_pos (by norm_num) n) hR
  have hrR (n : ℕ) : r n ≤ R := mul_le_of_le_one_left hR.le
    (pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hInt (n : ℕ) : IntegrableOn f (ball x (r n)) volume :=
    hi.mono_set (ball_subset_ball (hrR n))
  have hScale (n : ℕ) : (r n) ^ β = q ^ n * R ^ β := by
    dsimp only [r, q]
    rw [Real.mul_rpow (pow_nonneg (by norm_num) _) hR.le,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    ring_nf
  have hDiff (n : ℕ) : |a (n + 1) - a n| ≤ P * q ^ n := by
    have hStep : r (n + 1) = (1 / 2 : ℝ) * r n := by dsimp only [r]; rw [pow_succ]; ring
    have hSub : r (n + 1) ≤ r n := by rw [hStep]; linarith only [hr n]
    have h := spatial_campanato_nested_means hd f x x (r (n + 1)) (r n) L β
      (hr _) (hr _) (ball_subset_ball hSub) (hInt n) (hOsc (r n) (hr n) (hrR n))
    change (r (n + 1) ^ d * V) * |a (n + 1) - a n| ≤ L * (r n) ^ ((d : ℝ) + β) at h
    have hEq : (r (n + 1) ^ d * V) * (L / (V * (1 / 2 : ℝ) ^ d) * (r n) ^ β) =
        L * (r n) ^ ((d : ℝ) + β) := by
      rw [hStep, mul_pow, Real.rpow_add (hr n), Real.rpow_natCast]
      field_simp [hV.ne', (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) d).ne']
    rw [← hEq] at h
    have h' := (mul_le_mul_iff_right₀ (mul_pos (pow_pos (hr _) _) hV)).1 h
    rw [hScale] at h'
    exact h'.trans_eq (by dsimp only [P]; ring)
  obtain ⟨b, hbLim, hb⟩ := geometric_increment_limit q P a hq₀ hq₁ hP hDiff
  have hbEq : b = f x := tendsto_nhds_unique hbLim hTrue
  have h := hb 0
  rw [hbEq] at h
  simpa [a, r, P, V, q, abs_sub_comm] using h

/-- Local L² mass and regional oscillation bound the essential height on the half ball. -/
private theorem regional_ae_height (hd : 0 < d) {s R : ℝ} (hs : 0 < s)
    (hsc : (d : ℝ) < 2 * s) (hR : 0 < R) (x₀ : Space d)
    (f : Space d → ℝ) (hf : MemLocalEnergy s (ball x₀ R) (ball x₀ R) f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᵐ x ∂volume.restrict (ball x₀ (R / 2)), |f x| ≤ A := by
  let U := ball x₀ R
  let ρ := R / 2
  let β := s - (d : ℝ) / 2
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let M := regionalOscillationBudget d s (fractionalEnergy s U U f)
  let g := U.indicator f
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hβ : 0 < β := by dsimp [β]; linarith only [hsc]
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hM : 0 ≤ M := regionalOscillationBudget_nonneg _ _ _
  have hq : 0 < 1 - (1 / 2 : ℝ) ^ β :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hβ)
  have hU : MeasurableSet U := measurableSet_ball
  have : IsFiniteMeasure ((volume : Measure (Space d)).restrict U) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf₁ : IntegrableOn f U volume := hf.2.1.integrable (by norm_num)
  have hg : Integrable g volume := (integrable_indicator_iff hU).mpr hf₁
  let N := ∫ z, |g z| ∂(volume : Measure (Space d))
  let D := M / (V * (1 / 2 : ℝ) ^ d) * ρ ^ β / (1 - (1 / 2 : ℝ) ^ β)
  refine ⟨D + (ρ ^ d * V)⁻¹ * N, ?_, ?_⟩
  · have hN : 0 ≤ N := integral_nonneg fun z => abs_nonneg (g z)
    dsimp only [D]
    positivity
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure (Space d)))
        (measurableSet_ball (x := x₀) (ε := ρ)),
      ae_restrict_of_ae (ae_tendsto_dyadic_openBall_average hd hρ g hg)] with x hx hdiff
    have hsmall (r : ℝ) (hr : r ≤ ρ) : ball x r ⊆ U := by
      apply ball_subset_ball'
      have hx' := mem_ball.mp hx
      dsimp only [ρ] at hr hx'
      linarith only [hr, hx']
    have hxu : x ∈ U := (hsmall ρ le_rfl) (mem_ball_self hρ)
    have hgx : g x = f x := indicator_of_mem hxu _
    have hmean (r : ℝ) (hr : r ≤ ρ) :
        (⨍ y in ball x r, g y) = ⨍ y in ball x r, f y := by
      rw [setAverage_eq, setAverage_eq]
      congr 1
      exact setIntegral_congr_fun measurableSet_ball
        (fun _ hy => indicator_of_mem (hsmall r hr hy) _)
    have hosc (r : ℝ) (hr : 0 < r) (hrr : r ≤ ρ) :
        (∫ y in ball x r, |g y - (⨍ z in ball x r, g z)|) ≤
          M * r ^ ((d : ℝ) + β) := by
      rw [hmean r hrr]
      calc
        _ = (∫ y in ball x r, |f y - (⨍ z in ball x r, f z)|) :=
          setIntegral_congr_fun measurableSet_ball
            (fun y hy => by rw [show g y = f y from indicator_of_mem (hsmall r hrr hy) _])
        _ ≤ _ := regional_ball_l1_oscillation hd hs hf x hr (hsmall r hrr)
    have hdiff' := dyadic_value_mean_bound hd hβ g x ρ M hρ hM hg.integrableOn hosc hdiff
    let a := ⨍ z in ball x ρ, g z
    have ha : |a| ≤ (ρ ^ d * V)⁻¹ * N := by
      dsimp only [a]
      rw [setAverage_eq, smul_eq_mul, ball_volume_real_eq_radius_pow hd x hρ, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (ρ ^ d * V)⁻¹)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (mul_nonneg (pow_nonneg hρ.le _) hV.le))
      calc
        _ ≤ (∫ z in ball x ρ, |g z|) := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (μ := volume.restrict (ball x ρ)) g)
        _ ≤ N := setIntegral_le_integral hg.abs (Eventually.of_forall fun z => abs_nonneg (g z))
    rw [← hgx]
    calc
      |g x| ≤ |g x - a| + |a| := by
        simpa only [sub_add_cancel] using abs_add_le (g x - a) a
      _ ≤ _ := add_le_add hdiff' ha

/-- A supplied essential height and one regional energy suffice for the local
Campanato representative. The coefficient is uniform in the center and profile. -/
theorem regional_sobolev_holder_representative_of_ae_bound
    (hd : 0 < d) {s R : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hsc : (d : ℝ) < 2 * s)
    (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x₀ : Space d) (f : Space d → ℝ) (A : ℝ),
      MemLocalEnergy s (ball x₀ R) (ball x₀ R) f → 0 ≤ A →
      (∀ᵐ x ∂volume.restrict (ball x₀ R), |f x| ≤ A) →
      ∃ w : ball x₀ (R / 4) → ℝ, Continuous w ∧
        (∀ᵐ x : ball x₀ (R / 4) ∂volume.comap Subtype.val, f x.val = w x) ∧
        ∀ x y, |w x - w y| ≤ C *
          (A + Real.sqrt (fractionalEnergy s (ball x₀ R) (ball x₀ R) f).toReal) *
          ‖x.val - y.val‖ ^ (s - (d : ℝ) / 2) := by
  let β := s - (d : ℝ) / 2
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let K := V ^ (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((d : ℝ) + 2 * s) / V)
  have hβ : 0 < β := by dsimp [β]; linarith only [hsc]
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hβ₁ : β < 1 := by dsimp [β]; linarith only [hs₁, hd']
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨C, hC, hrep⟩ :=
    bounded_spatial_campanato_linear_representative hd β hβ hβ₁ hR
      (show 0 < R / 4 by positivity) le_rfl
  refine ⟨C * (1 + K), by positivity, ?_⟩
  intro x₀ f A hf hA hbound
  let U := ball x₀ R
  let g := hf.1.mk f
  have hg : Measurable g := hf.1.measurable_mk
  have hfg : f =ᵐ[volume.restrict U] g := hf.1.ae_eq_mk
  have henergy : fractionalEnergy s U U f = fractionalEnergy s U U g :=
    fractionalEnergy_congr_ae_restrict s U U hfg
  have hgLocal : MemLocalEnergy s U U g :=
    ⟨hg.aemeasurable, (memLp_congr_ae hfg).mp hf.2.1, by rw [← henergy]; exact hf.2.2⟩
  let E := Real.sqrt (fractionalEnergy s U U f).toReal
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hM : regionalOscillationBudget d s (fractionalEnergy s U U g) = K * E := by
    rw [← henergy]
    dsimp only [regionalOscillationBudget, K, E]
    rw [Real.sqrt_mul (show 0 ≤ (2 : ℝ) ^ ((d : ℝ) + 2 * s) / V by positivity), ← mul_assoc]
  have hgbound : ∀ᵐ x ∂volume.restrict U, |g x| ≤ A + E := by
    filter_upwards [hfg, hbound] with x hx hb
    rw [← hx]
    exact hb.trans (le_add_of_nonneg_right hE)
  have hosc (y : Space d) (hy : y ∈ ball x₀ (R / 2)) (r : ℝ) (hr : 0 < r)
      (hrr : r ≤ R / 4) :
      (∫ z in ball y r, |g z - (⨍ w in ball y r, g w)|) ≤
        K * (A + E) * r ^ ((d : ℝ) + β) := by
    have hsub : ball y r ⊆ U := by
      apply ball_subset_ball'
      have hy' := mem_ball.mp hy
      linarith only [hy', hrr, hR]
    have h := regional_ball_l1_oscillation hd hs hgLocal y hr hsub
    rw [hM] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) hK)
      (Real.rpow_nonneg hr.le _))
  obtain ⟨w, hw, hae, hpair⟩ :=
    hrep x₀ g hg (A + E) K (add_nonneg hA hE) hK hgbound hosc
  refine ⟨w, hw, ?_, hpair⟩
  have hsub : ball x₀ (R / 4) ⊆ U := ball_subset_ball (by linarith only [hR])
  have hfg' := (ae_restrict_iff_subtype measurableSet_ball (p := fun x => f x = g x)).mp
    (ae_restrict_of_ae_restrict_of_subset hsub hfg)
  filter_upwards [hfg', hae] with x hx hy
  exact hx.trans hy

/-- The raw regional Sobolev profile has a Hölder representative on the
concentric eighth ball. The exponent is the supercritical Sobolev exponent. -/
theorem regional_sobolev_holder_representative
    (hd : 0 < d) {s R : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hsc : (d : ℝ) < 2 * s)
    (hR : 0 < R) (x₀ : Space d) (f : Space d → ℝ)
    (hf : MemLocalEnergy s (ball x₀ R) (ball x₀ R) f) :
    ∃ w : ball x₀ (R / 8) → ℝ, Continuous w ∧
      (∀ᵐ x : ball x₀ (R / 8) ∂volume.comap Subtype.val, f x.val = w x) ∧
      ∃ H : ℝ, 0 ≤ H ∧
        ∀ x y, |w x - w y| ≤ H * ‖x.val - y.val‖ ^ (s - (d : ℝ) / 2) := by
  obtain ⟨A, hA, hbound⟩ := regional_ae_height hd hs hsc hR x₀ f hf
  have hsub : ball x₀ (R / 2) ⊆ ball x₀ R := ball_subset_ball (by linarith only [hR])
  have hf2 := hf.2.1.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hf' : MemLocalEnergy s (ball x₀ (R / 2)) (ball x₀ (R / 2)) f :=
    ⟨hf2.aestronglyMeasurable.aemeasurable, hf2,
      (fractionalEnergy_mono s f hsub hsub).trans_lt hf.2.2⟩
  have hhalf : 0 < R / 2 := by positivity
  obtain ⟨C, hC, hrep⟩ :=
    regional_sobolev_holder_representative_of_ae_bound hd hs hs₁ hsc hhalf
  have heq : R / 2 / 4 = R / 8 := by ring
  rw [← heq]
  obtain ⟨w, hw, hae, hpair⟩ := hrep x₀ f A hf' hA hbound
  exact ⟨w, hw, hae, _, mul_nonneg hC.le (add_nonneg hA (Real.sqrt_nonneg _)), hpair⟩

/-- On a centered scalar interval the same regional integral gives a
representative across the origin with exponent `s - 1/2`. -/
theorem scalar_regional_sobolev_holder_representative
    {s R : ℝ} (hs : 1 / 2 < s) (hs₁ : s < 1) (hR : 0 < R)
    (v : ℝ → ℝ) (hv : MemLp v 2 (volume.restrict (Ioo (-R) R)))
    (hvE : (∫⁻ z in Ioo (-R) R ×ˢ Ioo (-R) R,
      ENNReal.ofReal ((v z.1 - v z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * s))) < ∞) :
    ∃ w : Ioo (-(R / 8)) (R / 8) → ℝ, Continuous w ∧
      (∀ᵐ x : Ioo (-(R / 8)) (R / 8) ∂volume.comap Subtype.val, v x.val = w x) ∧
      ∃ H : ℝ, 0 ≤ H ∧
        ∀ x y, |w x - w y| ≤ H * |x.val - y.val| ^ (s - 1 / 2) := by
  let u (x : Space 1) := v (x 0)
  let e (t : ℝ) := (PiLp.single 2 (0 : Fin 1) t : Space 1)
  let r := R / 8
  let B := ball (0 : Space 1) r
  let I := Ioo (-r) r
  have hu : MemLocalEnergy s (ball (0 : Space 1) R) (ball 0 R) u := by
    apply (one_dimensional_memLocalEnergy_iff_scalar s R u).mpr
    simpa only [u, PiLp.single_eq_same] using And.intro hv hvE
  have hs₀ : 0 < s := by linarith only [hs]
  have hsc : ((1 : ℕ) : ℝ) < 2 * s := by
    simpa only [Nat.cast_one] using (show (1 : ℝ) < 2 * s by linarith only [hs])
  obtain ⟨w, hw, hae, H, hH, hpair⟩ :=
    regional_sobolev_holder_representative (d := 1) (by decide) hs₀ hs₁ hsc hR 0 u hu
  have hIso : Isometry e := isometry_iff_dist_eq.mpr (fun x y => PiLp.dist_single_same ..)
  have hEmb : MeasurableEmbedding e := hIso.isClosedEmbedding.measurableEmbedding
  have hpre : e ⁻¹' B = I := by
    ext t
    change dist (e t) 0 < r ↔ t ∈ Ioo (-r) r
    dsimp only [e]
    rw [dist_zero_right, PiLp.norm_single, Real.norm_eq_abs, abs_lt, mem_Ioo]
  have hMP : MeasurePreserving e (volume.restrict I) (volume.restrict B) := by
    rw [← hpre]
    exact one_dimensional_coordinate_measurePreserving.2.restrict_preimage_emb hEmb B
  have heMem (t : ℝ) (ht : t ∈ I) : e t ∈ B := by
    change t ∈ e ⁻¹' B
    rwa [hpre]
  let j (t : I) : B := ⟨e t.val, heMem t.val t.property⟩
  have hj : Continuous j :=
    (hIso.continuous.comp continuous_subtypeVal).subtype_mk _
  refine ⟨w ∘ j, hw.comp hj, ?_, H, hH, ?_⟩
  · have hB : MeasurableSet B := measurableSet_ball
    have hI : MeasurableSet I := measurableSet_Ioo
    have haeB : ∀ᵐ x ∂volume.restrict B, ∀ hx : x ∈ B, u x = w ⟨x, hx⟩ := by
      apply (ae_restrict_iff_subtype hB).mpr
      filter_upwards [hae] with x hx
      intro hmem
      exact hx
    have haeI := (ae_restrict_iff_subtype hI).mp (hMP.quasiMeasurePreserving.ae haeB)
    filter_upwards [haeI] with t ht
    have hvw := ht (heMem t.val t.property)
    simpa only [Function.comp_apply, j, e, u, PiLp.single_eq_same] using hvw
  · intro x y
    have hdist : ‖e x.val - e y.val‖ = |x.val - y.val| := by
      rw [← dist_eq_norm, hIso.dist_eq, Real.dist_eq]
    have h := hpair (j x) (j y)
    simpa only [Function.comp_apply, j, Nat.cast_one, hdist] using h

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
