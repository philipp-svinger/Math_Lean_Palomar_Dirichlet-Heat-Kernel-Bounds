/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyMollification
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-! Density steps for the Gagliardo graph. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open Filter
open scoped ContDiff Topology

variable {d : ℕ}

/-- The spatial projection of the full Hˢ graph has dense range in whole-space L².
The approximants are smooth and compactly supported. -/
theorem Hs.toL2CLM_denseRange (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    DenseRange (Hs.toL2CLM (d := d) s) := by
  have hbase : Dense {f : Lp ℝ 2 (volume : Measure (Space d)) |
      ∃ g : Space d → ℝ, f =ᵐ[volume] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ENNReal) ≠ ⊤)
  apply Dense.mono _ hbase
  rintro f ⟨g, hfg, hgcompact, hgsmooth⟩
  let hg : MemHs s g := memHs_of_contDiff_compact hd hs0 hs1 g hgsmooth hgcompact
  refine ⟨Hs.ofMemHs s g hg, ?_⟩
  apply Lp.ext
  exact (Hs.ofMemHs_ae s g hg).trans hfg.symm

/-- A smooth compact function can be masked into any open set. The masks converge
pointwise on the open set and have a uniform pointwise L² majorant. -/
theorem exists_smoothCompact_open_masks (D : Set (Space d)) (hD : IsOpen D)
    (g : Space d → ℝ) (hgcompact : HasCompactSupport g)
    (hgsmooth : ContDiff ℝ ∞ g) :
    ∃ F : ℕ → Space d → ℝ,
      (∀ n, HasCompactSupport (F n) ∧ ContDiff ℝ ∞ (F n) ∧
        Function.support (F n) ⊆ D) ∧
      (∀ x ∈ D, Tendsto (fun n => F n x) atTop (𝓝 (g x))) ∧
      (∀ n x, |F n x - g x| ≤ |g x|) := by
  obtain ⟨φ, hφsupp, hφsmooth, hφrange⟩ :=
    hD.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  have hφnonneg (x : Space d) : 0 ≤ φ x := (hφrange (Set.mem_range_self x)).1
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ha_pos (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  let ψ (n : ℕ) (x : Space d) : ℝ := φ x / (φ x + a n)
  have hden (n : ℕ) (x : Space d) : φ x + a n ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (hφnonneg x) (ha_pos n))
  have hψsmooth (n : ℕ) : ContDiff ℝ ∞ (ψ n) := by
    change ContDiff ℝ ∞ (fun x => φ x / (φ x + a n))
    exact hφsmooth.div (hφsmooth.add contDiff_const) (hden n)
  let F (n : ℕ) (x : Space d) : ℝ := ψ n x * g x
  refine ⟨F, ?_, ?_, ?_⟩
  · intro n
    refine ⟨hgcompact.mul_left, (hψsmooth n).mul hgsmooth, ?_⟩
    intro x hx
    by_contra hxD
    have hφx : φ x = 0 := by
      apply Function.notMem_support.mp
      rw [hφsupp]
      exact hxD
    have hFx : F n x = 0 := by simp [F, ψ, hφx]
    exact hx hFx
  · intro x hx
    have hφx : φ x ≠ 0 := by
      rw [← hφsupp] at hx
      exact hx
    have hlim : Tendsto (fun n => a n) atTop (𝓝 (0 : ℝ)) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hψ : Tendsto (fun n => ψ n x) atTop (𝓝 (1 : ℝ)) := by
      have h := (tendsto_const_nhds (x := φ x)).div
        ((tendsto_const_nhds (x := φ x)).add hlim) (by simpa using hφx)
      convert h using 1; simp [hφx]
    convert hψ.mul_const (g x) using 1; simp
  · intro n x
    have hψ0 : 0 ≤ ψ n x :=
      div_nonneg (hφnonneg x)
        (le_of_lt (add_pos_of_nonneg_of_pos (hφnonneg x) (ha_pos n)))
    have hψ1 : ψ n x ≤ 1 := by
      apply (div_le_one (add_pos_of_nonneg_of_pos (hφnonneg x) (ha_pos n))).2
      linarith [ha_pos n]
    have hψabs : |ψ n x - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc
      |F n x - g x| = |ψ n x - 1| * |g x| := by rw [← abs_mul]; congr 1; dsimp [F]; ring
      _ ≤ |g x| := by nlinarith [abs_nonneg (g x)]

/-- The supported masks approximate a smooth compact function in the domain L² norm. -/
theorem exists_smoothCompact_open_masks_L2 (D : Set (Space d)) (hD : IsOpen D)
    (g : Space d → ℝ) (hgcompact : HasCompactSupport g)
    (hgsmooth : ContDiff ℝ ∞ g) :
    ∃ F : ℕ → Space d → ℝ,
      (∀ n, HasCompactSupport (F n) ∧ ContDiff ℝ ∞ (F n) ∧
        Function.support (F n) ⊆ D) ∧
      Tendsto (fun n => eLpNorm (F n - g) 2 (volume.restrict D)) atTop (𝓝 0) := by
  obtain ⟨F, hF, hpoint, hbound⟩ :=
    exists_smoothCompact_open_masks D hD g hgcompact hgsmooth
  let μ : Measure (Space d) := volume.restrict D
  have hgLp : MemLp g 2 μ := hgsmooth.continuous.memLp_of_hasCompactSupport hgcompact
  have hmeas (n : ℕ) : Measurable (fun x => ‖F n x - g x‖ₑ ^ (2 : ℝ)) := by
    exact (((hF n).2.1.continuous.measurable.sub hgsmooth.continuous.measurable).eNorm).pow_const _
  have hbound' (n : ℕ) :
      (fun x => ‖F n x - g x‖ₑ ^ (2 : ℝ)) ≤ᵐ[μ]
        (fun x => ‖g x‖ₑ ^ (2 : ℝ)) := by
    apply Filter.Eventually.of_forall
    intro x
    exact ENNReal.rpow_le_rpow
      (eNorm_le_iff_norm_le.mpr (by simpa [Real.norm_eq_abs] using hbound n x))
      (by norm_num)
  have hfinite : (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ≠ ⊤ := by
    exact ne_of_lt (by simpa using
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := (2 : ENNReal))
        (by norm_num) (by norm_num) (lt_top_iff_ne_top.mpr hgLp.eLpNorm_ne_top)))
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖F n x - g x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    apply ae_restrict_of_forall_mem hD.measurableSet
    intro x hx
    have hzero : Tendsto (fun n => F n x - g x) atTop (𝓝 (0 : ℝ)) := by
      simpa using (hpoint x hx).sub_const (g x)
    have he : Tendsto (fun n => ‖F n x - g x‖ₑ) atTop (𝓝 (0 : ENNReal)) := by
      simpa only [Function.comp_def, eNorm_zero] using
        (continuous_eNorm.tendsto (0 : ℝ)).comp hzero
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
      ((ENNReal.continuous_rpow_const (y := 2)).tendsto (0 : ENNReal)).comp he
  have hint := tendsto_lintegral_of_dominated_convergence
    (fun x => ‖g x‖ₑ ^ (2 : ℝ)) hmeas hbound' hfinite hlim
  refine ⟨F, hF, ?_⟩
  have hnorm (n : ℕ) : eLpNorm (F n - g) 2 μ =
      (∫⁻ x, ‖F n x - g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    apply eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    exact ((hF n).2.1.continuous.aestronglyMeasurable.sub
      hgsmooth.continuous.aestronglyMeasurable).restrict
  change Tendsto (fun n => eLpNorm (F n - g) 2 μ) atTop (𝓝 0)
  simp_rw [hnorm]
  have hint0 : Tendsto (fun n => ∫⁻ x, ‖F n x - g x‖ₑ ^ (2 : ℝ) ∂μ)
      atTop (𝓝 (0 : ENNReal)) := by simpa using hint
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ENNReal)).comp hint0

/-- The zero-exterior graph embeds densely in domain L² for every open domain. -/
theorem HsZero_toL2_denseRange (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) :
    DenseRange (HsZero.toL2DomainCLM (d := d) s D) := by
  let μ : Measure (Space d) := volume.restrict D
  have hbase : Dense {f : Lp ℝ 2 μ |
      ∃ g : Space d → ℝ, f =ᵐ[μ] g ∧
        HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff (by norm_num : (2 : ENNReal) ≠ ⊤)
  apply Dense.of_closure
  apply Dense.mono _ hbase
  rintro f ⟨g, hfg, hgcompact, hgsmooth⟩
  have hgLp : MemLp g 2 μ := hgsmooth.continuous.memLp_of_hasCompactSupport hgcompact
  have hfeq : f = hgLp.toLp g := Lp.ext
    (hfg.trans (MemLp.coeFn_toLp hgLp).symm)
  rw [hfeq]
  obtain ⟨F, hF, hlim⟩ :=
    exists_smoothCompact_open_masks_L2 D hD g hgcompact hgsmooth
  let hFLp (n : ℕ) : MemLp (F n) 2 μ :=
    ((hF n).2.1.continuous.memLp_of_hasCompactSupport (hF n).1)
  let u (n : ℕ) : HsZero d s D :=
    HsZero.ofSmoothCompact hd s hs0 hs1 D hD.measurableSet
      (F n) (hF n).2.1 (hF n).1 (hF n).2.2
  have hu (n : ℕ) : HsZero.toL2DomainCLM s D (u n) = (hFLp n).toLp (F n) := by
    apply Lp.ext
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (u n : Hs d s))).trans
      (((HsZero.ofSmoothCompact_ae hd s hs0 hs1 D hD.measurableSet
          (F n) (hF n).2.1 (hF n).1 (hF n).2.2).restrict).trans
        (MemLp.coeFn_toLp (hFLp n)).symm)
  have hLp : Tendsto (fun n => (hFLp n).toLp (F n)) atTop (𝓝 (hgLp.toLp g)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hFLp g hgLp).2 hlim
  change (hgLp.toLp g) ∈ closure (Set.range (HsZero.toL2DomainCLM (d := d) s D))
  apply mem_closure_of_tendsto (hLp.congr' (Filter.Eventually.of_forall fun n => (hu n).symm))
  exact Filter.Eventually.of_forall (fun n => Set.mem_range_self (u n))

/-- At radii at least one, the cutoff commutator kernel has a fixed integrable majorant. -/
theorem cutoffEnergyRadialMajorant_le_unit (s : ℝ) (R : ℝ) (hR : 1 ≤ R)
    (z : Space d) :
    cutoffEnergyRadialMajorant s R z ≤ compactEnergyRadialMajorant s z := by
  let r := ‖z‖
  let q := (d : ℝ) + 2 * s
  have hRpos : 0 < R := by linarith
  have hinv : ‖R⁻¹‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
    exact inv_le_one_of_one_le₀ hR
  by_cases hsmall : r < 1
  · have hnearR : z ∈ Metric.ball (0 : Space d) R := by
      simpa [Metric.mem_ball, r] using (lt_of_lt_of_le hsmall hR)
    have hnear1 : z ∈ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball, r] using hsmall
    have hsq : ‖R⁻¹‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (R⁻¹)]
    have hmul := mul_le_of_le_one_left
      (Real.rpow_nonneg (norm_nonneg z) (2 - (d : ℝ) - 2 * s)) hsq
    simpa [cutoffEnergyRadialMajorant, compactEnergyRadialMajorant,
      hnearR, hnear1] using hmul
  · have hfar1 : z ∉ Metric.ball (0 : Space d) 1 := by
      simpa [Metric.mem_ball, r] using hsmall
    by_cases hnearR : z ∈ Metric.ball (0 : Space d) R
    · have hrpos : 0 < r := by
        have : 1 ≤ r := le_of_not_gt hsmall
        linarith
      have hrle : r ≤ R := le_of_lt (by simpa [Metric.mem_ball, r] using hnearR)
      have hdiv : r / R ≤ 1 := (div_le_one hRpos).2 hrle
      have hdiv0 : 0 ≤ r / R := div_nonneg hrpos.le hRpos.le
      have hpow : (r / R) ^ 2 ≤ 1 := by nlinarith
      have hcore : ‖R⁻¹‖ ^ 2 * r ^ (2 - q) ≤ r ^ (-q) := calc
        ‖R⁻¹‖ ^ 2 * r ^ (2 - q) = (r / R) ^ 2 * r ^ (-q) := by
          rw [show 2 - q = 2 + -q by ring, Real.rpow_add hrpos,
            Real.rpow_two, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
          ring
        _ ≤ r ^ (-q) := by
          exact mul_le_of_le_one_left (Real.rpow_nonneg hrpos.le _) hpow
      have hcore' : ‖R⁻¹‖ ^ 2 * ‖z‖ ^ (2 - (d : ℝ) - 2 * s) ≤
          ‖z‖ ^ (-(d : ℝ) - 2 * s) := by
        rw [show 2 - (d : ℝ) - 2 * s = 2 - q by dsimp [q]; ring,
          show -(d : ℝ) - 2 * s = -q by dsimp [q]; ring]
        exact hcore
      simpa [cutoffEnergyRadialMajorant, compactEnergyRadialMajorant,
        hnearR, hfar1] using hcore'
    · simp [cutoffEnergyRadialMajorant, compactEnergyRadialMajorant,
        hnearR, hfar1]

/-- Expanding ball cutoffs eventually equal one at every fixed point. -/
theorem ballCutoff_atTop_one (x : Space d) :
    Tendsto (fun n : ℕ => ballCutoff (0 : Space d) ((n : ℝ) + 1)
      (by positivity : 0 < (n : ℝ) + 1) x) atTop (𝓝 1) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * ‖x‖ ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop (2 * ‖x‖))
  apply tendsto_const_nhds.congr' ?_
  filter_upwards [hlarge] with n hn
  symm
  apply ballCutoff_one
  simp only [Metric.mem_closedBall, dist_zero_right]
  linarith

/-- A single integrable profile dominates every large-radius truncated difference field. -/
theorem ballCutoff_gagliardo_sq_le_unit_majorant :
    ∃ C : NNReal, ∀ (s : ℝ) (n : ℕ) (v : Space d → ℝ) (x y : Space d),
      (gagliardoDifference s
        (fun z => ballCutoff (0 : Space d) ((n : ℝ) + 1)
          (by positivity : 0 < (n : ℝ) + 1) z * v z) (x, y)) ^ 2 ≤
      2 * (gagliardoDifference s v (x, y)) ^ 2 +
        2 * ((C : ℝ) ^ 2 + 1) * (v y) ^ 2 *
          compactEnergyRadialMajorant s (x - y) := by
  obtain ⟨C, hC⟩ := ballCutoff_gagliardo_sq_le_majorant (d := d)
  refine ⟨C, ?_⟩
  intro s n v x y
  let R : ℝ := (n : ℝ) + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hRone : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbase := hC s (0 : Space d) R hRpos v x y
  have hprofile := cutoffEnergyRadialMajorant_le_unit (d := d) s R hRone (x - y)
  have hcoeff : 0 ≤ 2 * ((C : ℝ) ^ 2 + 1) * (v y) ^ 2 := by positivity
  dsimp [R] at hbase hprofile
  nlinarith [mul_le_mul_of_nonneg_left hprofile hcoeff]

/-- Dominated convergence in a real L² space, with a squared-error majorant. -/
theorem eLpNorm_two_tendsto_zero_of_sq_dominated {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : ℕ → α → ℝ) (g B : α → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (hB : Integrable B μ) (hBnonneg : 0 ≤ᵐ[μ] B)
    (hbound : ∀ n, (fun x => (f n x - g x) ^ 2) ≤ᵐ[μ] B)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEMeasurable (fun x => ‖f n x - g x‖ₑ ^ (2 : ℝ)) μ :=
    (((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).eNorm.pow_const _)
  have hbound' (n : ℕ) :
      (fun x => ‖f n x - g x‖ₑ ^ (2 : ℝ)) ≤ᵐ[μ]
        (fun x => ENNReal.ofReal (B x)) := by
    filter_upwards [hbound n] with x hx
    have hsq : ‖f n x - g x‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((f n x - g x) ^ 2) := by
      simp [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow, sq_abs]
    rw [hsq]
    exact ENNReal.ofReal_le_ofReal hx
  have hfinite : (∫⁻ x, ENNReal.ofReal (B x) ∂μ) ≠ ⊤ :=
    (lintegral_ofReal_ne_top_iff_integrable hB.aestronglyMeasurable hBnonneg).2 hB
  have hlim : ∀ᵐ x ∂μ,
      Tendsto (fun n => ‖f n x - g x‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    filter_upwards [hpoint] with x hx
    have hzero : Tendsto (fun n => f n x - g x) atTop (𝓝 (0 : ℝ)) := by
      simpa using hx.sub_const (g x)
    have he : Tendsto (fun n => ‖f n x - g x‖ₑ) atTop (𝓝 (0 : ENNReal)) := by
      simpa only [Function.comp_def, eNorm_zero] using
        (continuous_eNorm.tendsto (0 : ℝ)).comp hzero
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
      ((ENNReal.continuous_rpow_const (y := 2)).tendsto (0 : ENNReal)).comp he
  have hint := tendsto_lintegral_of_dominated_convergence'
    (fun x => ENNReal.ofReal (B x)) hmeas hbound' hfinite hlim
  have hint0 : Tendsto (fun n => ∫⁻ x, ‖f n x - g x‖ₑ ^ (2 : ℝ) ∂μ)
      atTop (𝓝 (0 : ENNReal)) := by simpa using hint
  have hnorm (n : ℕ) : eLpNorm (f n - g) 2 μ =
      (∫⁻ x, ‖f n x - g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
    apply eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    exact (hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable
  simp_rw [hnorm]
  simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
    ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto (0 : ENNReal)).comp hint0

/-- Expanding compact cutoffs converge in the full Gagliardo graph norm. -/
theorem ballCutoff_mul_tendsto_Hs (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (v : Space d → ℝ) (hv : MemHs s v) :
    Tendsto (fun n : ℕ =>
      Hs.ofMemHs s
        (fun x => ballCutoff (0 : Space d) ((n : ℝ) + 1)
          (by positivity : 0 < (n : ℝ) + 1) x * v x)
        (hv.mul_cutoff hd hs0 hs1 0 ((n : ℝ) + 1) (by positivity)))
      atTop (𝓝 (Hs.ofMemHs s v hv)) := by
  let w (n : ℕ) (x : Space d) :=
    ballCutoff (0 : Space d) ((n : ℝ) + 1)
      (by positivity : 0 < (n : ℝ) + 1) x * v x
  let hw (n : ℕ) : MemHs s (w n) :=
    hv.mul_cutoff hd hs0 hs1 0 ((n : ℝ) + 1) (by positivity)
  let u (n : ℕ) : Hs d s := Hs.ofMemHs s (w n) (hw n)
  let u₀ : Hs d s := Hs.ofMemHs s v hv
  have hwpoint (x : Space d) : Tendsto (fun n => w n x) atTop (𝓝 (v x)) := by
    simpa [w] using (ballCutoff_atTop_one (d := d) x).mul_const (v x)
  have hLdom : Integrable (fun x : Space d => (v x) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hv.1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hLbound (n : ℕ) :
      (fun x : Space d => (w n x - v x) ^ 2) ≤ᵐ[volume] (fun x => (v x) ^ 2) := by
    apply Filter.Eventually.of_forall
    intro x
    have hη := ballCutoff_mem_Icc (0 : Space d) ((n : ℝ) + 1)
      (by positivity) x
    have hηsq : (ballCutoff (0 : Space d) ((n : ℝ) + 1)
        (by positivity : 0 < (n : ℝ) + 1) x - 1) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hη.1 (sub_nonneg.mpr hη.2)]
    dsimp [w]
    nlinarith [mul_nonneg (sub_nonneg.mpr hηsq) (sq_nonneg (v x))]
  have hLnorm : Tendsto (fun n => eLpNorm (w n - v) 2 volume) atTop (𝓝 0) :=
    eLpNorm_two_tendsto_zero_of_sq_dominated volume w v (fun x => (v x) ^ 2)
      (fun n => (hw n).1) hv.1 hLdom
      (Filter.Eventually.of_forall fun x => sq_nonneg (v x)) hLbound
      (Filter.Eventually.of_forall hwpoint)
  have hL2 : Tendsto (fun n => Hs.toL2 s (u n)) atTop (𝓝 (Hs.toL2 s u₀)) := by
    convert (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' w
      (fun n => (hw n).1) v hv.1).2 hLnorm using 1 <;> rfl
  obtain ⟨C, hC⟩ := ballCutoff_gagliardo_sq_le_unit_majorant (d := d)
  let G (f : Space d → ℝ) := gagliardoDifference s f
  have hvG : MemLp (G v) 2 (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s v).1 hv).2
  have hwG (n : ℕ) : MemLp (G (w n)) 2 (volume : Measure (Space d × Space d)) :=
    ((memHs_iff_memLp_gagliardo s (w n)).1 (hw n)).2
  have hGpoint (z : Space d × Space d) :
      Tendsto (fun n => G (w n) z) atTop (𝓝 (G v z)) := by
    simpa only [G, gagliardoDifference] using
      ((hwpoint z.1).sub (hwpoint z.2)).div_const
        (‖z.1 - z.2‖ ^ ((d : ℝ) / 2 + s))
  have hGdom₁ : Integrable (fun z : Space d × Space d => (G v z) ^ 2) volume := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      hvG.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  have hGdom₂ : Integrable (fun z : Space d × Space d =>
      (v z.2) ^ 2 * compactEnergyRadialMajorant s (z.1 - z.2)) volume := by
    simpa [cutoffEnergyRadialMajorant, compactEnergyRadialMajorant] using
      (integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1
        (R := 1) zero_lt_one hv.1)
  have hGdom : Integrable (fun z : Space d × Space d =>
      6 * (G v z) ^ 2 +
        4 * ((C : ℝ) ^ 2 + 1) * (v z.2) ^ 2 *
          compactEnergyRadialMajorant s (z.1 - z.2)) volume := by
    convert (hGdom₁.const_mul 6).add
      (hGdom₂.const_mul (4 * ((C : ℝ) ^ 2 + 1))) using 1
    funext z
    simp only [Pi.add_apply]
    ring
  have hGbound (n : ℕ) :
      (fun z : Space d × Space d => (G (w n) z - G v z) ^ 2) ≤ᵐ[volume]
      (fun z => 6 * (G v z) ^ 2 +
        4 * ((C : ℝ) ^ 2 + 1) * (v z.2) ^ 2 *
          compactEnergyRadialMajorant s (z.1 - z.2)) := by
    apply Filter.Eventually.of_forall
    intro z
    have hb := hC s n v z.1 z.2
    change (G (w n) z) ^ 2 ≤ _ at hb
    nlinarith [sq_nonneg (G (w n) z + G v z)]
  have hGnorm : Tendsto (fun n => eLpNorm (G (w n) - G v) 2
      (volume : Measure (Space d × Space d))) atTop (𝓝 0) :=
    eLpNorm_two_tendsto_zero_of_sq_dominated volume
      (fun n => G (w n)) (G v) _ hwG hvG hGdom
      (Filter.Eventually.of_forall fun z => by
        have hmaj := compactEnergyRadialMajorant_nonneg (d := d) s (z.1 - z.2)
        have hcoeff : 0 ≤ 4 * ((C : ℝ) ^ 2 + 1) * (v z.2) ^ 2 := by positivity
        change 0 ≤ 6 * (G v z) ^ 2 +
          4 * ((C : ℝ) ^ 2 + 1) * (v z.2) ^ 2 *
            compactEnergyRadialMajorant s (z.1 - z.2)
        nlinarith [mul_nonneg hcoeff hmaj, sq_nonneg (G v z)])
      hGbound (Filter.Eventually.of_forall hGpoint)
  have hG2 : Tendsto (fun n => (u n).val.snd) atTop (𝓝 u₀.val.snd) := by
    convert (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun n => G (w n)) hwG (G v) hvG).2 hGnorm using 1 <;> rfl
  have hLnorm₂ : Tendsto (fun n => ‖Hs.toL2 s (u n) - Hs.toL2 s u₀‖)
      atTop (𝓝 (0 : ℝ)) := by
    have hdiff : Tendsto (fun n => Hs.toL2 s (u n) - Hs.toL2 s u₀)
        atTop (𝓝 (0 : Lp ℝ 2 (volume : Measure (Space d)))) := by
      simpa using hL2.sub_const (Hs.toL2 s u₀)
    simpa only [Function.comp_def, sub_self, norm_zero] using
      (continuous_norm.tendsto (0 : Lp ℝ 2 (volume : Measure (Space d)))).comp
        hdiff
  have hGnorm₂ : Tendsto (fun n => ‖(u n).val.snd - u₀.val.snd‖)
      atTop (𝓝 (0 : ℝ)) := by
    have hdiff : Tendsto (fun n => (u n).val.snd - u₀.val.snd)
        atTop (𝓝 (0 : Lp ℝ 2 (volume : Measure (Space d × Space d)))) := by
      simpa using hG2.sub_const u₀.val.snd
    simpa only [Function.comp_def, sub_self, norm_zero] using
      (continuous_norm.tendsto (0 : Lp ℝ 2
        (volume : Measure (Space d × Space d)))).comp
        hdiff
  have hsq (n : ℕ) : ‖u n - u₀‖ ^ 2 =
      ‖Hs.toL2 s (u n) - Hs.toL2 s u₀‖ ^ 2 +
        ‖(u n).val.snd - u₀.val.snd‖ ^ 2 := by
    rw [Hs.norm_sq]
    rfl
  have hsq0 : Tendsto (fun n => ‖u n - u₀‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simp_rw [hsq]
    simpa using (hLnorm₂.pow 2).add (hGnorm₂.pow 2)
  have hnorm0 : Tendsto (fun n => ‖u n - u₀‖) atTop (𝓝 (0 : ℝ)) := by
    have h := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hsq0
    convert h using 1
    · funext n
      simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)]
    · simp
  change Tendsto u atTop (𝓝 u₀)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm0

/-- Smooth compactly supported functions are dense in the full Hˢ graph norm. -/
theorem smoothCompact_dense_Hs (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) :
    Dense {u : Hs d s | ∃ v : Space d → ℝ, ∃ hv : MemHs s v,
      ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ u = Hs.ofMemHs s v hv} := by
  let S : Set (Hs d s) := {u | ∃ v : Space d → ℝ, ∃ hv : MemHs s v,
    ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ u = Hs.ofMemHs s v hv}
  have hcompact_closure (v : Space d → ℝ) (hv : MemHs s v)
      (hvc : HasCompactSupport v) : Hs.ofMemHs s v hv ∈ closure S := by
    apply mem_closure_of_tendsto
      (hsMollifyCompactAtHs_tendsto hd hs0 hs1 v hv hvc)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ⟨hsMollify ε hε v,
      hsMollify_memHs_of_compact hd hs0 hs1 ε hε v hv hvc,
      hsMollify_smooth ε hε v hv, hsMollify_compact ε hε v hvc, ?_⟩
    simp [hsMollifyCompactAtHs, show 0 < ε from hε]
  intro u
  let v : Space d → ℝ := Hs.toL2 s u
  let hv : MemHs s v := Hs.memHs_rep s u
  have hu : Hs.ofMemHs s v hv = u :=
    (Hs.ofMemHs_eq_iff s v hv u).2 (Filter.EventuallyEq.rfl)
  have hcutoff : ∀ n : ℕ,
      Hs.ofMemHs s
        (fun x => ballCutoff (0 : Space d) ((n : ℝ) + 1)
          (by positivity : 0 < (n : ℝ) + 1) x * v x)
        (hv.mul_cutoff hd hs0 hs1 0 ((n : ℝ) + 1) (by positivity)) ∈ closure S := by
    intro n
    let w : Space d → ℝ := fun x => ballCutoff (0 : Space d) ((n : ℝ) + 1)
      (by positivity : 0 < (n : ℝ) + 1) x * v x
    let hw : MemHs s w := hv.mul_cutoff hd hs0 hs1 0 ((n : ℝ) + 1) (by positivity)
    have hvc : HasCompactSupport w :=
      (ballCutoff_hasCompactSupport (0 : Space d) ((n : ℝ) + 1)
        (by positivity)).mul_right
    exact hcompact_closure w hw hvc
  have hlim := ballCutoff_mul_tendsto_Hs hd s hs0 hs1 v hv
  rw [hu] at hlim
  exact isClosed_closure.mem_of_tendsto hlim (Filter.Eventually.of_forall hcutoff)

/-- Every Hˢ element is the limit of an explicit sequence of smooth compact graph elements. -/
theorem smoothCompact_exists_seq_tendsto_Hs (hd : 0 < d) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s < 1) (u : Hs d s) :
    ∃ a : ℕ → Hs d s,
      (∀ n, ∃ v : Space d → ℝ, ∃ hv : MemHs s v,
        ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ a n = Hs.ofMemHs s v hv) ∧
      Tendsto a atTop (𝓝 u) := by
  exact (mem_closure_iff_seq_limit.mp (smoothCompact_dense_Hs hd s hs0 hs1 u))

end MathLeanDirichletHeatKernelBounds.Internal
