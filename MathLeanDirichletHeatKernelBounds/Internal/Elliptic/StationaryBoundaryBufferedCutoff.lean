/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.BufferedLocalEnergyCutoffForcing
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalForcedSignedDirichletWeightedBound
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localizing a signed forced solution for weak boundary comparison. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set MeasureTheory
open scoped ContDiff ENNReal

private theorem boundary_cutoff_mono_coe {d : ℕ} {s : ℝ} {D U : Set (Space d)}
    (hDU : D ⊆ U) (p : HsZero d s D) :
    (HsZero.mono s hDU p : Hs d s) = (p : Hs d s) := by
  unfold HsZero.mono
  exact Submodule.coe_inclusion _ p

private theorem abs_source_pairing_le_of_ae_bound {d : ℕ} {s : ℝ} {D U : Set (Space d)}
    (hD : MeasurableSet D) (hU : MeasurableSet U) (hDb : Bornology.IsBounded D)
    (hDU : D ⊆ U) (p : HsZero d s D)
    (hp : 0 ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ))
    (f : Space d → ℝ) (M : ℝ)
    (hf : IntegrableOn (fun y => f y * (Hs.toL2 s (p : Hs d s)) y) U volume)
    (hM : ∀ᵐ y ∂volume.restrict D, |f y| ≤ M) :
    |∫ y in U, f y * (Hs.toL2 s (p : Hs d s)) y| ≤
      M * ∫ y in D, (Hs.toL2 s (p : Hs d s)) y := by
  let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hv0 := (ae_restrict_iff' hD.compl).mp (HsZero.exterior_ae_zero s D p)
  have hzero : ∀ᵐ y ∂volume, y ∈ U \ D → f y * v y = 0 := by
    filter_upwards [hv0] with x hx hxD
    have hvx : v x = 0 := hx hxD.2
    rw [hvx, mul_zero]
  have hEq := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.nullMeasurableSet hDU hzero
  rw [hEq, ← integral_const_mul]
  let _ : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hv : IntegrableOn v D volume :=
    ((Hs.memHs_rep s (p : Hs d s)).1.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (hf.mono_set hDU).abs (hv.const_mul M)
  filter_upwards [hM, ae_restrict_of_ae hp] with y hfy hvy
  rw [abs_mul, abs_of_nonneg hvy]
  exact mul_le_mul_of_nonneg_right hfy hvy

private theorem source_integral_restrict_to_supported_test {d : ℕ} {s : ℝ}
    {D U : Set (Space d)} (hD : MeasurableSet D) (hU : MeasurableSet U) (hDU : D ⊆ U)
    (p : HsZero d s D) (f : Space d → ℝ) :
    (∫ y in U, f y * (Hs.toL2 s (p : Hs d s)) y) =
      ∫ y in D, f y * (Hs.toL2 s (p : Hs d s)) y := by
  apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hU.nullMeasurableSet hDU
  have hv0 := (ae_restrict_iff' hD.compl).mp (HsZero.exterior_ae_zero s D p)
  filter_upwards [hv0] with y hy hyDU
  rw [hy hyDU.2, Pi.zero_apply, mul_zero]

private theorem abs_buffered_forcing_pairing_le {d : ℕ} {s : ℝ}
    {D U V : Set (Space d)} (hDm : MeasurableSet D) (hUm : MeasurableSet U)
    (hVm : MeasurableSet V) (hDb : Bornology.IsBounded D) (hDU : D ⊆ U) (hDV : D ⊆ V)
    (p : HsZero d s D) (hp : 0 ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ))
    (f F : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict U))
    (hF : MemLp F 2 (volume.restrict V)) (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hFbound : ∀ x ∈ D, |F x| ≤ C * N) :
    |(∫ y in U, f y * (Hs.toL2 s (p : Hs d s)) y) +
      ∫ y in V, F y * (Hs.toL2 s (p : Hs d s)) y| ≤
      (1 + C) * (N + (eLpNorm f ⊤ (volume.restrict U)).toReal) *
        (∫ y in D, (Hs.toL2 s (p : Hs d s)) y) := by
  let z : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  let P := ∫ y in D, z y
  have hP : 0 ≤ P := integral_nonneg_of_ae (ae_restrict_of_ae hp)
  let b := (eLpNorm f ⊤ (volume.restrict U)).toReal
  have hzMem := (Hs.memHs_rep s (p : Hs d s)).1
  have hzLp : MemLp z 2 (volume.restrict V) := hzMem.mono_measure Measure.restrict_le_self
  have hFInt : IntegrableOn (fun y => F y * z y) V volume := hF.integrable_mul hzLp
  have hFC : |∫ y in V, F y * z y| ≤ (C * N) * P :=
    abs_source_pairing_le_of_ae_bound hDm hVm hDb hDV p hp F (C * N) hFInt
      (ae_restrict_of_forall_mem hDm hFbound)
  have hFsmall := hf.mono_measure (Measure.restrict_mono_set volume hDU)
  let _ : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hz : IntegrableOn z D volume := (hzMem.mono_measure Measure.restrict_le_self).integrable
    (by norm_num)
  have hfC : |∫ y in U, f y * z y| ≤ b * P := by
    rw [source_integral_restrict_to_supported_test hDm hUm hDU p f]
    apply abs_source_pairing_le_of_ae_bound hDm hDm hDb Subset.rfl p hp f b
      (hz.mul_of_top_right hFsmall)
    apply ae_restrict_of_ae_restrict_of_subset hDU
    filter_upwards [ae_le_lpNorm_exponent_top hf] with y hy
    simpa only [Real.norm_eq_abs, toReal_eLpNorm, b] using hy
  change |(∫ y in U, f y * z y) + ∫ y in V, F y * z y| ≤ (1 + C) * (N + b) * P
  calc
    _ ≤ |∫ y in U, f y * z y| + |∫ y in V, F y * z y| := abs_add_le _ _
    _ ≤ b * P + (C * N) * P := add_le_add hfC hFC
    _ = (b + C * N) * P := by ring
    _ ≤ _ := by
      have hb : 0 ≤ b := ENNReal.toReal_nonneg
      apply mul_le_mul_of_nonneg_right _ hP
      nlinarith only [hN, mul_nonneg hC hb]

/-- The cutoff agrees with the original solution near the boundary test
region and gives compact global energy data for the maximum principle. The
absolute weak forcing on nonnegative supported tests has the correct budget. -/
theorem stationary_forced_boundary_buffered_cutoff_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ M S : ℝ, 0 < M ∧ 0 < S ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space d) 1 \ Ω, u x = 0) →
      let U := Ω ∩ ball (0 : Space d) 1
      ∀ f : Space d → ℝ, MemLp f ⊤ (volume.restrict U) →
        (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ y in U, f y * (Hs.toL2 s (p : Hs d s)) y) →
      let L := (weightedTailNorm s u).toReal + (eLpNorm f ⊤ (volume.restrict U)).toReal
      let D := ball (0 : Space d) (1 / 4) ∩ Ω
      ∃ v : Space d → ℝ, Continuous v ∧ MemHs s v ∧
        (∀ x ∈ ball (0 : Space d) (1 / 4), v x = u x) ∧
        (∀ x ∉ Ω, v x = 0) ∧ (∀ x ∉ ball (0 : Space d) (3 / 4), v x = 0) ∧
        (∀ x, |v x| ≤ M * L) ∧
        ∀ p : HsZero d s D,
          (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
          |energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s))| ≤
            S * L * (∫ y in D, (Hs.toL2 s (p : Hs d s)) y) := by
  refine Exists.elim
    (elliptic_natural_stationary_forced_signed_dirichlet_weighted_pointwise_bound_exists
      hd hs hs₁ hlower hupper) ?_
  intro M hMData
  have hM := hMData.1
  have hHeight := hMData.2
  refine Exists.elim (buffered_local_energy_cutoff_forcing_exists hd hs hs₁ hlower hupper
    (2 / 3) (17 / 24) (3 / 4) (by norm_num) (by norm_num) (by norm_num)) ?_
  intro C hCData
  have hC := hCData.1
  have hCutoff := hCData.2
  refine ⟨M, 1 + C, hM, by positivity, ?_⟩
  intro Ω hΩ K₀ hK u hu huLocal huTail huZero U f hf hForm L D
  let χ : ContDiffBump (0 : Space d) := ⟨17 / 24, 35 / 48, by norm_num, by norm_num⟩
  have hχSmooth : ContDiff ℝ ∞ (χ : Space d → ℝ) := χ.contDiff
  have hχ (x : Space d) : 0 ≤ χ x ∧ χ x ≤ 1 := ⟨χ.nonneg, χ.le_one⟩
  have hχOne (x : Space d) (hx : x ∈ ball (0 : Space d) (17 / 24)) : χ x = 1 :=
    χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  have hχSupp : tsupport χ ⊆ ball (0 : Space d) (3 / 4) := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by norm_num [χ])
  have hχZero (x : Space d) (hx : x ∉ ball (0 : Space d) (3 / 4)) : χ x = 0 := by
    apply Function.notMem_support.mp
    exact fun h => hx (hχSupp (subset_tsupport (χ : Space d → ℝ) h))
  let v : Space d → ℝ := fun x => χ x * u x
  let F : Space d → ℝ := fun x => ∫ y in (ball (0 : Space d) (17 / 24))ᶜ,
    (u y - v y) * (K₀ x y).toReal
  have hCut := hCutoff K₀ hK u hu huLocal huTail χ hχSmooth χ.hasCompactSupport hχ hχOne hχSupp
  rcases hCut with ⟨hv, _, hFbound, _, hFLp, _, hvForm⟩
  have hvDef (x : Space d) : v x = χ x * u x := rfl
  have hvCont : Continuous v := hχSmooth.continuous.mul hu
  change MemHs s v at hv
  let V := ball (0 : Space d) (2 / 3)
  change ∀ x ∈ V, |F x| ≤ C * (weightedTailNorm s u).toReal at hFbound
  change MemLp F 2 (volume.restrict V) at hFLp
  change ∀ p : HsZero d s V,
    energyForm (fun _ : ℝ => K₀) 0 v (Hs.toL2 s (p : Hs d s)) =
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) +
        ∫ x in V, F x * (Hs.toL2 s (p : Hs d s)) x at hvForm
  clear_value v F
  have huZeroAE : u =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω)] 0 :=
    ae_restrict_of_forall_mem (measurableSet_ball.diff hΩ.measurableSet) huZero
  have huBound := hHeight Ω hΩ K₀ hK u hu huLocal huTail f hf hForm huZeroAE
  have hL : 0 ≤ L := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨v, hvCont, hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hvDef, hχOne x (ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 17 / 24) hx), one_mul]
  · intro x hx
    rw [hvDef]
    by_cases hxB : x ∈ ball (0 : Space d) (3 / 4)
    · rw [huZero x ⟨ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1) hxB, hx⟩, mul_zero]
    · rw [hχZero x hxB, zero_mul]
  · intro x hx
    rw [hvDef, hχZero x hx, zero_mul]
  · intro x
    by_cases hx : x ∈ ball (0 : Space d) (3 / 4)
    · rw [hvDef, abs_mul, abs_of_nonneg (hχ x).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ x).2).trans (huBound x hx)
    · rw [hvDef, hχZero x hx, zero_mul, abs_zero]
      exact mul_nonneg hM.le hL
  · intro p hp
    have hDa : D ⊆ V := inter_subset_left.trans (ball_subset_ball (by norm_num))
    have hDU : D ⊆ U := fun _ hy => ⟨hy.2, ball_subset_ball (by norm_num) hy.1⟩
    have hDm : MeasurableSet D := measurableSet_ball.inter hΩ.measurableSet
    have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_left
    have hUm : MeasurableSet U := hΩ.measurableSet.inter measurableSet_ball
    let z : Space d → ℝ := Hs.toL2 s (p : Hs d s)
    let N := (weightedTailNorm s u).toReal
    have hE := hvForm (HsZero.mono s hDa p)
    have hUForm := hForm (HsZero.mono s hDU p)
    rw [boundary_cutoff_mono_coe hDa p] at hE
    rw [boundary_cutoff_mono_coe hDU p] at hUForm
    change energyForm (fun _ : ℝ => K₀) 0 u z = ∫ y in U, f y * z y at hUForm
    change energyForm (fun _ : ℝ => K₀) 0 v z =
      energyForm (fun _ : ℝ => K₀) 0 u z + ∫ y in V, F y * z y at hE
    rw [hUForm] at hE
    rw [hE]
    exact abs_buffered_forcing_pairing_le hDm hUm measurableSet_ball hDb hDU hDa
      p hp f F hf hFLp C N hC.le ENNReal.toReal_nonneg (fun y hy => hFbound y (hDa hy))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
