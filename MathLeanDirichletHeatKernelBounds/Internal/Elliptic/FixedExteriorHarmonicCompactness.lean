/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.WeightedBudgetEnergyConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HarmonicExteriorEnergyStability
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.HolderWeightedCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExterior

/-! Compactness of a harmonic family with fixed exterior data on the
original auxiliary domain. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- The checked global seminorm estimate gives a bound on the original
extended nonnegative fractional energy. -/
theorem fractionalEnergy_le_of_homogeneous_fixed_exterior
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (t : ℝ)
    (D : Set (Space d)) (u g : Space d → ℝ) (hu : MemHs s u) (hg : MemHs s g)
    (hExterior : u =ᵐ[volume.restrict Dᶜ] g)
    (hForm : ∀ p : HsZero d s D, energyForm K t u (Hs.toL2 s (p : Hs d s)) = 0) :
    fractionalEnergy s univ univ u ≤ ENNReal.ofReal
      ((upper / lower) ^ 2 * (fractionalEnergy s univ univ g).toReal) := by
  have hSqrt := harmonic_exterior_fractionalEnergy_sqrt_le
    hd hK hlower hupper t D u g hu hg hExterior hForm
  apply (ENNReal.toReal_le_toReal hu.2.ne ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)]
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hSqrt 2
  rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg] at h

/-- A uniformly Hölder family of stationary harmonic extensions on one
bounded C¹,α domain has a common kernel and profile subsequence. The
limit solves the exact energy exterior problem with the original data. -/
theorem exists_fixed_exterior_harmonic_kernel_profile_subsequence
    {d : ℕ} (hd : 0 < d) {s lower upper α H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hH : 0 ≤ H)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hDb : Bornology.IsBounded D)
    (g : Space d → ℝ) (hg : MemHs s g) (hgComp : HasCompactSupport g)
    (K : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (hTrans : ∀ n x y a, K n (x + a) (y + a) = K n x y)
    (u : ℕ → Space d → ℝ) (hu : ∀ n, MemHs s (u n))
    (huRange : ∀ n x, 0 ≤ u n x ∧ u n x ≤ 1)
    (huHolder : ∀ n x y, |u n x - u n y| ≤ H * ‖x - y‖ ^ s)
    (huExt : ∀ n x, x ∉ D → u n x = g x)
    (huForm : ∀ n (p : HsZero d s D),
      energyForm (fun _ : ℝ => K n) 0 (u n) (Hs.toL2 s (p : Hs d s)) = 0) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞) (v : Space d → ℝ),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a, Kinf (x + a) (y + a) = Kinf x y) ∧
      Continuous v ∧ MemHs s v ∧ (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
      (∀ x ∉ D, v x = g x) ∧
      (∀ p : HsZero d s D,
        energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) = 0) ∧
      ∀ A : Set (Space d), IsCompact A → TendstoUniformlyOn (fun n => u (σ n)) v atTop A := by
  have huAbs (n : ℕ) (x : Space d) : |u n x| ≤ 1 := by
    rw [abs_of_nonneg (huRange n x).1]
    exact (huRange n x).2
  have hDbG : Bornology.IsBounded (D ∪ tsupport g) := hDb.union hgComp.isBounded
  obtain ⟨R, hR, hSupport⟩ := hDbG.subset_ball_lt 0 (0 : Space d)
  have huZero (n : ℕ) (x : Space d) (hx : x ∉ ball (0 : Space d) R) : u n x = 0 := by
    rw [huExt n x (fun h => hx (hSupport (Or.inl h)))]
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (hSupport (Or.inr h)))
  obtain ⟨v, hv, _, i, hi, _, hUniform, hTailConv⟩ :=
    exists_weighted_locally_uniform_subsequence_of_eventual_holder_bounds hs.le hs u
      (fun n => (hu n).1.aemeasurable)
      (fun R _ => ⟨1 + H, by positivity, Eventually.of_forall fun n => ⟨
        fun x _ => (huAbs n x).trans (le_add_of_nonneg_right hH), fun x _ y _ =>
          (huHolder n x y).trans (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left zero_le_one) (Real.rpow_nonneg (norm_nonneg _) _))⟩⟩)
      (by
        intro ε hε
        refine ⟨R, hR, Eventually.of_forall fun n => ?_⟩
        have hEq : ((ball (0 : Space d) R)ᶜ.indicator (u n)) = 0 := by
          funext x
          by_cases hx : x ∈ ball (0 : Space d) R
          · exact indicator_of_notMem (show x ∉ (ball (0 : Space d) R)ᶜ from fun h => h hx) _
          · exact (indicator_of_mem hx _).trans (huZero n x hx)
        rw [hEq]
        simp [weightedTailNorm])
  have hPoint (x : Space d) : Tendsto (fun n => u (i n) x) atTop (𝓝 (v x)) :=
    (hUniform {x} isCompact_singleton).tendsto_at (mem_singleton x)
  have hvRange (x : Space d) : 0 ≤ v x ∧ v x ≤ 1 :=
    ⟨ge_of_tendsto (hPoint x) (Eventually.of_forall fun n => (huRange (i n) x).1),
      le_of_tendsto (hPoint x) (Eventually.of_forall fun n => (huRange (i n) x).2)⟩
  have hvExt (x : Space d) (hx : x ∉ D) : v x = g x :=
    tendsto_nhds_unique (hPoint x) (tendsto_const_nhds.congr' (Eventually.of_forall
      fun n => (huExt (i n) x hx).symm))
  let B := ENNReal.ofReal ((upper / lower) ^ 2 * (fractionalEnergy s univ univ g).toReal)
  let L := (volume : Measure (Space d)) D ^ (((2 : ℝ≥0∞).toReal)⁻¹)
  let T := weightedTailNorm s (fun _ : Space d => (1 : ℝ))
  have hB : B < ⊤ := ENNReal.ofReal_lt_top
  have hL : L < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hDb.measure_lt_top.ne
  have hT : T < ⊤ :=
    weightedTailNorm_lt_top_of_ae_subcritical_growth hd s 0 1 hs le_rfl (by linarith) zero_le_one
      aemeasurable_const (Eventually.of_forall fun _ => by simp)
  have huEnergy (n : ℕ) : fractionalEnergy s D univ (u n) ≤ B :=
    (fractionalEnergy_mono s (u n) (subset_univ _) subset_rfl).trans
      (fractionalEnergy_le_of_homogeneous_fixed_exterior hd hlower hupper
        (fun _ => K n) (hK n) 0 D (u n) g (hu n) hg
        (ae_restrict_of_forall_mem hD.1.measurableSet.compl (huExt n)) (huForm n))
  have huL (n : ℕ) : eLpNorm (u n) 2 (volume.restrict D) ≤ L := by
    have h := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞))
      ((hu n).1.aestronglyMeasurable.restrict (s := D)) (Eventually.of_forall (fun x =>
        (show ‖u n x‖ ≤ 1 by rw [Real.norm_eq_abs]; exact huAbs n x)))
    simpa only [ENNReal.ofReal_one, one_mul, mul_one, Measure.restrict_apply_univ, L] using h
  have huT (n : ℕ) : weightedTailNorm s (u n) ≤ T := by
    unfold T weightedTailNorm
    apply lintegral_mono
    intro x
    simp only [abs_one]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (huAbs n x) (by positivity))
  obtain ⟨j, Kinf, hj, hKinf, hTransInf, hBudget⟩ :=
    exists_ellipticKernel_weighted_budget_energy_subsequence hd hs hs₁ hlower hupper
      (K ∘ i) (fun n => hK (i n)) (fun n => hTrans (i n))
  obtain ⟨hvLoc, _, hPair⟩ :=
    hBudget α D univ hD hα hDb MeasurableSet.univ (subset_univ _) 1 zero_lt_one
      (by simp) (u ∘ i) v (fun n => (hu (i n)).1.aemeasurable) hv.aemeasurable hTailConv
      B L T hB hL hT (fun n => huEnergy (i n)) (fun n => huL (i n)) (fun n => huT (i n))
  have hgLoc : MemLocalEnergy s D univ g :=
    ⟨hg.1.aemeasurable.restrict, hg.1.restrict D,
      (fractionalEnergy_mono s g (subset_univ _) subset_rfl).trans_lt hg.2⟩
  let w := v - g
  have hwL : MemLp w 2 (volume.restrict D) := hvLoc.2.1.sub hgLoc.2.1
  have hwE : fractionalEnergy s D univ w < ⊤ :=
    (localEnergy_difference_energy_le s D v g hvLoc hgLoc).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hvLoc.2.2,
        ENNReal.mul_lt_top (by norm_num) hgLoc.2.2⟩)
  have hwZero : w =ᵐ[volume.restrict Dᶜ] 0 := by
    filter_upwards [ae_restrict_mem hD.1.measurableSet.compl] with x hx
    change v x - g x = 0
    rw [hvExt x hx, sub_self]
  have hw := memHs_of_interiorL2_interaction_zeroExterior s D hD.1.measurableSet w hwL hwE hwZero
  have hvHs : MemHs s v := by
    have hEq : w + g = v := by funext x; exact sub_add_cancel _ _
    exact hEq ▸ hw.add s hg
  refine ⟨i ∘ j, Kinf, v, hi.comp hj, hKinf, hTransInf, hv, hvHs, hvRange, hvExt, ?_, ?_⟩
  · intro p
    have h := hPair (Hs.toL2 s (p : Hs d s)) (Hs.memHs_rep s (p : Hs d s))
      (HsZero.exterior_ae_zero s D p)
    have he : (fun n => energyForm (fun _ : ℝ => K (i (j n))) 0 (u (i (j n)))
        (Hs.toL2 s (p : Hs d s))) = fun _ => 0 := funext fun n => huForm (i (j n)) p
    change Tendsto (fun n => energyForm (fun _ : ℝ => K (i (j n))) 0 (u (i (j n)))
      (Hs.toL2 s (p : Hs d s))) atTop _ at h
    rw [he] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro A hA
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    exact hj.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp (hUniform A hA) ε hε)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
