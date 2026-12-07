/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedWeakLimit

/-! Finite tensor testing and strong-test limit passage for mixed equations. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ENNReal

private theorem mixedTesting_scalar_dual_integrable
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {I : Set ℝ} (G : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (v : V) (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun t => η t * G t v) (volume.restrict I) := by
  have hηLp : MemLp η 2 (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let L : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hG : MemLp (fun t => G t v) 2 (volume.restrict I) :=
    L.comp_memLp' (Lp.memLp G)
  exact memLp_one_iff_integrable.mp (hηLp.mul hG)

private theorem mixedTesting_scalar_pivot_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} (T : HilbertTriple V H)
    (u : Lp V 2 (volume.restrict I)) (v : V)
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun t => η t * T.pivot (T.inclusion (u t)) v)
      (volume.restrict I) := by
  have hηLp : MemLp η 2 (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let L : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hu : MemLp (fun t => L (u t)) 2 (volume.restrict I) :=
    L.comp_memLp' (Lp.memLp u)
  exact memLp_one_iff_integrable.mp (hηLp.mul hu)

private theorem mixedTesting_scalar_H_integrable
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {I : Set ℝ} (T : HilbertTriple V H) (k : ℝ → H)
    (hk : Integrable k (volume.restrict I)) (v : V)
    (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η) :
    Integrable (fun t => η t * T.pivot (k t) v) (volume.restrict I) := by
  have hηLp : MemLp η (⊤ : ℝ≥0∞) (volume.restrict I) :=
    (hη.memLp_of_hasCompactSupport hc).mono_measure Measure.restrict_le_self
  let L : H →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ v).comp T.pivotCLM
  have hL : MemLp (fun t => L (k t)) 1 (volume.restrict I) :=
    memLp_one_iff_integrable.mpr (L.integrable_comp hk)
  exact memLp_one_iff_integrable.mp (hηLp.mul hL)

/-- Sum the supplied scalar tensor equations over an actual finite family.
All four time integrands are integrable; no derivative of the solution path
is assumed. The additional source is evaluated on the sum of energy tensors. -/
theorem mixedTensor_finite_testing
    {V H K : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (Q : V →L[ℝ] K)
    (I : Set ℝ) (u : Lp V 2 (volume.restrict I))
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (k : ℝ → H) (hk : Integrable k (volume.restrict I))
    (F : EnergyIntersection Q I →L[ℝ] ℝ)
    (heq : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η), tsupport η ⊆ I → ∀ v : V,
      -(∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) v) +
        (∫ t in I, η t * A.formOperator t (u t) v) =
      (∫ t in I, η t * F₀ t v) + (∫ t in I, η t * T.pivot (k t) v) +
        F (EnergyIntersection.smoothTensor Q I η hη.continuous hc v))
    {N : ℕ} (v : Fin N → V) (η : Fin N → ℝ → ℝ)
    (hη : ∀ i, ContDiff ℝ (↑(⊤ : ℕ∞)) (η i) ∧ HasCompactSupport (η i) ∧
      tsupport (η i) ⊆ I) :
    Integrable (fun t => T.pivot (T.inclusion (u t)) (∑ i, deriv (η i) t • v i))
      (volume.restrict I) ∧
    Integrable (fun t => A.formOperator t (u t) (∑ i, η i t • v i))
      (volume.restrict I) ∧
    Integrable (fun t => F₀ t (∑ i, η i t • v i)) (volume.restrict I) ∧
    Integrable (fun t => T.pivot (k t) (∑ i, η i t • v i)) (volume.restrict I) ∧
    -(∫ t in I, T.pivot (T.inclusion (u t)) (∑ i, deriv (η i) t • v i)) +
      (∫ t in I, A.formOperator t (u t) (∑ i, η i t • v i)) =
      (∫ t in I, F₀ t (∑ i, η i t • v i)) +
      (∫ t in I, T.pivot (k t) (∑ i, η i t • v i)) +
      F (∑ i, EnergyIntersection.smoothTensor Q I (η i) (hη i).1.continuous
        (hη i).2.1 (v i)) := by
  classical
  have hP i : Integrable (fun t => deriv (η i) t * T.pivot (T.inclusion (u t)) (v i))
      (volume.restrict I) :=
    mixedTesting_scalar_pivot_integrable T u (v i) (deriv (η i))
      ((contDiff_infty_iff_deriv.mp (hη i).1).2.continuous) (hη i).2.1.deriv
  have hB i : Integrable (fun t => η i t * A.formOperator t (u t) (v i))
      (volume.restrict I) := by
    have hi := mixedTesting_scalar_dual_integrable (A.timeAction (volume.restrict I) u)
      (v i) (η i) (hη i).1.continuous (hη i).2.1
    apply hi.congr
    filter_upwards [A.timeAction_apply_ae u] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => η i t * L (v i)) ht
  have hF i := mixedTesting_scalar_dual_integrable F₀ (v i) (η i)
    (hη i).1.continuous (hη i).2.1
  have hK i := mixedTesting_scalar_H_integrable T k hk (v i) (η i)
    (hη i).1.continuous (hη i).2.1
  have hPeq : (fun t => T.pivot (T.inclusion (u t)) (∑ i, deriv (η i) t • v i)) =
      (fun t => ∑ i, deriv (η i) t * T.pivot (T.inclusion (u t)) (v i)) := by
    funext t
    simp only [map_sum, map_smul, smul_eq_mul]
  have hBeq : (fun t => A.formOperator t (u t) (∑ i, η i t • v i)) =
      (fun t => ∑ i, η i t * A.formOperator t (u t) (v i)) := by
    funext t
    simp only [map_sum, map_smul, smul_eq_mul]
  have hFeq : (fun t => F₀ t (∑ i, η i t • v i)) =
      (fun t => ∑ i, η i t * F₀ t (v i)) := by
    funext t
    simp only [map_sum, map_smul, smul_eq_mul]
  have hKeq : (fun t => T.pivot (k t) (∑ i, η i t • v i)) =
      (fun t => ∑ i, η i t * T.pivot (k t) (v i)) := by
    funext t
    simp only [map_sum, map_smul, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hPeq]
    exact integrable_finsetSum _ (fun i _ => hP i)
  · rw [hBeq]
    exact integrable_finsetSum _ (fun i _ => hB i)
  · rw [hFeq]
    exact integrable_finsetSum _ (fun i _ => hF i)
  · rw [hKeq]
    exact integrable_finsetSum _ (fun i _ => hK i)
  · rw [hPeq, hBeq, hFeq, hKeq, map_sum]
    rw [integral_finsetSum _ (fun i _ => hP i), integral_finsetSum _ (fun i _ => hB i),
      integral_finsetSum _ (fun i _ => hF i), integral_finsetSum _ (fun i _ => hK i)]
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun i _ => heq (η i) (hη i).1 (hη i).2.1 (hη i).2.2 (v i))
    simpa only [Finset.sum_add_distrib, Finset.sum_neg_distrib] using hsum

/-- Pass the finite-test identities under strong V and actual derivative-H
convergence. The L¹H and additional-source pairings have separate, explicit
continuity inputs. This generic limit lemma does not construct public tests. -/
theorem mixedTensor_test_limit
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (μ : Measure ℝ)
    (u : Lp V 2 μ) (F₀ : Lp (V →L[ℝ] ℝ) 2 μ) (k : ℝ → H)
    (vₙ : ℕ → Lp V 2 μ) (v : Lp V 2 μ) (hv : Tendsto vₙ atTop (𝓝 v))
    (zₙ : ℕ → Lp H 2 μ) (z : Lp H 2 μ) (hz : Tendsto zₙ atTop (𝓝 z))
    (J : ℕ → ℝ) (j : ℝ) (hJ : Tendsto J atTop (𝓝 j))
    (hK : Tendsto (fun n => ∫ t, ⟪k t, T.inclusion (vₙ n t)⟫_ℝ ∂μ)
      atTop (𝓝 (∫ t, ⟪k t, T.inclusion (v t)⟫_ℝ ∂μ)))
    (hkTest : Integrable (fun t => ⟪k t, T.inclusion (v t)⟫_ℝ) μ)
    (heq : ∀ n,
      -(∫ t, ⟪T.inclusion (u t), zₙ n t⟫_ℝ ∂μ) +
        (∫ t, A.formOperator t (u t) (vₙ n t) ∂μ) =
      (∫ t, F₀ t (vₙ n t) ∂μ) +
        (∫ t, ⟪k t, T.inclusion (vₙ n t)⟫_ℝ ∂μ) + J n) :
    Integrable (fun t => ⟪T.inclusion (u t), z t⟫_ℝ) μ ∧
    Integrable (fun t => A.formOperator t (u t) (v t)) μ ∧
    Integrable (fun t => F₀ t (v t)) μ ∧
    Integrable (fun t => ⟪k t, T.inclusion (v t)⟫_ℝ) μ ∧
    -(∫ t, ⟪T.inclusion (u t), z t⟫_ℝ ∂μ) +
      (∫ t, A.formOperator t (u t) (v t) ∂μ) =
      (∫ t, F₀ t (v t) ∂μ) + (∫ t, ⟪k t, T.inclusion (v t)⟫_ℝ ∂μ) + j := by
  have huH : MemLp (fun t => T.inclusion (u t)) 2 μ :=
    T.inclusion.comp_memLp' (Lp.memLp u)
  let uH : Lp H 2 μ := huH.toLp (fun t => T.inclusion (u t))
  have hinnerEq (q : Lp H 2 μ) :
      (fun t => ⟪uH t, q t⟫_ℝ) =ᵐ[μ]
        (fun t => ⟪T.inclusion (u t), q t⟫_ℝ) := by
    filter_upwards [huH.coeFn_toLp] with t ht
    exact congrArg (fun x : H => ⟪x, q t⟫_ℝ) ht
  have hinnerIntegral (q : Lp H 2 μ) :
      (∫ t, ⟪uH t, q t⟫_ℝ ∂μ) = ∫ t, ⟪T.inclusion (u t), q t⟫_ℝ ∂μ :=
    integral_congr_ae (hinnerEq q)
  have htime : Tendsto (fun n => ∫ t, ⟪T.inclusion (u t), zₙ n t⟫_ℝ ∂μ)
      atTop (𝓝 (∫ t, ⟪T.inclusion (u t), z t⟫_ℝ ∂μ)) := by
    have hl : Tendsto (fun n => ⟪uH, zₙ n⟫_ℝ) atTop (𝓝 ⟪uH, z⟫_ℝ) :=
      (tendsto_const_nhds (x := uH)).inner hz
    simpa only [L2.inner_def, hinnerIntegral] using hl
  have hformEq (q : Lp V 2 μ) :
      (fun t => (A.timeAction μ u) t (q t)) =ᵐ[μ]
        (fun t => A.formOperator t (u t) (q t)) := by
    filter_upwards [A.timeAction_apply_ae u] with t ht
    exact congrArg (fun L : V →L[ℝ] ℝ => L (q t)) ht
  have hformIntegral (q : Lp V 2 μ) :
      (∫ t, (A.timeAction μ u) t (q t) ∂μ) =
        ∫ t, A.formOperator t (u t) (q t) ∂μ := integral_congr_ae (hformEq q)
  have hform : Tendsto (fun n => ∫ t, A.formOperator t (u t) (vₙ n t) ∂μ)
      atTop (𝓝 (∫ t, A.formOperator t (u t) (v t) ∂μ)) := by
    simpa only [hformIntegral] using dualPair_integral_tendsto
      (fun _ : ℕ => A.timeAction μ u) vₙ (A.timeAction μ u) v tendsto_const_nhds hv
  have hforcing := dualPair_integral_tendsto (fun _ : ℕ => F₀) vₙ F₀ v
    tendsto_const_nhds hv
  refine ⟨(L2.integrable_inner (𝕜 := ℝ) uH z).congr (hinnerEq z),
    (dualPair_integrable (A.timeAction μ u) v).congr (hformEq v),
    dualPair_integrable F₀ v, hkTest, ?_⟩
  exact tendsto_nhds_unique (htime.neg.add hform)
    (((hforcing.add hK).add hJ).congr (fun n => (heq n).symm))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
