/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.TimeAverages
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Euler
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.EulerEstimates
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Reconstruction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Limit
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.InitialTrace
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Forms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.TruncatedForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.WeakCompactness

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.ConcreteEvolution

open MeasureTheory MeasureTheory.Measure Filter Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- Uniformly L²-bounded dual coefficient paths can be paired with an arbitrary L²V
test: replacing the test by its cell means creates an error tending to zero. This is
the strong-test convergence used when passing measurable time coefficients. -/
theorem hilbertTriple_timeCellAverage_coefficient_passage
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) {a b : ℝ} (hab : a < b)
    (φ : Lp V 2 (timeAverageMeasure a b))
    (F : ℕ → Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (M : ℝ) (_hM : 0 ≤ M) (hF : ∀ N, ‖F N‖ ≤ M) :
    letI : CompleteSpace V := T.completeV
    Tendsto (fun N => ∫ t, F N t ((timeCellAverage a b N φ - φ) t)
      ∂timeAverageMeasure a b) atTop (𝓝 0) := by
  let : CompleteSpace V := T.completeV
  have herr : Tendsto (fun N => ‖timeCellAverage a b N φ - φ‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero] using
      ((timeCellAverage_tendsto hab φ).sub (tendsto_const_nhds (x := φ))).norm
  apply squeeze_zero_norm (fun N => ?_) (by simpa using herr.const_mul M)
  rw [Real.norm_eq_abs]
  exact (dualPair_integral_bound (F N) (timeCellAverage a b N φ - φ)).trans
    (mul_le_mul_of_nonneg_right (hF N) (norm_nonneg _))

/-- For an actual scalar-measurable form and a bounded sequence of energy paths,
the error from cell-averaging an arbitrary L²V test vanishes in the integrated form. -/
theorem hilbertTriple_timeCellAverage_form_passage
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b) (φ : Lp V 2 (timeAverageMeasure a b))
    (u : ℕ → Lp V 2 (timeAverageMeasure a b))
    (C : ℝ) (hC : 0 ≤ C) (hu : ∀ N, ‖u N‖ ≤ C) :
    letI : CompleteSpace V := T.completeV
    Tendsto (fun N => ∫ t, A.form t (u N t) ((timeCellAverage a b N φ - φ) t)
      ∂timeAverageMeasure a b) atTop (𝓝 0) := by
  let : CompleteSpace V := T.completeV
  have h := hilbertTriple_timeCellAverage_coefficient_passage T hab φ
    (fun N => A.timeAction (timeAverageMeasure a b) (u N)) (A.M * C)
    (mul_nonneg A.M_nonneg hC) (fun N => (A.timeAction_norm_le (u N)).trans
      (mul_le_mul_of_nonneg_left (hu N) A.M_nonneg))
  have heq : (fun N => ∫ t, A.form t (u N t) ((timeCellAverage a b N φ - φ) t)
      ∂timeAverageMeasure a b) =
      (fun N => ∫ t, A.timeAction (timeAverageMeasure a b) (u N) t
        ((timeCellAverage a b N φ - φ) t) ∂timeAverageMeasure a b) := by
    funext N
    apply integral_congr_ae
    filter_upwards [A.timeAction_apply_ae (u N)] with t ht
    rw [ht, MeasurableEnergyForm.formOperator_apply]
  rw [heq]
  exact h

set_option maxHeartbeats 400000 in
-- The implicit Euler construction elaborates the concrete energy and pivot spaces.
/-- For every positive number of steps, a merely measurable-time elliptic kernel,
arbitrary L²(D) initial data and arbitrary L² dual forcing produce the unique
finite Euler evolution. The displayed equation uses the actual scalar Lebesgue
cell integrals. `N - 1` translates the averaging API's mesh convention. -/
theorem boundedOpen_kernel_implicitEuler {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {a b : ℝ} (hab : a < b)
    (N : ℕ) (hN : 1 ≤ N)
    (F : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₀ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    let n := N - 1
    let T := energyTriple hd s hs0 hs1 D hD
    let A := kernelEnergyForm hd hs0 hs1 D hD hb hK hlambda hΛ
    let τ := (b - a) / (n + 1 : ℕ)
    let u := implicitEuler T A rfl hab n F h₀
    let h := implicitEulerState T A rfl hab n F h₀
    n + 1 = N ∧ h 0 = h₀ ∧
    (∀ k : Fin (n + 1), h ⟨k.val + 1, by omega⟩ = HsZero.toL2Domain s D (u k)) ∧
    (∀ (k : Fin (n + 1)) (v : HsZero d s D),
      τ⁻¹ * inner ℝ (HsZero.toL2Domain s D (u k)) (HsZero.toL2Domain s D v) +
        τ⁻¹ * (∫ t in timeCell a b n k,
          energyForm K t (Hs.toL2 s (u k : Hs d s)) (Hs.toL2 s (v : Hs d s))) =
        τ⁻¹ * (∫ t in timeCell a b n k, F t v) +
          τ⁻¹ * inner ℝ (h ⟨k.val, by omega⟩) (HsZero.toL2Domain s D v)) ∧
    (0 < τ ∧ timePartitionPoint a b n 0 = a ∧ timePartitionPoint a b n (n + 1) = b ∧
      (∀ k : Fin (n + 2), a ≤ timePartitionPoint a b n k.val ∧
        timePartitionPoint a b n k.val ≤ b) ∧
      (∀ k : Fin (n + 1), timePartitionPoint a b n k.val <
        timePartitionPoint a b n (k.val + 1))) ∧
    (∀ (u' : Fin (n + 1) → HsZero d s D)
      (h' : Fin (n + 2) → Lp ℝ 2 ((volume : Measure (Space d)).restrict D)),
      h' 0 = h₀ →
      (∀ k : Fin (n + 1), h' ⟨k.val + 1, by omega⟩ = HsZero.toL2Domain s D (u' k)) →
      (∀ (k : Fin (n + 1)) (v : HsZero d s D),
        τ⁻¹ * inner ℝ (HsZero.toL2Domain s D (u' k)) (HsZero.toL2Domain s D v) +
          τ⁻¹ * (∫ t in timeCell a b n k,
            energyForm K t (Hs.toL2 s (u' k : Hs d s)) (Hs.toL2 s (v : Hs d s))) =
          τ⁻¹ * (∫ t in timeCell a b n k, F t v) +
            τ⁻¹ * inner ℝ (h' ⟨k.val, by omega⟩) (HsZero.toL2Domain s D v)) →
      u' = u ∧ h' = h) := by
  let n := N - 1
  let T := energyTriple hd s hs0 hs1 D hD
  let A := kernelEnergyForm hd hs0 hs1 D hD hb hK hlambda hΛ
  let u := implicitEuler T A rfl hab n F h₀
  have heval (t : ℝ) (v w : HsZero d s D) : A.form t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
    kernelEnergyForm_apply hd hs0 hs1 D hD hb hK hlambda hΛ t v w
  change n + 1 = N ∧ _
  refine ⟨Nat.sub_add_cancel hN, implicitEulerState_initial T A rfl hab n F h₀,
    implicitEulerState_succ T A rfl hab n F h₀, ?_, implicitEuler_time_bounds hab n, ?_⟩
  · intro k v
    have heq := implicitEuler_step_equation T A rfl hab n F h₀ k v
    conv_lhs at heq =>
      rhs
      rw [A.timeAverageForm_eq_volume hab n k (u k) v]
    conv_rhs at heq =>
      lhs
      rw [timeAverageForcing_eq_volume hab n k F v]
    simpa only [heval, T, energyTriple_inclusion_apply] using heq
  · intro u' h' hinitial hstate heq
    apply implicitEuler_unique T A rfl hab n F h₀ u' h' hinitial hstate
    intro k v
    conv_lhs =>
      rhs
      rw [A.timeAverageForm_eq_volume hab n k (u' k) v]
    conv_rhs =>
      lhs
      rw [timeAverageForcing_eq_volume hab n k F v]
    simpa only [heval, T, energyTriple_inclusion_apply] using heq k v

set_option maxHeartbeats 400000 in
-- The implicit Euler construction elaborates the concrete energy and pivot spaces.
/-- Actual measurable-time elliptic kernels yield an L²V* discrete derivative
for every positive step count and arbitrary L²(D) initial data. The first
difference uses the pivot of that datum directly, without a V lift. -/
theorem boundedOpen_kernel_implicitEuler_dualDerivative {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {a b : ℝ} (hab : a < b)
    (N : ℕ) (hN : 1 ≤ N)
    (F : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₀ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    let n := N - 1
    let T := energyTriple hd s hs0 hs1 D hD
    let A := kernelEnergyForm hd hs0 hs1 D hD hb hK hlambda hΛ
    let τ := (b - a) / (n + 1 : ℕ)
    let h := implicitEulerState T A rfl hab n F h₀
    let δ := implicitEulerDualDerivative T A rfl hab n F h₀
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    n + 1 = N ∧
      (∀ k : Fin (n + 1), δ k = τ⁻¹ •
        (T.pivotCLM (h ⟨k.val + 1, by omega⟩) - T.pivotCLM (h ⟨k.val, by omega⟩))) ∧
      δ 0 = τ⁻¹ • (T.pivotCLM (h 1) - T.pivotCLM h₀) ∧
      (∑ k : Fin (n + 1), τ * ‖δ k‖ ^ 2) ≤
        2 * ‖F‖ ^ 2 + 2 * (Λ / 2) ^ 2 * A.α⁻¹ * R := by
  let n := N - 1
  let T := energyTriple hd s hs0 hs1 D hD
  let A := kernelEnergyForm hd hs0 hs1 D hD hb hK hlambda hΛ
  refine ⟨Nat.sub_add_cancel hN, implicitEuler_dualDerivative_eq T A rfl hab n F h₀,
    ?_, implicitEuler_dualDerivative_bound T A rfl hab n F h₀⟩
  have hone : (⟨0 + 1, by omega⟩ : Fin (n + 2)) = 1 := Fin.ext (by simp)
  exact (implicitEuler_dualDerivative_eq T A rfl hab n F h₀ ⟨0, by omega⟩).trans
    (congrArg (fun k : Fin (n + 2) => ((b - a) / (n + 1 : ℕ))⁻¹ •
      (T.pivotCLM (implicitEulerState T A rfl hab n F h₀ k) - T.pivotCLM h₀)) hone)

/-- Bounded L² energy paths and genuine L² continuous-dual derivative paths on a
Hilbert triple have one common subsequence. Every scalar continuous linear
functional converges, including those on the pair, and both limiting norms satisfy
lower semicontinuity. The dual path is not required to have spatial L² values. -/
theorem hilbertTriple_bochnerHilbert_weak_subsequence
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (T : HilbertTriple V H)
    {a b : ℝ} (_hab : a < b)
    (u : ℕ → Lp V 2 (timeAverageMeasure a b))
    (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (C B : ℝ) :
    (∀ n, ‖u n‖ ≤ C) → (∀ n, ‖g n‖ ≤ B) →
    ∃ v : Lp V 2 (timeAverageMeasure a b),
      ∃ f : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ‖v‖ ≤ C ∧ ‖f‖ ≤ B ∧
      ‖v‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop ∧
      ‖f‖ ≤ liminf (fun n => ‖g (σ n)‖) atTop ∧
      ENNReal.ofReal ‖v‖ ≤ liminf (fun n => ENNReal.ofReal ‖u (σ n)‖) atTop ∧
      ENNReal.ofReal ‖f‖ ≤ liminf (fun n => ENNReal.ofReal ‖g (σ n)‖) atTop ∧
      (∀ ℓ : Lp V 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (u (σ n))) atTop (𝓝 (ℓ v))) ∧
      (∀ ℓ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (g (σ n))) atTop (𝓝 (ℓ f))) ∧
      (∀ ℓ : (Lp V 2 (timeAverageMeasure a b) ×
          Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) →L[ℝ] ℝ,
        Tendsto (fun n => ℓ (u (σ n), g (σ n))) atTop (𝓝 (ℓ (v, f)))) := by
  intro hu hg
  let : CompleteSpace V := T.completeV
  let : SecondCountableTopology V := T.separableV
  obtain ⟨v, f, σ, hσ, _hv, _hf, hvlim, hflim, hpair⟩ :=
    bochnerHilbert_weak_subsequence (timeAverageMeasure a b) u g C B hu hg
  refine ⟨v, f, σ, hσ, ?_, ?_, ?_, ?_, ?_, ?_, hvlim, hflim, hpair⟩
  · exact weakLimit_norm_le_of_bound _ v hvlim C (Eventually.of_forall (fun n => hu (σ n)))
  · exact weakLimit_norm_le_of_bound _ f hflim B (Eventually.of_forall (fun n => hg (σ n)))
  · exact weakLimit_norm_le _ v hvlim C (fun n => hu (σ n))
  · exact weakLimit_norm_le _ f hflim B (fun n => hg (σ n))
  · exact weakLimit_enorm_le _ v hvlim
  · exact weakLimit_enorm_le _ f hflim

/-- Starting with arbitrary H initial data and L²V* forcing, actual Euler weak
limits satisfy the limiting equation for every L²V test under only scalar time
measurability of the form. The a.e. set works simultaneously for all v∈V. -/
theorem hilbertTriple_implicitEuler_limit_operator_equation
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
    {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ φ : Lp V 2 (timeAverageMeasure a b),
        Tendsto (fun n => ∫ t, ∑ k : Fin (σ n + 1),
          (timeCell a b (σ n) k).indicator
            (fun t => A.timeAverageForm hab (σ n) k
              (implicitEuler T A hω hab (σ n) F h₀ k) (φ t)) t
          ∂timeAverageMeasure a b) atTop
          (𝓝 (∫ t, A.form t (u t) (φ t) ∂timeAverageMeasure a b))) ∧
      g = F - A.timeAction (timeAverageMeasure a b) u ∧
      (∀ φ : Lp V 2 (timeAverageMeasure a b),
        (∫ t, g t (φ t) ∂timeAverageMeasure a b) +
          (∫ t, A.form t (u t) (φ t) ∂timeAverageMeasure a b) =
          ∫ t, F t (φ t) ∂timeAverageMeasure a b) ∧
      (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V,
        g t v + A.form t (u t) v = F t v) := by
  obtain ⟨u, g, σ, hσ, hu, hg, _⟩ := implicitEuler_weak_limits T A hω hab F h₀
  obtain ⟨heq, htest, hae⟩ :=
    implicitEuler_limit_operator_equation T A hω hab F h₀ u g σ hσ hu hg
  refine ⟨u, g, σ, hσ, ?_, heq, htest, ?_⟩
  · exact fun φ => implicitEuler_form_limit T A hω hab F h₀ u σ hσ hu φ
  · filter_upwards [hae] with t ht v
    rw [ht, _root_.sub_apply, MeasurableEnergyForm.formOperator_apply]
    ring

/-- Arbitrary H data and L² dual forcing produce an actual Euler limit with
the distributional equation, the full form equation, and a closed-interval H
trace. Both new limit results are applied to the extracted weak subsequence. -/
theorem hilbertTriple_implicitEuler_limit_energyClass
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
    {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
      HasEnergyTimeDerivative T (Ioo a b)
        ((timeAverageMeasure_eq_open a b) ▸ u)
        ((timeAverageMeasure_eq_open a b) ▸ g) ∧
      (((timeAverageMeasure_eq_open a b) ▸ u),
        ((timeAverageMeasure_eq_open a b) ▸ g)) ∈ EnergyTimeClass T (Ioo a b) ∧
      g = F - A.timeAction (timeAverageMeasure a b) u ∧
      (∀ φ : Lp V 2 (timeAverageMeasure a b),
        (∫ t, g t (φ t) ∂timeAverageMeasure a b) +
          (∫ t, A.form t (u t) (φ t) ∂timeAverageMeasure a b) =
          ∫ t, F t (φ t) ∂timeAverageMeasure a b) ∧
      (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V,
        g t v + A.form t (u t) v = F t v) ∧
      ∃ (h : ℝ → H) (G : ℝ → V →L[ℝ] ℝ),
        ContinuousOn h (Icc a b) ∧
        h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (u t)) ∧
        AbsolutelyContinuousOnInterval G a b ∧
        (∀ t ∈ Icc a b, T.pivot (h t) = G t) ∧
        ∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
          G t - G r = ∫ τ in r..t, g τ := by
  obtain ⟨u, g, σ, hσ, hu, hg, _⟩ := implicitEuler_weak_limits T A hω hab F h₀
  have hd := implicitEuler_limit_timeDerivative T A hω hab F h₀ u g σ hσ hu hg
  obtain ⟨hw, heq, htest, hae, htrace⟩ :=
    implicitEuler_limit_energyClass T A hω hab F h₀ u g σ hσ hu hg
  refine ⟨u, g, hd, hw, heq, htest, ?_, htrace⟩
  filter_upwards [hae] with t ht v
  rw [ht, _root_.sub_apply, MeasurableEnergyForm.formOperator_apply]
  ring

/-- Arbitrary H data and L²V* forcing: discrete endpoint tests retain the datum,
and extraction of the actual Euler weak limits gives a continuous H trace with
that initial value. Both endpoint formulas are applied without a V norm of h₀
or an assumed limiting value of any Euler time slice. -/
theorem hilbertTriple_implicitEuler_limit_initial_trace
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T) (hω : A.ω = 0)
    {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    (∀ (N : ℕ) (η : ℝ → ℝ), ContDiff ℝ 1 η → η b = 0 → ∀ v : V,
      (∫ t in a..b, T.pivotCLM (eulerAffinePath T A hω hab N F h₀ t) v * deriv η t) =
        -(∫ t in a..b, eulerDualDerivativePath T A hω hab N F h₀ t v * η t) -
          η a * T.pivotCLM h₀ v) ∧
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
        ∃ (h : ℝ → H) (G : ℝ → V →L[ℝ] ℝ),
          (((timeAverageMeasure_eq_open a b) ▸ u),
            ((timeAverageMeasure_eq_open a b) ▸ g)) ∈ EnergyTimeClass T (Ioo a b) ∧
          g = F - A.timeAction (timeAverageMeasure a b) u ∧
          ContinuousOn h (Icc a b) ∧
          h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (u t)) ∧
          h a = h₀ ∧
          AbsolutelyContinuousOnInterval G a b ∧
          (∀ t ∈ Icc a b, T.pivot (h t) = G t) ∧
          (∀ r ∈ Icc a b, ∀ t ∈ Icc a b,
            G t - G r = ∫ τ in r..t, g τ) ∧
          ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → η b = 0 → ∀ v : V,
            (∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂timeAverageMeasure a b) =
              -(∫ t, η t * g t v ∂timeAverageMeasure a b) - η a * T.pivot h₀ v := by
  refine ⟨?_, ?_⟩
  · intro N η hη hηb v
    exact implicitEuler_initial_ibp T A hω hab F h₀ N η hη hηb v
  · obtain ⟨u, g, σ, hσ, hu, hg, _⟩ := implicitEuler_weak_limits T A hω hab F h₀
    obtain ⟨hw, heq, _, _, h, G, hh, hae, hG, hmatch, hinc⟩ :=
      implicitEuler_limit_energyClass T A hω hab F h₀ u g σ hσ hu hg
    refine ⟨u, g, h, G, hw, heq, hh, hae, ?_, hG, hmatch, hinc, ?_⟩
    · exact implicitEuler_limit_initial_trace T A hω hab F h₀ u g σ hσ hu hg h hh hae
    · intro η hη hηb v
      exact implicitEuler_limit_initial_ibp T A hω hab F h₀ u g σ hσ hu hg η hη hηb v

/-- The whole-space elliptic kernel is used with its Gårding mass, rather than
as a strictly coercive form. The constructed equation and H initial trace are
unshifted, for arbitrary global L² data and L² energy-dual forcing. -/
theorem wholeSpace_kernel_garding_parabolic_exists {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {a b : ℝ} (hab : a < b)
    (F : Lp ((Hs d s) →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₀ : Lp ℝ 2 (volume : Measure (Space d))) :
    let T := wholeSpaceEnergyTriple hd s hs0 hs1
    let A := wholeSpaceKernelForm hd hs0 hs1 hK hlambda hΛ
    let C := Real.exp (A.ω * (b - a))
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∃ u : Lp (Hs d s) 2 (timeAverageMeasure a b),
      ∃ g : Lp ((Hs d s) →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
        ∃ h : ℝ → Lp ℝ 2 (volume : Measure (Space d)),
          IsParabolicSolution T A a b F h₀ u g h ∧
          (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : Hs d s,
            g t v + energyForm K t (Hs.toL2 s (u t)) (Hs.toL2 s v) = F t v) ∧
          h a = h₀ ∧ (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C ^ 2 * R) ∧
          A.α * ‖u‖ ^ 2 ≤ C ^ 2 * R := by
  exact garding_parabolic_exists_concrete (wholeSpaceEnergyTriple hd s hs0 hs1)
    (wholeSpaceKernelForm hd hs0 hs1 hK hlambda hΛ) hab F h₀
    (fun t v w => energyForm K t (Hs.toL2 s v) (Hs.toL2 s w))
    (fun t v w => hsKernelBilin_apply hd hK hlambda hΛ t v w)

/-- The whole-space short-jump equation also has an unshifted solution with
arbitrary L² initial data, dual forcing and the explicit exponential bounds. -/
theorem wholeSpace_jumpTruncated_garding_parabolic_exists {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    {a b : ℝ} (hab : a < b)
    (F : Lp ((Hs d s) →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₀ : Lp ℝ 2 (volume : Measure (Space d))) :
    let T := wholeSpaceEnergyTriple hd s hs0 hs1
    let A := jumpTruncatedForm hd hs0 hs1 hK hlambda hΛ hρ
    let C := Real.exp (A.ω * (b - a))
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∃ u : Lp (Hs d s) 2 (timeAverageMeasure a b),
      ∃ g : Lp ((Hs d s) →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
        ∃ h : ℝ → Lp ℝ 2 (volume : Measure (Space d)),
          IsParabolicSolution T A a b F h₀ u g h ∧
          (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : Hs d s,
            g t v + energyForm (jumpTruncatedKernel K ρ) t
              (Hs.toL2 s (u t)) (Hs.toL2 s v) = F t v) ∧
          h a = h₀ ∧ (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C ^ 2 * R) ∧
          A.α * ‖u‖ ^ 2 ≤ C ^ 2 * R := by
  exact garding_parabolic_exists_concrete (wholeSpaceEnergyTriple hd s hs0 hs1)
    (jumpTruncatedForm hd hs0 hs1 hK hlambda hΛ hρ) hab F h₀
    (fun t v w => energyForm (jumpTruncatedKernel K ρ) t (Hs.toL2 s v) (Hs.toL2 s w))
    (jumpTruncatedForm_apply hd hs0 hs1 hK hlambda hΛ hρ)

/-- The short-jump Gårding bound gives an evolution on an arbitrary open set. The resulting
equation and initial trace have no added mass term. -/
theorem jumpTruncated_zero_garding_parabolic_exists {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    {a b : ℝ} (hab : a < b)
    (F : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₀ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T := energyTriple hd s hs0 hs1 D hD
    let A := jumpTruncatedZeroForm hd hs0 hs1 D hD hK hlambda hΛ hρ
    let C := Real.exp (A.ω * (b - a))
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∃ u : Lp (HsZero d s D) 2 (timeAverageMeasure a b),
      ∃ g : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
        ∃ h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D),
          IsParabolicSolution T A a b F h₀ u g h ∧
          (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : HsZero d s D,
            g t v + energyForm (jumpTruncatedKernel K ρ) t
              (Hs.toL2 s (u t : Hs d s)) (Hs.toL2 s (v : Hs d s)) = F t v) ∧
          h a = h₀ ∧ (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C ^ 2 * R) ∧
          A.α * ‖u‖ ^ 2 ≤ C ^ 2 * R := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  exact garding_parabolic_exists_concrete (energyTriple hd s hs0 hs1 D hD)
    (jumpTruncatedZeroForm hd hs0 hs1 D hD hK hlambda hΛ hρ) hab F h₀
    (fun t v w => energyForm (jumpTruncatedKernel K ρ) t
      (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)))
    (jumpTruncatedZeroForm_apply hd hs0 hs1 D hD hK hlambda hΛ hρ)


/-- The original zero-exterior short-jump equation contracts in domain L²,
even though its existence construction uses a nonzero Gårding shift. -/
theorem jumpTruncated_zero_evolution_contraction {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {ρ : ℝ} (hρ : 0 < ρ)
    (a b : ℝ) (hab : a ≤ b)
    (h₁ h₂ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T := energyTriple hd s hs0 hs1 D hD
    let A := jumpTruncatedZeroForm hd hs0 hs1 D hD hK hlambda hΛ hρ
    ‖evolution T A a b hab h₁ - evolution T A a b hab h₂‖ ≤ ‖h₁ - h₂‖ ∧
      ‖evolution T A a b hab h₁‖ ≤ ‖h₁‖ := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let T := energyTriple hd s hs0 hs1 D hD
  let A := jumpTruncatedZeroForm hd hs0 hs1 D hD hK hlambda hΛ hρ
  have hA : ∀ t v, 0 ≤ A.form t v v :=
    jumpTruncatedZeroForm_nonnegative hd hs0 hs1 D hD hK hlambda hΛ hρ
  refine ⟨evolution_contraction T A hA a b hab h₁ h₂, ?_⟩
  simpa only [evolution_zero, sub_zero] using evolution_contraction T A hA a b hab h₁ 0

end MathLeanDirichletHeatKernelBounds.Internal.Variational.ConcreteEvolution
