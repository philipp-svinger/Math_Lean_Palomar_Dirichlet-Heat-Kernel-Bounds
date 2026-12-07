/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.InitialTrace
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.EnergyIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Measurable-time parabolic equations for coercive and Gårding forms with H initial data.
The solution predicate records only the equation, derivative, and trace conditions;
existence and energy estimates are proved below. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal InnerProductSpace ContDiff

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A variational solution, with a continuous H representative and an L²V* derivative. -/
def IsParabolicSolution (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h : ℝ → H) : Prop :=
  (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
    ∀ v : V, -(∫ t, deriv η t * T.pivot (T.inclusion (u t)) v
      ∂timeAverageMeasure a b) = ∫ t, η t * g t v ∂timeAverageMeasure a b) ∧
  g = F - A.timeAction (timeAverageMeasure a b) u ∧
  ContinuousOn h (Icc a b) ∧
  h =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (u t)) ∧ h a = h₀

private theorem derivative_transport (T : HilbertTriple V H) (a b : ℝ)
    {μ : Measure ℝ} (hμ : μ = volume.restrict (Ioo a b))
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ) :
    HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g) ↔
      (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
        ∀ v : V, -(∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂μ) =
          ∫ t, η t * g t v ∂μ) := by
  subst μ
  rfl

variable (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
  {a b : ℝ} (hab : a < b)
  (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)

include hab in
/-- Existence for scalar-measurable, uniformly strictly coercive forms, arbitrary
H initial data and L²V* forcing. No subsequence appears in the solution API. -/
theorem coercive_parabolic_exists (hω : A.ω = 0) :
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b), ∃ h : ℝ → H,
        IsParabolicSolution T A a b F h₀ u g h := by
  obtain ⟨u, g, σ, hσ, hu, hg, _⟩ := implicitEuler_weak_limits T A hω hab F h₀
  have hw := implicitEuler_limit_timeDerivative T A hω hab F h₀ u g σ hσ hu hg
  obtain ⟨_, heq, _, _, h, G, hh, hae, _⟩ :=
    implicitEuler_limit_energyClass T A hω hab F h₀ u g σ hσ hu hg
  exact ⟨u, g, h,
    (derivative_transport T a b (timeAverageMeasure_eq_open a b) u g).mp hw,
    heq, hh, hae,
    implicitEuler_limit_initial_trace T A hω hab F h₀ u g σ hσ hu hg h hh hae⟩

variable {T A F h₀}
  {u : Lp V 2 (timeAverageMeasure a b)}
  {g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {h : ℝ → H}

/-- The solution's distributional equation gives membership in the existing W graph space. -/
theorem IsParabolicSolution.timeDerivative
    (hs : IsParabolicSolution T A a b F h₀ u g h) :
    HasEnergyTimeDerivative T (Ioo a b)
      ((timeAverageMeasure_eq_open a b) ▸ u) ((timeAverageMeasure_eq_open a b) ▸ g) :=
  (derivative_transport T a b (timeAverageMeasure_eq_open a b) u g).mpr hs.1

/-- One common null set suffices for the equation against every spatial energy test. -/
theorem IsParabolicSolution.equation_ae
    (hs : IsParabolicSolution T A a b F h₀ u g h) :
    ∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V, g t v + A.form t (u t) v = F t v := by
  have heq : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[timeAverageMeasure a b]
      fun t => F t - A.formOperator t (u t) := by
    rw [hs.2.1]
    filter_upwards [Lp.coeFn_sub F (A.timeAction (timeAverageMeasure a b) u),
      A.timeAction_apply_ae u] with t ht hA
    rw [ht, Pi.sub_apply, hA]
  filter_upwards [heq] with t ht v
  rw [ht, _root_.sub_apply, MeasurableEnergyForm.formOperator_apply]
  ring

include hab in
private theorem pairing_energy_transport {μ : Measure ℝ}
    (hμ : μ = volume.restrict (Ioo a b))
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ)
    (hw : HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g))
    (h : ℝ → H) (hc : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[μ] (fun t => T.inclusion (u t)))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, g s (u s)) = (1 / 2 : ℝ) * ‖h t‖ ^ 2 -
      (1 / 2 : ℝ) * ‖h r‖ ^ 2 := by
  subst μ
  have heq := energyTrace_unique T a b hab u h _ hc
    (energyTraceRep_spec T a b hab ⟨(u, g), hw⟩).1 hae
    (energyTraceRep_spec T a b hab ⟨(u, g), hw⟩).2
  rw [energy_identity T a b hab u g hw r t hr ht hrt, ← heq ht, ← heq hr]

private theorem form_integrable (A : MeasurableEnergyForm T) {μ : Measure ℝ}
    (u : Lp V 2 μ) : Integrable (fun t => A.form t (u t) (u t)) μ := by
  apply (dualPair_integrable (A.timeAction μ u) u).congr
  filter_upwards [A.timeAction_apply_ae u] with t ht
  rw [ht, MeasurableEnergyForm.formOperator_apply]

private theorem subinterval_integrable {f : ℝ → ℝ}
    (hf : Integrable f (timeAverageMeasure a b))
    {r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    IntervalIntegrable f volume r t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrt]
  change IntegrableOn f (Ioc a b) at hf
  exact hf.mono_set (Ioc_subset_Ioc hr.1 ht.2)

include hab in
/-- Exact energy balance on every closed subinterval, including both endpoints,
deduced from the limiting equation for any variational solution. -/
theorem parabolic_energy_identity
    (hs : IsParabolicSolution T A a b F h₀ u g h)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (1 / 2 : ℝ) * ‖h t‖ ^ 2 + (∫ s in r..t, A.form s (u s) (u s)) =
      (1 / 2 : ℝ) * ‖h r‖ ^ 2 + ∫ s in r..t, F s (u s) := by
  have hid := pairing_energy_transport hab (timeAverageMeasure_eq_open a b)
    u g hs.timeDerivative h hs.2.2.1 hs.2.2.2.1 r t hr ht hrt
  have hpair := subinterval_integrable (dualPair_integrable g u) hr ht hrt
  have hform := subinterval_integrable (form_integrable A u) hr ht hrt
  have heq : (∫ s in r..t, g s (u s)) + (∫ s in r..t, A.form s (u s) (u s)) =
      ∫ s in r..t, F s (u s) := by
    rw [← intervalIntegral.integral_add hpair hform]
    rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hrt]
    apply integral_congr_ae
    have hae := hs.equation_ae
    have hsub : volume.restrict (Ioc r t) ≤ timeAverageMeasure a b :=
      Measure.restrict_mono (Ioc_subset_Ioc hr.1 ht.2) le_rfl
    filter_upwards [ae_mono hsub hae] with s hs
    exact hs (u s)
  linarith

private theorem lp_integral_sq {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (f : Lp E 2 μ) :
    ∫ t, ‖f t‖ ^ 2 ∂μ = ‖f‖ ^ 2 := by
  have hi : 0 ≤ ∫ t, ‖f t‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hn : ‖f‖ = (∫ t, ‖f t‖ ^ 2 ∂μ) ^ (2 : ℝ)⁻¹ := by
    rw [Lp.norm_def, (Lp.memLp f).eLpNorm_eq_integral_rpow_norm (by norm_num)
      (by simp)]
    simp [ENNReal.toReal_ofReal, Real.rpow_nonneg hi]
  rw [hn, ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

private theorem young_bound (c x y : ℝ) (hc : 0 < c) :
    2 * x * y ≤ c * y ^ 2 + c⁻¹ * x ^ 2 := by
  calc
    2 * x * y ≤ (c * y ^ 2 * c + x ^ 2) / c := by
      apply (le_div_iff₀ hc).mpr
      nlinarith [sq_nonneg (c * y - x)]
    _ = c * y ^ 2 + c⁻¹ * x ^ 2 := by field_simp

include hab in
/-- The coercive estimate on each initial segment, derived from the exact
solution energy identity and Young's inequality, without Euler-limit bounds. -/
theorem parabolic_energy_bound_prefix (hω : A.ω = 0)
    (hs : IsParabolicSolution T A a b F h₀ u g h)
    (t : ℝ) (ht : t ∈ Icc a b) :
    ‖h t‖ ^ 2 + A.α * (∫ s in a..t, ‖u s‖ ^ 2) ≤
      ‖h₀‖ ^ 2 + A.α⁻¹ * (∫ s in a..t, ‖F s‖ ^ 2) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hu : Integrable (fun s => ‖u s‖ ^ 2) (timeAverageMeasure a b) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hF : Integrable (fun s => ‖F s‖ ^ 2) (timeAverageMeasure a b) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hui := subinterval_integrable hu ha ht ht.1
  have hFi := subinterval_integrable hF ha ht ht.1
  have hp := subinterval_integrable (dualPair_integrable F u) ha ht ht.1
  have hAi := subinterval_integrable (form_integrable A u) ha ht ht.1
  have hco : A.α * (∫ s in a..t, ‖u s‖ ^ 2) ≤
      ∫ s in a..t, A.form s (u s) (u s) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ht.1 (hui.const_mul _) hAi
    intro s _
    simpa only [hω, zero_mul, sub_zero] using A.garding s (u s)
  have hy : 2 * (∫ s in a..t, F s (u s)) ≤
      A.α * (∫ s in a..t, ‖u s‖ ^ 2) +
        A.α⁻¹ * (∫ s in a..t, ‖F s‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hui.const_mul _) (hFi.const_mul _)]
    apply intervalIntegral.integral_mono_on ht.1 (hp.const_mul _)
      ((hui.const_mul _).add (hFi.const_mul _))
    intro s _
    have hdual : F s (u s) ≤ ‖F s‖ * ‖u s‖ :=
      (le_abs_self _).trans ((F s).le_opNorm (u s))
    exact (mul_le_mul_of_nonneg_left hdual (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by simpa only [mul_assoc] using young_bound A.α ‖F s‖ ‖u s‖ A.α_pos)
  have hid := parabolic_energy_identity hab hs a t ha ht ht.1
  rw [hs.2.2.2.2] at hid
  linarith

include hab in
/-- Uniform C_H and L²V bounds for every solution. The constant depends only
on the strict coercivity constant and the two data norms. -/
theorem parabolic_energy_bound (hω : A.ω = 0)
    (hs : IsParabolicSolution T A a b F h₀ u g h) :
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ R) ∧ A.α * ‖u‖ ^ 2 ≤ R := by
  dsimp only
  have hF : Integrable (fun s => ‖F s‖ ^ 2) (timeAverageMeasure a b) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  constructor
  · intro t ht
    have hp := parabolic_energy_bound_prefix hab hω hs t ht
    have hn : 0 ≤ ∫ s in a..t, ‖u s‖ ^ 2 :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => sq_nonneg _)
    have hFn : (∫ s in a..t, ‖F s‖ ^ 2) ≤ ‖F‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le ht.1, ← lp_integral_sq F]
      exact setIntegral_mono_set hF (Eventually.of_forall (fun _ => sq_nonneg _))
        (Eventually.of_forall (fun _ hx => ⟨hx.1, hx.2.trans ht.2⟩))
    have hFm := mul_le_mul_of_nonneg_left hFn (inv_nonneg.mpr A.α_pos.le)
    have hun := mul_nonneg A.α_pos.le hn
    linarith
  · have hp := parabolic_energy_bound_prefix hab hω hs b ⟨hab.le, le_rfl⟩
    rw [intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_of_le hab.le] at hp
    change ‖h b‖ ^ 2 + A.α * (∫ s, ‖u s‖ ^ 2 ∂timeAverageMeasure a b) ≤
      ‖h₀‖ ^ 2 + A.α⁻¹ * (∫ s, ‖F s‖ ^ 2 ∂timeAverageMeasure a b) at hp
    rw [lp_integral_sq u, lp_integral_sq F] at hp
    linarith [sq_nonneg ‖h b‖]

private theorem coercive_exists_concrete (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) (hω : A.ω = 0)
    (B : ℝ → V → V → ℝ) (hB : ∀ t v w, A.form t v w = B t v w) :
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b), ∃ h : ℝ → H,
        IsParabolicSolution T A a b F h₀ u g h ∧
        (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V, g t v + B t (u t) v = F t v) ∧
        (∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
          (1 / 2 : ℝ) * ‖h t‖ ^ 2 + (∫ τ in r..t, B τ (u τ) (u τ)) =
            (1 / 2 : ℝ) * ‖h r‖ ^ 2 + ∫ τ in r..t, F τ (u τ)) ∧
        (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ R) ∧ A.α * ‖u‖ ^ 2 ≤ R := by
  obtain ⟨u, g, h, hs⟩ := coercive_parabolic_exists T A hab F h₀ hω
  refine ⟨u, g, h, hs, ?_, ?_, parabolic_energy_bound hab hω hs⟩
  · filter_upwards [hs.equation_ae] with t ht
    intro v
    rw [← hB t (u t) v]
    exact ht v
  · intro r hr t ht hrt
    have hid := parabolic_energy_identity hab hs r t hr ht hrt
    have hi : (∫ τ in r..t, A.form τ (u τ) (u τ)) =
        ∫ τ in r..t, B τ (u τ) (u τ) := by
      apply intervalIntegral.integral_congr
      intro τ _
      exact hB τ (u τ) (u τ)
    rw [hi] at hid
    exact hid

/-- Bounded-open elliptic kernels with genuine L²(D) initial data and L² energy
dual forcing: the concrete kernel equation, endpoint energy identity, and uniform
energy bounds. The kernel is allowed to depend measurably on time. -/
theorem kernel_coercive_parabolic_exists {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) {a b : ℝ} (hab : a < b)
    (F : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₀ : Lp ℝ 2 ((volume : Measure (Space d)).restrict D)) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    let T := energyTriple hd s hs0 hs1 D hD
    let A := kernelEnergyForm hd hs0 hs1 D hD hb hK hlambda hΛ
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∃ u : Lp (HsZero d s D) 2 (timeAverageMeasure a b),
      ∃ g : Lp ((HsZero d s D) →L[ℝ] ℝ) 2 (timeAverageMeasure a b),
        ∃ h : ℝ → Lp ℝ 2 ((volume : Measure (Space d)).restrict D),
          IsParabolicSolution T A a b F h₀ u g h ∧
          (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : HsZero d s D,
            g t v + energyForm K t (Hs.toL2 s (u t : Hs d s))
              (Hs.toL2 s (v : Hs d s)) = F t v) ∧
          (∀ r ∈ Icc a b, ∀ t ∈ Icc a b, r ≤ t →
            (1 / 2 : ℝ) * ‖h t‖ ^ 2 +
              (∫ τ in r..t, energyForm K τ (Hs.toL2 s (u τ : Hs d s))
                (Hs.toL2 s (u τ : Hs d s))) =
              (1 / 2 : ℝ) * ‖h r‖ ^ 2 + ∫ τ in r..t, F τ (u τ)) ∧
          (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ R) ∧ A.α * ‖u‖ ^ 2 ≤ R := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  exact coercive_exists_concrete (energyTriple hd s hs0 hs1 D hD)
    (kernelEnergyForm hd hs0 hs1 D hD hb hK hlambda hΛ) hab F h₀ rfl
    (fun t v w => energyForm K t (Hs.toL2 s (v : Hs d s))
      (Hs.toL2 s (w : Hs d s)))
    (kernelEnergyForm_apply hd hs0 hs1 D hD hb hK hlambda hΛ)

section ExponentialChange

private theorem scalar_pivot_test_integrable (T : HilbertTriple V H)
    (I : Set ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (u : Lp V 2 (volume.restrict I)) (v : V) :
    Integrable (fun t => η t * T.pivot (T.inclusion (u t)) v) (volume.restrict I) := by
  let L := (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hu : MemLp (fun t => L (u t)) 2 (volume.restrict I) :=
    L.comp_memLp' (Lp.memLp u)
  have hη₂ : MemLp η 2 (volume.restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure Measure.restrict_le_self
  exact memLp_one_iff_integrable.mp (hη₂.mul hu)

/-- Multiplication by a smooth scalar preserves the weak derivative, whenever
the displayed product paths belong to L². No differentiability of the energy
path or Hilbert-valued derivative is assumed. -/
theorem HasEnergyTimeDerivative.smooth_mul (T : HilbertTriple V H) (I : Set ℝ)
    {u : Lp V 2 (volume.restrict I)}
    {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I)}
    (hw : HasEnergyTimeDerivative T I u g)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ)
    (z : Lp V 2 (volume.restrict I))
    (k : Lp (V →L[ℝ] ℝ) 2 (volume.restrict I))
    (hz : (z : ℝ → V) =ᵐ[volume.restrict I] fun t => ρ t • u t)
    (hk : (k : ℝ → V →L[ℝ] ℝ) =ᵐ[volume.restrict I]
      fun t => ρ t • g t + deriv ρ t • T.pivot (T.inclusion (u t))) :
    HasEnergyTimeDerivative T I z k := by
  intro η hη hηc hηI v
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have h₁ := scalar_pivot_test_integrable T I (ρ * deriv η) (hρ.mul hη')
    hηc.deriv.mul_left u v
  have h₂ := scalar_pivot_test_integrable T I (deriv ρ * η) (hρ'.mul hη)
    hηc.mul_left u v
  simp only [Pi.mul_apply] at h₁ h₂
  have hd : ∀ t, deriv (ρ * η) t = ρ t * deriv η t + deriv ρ t * η t := by
    intro t
    rw [deriv_mul (hρ.differentiable (by norm_num) t)
      (hη.differentiable (by norm_num) t)]
    ring
  have heq := hw (ρ * η) (hρ.mul hη) hηc.mul_left
    (tsupport_mul_subset_right.trans hηI) v
  have hleft : (∫ t in I, deriv (ρ * η) t * T.pivot (T.inclusion (u t)) v) =
      (∫ t in I, (ρ t * deriv η t) * T.pivot (T.inclusion (u t)) v) +
        ∫ t in I, (deriv ρ t * η t) * T.pivot (T.inclusion (u t)) v := by
    rw [← integral_add h₁ h₂]
    apply integral_congr_ae
    filter_upwards [] with t
    rw [hd]
    ring
  have hzint : (∫ t in I, deriv η t * T.pivot (T.inclusion (z t)) v) =
      ∫ t in I, (ρ t * deriv η t) * T.pivot (T.inclusion (u t)) v := by
    apply integral_congr_ae
    filter_upwards [hz] with t ht
    simp only [ht, map_smul, HilbertTriple.pivot_apply, inner_smul_left, starRingEnd_apply,
      star_trivial]
    ring
  have hgint : Integrable (fun t => (ρ * η) t * g t v) (volume.restrict I) := by
    have hη₂ : MemLp (ρ * η) 2 (volume.restrict I) :=
      ((hρ.mul hη).continuous.memLp_of_hasCompactSupport hηc.mul_left).mono_measure
        Measure.restrict_le_self
    have hg₂ := (ContinuousLinearMap.apply ℝ ℝ v).comp_memLp' (Lp.memLp g)
    exact memLp_one_iff_integrable.mp (hη₂.mul hg₂)
  have hkint : (∫ t in I, η t * k t v) =
      (∫ t in I, (ρ * η) t * g t v) +
        ∫ t in I, (deriv ρ t * η t) * T.pivot (T.inclusion (u t)) v := by
    rw [← integral_add hgint h₂]
    apply integral_congr_ae
    filter_upwards [hk] with t ht
    simp only [ht, _root_.add_apply, _root_.smul_apply,
      smul_eq_mul, Pi.mul_apply]
    ring
  rw [hzint, hkint]
  rw [hleft] at heq
  linarith

/-- The time multiplier, with value one at the initial endpoint. Both signs of
`c` are allowed, so the same API implements the change and its inverse. -/
def exponentialTimeWeight (c a t : ℝ) : ℝ := Real.exp (c * (t - a))

theorem exponentialTimeWeight_smooth (c a : ℝ) :
    ContDiff ℝ ∞ (exponentialTimeWeight c a) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).exp

theorem exponentialTimeWeight_deriv (c a t : ℝ) :
    deriv (exponentialTimeWeight c a) t = c * exponentialTimeWeight c a t := by
  have hd := (((hasDerivAt_id t).sub_const a).const_mul c).exp
  change deriv (fun x => Real.exp (c * (x - a))) t = _
  simpa only [exponentialTimeWeight, id_eq, mul_one, mul_comm] using hd.deriv

private theorem exponentialTimeWeight_bound (c a b t : ℝ) (ht : t ∈ Icc a b) :
    ‖exponentialTimeWeight c a t‖ ≤ Real.exp (|c| * (b - a)) := by
  rw [exponentialTimeWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) (sub_nonneg.mpr ht.1)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) (abs_nonneg c))

theorem exponentialTimeWeight_memLp_top (c a b : ℝ) :
    MemLp (exponentialTimeWeight c a) ∞ (timeAverageMeasure a b) := by
  apply memLp_top_of_bound (exponentialTimeWeight_smooth c a).continuous.aestronglyMeasurable
    (Real.exp (|c| * (b - a)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact exponentialTimeWeight_bound c a b t ⟨ht.1.le, ht.2⟩

/-- Multiplication of any Bochner L² path by the bounded exponential on the
finite time interval. -/
def exponentialTimeMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c a b : ℝ) (f : Lp E 2 (timeAverageMeasure a b)) :
    Lp E 2 (timeAverageMeasure a b) :=
  ((exponentialTimeWeight_memLp_top c a b).smul (Lp.memLp f)).toLp
    (fun t => exponentialTimeWeight c a t • f t)

theorem exponentialTimeMul_apply_ae {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c a b : ℝ) (f : Lp E 2 (timeAverageMeasure a b)) :
    (exponentialTimeMul c a b f : ℝ → E) =ᵐ[timeAverageMeasure a b]
      fun t => exponentialTimeWeight c a t • f t := by
  exact MemLp.coeFn_toLp _

theorem exponentialTimeMul_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c a b : ℝ) (f : Lp E 2 (timeAverageMeasure a b)) :
    ‖exponentialTimeMul c a b f‖ ≤ Real.exp (|c| * (b - a)) * ‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [exponentialTimeMul_apply_ae c a b f,
    ae_restrict_mem measurableSet_Ioc] with t ht hI
  rw [ht, norm_smul]
  exact mul_le_mul_of_nonneg_right
    (exponentialTimeWeight_bound c a b t ⟨hI.1.le, hI.2⟩) (norm_nonneg _)

/-- The exponential change in the weak derivative class. In particular `c=-ω`
gives `z=exp(-ω(t-a))u` and `z'=exp(-ω(t-a))(g-ω j(i(u)))`.
The L² transformed paths are constructed rather than postulated. -/
theorem exponential_energy_transform (T : HilbertTriple V H) (c : ℝ)
    (a b : ℝ) (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (hw : HasEnergyTimeDerivative T (Ioo a b)
      ((timeAverageMeasure_eq_open a b) ▸ u) ((timeAverageMeasure_eq_open a b) ▸ g)) :
    let z := exponentialTimeMul c a b u
    let k := exponentialTimeMul c a b
      (g + c • (T.pivotCLM.comp T.inclusion).compLp u)
    HasEnergyTimeDerivative T (Ioo a b)
      ((timeAverageMeasure_eq_open a b) ▸ z) ((timeAverageMeasure_eq_open a b) ▸ k) ∧
    ((z : ℝ → V) =ᵐ[timeAverageMeasure a b]
      fun t => exponentialTimeWeight c a t • u t) ∧
    ((k : ℝ → V →L[ℝ] ℝ) =ᵐ[timeAverageMeasure a b]
      fun t => exponentialTimeWeight c a t •
        (g t + c • T.pivot (T.inclusion (u t)))) := by
  dsimp only
  have hz := exponentialTimeMul_apply_ae c a b u
  have hk : (exponentialTimeMul c a b
      (g + c • (T.pivotCLM.comp T.inclusion).compLp u) : ℝ → V →L[ℝ] ℝ)
      =ᵐ[timeAverageMeasure a b] fun t => exponentialTimeWeight c a t •
        (g t + c • T.pivot (T.inclusion (u t))) := by
    filter_upwards [exponentialTimeMul_apply_ae c a b
      (g + c • (T.pivotCLM.comp T.inclusion).compLp u),
      Lp.coeFn_add g (c • (T.pivotCLM.comp T.inclusion).compLp u),
      Lp.coeFn_smul c ((T.pivotCLM.comp T.inclusion).compLp u),
      (T.pivotCLM.comp T.inclusion).coeFn_compLp u] with t he ha hs hm
    simp only [he, ha, Pi.add_apply, hs, Pi.smul_apply, hm,
      ContinuousLinearMap.comp_apply, HilbertTriple.pivotCLM_apply]
  refine ⟨?_, hz, hk⟩
  have helper {μ : Measure ℝ} (hμ : μ = volume.restrict (Ioo a b))
      (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ)
      (z : Lp V 2 μ) (k : Lp (V →L[ℝ] ℝ) 2 μ)
      (hw : HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g))
      (hz : (z : ℝ → V) =ᵐ[μ] fun t => exponentialTimeWeight c a t • u t)
      (hk : (k : ℝ → V →L[ℝ] ℝ) =ᵐ[μ] fun t => exponentialTimeWeight c a t •
        (g t + c • T.pivot (T.inclusion (u t)))) :
      HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ z) (hμ ▸ k) := by
    subst μ
    apply hw.smooth_mul T (Ioo a b) (exponentialTimeWeight c a)
      (exponentialTimeWeight_smooth c a) z k hz
    filter_upwards [hk] with t ht
    rw [ht, exponentialTimeWeight_deriv, smul_add, smul_smul]
    rw [mul_comm c]
  exact helper (timeAverageMeasure_eq_open a b) u g _ _ hw hz hk

/-- Bundle the Gårding mass shift as a scalar-measurable strictly coercive form,
retaining the original positive energy-space coercivity constant. -/
def MeasurableEnergyForm.coerciveShift (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) : MeasurableEnergyForm T where
  form := A.shiftedForm A.ω
  M := A.M + A.ω * ‖MeasurableEnergyForm.massForm T‖
  α := A.α
  «ω» := 0
  M_nonneg := add_nonneg A.M_nonneg
    (mul_nonneg A.ω_nonneg (norm_nonneg (MeasurableEnergyForm.massForm T)))
  α_pos := A.α_pos
  ω_nonneg := le_rfl
  bound := by
    intro t v w
    rw [MeasurableEnergyForm.shiftedForm_apply]
    calc
      |A.form t v w + A.ω * ⟪T.inclusion v, T.inclusion w⟫_ℝ| ≤
          |A.form t v w| + A.ω * |⟪T.inclusion v, T.inclusion w⟫_ℝ| := by
        simpa only [abs_mul, abs_of_nonneg A.ω_nonneg] using abs_add_le
          (A.form t v w) (A.ω * ⟪T.inclusion v, T.inclusion w⟫_ℝ)
      _ ≤ A.M * ‖v‖ * ‖w‖ + A.ω *
          (‖MeasurableEnergyForm.massForm T‖ * ‖v‖ * ‖w‖) := by
        apply add_le_add (A.bound t v w)
        apply mul_le_mul_of_nonneg_left _ A.ω_nonneg
        simpa only [MeasurableEnergyForm.massForm_apply, Real.norm_eq_abs] using
          (MeasurableEnergyForm.massForm T).le_opNorm₂ v w
      _ = _ := by ring
  measurable := by
    intro v w
    simpa only [MeasurableEnergyForm.shiftedForm_apply] using
      (A.measurable v w).add_const (A.ω * ⟪T.inclusion v, T.inclusion w⟫_ℝ)
  garding := by
    intro t v
    simp only [zero_mul, sub_zero, MeasurableEnergyForm.shiftedForm_apply,
      real_inner_self_eq_norm_sq]
    linarith [A.garding t v]

/-- Change a solution by an exponential and remove the corresponding mass
term from its form. This proves both directions of the Gårding change,
including its original initial H trace. -/
theorem IsParabolicSolution.exponential_change (T : HilbertTriple V H)
    (A B : MeasurableEnergyForm T) (c : ℝ) (a b : ℝ)
    (hB : ∀ t v w, B.form t v w = A.form t v w -
      c * T.pivot (T.inclusion v) w)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)
    (u : Lp V 2 (timeAverageMeasure a b))
    (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h : ℝ → H)
    (hs : IsParabolicSolution T A a b F h₀ u g h) :
    IsParabolicSolution T B a b (exponentialTimeMul c a b F) h₀
      (exponentialTimeMul c a b u)
      (exponentialTimeMul c a b (g + c • (T.pivotCLM.comp T.inclusion).compLp u))
      (fun t => exponentialTimeWeight c a t • h t) := by
  obtain ⟨hw, hz, hk⟩ := exponential_energy_transform T c a b u g hs.timeDerivative
  refine ⟨(derivative_transport T a b (timeAverageMeasure_eq_open a b) _ _).mp hw,
    ?_, ?_, ?_, ?_⟩
  · apply Lp.ext
    filter_upwards [hk, hz, exponentialTimeMul_apply_ae c a b F,
      B.timeAction_apply_ae (exponentialTimeMul c a b u),
      Lp.coeFn_sub (exponentialTimeMul c a b F)
        (B.timeAction (timeAverageMeasure a b) (exponentialTimeMul c a b u)),
      hs.equation_ae] with t hk hz hF hA hsub heq
    rw [hsub, Pi.sub_apply, hk, hF, hA]
    apply ContinuousLinearMap.ext
    intro v
    simp only [_root_.smul_apply, _root_.sub_apply, _root_.add_apply,
      smul_eq_mul, MeasurableEnergyForm.formOperator_apply, hz,
      map_smul, hB]
    have he := heq v
    rw [← he]
    ring
  · exact (exponentialTimeWeight_smooth c a).continuous.continuousOn.smul hs.2.2.1
  · filter_upwards [hs.2.2.2.1, hz] with t ht hz
    simp only [hz, map_smul, ht]
  · simp only [exponentialTimeWeight, sub_self, mul_zero, Real.exp_zero, one_smul,
      hs.2.2.2.2]

private theorem exponentialTimeWeight_neg_cancel (c a t : ℝ) :
    exponentialTimeWeight c a t * exponentialTimeWeight (-c) a t = 1 := by
  rw [exponentialTimeWeight, exponentialTimeWeight, ← Real.exp_add]
  rw [show c * (t - a) + -c * (t - a) = 0 by ring, Real.exp_zero]

/-- The inverse exponential recovers the original L² path. -/
theorem exponentialTimeMul_neg_cancel {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c a b : ℝ) (f : Lp E 2 (timeAverageMeasure a b)) :
    exponentialTimeMul c a b (exponentialTimeMul (-c) a b f) = f := by
  apply Lp.ext
  filter_upwards [exponentialTimeMul_apply_ae c a b (exponentialTimeMul (-c) a b f),
    exponentialTimeMul_apply_ae (-c) a b f] with t ht hf
  rw [ht, hf, smul_smul, exponentialTimeWeight_neg_cancel, one_smul]

/-- The decaying exponential contracts every Bochner L² data norm. -/
theorem exponentialTimeMul_norm_le_of_nonpos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (c a b : ℝ) (hc : c ≤ 0)
    (f : Lp E 2 (timeAverageMeasure a b)) : ‖exponentialTimeMul c a b f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [exponentialTimeMul_apply_ae c a b f,
    ae_restrict_mem measurableSet_Ioc] with t ht hI
  rw [ht, norm_smul]
  have he : ‖exponentialTimeWeight c a t‖ ≤ 1 := by
    rw [exponentialTimeWeight, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg hc (sub_nonneg.mpr hI.1.le))
  simpa only [one_mul] using mul_le_mul_of_nonneg_right he (norm_nonneg (f t))

private theorem coerciveShift_forward_form (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) (t : ℝ) (v w : V) :
    (A.coerciveShift T).form t v w = A.form t v w -
      (-A.ω) * T.pivot (T.inclusion v) w := by
  change A.shiftedForm A.ω t v w = _
  simp only [MeasurableEnergyForm.shiftedForm_apply, HilbertTriple.pivot_apply]
  ring

/-- Existence for uniformly bounded scalar-measurable Gårding forms, arbitrary
H initial values and L² dual forcing. The returned equation uses the original
unshifted form; only its construction uses the coercive mass shift. -/
theorem garding_parabolic_exists (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b), ∃ h : ℝ → H,
        IsParabolicSolution T A a b F h₀ u g h := by
  obtain ⟨z, k, h, hs⟩ := coercive_parabolic_exists T (A.coerciveShift T) hab
    (exponentialTimeMul (-A.ω) a b F) h₀ rfl
  have hform : ∀ t v w, A.form t v w = (A.coerciveShift T).form t v w -
      A.ω * T.pivot (T.inclusion v) w := by
    intro t v w
    change A.form t v w = A.shiftedForm A.ω t v w - _
    simp only [MeasurableEnergyForm.shiftedForm_apply, HilbertTriple.pivot_apply]
    ring
  have hnew := hs.exponential_change T (A.coerciveShift T) A A.ω a b hform
    (exponentialTimeMul (-A.ω) a b F) h₀ z k h
  rw [exponentialTimeMul_neg_cancel] at hnew
  exact ⟨_, _, _, hnew⟩

/-- The original Gårding equation has uniform H and L²V bounds with the
explicit interval factor `exp(ω(b-a))²`. Only the original data norms occur
on the right side, including arbitrary V*-valued forcing. -/
theorem garding_energy_bound (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    {F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {h₀ : H}
    {u : Lp V 2 (timeAverageMeasure a b)}
    {g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {h : ℝ → H}
    (hs : IsParabolicSolution T A a b F h₀ u g h) :
    let C := Real.exp (A.ω * (b - a))
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C ^ 2 * R) ∧
      A.α * ‖u‖ ^ 2 ≤ C ^ 2 * R := by
  dsimp only
  let z := exponentialTimeMul (-A.ω) a b u
  let Fw := exponentialTimeMul (-A.ω) a b F
  let C := Real.exp (A.ω * (b - a))
  let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
  let Rw := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖Fw‖ ^ 2
  have hshift := hs.exponential_change T A (A.coerciveShift T) (-A.ω) a b
    (coerciveShift_forward_form T A) F h₀ u g h
  have hb := parabolic_energy_bound hab (A := A.coerciveShift T) rfl hshift
  change (∀ t ∈ Icc a b, ‖exponentialTimeWeight (-A.ω) a t • h t‖ ^ 2 ≤ Rw) ∧
    A.α * ‖z‖ ^ 2 ≤ Rw at hb
  have hFw : ‖Fw‖ ≤ ‖F‖ :=
    exponentialTimeMul_norm_le_of_nonpos (-A.ω) a b (neg_nonpos.mpr A.ω_nonneg) F
  have hR : Rw ≤ R := by
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFw 2)
      (inv_nonneg.mpr A.α_pos.le)
    dsimp only [Rw, R]
    linarith
  have hz : ‖u‖ ≤ C * ‖z‖ := by
    have hn := exponentialTimeMul_norm_le A.ω a b z
    rw [abs_of_nonneg A.ω_nonneg] at hn
    simpa only [z, exponentialTimeMul_neg_cancel] using hn
  constructor
  · intro t ht
    have hh : ‖h t‖ ≤ C * ‖exponentialTimeWeight (-A.ω) a t • h t‖ := by
      calc
        ‖h t‖ = ‖exponentialTimeWeight A.ω a t •
            (exponentialTimeWeight (-A.ω) a t • h t)‖ := by
          rw [smul_smul, exponentialTimeWeight_neg_cancel, one_smul]
        _ ≤ C * ‖exponentialTimeWeight (-A.ω) a t • h t‖ := by
          rw [norm_smul]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          simpa only [abs_of_nonneg A.ω_nonneg] using
            exponentialTimeWeight_bound A.ω a b t ht
    calc
      ‖h t‖ ^ 2 ≤ (C * ‖exponentialTimeWeight (-A.ω) a t • h t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = C ^ 2 * ‖exponentialTimeWeight (-A.ω) a t • h t‖ ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * Rw := mul_le_mul_of_nonneg_left (hb.1 t ht) (sq_nonneg _)
      _ ≤ C ^ 2 * R := mul_le_mul_of_nonneg_left hR (sq_nonneg _)
  · calc
      A.α * ‖u‖ ^ 2 ≤ A.α * (C * ‖z‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz 2) A.α_pos.le
      _ = C ^ 2 * (A.α * ‖z‖ ^ 2) := by ring
      _ ≤ C ^ 2 * Rw := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)
      _ ≤ C ^ 2 * R := mul_le_mul_of_nonneg_left hR (sq_nonneg _)

/-- A scalar representation of the original form yields the corresponding
concrete unshifted equation together with the initial trace and energy bounds.
This packaging keeps kernel instances from expanding the L² constructions. -/
theorem garding_parabolic_exists_concrete (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H)
    (B : ℝ → V → V → ℝ) (hB : ∀ t v w, A.form t v w = B t v w) :
    let C := Real.exp (A.ω * (b - a))
    let R := ‖h₀‖ ^ 2 + A.α⁻¹ * ‖F‖ ^ 2
    ∃ u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b), ∃ h : ℝ → H,
        IsParabolicSolution T A a b F h₀ u g h ∧
        (∀ᵐ t ∂timeAverageMeasure a b, ∀ v : V, g t v + B t (u t) v = F t v) ∧
        h a = h₀ ∧ (∀ t ∈ Icc a b, ‖h t‖ ^ 2 ≤ C ^ 2 * R) ∧
        A.α * ‖u‖ ^ 2 ≤ C ^ 2 * R := by
  obtain ⟨u, g, h, hs⟩ := garding_parabolic_exists T A hab F h₀
  refine ⟨u, g, h, hs, ?_, hs.2.2.2.2, garding_energy_bound T A hab hs⟩
  filter_upwards [hs.equation_ae] with t ht v
  rw [← hB t (u t) v]
  exact ht v

end ExponentialChange


section UniquenessRestart

private theorem derivative_add_transport (T : HilbertTriple V H) (a b : ℝ)
    {μ : Measure ℝ} (hμ : μ = volume.restrict (Ioo a b))
    (u w : Lp V 2 μ) (g k : Lp (V →L[ℝ] ℝ) 2 μ)
    (hu : HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g))
    (hw : HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ w) (hμ ▸ k)) :
    HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ (u + w)) (hμ ▸ (g + k)) := by
  subst μ
  exact hu.add T (Ioo a b) hw

private theorem derivative_smul_transport (T : HilbertTriple V H) (a b : ℝ)
    {μ : Measure ℝ} (hμ : μ = volume.restrict (Ioo a b))
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ)
    (hu : HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g)) (c : ℝ) :
    HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ (c • u)) (hμ ▸ (c • g)) := by
  subst μ
  exact hu.smul T (Ioo a b) c

variable {F₁ F₂ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {h₁ h₂ : H}
  {u₁ u₂ : Lp V 2 (timeAverageMeasure a b)}
  {g₁ g₂ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {z₁ z₂ : ℝ → H}

/-- Superposition preserves the weak equation and the initial H trace. -/
theorem IsParabolicSolution.add
    (hs₁ : IsParabolicSolution T A a b F₁ h₁ u₁ g₁ z₁)
    (hs₂ : IsParabolicSolution T A a b F₂ h₂ u₂ g₂ z₂) :
    IsParabolicSolution T A a b (F₁ + F₂) (h₁ + h₂) (u₁ + u₂) (g₁ + g₂)
      (fun t => z₁ t + z₂ t) := by
  refine ⟨(derivative_transport T a b (timeAverageMeasure_eq_open a b) _ _).mp
    (derivative_add_transport T a b (timeAverageMeasure_eq_open a b) _ _ _ _
      hs₁.timeDerivative hs₂.timeDerivative), ?_, hs₁.2.2.1.add hs₂.2.2.1, ?_, ?_⟩
  · rw [hs₁.2.1, hs₂.2.1, map_add]
    abel
  · filter_upwards [hs₁.2.2.2.1, hs₂.2.2.2.1, Lp.coeFn_add u₁ u₂] with t h1 h2 hu
    simp only [hu, Pi.add_apply, map_add, h1, h2]
  · simp only [hs₁.2.2.2.2, hs₂.2.2.2.2]

/-- Scalar multiplication preserves the weak equation and the initial H trace. -/
theorem IsParabolicSolution.smul
    (hs : IsParabolicSolution T A a b F h₀ u g h) (c : ℝ) :
    IsParabolicSolution T A a b (c • F) (c • h₀) (c • u) (c • g)
      (fun t => c • h t) := by
  refine ⟨(derivative_transport T a b (timeAverageMeasure_eq_open a b) _ _).mp
    (derivative_smul_transport T a b (timeAverageMeasure_eq_open a b) _ _
      hs.timeDerivative c), ?_, hs.2.2.1.const_smul c, ?_, ?_⟩
  · rw [hs.2.1, map_smul, smul_sub]
  · filter_upwards [hs.2.2.2.1, Lp.coeFn_smul c u] with t ht hu
    simp only [hu, Pi.smul_apply, map_smul, ht]
  · simp only [hs.2.2.2.2]

/-- Differences solve the equation with the differences of both data sets. -/
theorem IsParabolicSolution.sub
    (hs₁ : IsParabolicSolution T A a b F₁ h₁ u₁ g₁ z₁)
    (hs₂ : IsParabolicSolution T A a b F₂ h₂ u₂ g₂ z₂) :
    IsParabolicSolution T A a b (F₁ - F₂) (h₁ - h₂) (u₁ - u₂) (g₁ - g₂)
      (fun t => z₁ t - z₂ t) := by
  simpa only [neg_one_smul, ← sub_eq_add_neg] using hs₁.add (hs₂.smul (-1))

/-- Real linear combinations solve the corresponding combined-data problem. -/
theorem parabolic_solution_linear
    (hs₁ : IsParabolicSolution T A a b F₁ h₁ u₁ g₁ z₁)
    (hs₂ : IsParabolicSolution T A a b F₂ h₂ u₂ g₂ z₂) (c₁ c₂ : ℝ) :
    IsParabolicSolution T A a b (c₁ • F₁ + c₂ • F₂) (c₁ • h₁ + c₂ • h₂)
      (c₁ • u₁ + c₂ • u₂) (c₁ • g₁ + c₂ • g₂)
      (fun t => c₁ • z₁ t + c₂ • z₂ t) :=
  (hs₁.smul c₁).add (hs₂.smul c₂)

/-- Stability for two arbitrary H data and L²V* forces, for an unshifted
Gårding equation. The exponential constant depends only on the form and interval. -/
theorem parabolic_difference_bound (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    {F₁ F₂ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {h₁ h₂ : H}
    {u₁ u₂ : Lp V 2 (timeAverageMeasure a b)}
    {g₁ g₂ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {z₁ z₂ : ℝ → H}
    (hs₁ : IsParabolicSolution T A a b F₁ h₁ u₁ g₁ z₁)
    (hs₂ : IsParabolicSolution T A a b F₂ h₂ u₂ g₂ z₂) :
    let C := Real.exp (A.ω * (b - a))
    let R := ‖h₁ - h₂‖ ^ 2 + A.α⁻¹ * ‖F₁ - F₂‖ ^ 2
    (∀ t ∈ Icc a b, ‖z₁ t - z₂ t‖ ^ 2 ≤ C ^ 2 * R) ∧
      A.α * ‖u₁ - u₂‖ ^ 2 ≤ C ^ 2 * R :=
  garding_energy_bound T A hab (hs₁.sub hs₂)


/-- The equation controls stability of the L²V* derivatives as well as the
energy paths. Together with `parabolic_difference_bound` this gives W stability. -/
theorem parabolic_derivative_difference_bound
    (hs₁ : IsParabolicSolution T A a b F₁ h₁ u₁ g₁ z₁)
    (hs₂ : IsParabolicSolution T A a b F₂ h₂ u₂ g₂ z₂) :
    ‖g₁ - g₂‖ ≤ ‖F₁ - F₂‖ + A.M * ‖u₁ - u₂‖ := by
  have heq := (hs₁.sub hs₂).2.1
  rw [heq]
  exact (norm_sub_le _ _).trans
    (add_le_add le_rfl (A.timeAction_norm_le (u₁ - u₂)))

/-- The L² energy path and dual derivative are unique; continuous H traces
are unique everywhere on the closed time interval. -/
theorem IsParabolicSolution.unique (hab : a < b)
    (hs₁ : IsParabolicSolution T A a b F h₀ u₁ g₁ z₁)
    (hs₂ : IsParabolicSolution T A a b F h₀ u₂ g₂ z₂) :
    u₁ = u₂ ∧ g₁ = g₂ ∧ EqOn z₁ z₂ (Icc a b) := by
  have hb := parabolic_difference_bound T A hab hs₁ hs₂
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hb
  have hu : u₁ = u₂ := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hn : ‖u₁ - u₂‖ ^ 2 ≤ 0 := (mul_le_mul_iff_right₀ A.α_pos).mp
      (by simpa only [mul_zero] using hb.2)
    nlinarith [norm_nonneg (u₁ - u₂)]
  refine ⟨hu, ?_, ?_⟩
  · rw [hs₁.2.1, hs₂.2.1, hu]
  · intro t ht
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hn := hb.1 t ht
    nlinarith [norm_nonneg (z₁ t - z₂ t)]

/-- Unique solvability for arbitrary H initial data and L²V* forcing.
Uniqueness of the derivative and every closed-interval trace follows from `unique`. -/
theorem parabolic_dirichlet_exists_unique (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) {a b : ℝ} (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    ∃! u : Lp V 2 (timeAverageMeasure a b),
      ∃ g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b), ∃ h : ℝ → H,
        IsParabolicSolution T A a b F h₀ u g h := by
  obtain ⟨u, g, h, hs⟩ := garding_parabolic_exists T A hab F h₀
  refine ⟨u, ⟨g, h, hs⟩, ?_⟩
  rintro w ⟨k, z, hz⟩
  exact (hz.unique hab hs).1


/-- Restriction of a Bochner L² path to an ordered closed subinterval.
Endpoint conventions remain those of `timeAverageMeasure`. -/
def parabolicTimeRestrict {E : Type*} [NormedAddCommGroup E]
    (a b c d : ℝ) (hac : a ≤ c) (hdb : d ≤ b)
    (f : Lp E 2 (timeAverageMeasure a b)) : Lp E 2 (timeAverageMeasure c d) :=
  ((Lp.memLp f).mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc hac hdb) le_rfl)).toLp (f : ℝ → E)

/-- The restricted path agrees a.e. with the original path. -/
theorem parabolicTimeRestrict_apply_ae {E : Type*} [NormedAddCommGroup E]
    (a b c d : ℝ) (hac : a ≤ c) (hdb : d ≤ b)
    (f : Lp E 2 (timeAverageMeasure a b)) :
    (parabolicTimeRestrict a b c d hac hdb f : ℝ → E) =ᵐ[timeAverageMeasure c d] f :=
  MemLp.coeFn_toLp _

@[simp] theorem parabolicTimeRestrict_zero {E : Type*} [NormedAddCommGroup E]
    (a b c d : ℝ) (hac : a ≤ c) (hdb : d ≤ b) :
    parabolicTimeRestrict (E := E) a b c d hac hdb 0 = 0 := by
  apply Lp.ext
  filter_upwards [parabolicTimeRestrict_apply_ae a b c d hac hdb (0 : Lp E 2 _),
    ae_mono (Measure.restrict_mono (Ioc_subset_Ioc hac hdb) le_rfl)
      (Lp.coeFn_zero E 2 (timeAverageMeasure a b)),
    Lp.coeFn_zero E 2 (timeAverageMeasure c d)] with t hr hz hz'
  exact hr.trans (hz.trans hz'.symm)

private theorem derivative_restrict_transport (T : HilbertTriple V H)
    (a b c d : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    {μ ν : Measure ℝ} (hμ : μ = volume.restrict (Ioo a b))
    (hν : ν = volume.restrict (Ioo c d))
    (u : Lp V 2 μ) (g : Lp (V →L[ℝ] ℝ) 2 μ)
    (hw : HasEnergyTimeDerivative T (Ioo a b) (hμ ▸ u) (hμ ▸ g)) :
    ∃ (w : Lp V 2 ν) (k : Lp (V →L[ℝ] ℝ) 2 ν),
      HasEnergyTimeDerivative T (Ioo c d) (hν ▸ w) (hν ▸ k) ∧
      (w : ℝ → V) =ᵐ[ν] u ∧ (k : ℝ → V →L[ℝ] ℝ) =ᵐ[ν] g := by
  subst μ ν
  exact HasEnergyTimeDerivative.restrict T a b c d hac hcd hdb u g hw

/-- Restrict the original equation to any nondegenerate ordered subinterval.
Its initial value is the original H trace at the new left endpoint. -/
theorem IsParabolicSolution.restrict
    (hs : IsParabolicSolution T A a b F h₀ u g h)
    (c d : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    IsParabolicSolution T A c d (parabolicTimeRestrict a b c d hac hdb F) (h c)
      (parabolicTimeRestrict a b c d hac hdb u)
      (parabolicTimeRestrict a b c d hac hdb g) h := by
  let ur := parabolicTimeRestrict a b c d hac hdb u
  let gr := parabolicTimeRestrict a b c d hac hdb g
  let Fr := parabolicTimeRestrict a b c d hac hdb F
  have hua := parabolicTimeRestrict_apply_ae a b c d hac hdb u
  have hga := parabolicTimeRestrict_apply_ae a b c d hac hdb g
  have hFa := parabolicTimeRestrict_apply_ae a b c d hac hdb F
  have hμ : timeAverageMeasure c d ≤ timeAverageMeasure a b :=
    Measure.restrict_mono (Ioc_subset_Ioc hac hdb) le_rfl
  obtain ⟨w, k, hw, hwa, hka⟩ := derivative_restrict_transport T a b c d hac hcd hdb
    (timeAverageMeasure_eq_open a b) (timeAverageMeasure_eq_open c d)
    u g hs.timeDerivative
  have hwu : w = ur := Lp.ext (hwa.trans hua.symm)
  have hkg : k = gr := Lp.ext (hka.trans hga.symm)
  rw [hwu, hkg] at hw
  refine ⟨(derivative_transport T c d (timeAverageMeasure_eq_open c d) ur gr).mp hw,
    ?_, hs.2.2.1.mono (Icc_subset_Icc hac hdb), ?_, rfl⟩
  · apply Lp.ext
    filter_upwards [hga, hFa, hua, ae_mono hμ hs.equation_ae,
      A.timeAction_apply_ae ur, Lp.coeFn_sub Fr (A.timeAction _ ur)]
      with t hg hF hu heq hA hsub
    rw [hsub, Pi.sub_apply, hF, hA, hu, hg]
    apply ContinuousLinearMap.ext
    intro v
    simp only [_root_.sub_apply, MeasurableEnergyForm.formOperator_apply]
    linarith [heq v]
  · filter_upwards [ae_mono hμ hs.2.2.2.1, hua] with t ht hu
    rw [hu, ht]

/-- A solution tuple exists for every admissible pair of data. -/
theorem parabolicSolve_exists (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) (a b : ℝ) (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    ∃ p : Lp V 2 (timeAverageMeasure a b) ×
      Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) × (ℝ → H),
      IsParabolicSolution T A a b F h₀ p.1 p.2.1 p.2.2 := by
  obtain ⟨u, g, h, hs⟩ := garding_parabolic_exists T A hab F h₀
  exact ⟨(u, g, h), hs⟩

/-- A selected solution for downstream APIs. Only its proved closed-interval
trace, not arbitrary values outside the interval, is used. -/
def parabolicSolve (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    Lp V 2 (timeAverageMeasure a b) ×
      Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b) × (ℝ → H) :=
  Classical.choose (parabolicSolve_exists T A a b hab F h₀)

/-- The selected solve satisfies the original equation and initial H trace. -/
theorem parabolicSolve_spec (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (h₀ : H) :
    IsParabolicSolution T A a b F h₀ (parabolicSolve T A a b hab F h₀).1
      (parabolicSolve T A a b hab F h₀).2.1
      (parabolicSolve T A a b hab F h₀).2.2 :=
  Classical.choose_spec (parabolicSolve_exists T A a b hab F h₀)


/-- The selected solution is linear in both original data, with trace equality
at every closed-interval time and exact equality of both Bochner paths. -/
theorem parabolicSolve_linear (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a < b)
    (F₁ F₂ : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))
    (h₁ h₂ : H) (c₁ c₂ : ℝ) :
    let p := parabolicSolve T A a b hab (c₁ • F₁ + c₂ • F₂) (c₁ • h₁ + c₂ • h₂)
    let p₁ := parabolicSolve T A a b hab F₁ h₁
    let p₂ := parabolicSolve T A a b hab F₂ h₂
    p.1 = c₁ • p₁.1 + c₂ • p₂.1 ∧
      p.2.1 = c₁ • p₁.2.1 + c₂ • p₂.2.1 ∧
      EqOn p.2.2 (fun t => c₁ • p₁.2.2 t + c₂ • p₂.2.2 t) (Icc a b) :=
  (parabolicSolve_spec T A a b hab _ _).unique hab
    (parabolic_solution_linear (parabolicSolve_spec T A a b hab F₁ h₁)
      (parabolicSolve_spec T A a b hab F₂ h₂) c₁ c₂)

/-- Restart at every H trace time: the restriction is the fresh solve with
restricted original forcing and original trace as its initial H datum. -/
theorem evolution_restart
    (hs : IsParabolicSolution T A a b F h₀ u g h)
    (c d : ℝ) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    let p := parabolicSolve T A c d hcd (parabolicTimeRestrict a b c d hac hdb F) (h c)
    parabolicTimeRestrict a b c d hac hdb u = p.1 ∧
      parabolicTimeRestrict a b c d hac hdb g = p.2.1 ∧ EqOn h p.2.2 (Icc c d) :=
  (hs.restrict c d hac hcd hdb).unique hcd (parabolicSolve_spec T A c d hcd _ _)


/-- For a nonnegative form, solutions with the same forcing contract in H
on every ordered subinterval. This includes noncoercive original Gårding forms. -/
theorem parabolic_nonnegative_contraction
    (hA : ∀ t v, 0 ≤ A.form t v v) (hab : a < b)
    (hs₁ : IsParabolicSolution T A a b F h₁ u₁ g₁ z₁)
    (hs₂ : IsParabolicSolution T A a b F h₂ u₂ g₂ z₂)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    ‖z₁ t - z₂ t‖ ≤ ‖z₁ r - z₂ r‖ := by
  have hs := hs₁.sub hs₂
  rw [sub_self] at hs
  have hid := parabolic_energy_identity hab hs r t hr ht hrt
  have hzero : (∫ s in r..t, (0 : Lp (V →L[ℝ] ℝ) 2
      (timeAverageMeasure a b)) s ((u₁ - u₂) s)) = 0 := by
    rw [intervalIntegral.integral_of_le hrt]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_mono
      (Measure.restrict_mono (Ioc_subset_Ioc hr.1 ht.2) le_rfl)
      (Lp.coeFn_zero (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b))] with s hs
    exact congrArg (fun L : V →L[ℝ] ℝ => L ((u₁ - u₂) s)) hs
  have hn : 0 ≤ ∫ s in r..t, A.form s ((u₁ - u₂) s) ((u₁ - u₂) s) :=
    intervalIntegral.integral_nonneg hrt (fun s _ => hA s _)
  rw [hzero] at hid
  nlinarith [norm_nonneg (z₁ t - z₂ t), norm_nonneg (z₁ r - z₂ r)]

/-- The ordered two-parameter homogeneous evolution; coincident times give
the identity. The form is not assumed time independent. -/
def evolution (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (_hab : a ≤ b) (h₀ : H) : H :=
  if hlt : a < b then (parabolicSolve T A a b hlt 0 h₀).2.2 b else h₀

@[simp] theorem evolution_self (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a : ℝ) (h₀ : H) : evolution T A a a le_rfl h₀ = h₀ := by
  simp [evolution]


/-- The two-parameter evolution is real linear in its H initial datum. -/
theorem evolution_linear (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a ≤ b) (h₁ h₂ : H) (c₁ c₂ : ℝ) :
    evolution T A a b hab (c₁ • h₁ + c₂ • h₂) =
      c₁ • evolution T A a b hab h₁ + c₂ • evolution T A a b hab h₂ := by
  by_cases hlt : a < b
  · have he := parabolicSolve_linear T A a b hlt 0 0 h₁ h₂ c₁ c₂
    simp only [smul_zero, add_zero] at he
    simpa only [evolution, dite_eq_left hlt] using he.2.2 ⟨hab, le_rfl⟩
  · simp only [evolution, dite_eq_right hlt]

@[simp] theorem evolution_zero (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (hab : a ≤ b) : evolution T A a b hab 0 = 0 := by
  simpa only [zero_smul, zero_add] using evolution_linear T A a b hab 0 0 0 0

/-- Ordered two-parameter composition, including coincident endpoints,
proved by restarting the original time-dependent equation. -/
theorem evolution_compose (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a c b : ℝ) (hac : a ≤ c) (hcb : c ≤ b) (h₀ : H) :
    evolution T A c b hcb (evolution T A a c hac h₀) =
      evolution T A a b (hac.trans hcb) h₀ := by
  by_cases hac' : a < c
  · by_cases hcb' : c < b
    · have hab' := hac'.trans hcb'
      have hs := parabolicSolve_spec T A a b hab' 0 h₀
      have hleft := evolution_restart hs a c le_rfl hac' hcb
      have hright := evolution_restart hs c b hac hcb' le_rfl
      simp only [parabolicTimeRestrict_zero] at hleft hright
      have hce := hleft.2.2 ⟨hac, le_rfl⟩
      rw [hs.2.2.2.2] at hce
      have hbe := hright.2.2 ⟨hcb, le_rfl⟩
      simp only [evolution, dite_eq_left hac', dite_eq_left hcb', dite_eq_left hab']
      rw [← hce]
      exact hbe.symm
    · have hbc : b = c := le_antisymm (le_of_not_gt hcb') hcb
      subst b
      simp
  · have hca : c = a := le_antisymm (le_of_not_gt hac') hac
    subst c
    simp

/-- H contraction for the homogeneous evolution of any nonnegative form. -/
theorem evolution_contraction (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (hA : ∀ t v, 0 ≤ A.form t v v) (a b : ℝ) (hab : a ≤ b) (h₁ h₂ : H) :
    ‖evolution T A a b hab h₁ - evolution T A a b hab h₂‖ ≤ ‖h₁ - h₂‖ := by
  by_cases hlt : a < b
  · have hs₁ := parabolicSolve_spec T A a b hlt 0 h₁
    have hs₂ := parabolicSolve_spec T A a b hlt 0 h₂
    have hn := parabolic_nonnegative_contraction hA hlt hs₁ hs₂ a b
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
    rw [hs₁.2.2.2.2, hs₂.2.2.2.2] at hn
    simpa only [evolution, dite_eq_left hlt] using hn
  · simp only [evolution, dite_eq_right hlt, le_refl]

/-- The original Gårding evolution retains its explicit exponential H bound. -/
theorem evolution_exponential_bound (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) (a b : ℝ) (hab : a ≤ b) (h₁ h₂ : H) :
    ‖evolution T A a b hab h₁ - evolution T A a b hab h₂‖ ≤
      Real.exp (A.ω * (b - a)) * ‖h₁ - h₂‖ := by
  by_cases hlt : a < b
  · have hs₁ := parabolicSolve_spec T A a b hlt 0 h₁
    have hs₂ := parabolicSolve_spec T A a b hlt 0 h₂
    have hn := (parabolic_difference_bound T A hlt hs₁ hs₂).1 b ⟨hab, le_rfl⟩
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero] at hn
    simp only [evolution, dite_eq_left hlt]
    have hp := Real.exp_pos (A.ω * (b - a))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hp.le (norm_nonneg _))).mp
    simpa only [mul_pow] using hn
  · have hba : b = a := le_antisymm (le_of_not_gt hlt) hab
    subst b
    simp

end UniquenessRestart



end MathLeanDirichletHeatKernelBounds.Internal.Variational
