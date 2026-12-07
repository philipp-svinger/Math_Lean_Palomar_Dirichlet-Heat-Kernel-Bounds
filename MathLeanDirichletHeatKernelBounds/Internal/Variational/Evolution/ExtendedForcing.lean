/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L1Forcing

/-! Parabolic solvability with an L² dual source plus an L¹ Hilbert source. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ContDiff InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The mixed variational equation, with its actual initial continuous H trace.
Only integrability, the weak equation and representative conditions are recorded. -/
def IsParabolicSolutionL1H (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    (a b : ℝ) (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (h₀ : H) (u : Lp V 2 (volume.restrict (Ioo a b)))
    (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (h : ℝ → H) : Prop :=
  Integrable k (volume.restrict (Ioo a b)) ∧
  HasMixedEnergyTimeDerivative T a b u g k ∧
  g + A.timeAction (volume.restrict (Ioo a b)) u = F ∧
  ContinuousOn h (Icc a b) ∧
  h =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (u t)) ∧ h a = h₀

/-- An actual L² solve supplies a mixed solve for any square-integrable H source.
The derivative is split by subtracting the pivot source from the solved derivative. -/
theorem parabolic_l2H_mixed_exists (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) (a b : ℝ) (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (hk : MemLp k 2 (volume.restrict (Ioo a b))) (h₀ : H) :
    ∃ (u : Lp V 2 (volume.restrict (Ioo a b)))
      (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (h : ℝ → H),
      IsParabolicSolutionL1H T A a b F k h₀ u g h := by
  have solve {μ : Measure ℝ} (hμ : μ = timeAverageMeasure a b)
      (G : Lp (V →L[ℝ] ℝ) 2 μ) :
      ∃ (u : Lp V 2 μ) (d : Lp (V →L[ℝ] ℝ) 2 μ) (h : ℝ → H),
        (∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo a b →
          ∀ v : V, -(∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂μ) =
            ∫ t, η t * d t v ∂μ) ∧
        d = G - A.timeAction μ u ∧ ContinuousOn h (Icc a b) ∧
        h =ᵐ[μ] (fun t => T.inclusion (u t)) ∧ h a = h₀ := by
    subst μ
    exact garding_parabolic_exists T A hab G h₀
  let hp := T.pivotCLM.comp_memLp' hk
  let K := hp.toLp (fun t => T.pivotCLM (k t))
  obtain ⟨u, d, h, hd, he, hc, hae, hi⟩ :=
    solve (timeAverageMeasure_eq_open a b).symm (F + K)
  refine ⟨u, d - K, h, memLp_one_iff_integrable.mp
    (hk.mono_exponent (by norm_num)), ?_, ?_, hc, hae, hi⟩
  · intro η hη hηc hηs v
    rw [hd η hη hηc hηs v]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub d K, hp.coeFn_toLp] with t hsub hK
    change K t = T.pivot (k t) at hK
    simp only [hsub, Pi.sub_apply, hK, sub_add_cancel]
  · rw [he]
    abel

variable {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
  {F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {k : ℝ → H} {h₀ : H}
  {u w : Lp V 2 (volume.restrict (Ioo a b))}
  {g f : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h q : ℝ → H}

/-- Energy bounds use the L¹ norm of the H source, with no L²H hypothesis. -/
theorem parabolic_l1H_energy_bound (hab : a < b)
    (hs : IsParabolicSolutionL1H T A a b F k h₀ u g h) :
    let R := Real.exp (2 * A.ω * (b - a))
    let C := 1 + 2 * R + 4 * A.ω * (b - a) * R
    let B := 2 * A.α * C * ‖h₀‖ ^ 2 + C ^ 2 * ‖F‖ ^ 2 +
      2 * A.α * R * C * (∫ t in Ioo a b, ‖k t‖) ^ 2
    A.α ^ 2 * ‖u‖ ^ 2 ≤ B ∧
      ∀ t ∈ Icc a b, A.α * ‖h t‖ ^ 2 ≤
        2 * A.α * R * ‖h₀‖ ^ 2 + 2 * R * B + 2 * R * ‖F‖ ^ 2 +
          4 * A.α * R ^ 2 * (∫ t in Ioo a b, ‖k t‖) ^ 2 := by
  simpa only [hs.2.2.2.2.2] using energySolution_energy_bound_l1H
    T A a b hab u g F k hs.1 hs.2.1 hs.2.2.1 h hs.2.2.2.1 hs.2.2.2.2.1

/-- Uniqueness includes the split dual derivative and every closed-interval H trace. -/
theorem IsParabolicSolutionL1H.unique (hab : a < b)
    (hs : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (ht : IsParabolicSolutionL1H T A a b F k h₀ w f q) :
    u = w ∧ g = f ∧ EqOn h q (Icc a b) := by
  have hb := energySolution_stability_l1H T A a b hab u w g f F F k k
    hs.1 ht.1 hs.2.1 ht.2.1 hs.2.2.1 ht.2.2.1 h q
    hs.2.2.2.1 ht.2.2.2.1 hs.2.2.2.2.1 ht.2.2.2.2.1
  simp only [hs.2.2.2.2.2, ht.2.2.2.2.2, sub_self, norm_zero, integral_zero,
    zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hb
  have hu : u = w := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hn : ‖u - w‖ ^ 2 ≤ 0 :=
      (mul_le_mul_iff_right₀ (sq_pos_of_pos A.α_pos)).mp (by simpa using hb.1)
    nlinarith [norm_nonneg (u - w)]
  refine ⟨hu, ?_, ?_⟩
  · exact add_right_cancel (hs.2.2.1.trans (by rw [hu]; exact ht.2.2.1.symm))
  · intro t htI
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hn : ‖h t - q t‖ ^ 2 ≤ 0 :=
      (mul_le_mul_iff_right₀ A.α_pos).mp (by simpa using hb.2 t htI)
    nlinarith [norm_nonneg (h t - q t)]

/-- The exact mixed energy identity holds at every pair of ordered closed endpoints. -/
theorem IsParabolicSolutionL1H.energy_identity (hab : a < b)
    (hs : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ s in r..t, (g s (u s) + ⟪k s, h s⟫_ℝ)) =
      (1 / 2 : ℝ) * ‖h t‖ ^ 2 - (1 / 2 : ℝ) * ‖h r‖ ^ 2 := by
  obtain ⟨c, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) hs.2.2.2.1.norm
  have hM : ∀ᵐ s ∂volume.restrict (Ioo a b), ‖T.inclusion (u s)‖ ≤ ‖h c‖ := by
    filter_upwards [hs.2.2.2.2.1, ae_restrict_mem measurableSet_Ioo] with s hs' hsJ
    rw [← hs']
    exact hmax (Ioo_subset_Icc_self hsJ)
  exact energy_identity_l1H T a b hab u g k hs.1 hs.2.1 ‖h c‖ hM
    h hs.2.2.2.1 hs.2.2.2.2.1 r t hr ht hrt

/-- Existence and uniqueness for F+j(k), F∈L²V*, k∈L¹H, and arbitrary H initial data.
The approximating solutions are constructed by the L² solver; weak mixed stability
and closedness preserve the prescribed initial H trace in their limit. -/
theorem parabolic_exists_unique_l1H (T : HilbertTriple V H)
    (A : MeasurableEnergyForm T) (a b : ℝ) (hab : a < b)
    (F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (hk : Integrable k (volume.restrict (Ioo a b))) (h₀ : H) :
    ∃! u : Lp V 2 (volume.restrict (Ioo a b)),
      ∃ (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (h : ℝ → H),
        IsParabolicSolutionL1H T A a b F k h₀ u g h := by
  obtain ⟨htr₂, htrconv⟩ := l1HTruncation_L2_tendsto_L1 a b k hk
  have hex (n : ℕ) := parabolic_l2H_mixed_exists T A a b hab F
    (l1HTruncation k n) (htr₂ n) h₀
  choose U g h hs using hex
  have htrI (n : ℕ) : Integrable (l1HTruncation k n) (volume.restrict (Ioo a b)) :=
    (hs n).1
  have hd (n : ℕ) := (hs n).2.1
  have he (n : ℕ) := (hs n).2.2.1
  have hc (n : ℕ) := (hs n).2.2.2.1
  have hae (n : ℕ) := (hs n).2.2.2.2.1
  have hi : Tendsto (fun n => h n a) atTop (𝓝 h₀) := by
    simpa only [(fun n => (hs n).2.2.2.2.2)] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => h₀) atTop (𝓝 h₀))
  obtain ⟨hUc, hhc⟩ := energySolution_cauchy_l1H T A a b hab U g (fun _ => F)
    (l1HTruncation k) h htrI hd he hc hae F k hk h₀
    tendsto_const_nhds htrconv hi
  obtain ⟨u, f, q, _, _, _, qc, qae, qi, qd, qe, _⟩ :=
    energySolution_limit_l1H T A a b hab U g (fun _ => F) (l1HTruncation k) h
      htrI hd he hc hae hUc hhc F k hk h₀ tendsto_const_nhds htrconv hi
  have hsol : IsParabolicSolutionL1H T A a b F k h₀ u f q :=
    ⟨hk, qd, qe, qc, qae, qi⟩
  refine ⟨u, ⟨f, q, hsol⟩, ?_⟩
  rintro w ⟨d, z, hz⟩
  exact (hz.unique hab hsol).1

end MathLeanDirichletHeatKernelBounds.Internal.Variational
