/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ExtendedForcing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChainL1
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexPairing

/-! Nonlinear potential identities for actual solutions with L¹ pivot forcing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology Interval InnerProductSpace

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
  {F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))}
  {k : ℝ → H} {h₀ : H} {u : Lp V 2 (volume.restrict (Ioo a b))}
  {g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))} {h : ℝ → H}

/-- The nonlinear time identity follows from the actual derivative and trace
of the solution; the essential pivot bound is derived from that trace. -/
theorem IsParabolicSolutionL1H.potential_identity
    (hab : a < b) (hs : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ τ in r..t, g τ (P (u τ)) + ⟪k τ, PH (h τ)⟫_ℝ) = J (h t) - J (h r) := by
  obtain ⟨c, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr hab.le) hs.2.2.2.1.norm
  have hM : ∀ᵐ τ ∂volume.restrict (Ioo a b), ‖T.inclusion (u τ)‖ ≤ ‖h c‖ := by
    filter_upwards [hs.2.2.2.2.1, ae_restrict_mem measurableSet_Ioo] with τ hτ hτI
    rw [← hτ]
    exact hmax (Ioo_subset_Icc_self hτI)
  exact energy_potential_chain_rule_l1H T P hP hbound PH hPH hPH0 J hJcont hJ
    hcompat a b hab u g k hs.1 hs.2.1 ‖h c‖ hM h hs.2.2.2.1 hs.2.2.2.2.1
    r t hr ht hrt

/-- The actual variational equation tested by the nonlinear energy map.
All three integrands are integrable, and the form retains its literal action. -/
theorem IsParabolicSolutionL1H.nonlinear_equation
    (hs : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ τ in r..t, g τ (P (u τ))) +
      (∫ τ in r..t, A.formOperator τ (u τ) (P (u τ))) =
        ∫ τ in r..t, F τ (P (u τ)) := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have hsub : Ioo r t ⊆ Ioo a b :=
    fun _ hx => ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  have hgI := IntegrableOn.mono_set (s := Ioo r t)
    (normDecreasingComposition_pair_integrable P hP hbound u g) hsub
  have hAI := IntegrableOn.mono_set (s := Ioo r t)
    (measurableEnergyForm_nonlinear_pair_integrable T A μ P hP hbound u) hsub
  have heq : (fun τ => g τ (P (u τ)) + A.formOperator τ (u τ) (P (u τ))) =ᵐ[μ]
      (fun τ => F τ (P (u τ))) := by
    have hsum := Lp.ext_iff.mp hs.2.2.1
    filter_upwards [hsum, Lp.coeFn_add g (A.timeAction μ u),
      A.timeAction_apply_ae u] with τ hτ hsumτ hformτ
    have hvec : g τ + A.formOperator τ (u τ) = F τ :=
      (congrArg (fun L : V →L[ℝ] ℝ => g τ + L) hformτ).symm.trans
        (hsumτ.symm.trans hτ)
    simpa only [add_apply] using
      congrArg (fun L : V →L[ℝ] ℝ => L (P (u τ))) hvec
  simp only [intervalIntegral.integral_of_le hrt, integral_Ioc_eq_integral_Ioo]
  rw [← integral_add hgI hAI]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub heq)

/-- The potential balance for an actual solution, with the literal nonlinear
form and source pairings on any ordered closed subinterval. -/
theorem IsParabolicSolutionL1H.potential_balance
    (hab : a < b) (hs : IsParabolicSolutionL1H T A a b F k h₀ u g h)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    J (h t) - J (h r) + (∫ τ in r..t, A.formOperator τ (u τ) (P (u τ))) =
      (∫ τ in r..t, F τ (P (u τ))) + (∫ τ in r..t, ⟪k τ, PH (h τ)⟫_ℝ) := by
  have hsub : Ioo r t ⊆ Ioo a b :=
    fun _ hx => ⟨hr.1.trans_lt hx.1, hx.2.trans_le ht.2⟩
  have hi := energy_potential_chain_rule_l1H_pair_integrable
    a b P hP hbound PH hPH hPH0 u g k hs.1 h hs.2.2.2.1
  have hg : IntervalIntegrable (fun τ => g τ (P (u τ))) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set (s := Ioo r t) hi.1 hsub)
  have hk : IntervalIntegrable (fun τ => ⟪k τ, PH (h τ)⟫_ℝ) volume r t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hrt).mpr
      (IntegrableOn.mono_set (s := Ioo r t) hi.2 hsub)
  have hchain := hs.potential_identity hab P hP hbound PH hPH hPH0 J hJcont hJ
    hcompat r t hr ht hrt
  rw [intervalIntegral.integral_add hg hk] at hchain
  have heq := hs.nonlinear_equation P hP hbound r t hr ht hrt
  linarith only [hchain, heq]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
