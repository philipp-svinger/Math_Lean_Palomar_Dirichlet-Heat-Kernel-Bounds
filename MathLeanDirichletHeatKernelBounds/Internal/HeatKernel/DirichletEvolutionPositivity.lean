/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.Solver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChainL2
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.ConvexIdentity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePotentialOrder

/-! Positivity of the canonical homogeneous zero-exterior kernel evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Filter
open Variational
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal Interval InnerProductSpace

private theorem dirichlet_homogeneous_potential_nonincrease
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (A : MeasurableEnergyForm T)
    {a b : ℝ} (hab : a < b)
    (P : V → V) (hP : Continuous P) (hbound : ∀ v, ‖P v‖ ≤ ‖v‖)
    (PH : H → H) (hPH : LipschitzWith 1 PH) (hPH0 : PH 0 = 0)
    (J : H → ℝ) (hJcont : Continuous J)
    (hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x)
    (hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v))
    (hsign : ∀ t v, 0 ≤ A.form t v (P v))
    {h₀ : H} {U : Lp V 2 (timeAverageMeasure a b)}
    {G : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)} {h : ℝ → H}
    (hs : IsParabolicSolution T A a b 0 h₀ U G h) :
    ∀ t ∈ Icc a b, J (h t) ≤ J h₀ := by
  have hopen : ∀ (u : Lp V 2 (timeAverageMeasure a b))
      (g : Lp (V →L[ℝ] ℝ) 2 (timeAverageMeasure a b)) (q : ℝ → H),
      (∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
        tsupport η ⊆ Ioo a b → ∀ v : V,
        -(∫ t, deriv η t * T.pivot (T.inclusion (u t)) v ∂timeAverageMeasure a b) =
          ∫ t, η t * g t v ∂timeAverageMeasure a b) →
      g = 0 - A.timeAction (timeAverageMeasure a b) u →
      ContinuousOn q (Icc a b) →
      q =ᵐ[timeAverageMeasure a b] (fun t => T.inclusion (u t)) → q a = h₀ →
      ∀ t ∈ Icc a b, J (q t) ≤ J h₀ := by
    rw [timeAverageMeasure_eq_open a b]
    intro u g q hd he hh hae hi t ht
    have hmix : IsParabolicSolutionL1H T A a b 0 (fun _ => 0) h₀ u g q := by
      refine ⟨integrable_zero _ _ _, ?_, ?_, hh, hae, hi⟩
      · intro η hη hc hsupport v
        simpa only [_root_.add_apply, HilbertTriple.pivot_apply,
          inner_zero_left, add_zero] using hd η hη hc hsupport v
      · rw [he]
        simp only [zero_sub, neg_add_cancel]
    have hb := hmix.potential_balance hab P hP hbound PH hPH hPH0 J hJcont hJ
      hcompat a t ⟨le_rfl, hab.le⟩ ht ht.1
    have hz : (∫ τ in a..t,
        (0 : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) τ (P (u τ))) = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
      apply integral_eq_zero_of_ae
      have hsub : Ioo a t ⊆ Ioo a b := fun _ hx => ⟨hx.1, hx.2.trans_le ht.2⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
        (Lp.coeFn_zero (E := V →L[ℝ] ℝ) (p := 2)
          (μ := volume.restrict (Ioo a b)))] with τ hτ
      exact congrArg (fun L : V →L[ℝ] ℝ => L (P (u τ))) hτ
    have hn : 0 ≤ ∫ τ in a..t, A.formOperator τ (u τ) (P (u τ)) :=
      intervalIntegral.integral_nonneg ht.1 (fun τ _ => hsign τ (u τ))
    simp only [hi, hz, inner_zero_left, intervalIntegral.integral_zero, add_zero] at hb
    linarith only [hb, hn]
  exact hopen U G h hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2

/-- The actual bounded-domain kernel evolution preserves nonpositivity for
every time in the closed interval of its continuous energy trace. -/
theorem dirichlet_kernel_solution_nonpositive
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (A : MeasurableEnergyForm (energyTriple hd s hs0 hs1 Ω hΩ))
    (K : Kernel d)
    (hA : ∀ t v w, A.form t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)))
    {h₀ : Lp ℝ 2 (volume.restrict Ω)}
    {U : Lp (HsZero d s Ω) 2 (timeAverageMeasure a b)}
    {G : Lp (HsZero d s Ω →L[ℝ] ℝ) 2 (timeAverageMeasure a b)}
    {h : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hs : IsParabolicSolution (energyTriple hd s hs0 hs1 Ω hΩ) A a b 0 h₀ U G h)
    (hinit : (h₀ : Space d → ℝ) ≤ᵐ[volume.restrict Ω] 0) :
    ∀ t ∈ Icc a b, (h t : Space d → ℝ) ≤ᵐ[volume.restrict Ω] 0 := by
  let P : HsZero d s Ω → HsZero d s Ω := HsZero.positivePart s Ω
  have hP : Continuous P := hsZero_positivePart_continuous s Ω
  have hbound : ∀ v, ‖P v‖ ≤ ‖v‖ := hsZero_positivePart_norm_le s Ω
  have hPH0 : positivePartL2 (0 : Lp ℝ 2 (volume.restrict Ω)) = 0 := by
    apply Lp.ext
    filter_upwards [positivePartL2_ae (0 : Lp ℝ 2 (volume.restrict Ω)),
      Lp.coeFn_zero (E := ℝ) (p := 2) (μ := volume.restrict Ω)] with x hx hz
    simpa only [hz, Pi.zero_apply, max_self] using hx
  have hcompat : ∀ v, (energyTriple hd s hs0 hs1 Ω hΩ).inclusion (P v) =
      positivePartL2 ((energyTriple hd s hs0 hs1 Ω hΩ).inclusion v) := by
    intro v
    exact energyTriple_inclusion_positivePart hd s hs0 hs1 Ω hΩ v
  have hsign : ∀ t v, 0 ≤ A.form t v (P v) := by
    intro t v
    rw [hA]
    have hp : (Hs.toL2 s (P v : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => positivePart ((Hs.toL2 s (v : Hs d s)) x)) :=
      HsZero.positivePart_ae s Ω v
    exact (energyForm_positivePart_nonneg K t (Hs.toL2 s (v : Hs d s))).trans_eq
      (energyForm_congr_ae K t EventuallyEq.rfl hp.symm)
  have hmono := dirichlet_homogeneous_potential_nonincrease
    (energyTriple hd s hs0 hs1 Ω hΩ) A hab P hP hbound
    positivePartL2 positivePartL2_lipschitz hPH0 positivePartPotential
    contDiff_positivePartPotential.continuous hasFDerivAt_positivePartPotential
    hcompat hsign hs
  have hzero := (positivePartPotential_eq_zero_iff h₀).mpr hinit
  intro t ht
  apply (positivePartPotential_le_zero_iff (h t)).mp
  exact (hmono t ht).trans_eq hzero

set_option synthInstance.maxHeartbeats 100000 in
-- Reflection uses the scalar structure on the dual-valued time L² path.
/-- Nonnegative data remain nonnegative in the actual bounded-domain kernel
solution, by reflection of the homogeneous equation. -/
theorem dirichlet_kernel_solution_nonnegative
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (A : MeasurableEnergyForm (energyTriple hd s hs0 hs1 Ω hΩ))
    (K : Kernel d)
    (hA : ∀ t v w, A.form t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)))
    {h₀ : Lp ℝ 2 (volume.restrict Ω)}
    {U : Lp (HsZero d s Ω) 2 (timeAverageMeasure a b)}
    {G : Lp (HsZero d s Ω →L[ℝ] ℝ) 2 (timeAverageMeasure a b)}
    {h : ℝ → Lp ℝ 2 (volume.restrict Ω)}
    (hs : IsParabolicSolution (energyTriple hd s hs0 hs1 Ω hΩ) A a b 0 h₀ U G h)
    (hinit : 0 ≤ᵐ[volume.restrict Ω] (h₀ : Space d → ℝ)) :
    ∀ t ∈ Icc a b, 0 ≤ᵐ[volume.restrict Ω] (h t : Space d → ℝ) := by
  have hneg : IsParabolicSolution (energyTriple hd s hs0 hs1 Ω hΩ) A a b
      0 (-h₀) (-U) (-G) (fun t => -h t) := by
    simpa only [smul_zero, neg_one_smul] using hs.smul (-1 : ℝ)
  have hini : ((-h₀ : Lp ℝ 2 (volume.restrict Ω)) : Space d → ℝ)
      ≤ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hinit, Lp.coeFn_neg h₀] with x hx hn
    change (-h₀ : Lp ℝ 2 (volume.restrict Ω)) x ≤ 0
    rw [hn, Pi.neg_apply]
    exact neg_nonpos.mpr hx
  have hn := dirichlet_kernel_solution_nonpositive hd hs0 hs1 hab Ω hΩ A K hA hneg hini
  intro t ht
  filter_upwards [hn t ht, Lp.coeFn_neg (h t)] with x hx he
  rw [he, Pi.neg_apply] at hx
  exact neg_nonpos.mp hx

/-- The canonical homogeneous evolution `T A a b` preserves nonnegativity
of its domain `L²` initial datum on the whole closed time interval. -/
theorem dirichlet_evolution_nonnegative
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (_hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (f : Lp ℝ 2 (volume.restrict Ω))
    (hinit : 0 ≤ᵐ[volume.restrict Ω] (f : Space d → ℝ)) :
    let T := energyTriple hd s hs hs₁ Ω hΩ
    let A := kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper
    ∀ t, ∀ ht : t ∈ Icc a b,
      ∀ᵐ x ∂volume.restrict Ω, 0 ≤ (evolution T A a t ht.1 f) x := by
  intro T A t ht
  have hA (t : ℝ) (v w : HsZero d s Ω) : A.form t v w =
      energyForm K t (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) :=
    kernelEnergyForm_apply hd hs hs₁ Ω hΩ hBounded hK hlower hupper t v w
  by_cases hat : a < t
  · have hsolve := parabolicSolve_spec T A a t hat 0 f
    have hn := dirichlet_kernel_solution_nonnegative hd hs hs₁ hat Ω hΩ A K hA hsolve hinit
    filter_upwards [hn t ⟨hat.le, le_rfl⟩] with x hx
    change (0 : Space d → ℝ) x ≤ _ at hx
    simpa only [Pi.zero_apply, evolution, dite_eq_left hat] using hx
  · have hEq : t = a := le_antisymm (le_of_not_gt hat) ht.1
    subst t
    filter_upwards [hinit] with x hx
    change (0 : Space d → ℝ) x ≤ _ at hx
    simpa only [Pi.zero_apply, evolution_self] using hx

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
