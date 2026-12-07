/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.HomogeneousCorrectionTrace
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Trace

/-! Retaining a fixed homogeneous correction across a solution approximation. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology

/-- A fixed homogeneous energy path corrects every actual solution in an
approximating family. Strong convergence of the paths and uniform convergence
of their supplied traces pass to the corrected family, with one continuous
trace compatible with the corrected limit. -/
theorem exists_homogeneous_correction_approximating_family
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : HilbertTriple V H} {A : MeasurableEnergyForm T} {a b : ℝ}
    (hab : a < b)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → H) (h₀ : H)
    (Gₙ : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (wₙ : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
    (gₙ : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hₙ : ℕ → ℝ → H)
    (hsol : ∀ n, IsParabolicSolutionL1H T A a b (F₀ + Gₙ n) k h₀
      (wₙ n) (gₙ n) (hₙ n))
    (w : Lp V 2 (volume.restrict (Ioo a b)))
    (hwn : Tendsto wₙ atTop (𝓝 w))
    (hstar : ℝ → H)
    (htrace : TendstoUniformlyOn hₙ hstar atTop (Icc a b))
    (hstar_cont : ContinuousOn hstar (Icc a b))
    (hstar_ae : hstar =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion (w t)))
    (hstar_initial : hstar a = h₀)
    (z : Lp V 2 (volume.restrict (Ioo a b)))
    (hz : HasEnergyTimeDerivative T (Ioo a b) z
      (-A.timeAction (volume.restrict (Ioo a b)) z)) :
    ∃ zH : ℝ → H,
      ContinuousOn zH (Icc a b) ∧
      zH =ᵐ[volume.restrict (Ioo a b)] (fun t => T.inclusion (z t)) ∧
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + Gₙ n) k (h₀ + zH a)
        (wₙ n + z) (gₙ n - A.timeAction (volume.restrict (Ioo a b)) z)
        (fun t => hₙ n t + zH t)) ∧
      Tendsto (fun n => wₙ n + z) atTop (𝓝 (w + z)) ∧
      TendstoUniformlyOn (fun n t => hₙ n t + zH t)
        (fun t => hstar t + zH t) atTop (Icc a b) ∧
      ContinuousOn (fun t => hstar t + zH t) (Icc a b) ∧
      (fun t => hstar t + zH t) =ᵐ[volume.restrict (Ioo a b)]
        (fun t => T.inclusion ((w + z) t)) ∧
      hstar a + zH a = h₀ + zH a := by
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  obtain ⟨zH, hzH_cont, hzH_ae⟩ :=
    energy_timeTrace_ae T a b hab z (-A.timeAction μ z) hz
  have hcorrect : ∀ n,
      IsParabolicSolutionL1H T A a b (F₀ + Gₙ n) k (h₀ + zH a)
        (wₙ n + z) (gₙ n - A.timeAction μ z) (fun t => hₙ n t + zH t) := by
    intro n
    exact IsParabolicSolutionL1H.homogeneous_correction_with_trace hab (hsol n) z hz zH
      hzH_cont hzH_ae
  have hwn_corrected : Tendsto (fun n => wₙ n + z) atTop (𝓝 (w + z)) := by
    exact hwn.add tendsto_const_nhds
  have htrace_corrected : TendstoUniformlyOn (fun n t => hₙ n t + zH t)
      (fun t => hstar t + zH t) atTop (Icc a b) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp htrace ε hε] with n hn t ht
    calc
      dist (hstar t + zH t) (hₙ n t + zH t) =
          dist (zH t + hstar t) (zH t + hₙ n t) := by
            rw [add_comm (hstar t) (zH t), add_comm (hₙ n t) (zH t)]
      _ = dist (hstar t) (hₙ n t) := dist_add_left _ _ _
      _ < ε := hn t ht
  have hlimit_ae : (fun t => hstar t + zH t) =ᵐ[μ]
      (fun t => T.inclusion ((w + z) t)) := by
    filter_upwards [hstar_ae, hzH_ae, Lp.coeFn_add w z] with t htstar htzh hsum
    have hsum' : (w + z) t = w t + z t := hsum
    calc
      hstar t + zH t = T.inclusion (w t) + T.inclusion (z t) :=
        congrArg₂ (fun x y : H => x + y) htstar htzh
      _ = T.inclusion (w t + z t) := (T.inclusion.map_add (w t) (z t)).symm
      _ = T.inclusion ((w + z) t) := congrArg T.inclusion hsum'.symm
  have hlimit_cont : ContinuousOn (fun t => hstar t + zH t) (Icc a b) :=
    hstar_cont.add hzH_cont
  have hlimit_initial : hstar a + zH a = h₀ + zH a :=
    congrArg (fun x : H => x + zH a) hstar_initial
  exact ⟨zH, hzH_cont, hzH_ae, hcorrect, hwn_corrected, htrace_corrected,
    hlimit_cont, hlimit_ae, hlimit_initial⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
