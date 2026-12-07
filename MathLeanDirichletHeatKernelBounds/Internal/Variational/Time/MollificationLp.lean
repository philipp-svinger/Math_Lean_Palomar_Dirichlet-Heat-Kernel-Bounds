/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.Mollification

/-! Actual zero-extended time averages as strongly convergent L² paths. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- The literal averages of a zero-extended L² path give a strongly convergent
family on the original measurable time set. No endpoint continuity is asserted. -/
theorem exists_timeMollify_L2_approximation {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (I : Set ℝ) (hI : MeasurableSet I)
    (f : Lp E 2 (volume.restrict I)) :
    ∃ F : ℕ → Lp E 2 (volume.restrict I),
      (∀ n, (F n : ℝ → E) =ᵐ[volume.restrict I]
        timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n)
          (I.indicator (f : ℝ → E))) ∧
      Tendsto F atTop (𝓝 f) := by
  let f₀ : ℝ → E := I.indicator (f : ℝ → E)
  have hf₀ : MemLp f₀ 2 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).2 (Lp.memLp f)
  let g : Lp E 2 volume := hf₀.toLp f₀
  have hg : (g : ℝ → E) =ᵐ[volume.restrict I] (f : ℝ → E) := by
    filter_upwards [ae_restrict_of_ae hf₀.coeFn_toLp, ae_restrict_mem hI]
      with t ht hmem
    exact ht.trans (indicator_of_mem hmem _)
  let v : ℕ → ℝ → E := fun n =>
    timeMollify (timeMollifyRadius n) (timeMollifyRadius_pos n) f₀
  have hv (n : ℕ) : MemLp (v n) 2 (volume.restrict I) :=
    (timeMollify_memLp (timeMollifyRadius n) (timeMollifyRadius_pos n)
      f₀ hf₀).mono_measure Measure.restrict_le_self
  let F : ℕ → Lp E 2 (volume.restrict I) := fun n => (hv n).toLp (v n)
  have hF (n : ℕ) : (F n : ℝ → E) =ᵐ[volume.restrict I] v n :=
    (hv n).coeFn_toLp
  refine ⟨F, hF, ?_⟩
  have hsq : Tendsto (fun n => ∫ t in I, ‖v n t - f t‖ ^ 2) atTop (𝓝 0) := by
    have hconv := timeMollify_restrict_L2_tendsto_congr_ae g I (f : ℝ → E) hg
    have heq (n : ℕ) : timeMollify (timeMollifyRadius n)
        (timeMollifyRadius_pos n) (g : ℝ → E) = v n :=
      timeMollify_congr_ae _ _ hf₀.coeFn_toLp
    simpa only [heq] using hconv
  have hnorm (n : ℕ) :
      ‖F n - f‖ = Real.sqrt (∫ t in I, ‖v n t - f t‖ ^ 2) := by
    have hdiff : MemLp (v n - (f : ℝ → E)) 2 (volume.restrict I) :=
      (hv n).sub (Lp.memLp f)
    have heq : (F n - f : Lp E 2 (volume.restrict I)) =ᵐ[volume.restrict I]
        v n - (f : ℝ → E) := by
      filter_upwards [Lp.coeFn_sub (F n) f, hF n] with t ht hn
      exact ht.trans (congrArg (fun x : E => x - f t) hn)
    rw [Lp.norm_def, eLpNorm_congr_ae heq,
      hdiff.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div, Pi.sub_apply, Real.sqrt_eq_rpow, Real.rpow_two]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _)
  apply tendsto_iff_norm_sub_tendsto_zero.2
  simpa only [hnorm, Real.sqrt_zero, Function.comp_def] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

end MathLeanDirichletHeatKernelBounds.Internal.Variational
