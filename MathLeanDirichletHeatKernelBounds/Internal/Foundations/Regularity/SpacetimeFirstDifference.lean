/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Basic
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.DyadicFirstDifference
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Tactic.Positivity

/-! A dyadic estimate for global spatial first differences in spacetime `L^q` from a
second-difference bound. See Brasco–Lindgren, Lemma 2.3. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open scoped ENNReal NNReal

private theorem spacetimeFirstDifference_shift_preserving
    {d : ℕ} (I : Set ℝ) (h : Space d) :
    MeasurePreserving (fun z : SpaceTime d => (z.1, z.2 + h))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ))
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) := by
  rw [spacetime_restrict_eq_prod, Measure.restrict_univ]
  exact (MeasurePreserving.id (volume.restrict I)).prod
    (measurePreserving_add_right (volume : Measure (Space d)) h)

private theorem spacetimeFirstDifference_norm_eq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {q : ENNReal}
    (F : Lp ℝ q μ) (f : α → ℝ) (hF : (F : α → ℝ) =ᵐ[μ] f) :
    ‖F‖ = (eLpNorm f q μ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae hF]

/-- A global analytic second-difference bound on the original time interval
implies an actual first-difference bound for every spatial shift. The constant
is chosen before `f`, `M`, and all shifts; `I`, `d`, `q`, `β`, and `r0` are
already given data. Both `q = 1` and `q = ∞` are included.

A subsequent cutoff consumer must produce the displayed second-difference
premise for its actual cutoff function. -/
theorem spacetime_first_difference_gain
    {d : ℕ} (I : Set ℝ) (_hI : MeasurableSet I)
    (q : ENNReal) (hq : 1 ≤ q) (β r0 : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hr0 : 0 < r0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : SpaceTime d → ℝ),
        MemLp f q ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) →
      ∀ (M : ℝ), 0 ≤ M →
        (∀ h : Space d, 0 < ‖h‖ → ‖h‖ < r0 →
          eLpNorm (fun z : SpaceTime d =>
            f (z.1, z.2 + (2 : ℝ) • h) - 2 * f (z.1, z.2 + h) + f z)
            q ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) ≤
              ENNReal.ofReal (M * ‖h‖ ^ β)) →
      ∀ h : Space d,
        MemLp (fun z : SpaceTime d => f (z.1, z.2 + h) - f z)
          q ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) ∧
        eLpNorm (fun z : SpaceTime d => f (z.1, z.2 + h) - f z)
          q ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ)) ≤
          ENNReal.ofReal (C *
            (M + (eLpNorm f q
              ((volume : Measure (SpaceTime d)).restrict (I ×ˢ univ))).toReal) *
            ‖h‖ ^ β) := by
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ univ)
  let : Fact (1 ≤ q) := ⟨hq⟩
  let E := Lp ℝ q μ
  let shift : Space d → SpaceTime d → SpaceTime d :=
    fun h z => (z.1, z.2 + h)
  have hpres (h : Space d) : MeasurePreserving (shift h) μ μ :=
    spacetimeFirstDifference_shift_preserving I h
  let T : Space d → E →ₗᵢ[ℝ] E := fun h =>
    Lp.compMeasurePreservingₗᵢ ℝ (shift h) (hpres h)
  have hcoe (h : Space d) (F : E) :
      (T h F : SpaceTime d → ℝ) =ᵐ[μ] (F : SpaceTime d → ℝ) ∘ shift h :=
    Lp.coeFn_compMeasurePreserving F (hpres h)
  have hT0 : T 0 = (LinearIsometry.id : E →ₗᵢ[ℝ] E) := by
    apply LinearIsometry.ext
    intro F
    apply Lp.ext
    filter_upwards [hcoe 0 F] with z hz
    simpa only [shift, add_zero, Function.comp_apply,
      LinearIsometry.id_apply] using hz
  have hTadd (h k : Space d) : T (h + k) = (T h).comp (T k) := by
    apply LinearIsometry.ext
    intro F
    apply Lp.ext
    have hinner := (hpres h).quasiMeasurePreserving.ae_eq_comp (hcoe k F)
    filter_upwards [hcoe (h + k) F, hcoe h (T k F), hinner]
      with z hz ho hi
    change (T (h + k) F) z = (T h (T k F)) z
    simp only [shift, Function.comp_apply] at hz ho hi
    rw [hz, ho, hi, add_assoc]
  obtain ⟨C, hC, hgain⟩ := dyadic_first_difference_gain β r0 hβ0 hβ1 hr0
    (G := Space d) (E := E)
  refine ⟨C, hC, ?_⟩
  intro f hf M hM hsecond
  let F : E := hf.toLp f
  have hF : (F : SpaceTime d → ℝ) =ᵐ[μ] f := hf.coeFn_toLp
  have hactual (h : Space d) :
      (T h F : SpaceTime d → ℝ) =ᵐ[μ] f ∘ shift h :=
    (hcoe h F).trans ((hpres h).quasiMeasurePreserving.ae_eq_comp hF)
  have hshift (h : Space d) : MemLp (f ∘ shift h) q μ :=
    hf.comp_measurePreserving (hpres h)
  have hfirst (h : Space d) :
      MemLp (fun z : SpaceTime d => f (z.1, z.2 + h) - f z) q μ :=
    (hshift h).sub hf
  have hsecond_mem (h : Space d) :
      MemLp (fun z : SpaceTime d =>
        f (z.1, z.2 + (2 : ℝ) • h) - 2 * f (z.1, z.2 + h) + f z) q μ := by
    exact ((hshift ((2 : ℝ) • h)).sub ((hshift h).const_smul (2 : ℝ))).add hf
  have hfirst_ae (h : Space d) :
      (↑(T h F - F) : SpaceTime d → ℝ) =ᵐ[μ]
        (fun z => f (z.1, z.2 + h) - f z) := by
    filter_upwards [Lp.coeFn_sub (T h F) F, hactual h, hF] with z hz hh hfz
    exact hz.trans (congrArg₂ (fun a b : ℝ => a - b) hh hfz)
  have hsecond_ae (h : Space d) :
      (↑(T ((2 : ℝ) • h) F - (2 : ℝ) • T h F + F) : SpaceTime d → ℝ) =ᵐ[μ]
        (fun z => f (z.1, z.2 + (2 : ℝ) • h) -
          2 * f (z.1, z.2 + h) + f z) := by
    filter_upwards [Lp.coeFn_add
        (T ((2 : ℝ) • h) F - (2 : ℝ) • T h F) F,
      Lp.coeFn_sub (T ((2 : ℝ) • h) F) ((2 : ℝ) • T h F),
      Lp.coeFn_smul (2 : ℝ) (T h F), hactual ((2 : ℝ) • h), hactual h, hF]
      with z ha hs hm hd hh hfz
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Function.comp_apply, shift] at ha hs hm hd hh
    rw [ha, hs, hm, hd, hh, hfz]
  have hsecond_norm (h : Space d) (hh : 0 < ‖h‖) (hhr : ‖h‖ < r0) :
      ‖T ((2 : ℝ) • h) F - (2 : ℝ) • T h F + F‖ ≤ M * ‖h‖ ^ β := by
    -- Actual second differences belong to Lq, independently of the bound.
    have hfinite := (hsecond_mem h).eLpNorm_ne_top
    rw [spacetimeFirstDifference_norm_eq _ _ (hsecond_ae h)]
    have hb := (ENNReal.toReal_le_toReal hfinite ENNReal.ofReal_ne_top).2
      (hsecond h hh hhr)
    rwa [ENNReal.toReal_ofReal (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg h) β))]
      at hb
  intro h
  refine ⟨hfirst h, ?_⟩
  have hb := hgain T hT0 hTadd F M hM hsecond_norm h
  rw [spacetimeFirstDifference_norm_eq _ _ (hfirst_ae h),
    spacetimeFirstDifference_norm_eq F f hF] at hb
  change eLpNorm (fun z : SpaceTime d => f (z.1, z.2 + h) - f z) q μ ≤ _
  rw [← ENNReal.ofReal_toReal (hfirst h).eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal hb

end MathLeanDirichletHeatKernelBounds.Internal
