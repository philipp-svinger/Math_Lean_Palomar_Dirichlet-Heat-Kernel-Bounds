/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyFatou
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! An eventual uniform parabolic interaction energy bound survives
almost-everywhere convergence on a fixed time strip. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-- The time-dependent regional interaction energy is measurable up to
the actual null sets of the public time strip. -/
theorem aemeasurable_fractionalEnergy_time_restrict
    {d : ℕ} (s : ℝ) (I : Set ℝ) (D U : Set (Space d)) {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) :
    AEMeasurable (fun t => fractionalEnergy s D U (fun x => u (t, x)))
      ((volume : Measure ℝ).restrict I) := by
  let w := hu.mk u
  have hEq : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[(volume : Measure (Space d))] fun x => w (t, x) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq, w] using
      ae_slices_of_ae_spacetime_restrict hu.ae_eq_mk
  apply (measurable_fractionalEnergy_time s D U hu.measurable_mk).aemeasurable.congr
  filter_upwards [hEq] with t ht
  exact fractionalEnergy_congr_ae s D U ht.symm

/-- A uniform bound on the genuine time-integrated region survives the
limit, when both measurability and the bound hold eventually. -/
theorem parabolic_fractionalEnergy_le_of_eventual_bound
    {d : ℕ} (s : ℝ) (I : Set ℝ) (D U : Set (Space d))
    (u : ℕ → SpaceTime d → ℝ) (v : SpaceTime d → ℝ)
    (hu : ∀ᶠ n in atTop, AEStronglyMeasurable (u n) (volume.restrict (I ×ˢ univ)))
    (hConv : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ univ),
      Tendsto (fun n => u n z) atTop (𝓝 (v z))) (E : ℝ≥0∞)
    (hEnergy : ∀ᶠ n in atTop,
      (∫⁻ t in I, fractionalEnergy s D U (fun x => u n (t, x))) ≤ E) :
    (∫⁻ t in I, fractionalEnergy s D U (fun x => v (t, x))) ≤ E := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hEnergy)
  let w (n : ℕ) := u (n + N)
  let F (n : ℕ) (t : ℝ) := fractionalEnergy s D U (fun x => w n (t, x))
  let μ := (volume : Measure ℝ).restrict I
  have hMeas (n : ℕ) : AEStronglyMeasurable (w n) (volume.restrict (I ×ˢ univ)) :=
    (hN (n + N) (Nat.le_add_left N n)).1
  have hFM (n : ℕ) : AEMeasurable (F n) μ :=
    aemeasurable_fractionalEnergy_time_restrict s I D U (hMeas n)
  have hSpace (n : ℕ) : ∀ᵐ t ∂μ,
      AEMeasurable (fun x => w n (t, x)) (volume : Measure (Space d)) := by
    have hm := hMeas n
    rw [spacetime_restrict_eq_prod, Measure.restrict_univ] at hm
    exact hm.prodMk_left.mono fun _ ht => ht.aemeasurable
  have hSpaceAll : ∀ᵐ t ∂μ, ∀ n,
      AEMeasurable (fun x => w n (t, x)) (volume : Measure (Space d)) := ae_all_iff.mpr hSpace
  have hSpaceConv : ∀ᵐ t ∂μ, ∀ᵐ x : Space d,
      Tendsto (fun n => u n (t, x)) atTop (𝓝 (v (t, x))) := by
    simpa only [Measure.restrict_univ] using ae_slices_of_ae_spacetime_restrict hConv
  have hFatouPt : ∀ᵐ t ∂μ, fractionalEnergy s D U (fun x => v (t, x)) ≤
      liminf (fun n => F n t) atTop := by
    filter_upwards [hSpaceAll, hSpaceConv] with t ht htc
    exact fractionalEnergy_liminf_le_of_ae_restrict s D U
      (fun n x => w n (t, x)) (fun x => v (t, x)) ht
      (htc.mono fun x hx => hx.comp (tendsto_add_atTop_nat N))
  have hFatou := lintegral_liminf_le' (u := atTop) hFM
  have hFBound (n : ℕ) : (∫⁻ t, F n t ∂μ) ≤ E :=
    (hN (n + N) (Nat.le_add_left N n)).2
  exact (lintegral_mono_ae hFatouPt).trans
    (hFatou.trans (liminf_le_of_frequently_le' (Frequently.of_forall hFBound)))

end MathLeanDirichletHeatKernelBounds.Internal
