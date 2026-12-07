/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! A finite-time affine tail adapter that needs measurability only from the
representative selected on the original weak cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

/-- Affine tail scaling descends through an almost-everywhere measurable
representative on the original time interval. The first component transports
the actual tail pointwise almost everywhere in time; the second transports its
extended time-Lᵖ norm, including p = ∞. -/
theorem tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (p : ℝ≥0∞) (I : Set ℝ) (hI : MeasurableSet I)
    (u v : SpaceTime d → ℝ)
    (huv : u =ᵐ[(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ (Set.univ : Set (Space d)))] v)
    (hv : Measurable v)
    (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (O : Space d ≃ₗᵢ[ℝ] Space d) (x : Space d) (r : ℝ) (hr : 0 < r) :
    (∀ᵐ t ∂(volume : Measure ℝ).restrict
        (timeAffine t₀ R s hR ⁻¹' I),
      tail s r x (fun z => u (spacetimeAffine t₀ x₀ R s hR O z)) t =
        tail s (R * r) (spatialAffine x₀ R hR O x) u
          (timeAffine t₀ R s hR t)) ∧
    tailTimeNorm p (timeAffine t₀ R s hR ⁻¹' I) s r x
        (fun z => u (spacetimeAffine t₀ x₀ R s hR O z)) =
      ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
        tailTimeNorm p I s (R * r) (spatialAffine x₀ R hR O x) u := by
  let T := timeAffine t₀ R s hR
  let S := spatialAffine x₀ R hR O
  let P := spacetimeAffine t₀ x₀ R s hR O
  let Ir := T ⁻¹' I
  have hpre : P ⁻¹' (I ×ˢ (Set.univ : Set (Space d))) =
      Ir ×ˢ (Set.univ : Set (Space d)) := by
    ext z
    rcases z with ⟨t, y⟩
    rfl
  have huvPull : (fun z => u (P z)) =ᵐ[
      (volume : Measure (SpaceTime d)).restrict
        (Ir ×ˢ (Set.univ : Set (Space d)))]
      (fun z => v (P z)) := by
    have hpull := spacetimeAffine_ae_pull t₀ x₀ R s hR O
      (I ×ˢ (Set.univ : Set (Space d))) huv
    rw [hpre] at hpull
    exact hpull
  have huSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (Set.univ : Set (Space d))) huv
  have huTail : (fun t => tail s (R * r) (S x) u t) =ᵐ[
      (volume : Measure ℝ).restrict I]
      (fun t => tail s (R * r) (S x) v t) := by
    filter_upwards [huSlices] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[volume] (fun y => v (t, y)) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact tail_congr_ae s (R * r) (S x) t ht'
  have huPullSlices := ae_slices_of_ae_spacetime_restrict
    (I := Ir) (D := (Set.univ : Set (Space d))) huvPull
  have huPullTail :
      (fun t => tail s r x (fun z => u (P z)) t) =ᵐ[
        (volume : Measure ℝ).restrict Ir]
      (fun t => tail s r x (fun z => v (P z)) t) := by
    filter_upwards [huPullSlices] with t ht
    have ht' : (fun y => u (P (t, y))) =ᵐ[volume]
        (fun y => v (P (t, y))) := by
      simpa only [Measure.restrict_univ, Filter.EventuallyEq] using ht
    exact tail_congr_ae s r x t ht'
  have huTailPull := timeAffine_ae_pull t₀ R s hR I huTail
  have hmodelPoint (t : ℝ) :
      tail s r x (fun z => v (P z)) t =
        tail s (R * r) (S x) v (T t) := by
    change tail s r x (fun z =>
        v (timeAffine t₀ R s hR z.1,
          spatialAffine x₀ R hR O z.2)) t =
      tail s (R * r) (spatialAffine x₀ R hR O x) v
        (timeAffine t₀ R s hR t)
    exact tail_spatialAffine hd s hs v hv t₀ x₀ R hR O t x r hr
  have htailAffine :
      (fun t => tail s r x (fun z => u (P z)) t) =ᵐ[
        (volume : Measure ℝ).restrict Ir]
      (fun t => tail s (R * r) (S x) u (T t)) := by
    filter_upwards [huPullTail, huTailPull] with t hpull hphysical
    calc
      tail s r x (fun z => u (P z)) t =
          tail s r x (fun z => v (P z)) t := hpull
      _ = tail s (R * r) (S x) v (T t) := hmodelPoint t
      _ = tail s (R * r) (S x) u (T t) := hphysical.symm
  have hnormPull :
      tailTimeNorm p Ir s r x (fun z => u (P z)) =
        tailTimeNorm p Ir s r x (fun z => v (P z)) := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae huPullTail
  have hnormPhysical :
      tailTimeNorm p I s (R * r) (S x) u =
        tailTimeNorm p I s (R * r) (S x) v := by
    unfold tailTimeNorm
    exact eLpNorm_congr_ae huTail
  have hnormModel :
      tailTimeNorm p Ir s r x (fun z => v (P z)) =
        ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
          tailTimeNorm p I s (R * r) (S x) v := by
    change eLpNorm (fun t => tail s r x
        (fun z => v (T z.1, S z.2)) t) p
        ((volume : Measure ℝ).restrict (T ⁻¹' I)) = _
    exact tail_time_eLpNorm_spatialAffine hd s hs p I hI v hv
      t₀ x₀ R hR O x r hr
  refine ⟨htailAffine, ?_⟩
  calc
    tailTimeNorm p Ir s r x (fun z => u (P z)) =
        tailTimeNorm p Ir s r x (fun z => v (P z)) := hnormPull
    _ = ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
        tailTimeNorm p I s (R * r) (S x) v := hnormModel
    _ = ENNReal.ofReal (R ^ (-(2 * s) * invExponent p)) *
        tailTimeNorm p I s (R * r) (S x) u := by rw [← hnormPhysical]

end MathLeanDirichletHeatKernelBounds.Internal
