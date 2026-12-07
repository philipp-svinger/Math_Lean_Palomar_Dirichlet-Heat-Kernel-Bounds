/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Elliptic
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! Interaction lifts are stable under addition by a zero-exterior `Hs` correction.
The elliptic exterior solution is therefore itself an interaction lift, without
assuming that its original exterior data belongs to global `Hs` or `L²`. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

/-- A zero-exterior `Hs` vector, represented by its global `L²` function, is an
interaction lift on a bounded measurable domain. The representative may only
vanish almost everywhere outside the domain. -/
def hsZero_interactionLift (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (D : Set (Space d)) (hD : MeasurableSet D)
    (hDbounded : Bornology.IsBounded D) (u : HsZero d s D) :
    InteractionLift d s D := by
  classical
  let v : Space d → ℝ := Hs.toL2 s (u : Hs d s)
  let vD : Space d → ℝ := D.indicator v
  have hv : MemHs s v := Hs.memHs_rep s (u : Hs d s)
  have hvzero : v =ᵐ[volume.restrict Dᶜ] 0 := HsZero.exterior_ae_zero s D u
  have hvL2D : MemLp v 2 (volume.restrict D) :=
    hv.1.mono_measure Measure.restrict_le_self
  have hvD_eq : vD =ᵐ[volume.restrict D] v := by
    filter_upwards [ae_restrict_mem hD] with x hx
    simp [vD, hx]
  have hvDL2 : MemLp vD 2 (volume.restrict D) :=
    (memLp_congr_ae hvD_eq).2 hvL2D
  have hvDzero : ∀ x, x ∉ D → vD x = 0 := by
    intro x hx
    simp [vD, hx]
  have hweight : 0 ≤ (d : ℝ) + 2 * s := by positivity
  have htailD := energyRepresentative_weightedTail_bound hweight D hD vD hvDL2 hvDzero
  have hvD_ae : vD =ᵐ[volume] v := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D
    · filter_upwards [ae_restrict_mem hD] with x hx
      simp [vD, hx]
    · filter_upwards [ae_restrict_mem hD.compl, hvzero] with x hx hz
      simp [vD, Set.indicator, hz]
  have htailEq : weightedTailNorm s v = weightedTailNorm s vD :=
    weightedTailNorm_congr_ae s hvD_ae.symm
  have hDfinite : (volume : Measure (Space d)) D < ∞ :=
    hDbounded.measure_lt_top
  have hLpfinite : eLpNorm vD 2 (volume.restrict D) < ∞ := hvDL2.eLpNorm_lt_top
  have hvolfinite : ((volume : Measure (Space d)) D) ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hDfinite.ne
  have htailfinite : weightedTailNorm s v < ∞ := by
    rw [htailEq]
    exact lt_of_le_of_lt htailD (ENNReal.mul_lt_top hLpfinite hvolfinite)
  refine ⟨v, ?_, htailfinite⟩
  refine ⟨?_, hvL2D, ?_⟩
  · simpa only [v, Measure.restrict_univ] using hv.1.aemeasurable
  · exact lt_of_le_of_lt
      (fractionalEnergy_mono s v (subset_univ D) (Set.Subset.rfl)) hv.2

/-- The sum of two interaction lifts is an interaction lift. -/
def interactionLift_add {s : ℝ} {D : Set (Space d)}
    (g h : InteractionLift d s D) : InteractionLift d s D := by
  classical
  have hg : AEMeasurable (g : Space d → ℝ) (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using g.localEnergy.1
  have hh : AEMeasurable (h : Space d → ℝ) (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using h.localEnergy.1
  refine ⟨fun x => g x + h x, ?_, ?_⟩
  · refine ⟨?_, g.localEnergy.2.1.add h.localEnergy.2.1, ?_⟩
    · simpa only [Measure.restrict_univ] using hg.fun_add hh
    · apply lt_of_le_of_lt (fractionalEnergy_add_le_ae s D univ hg hh)
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top (by norm_num) g.localEnergy.2.2,
          ENNReal.mul_lt_top (by norm_num) h.localEnergy.2.2⟩
  · apply lt_of_le_of_lt (weightedTailNorm_add_le_ae s hg hh)
    exact ENNReal.add_lt_top.mpr ⟨g.tail, h.tail⟩

@[simp] theorem interactionLift_add_apply {s : ℝ} {D : Set (Space d)}
    (g h : InteractionLift d s D) (x : Space d) :
    interactionLift_add g h x = g x + h x := rfl

/-- The concrete elliptic exterior solution, with its literal defining function,
is an admissible interaction lift. Its local energy and weighted tail follow
from those of the original lift and the actual `HsZero` correction. -/
def elliptic_exterior_solution_lift {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D) :
    InteractionLift d s D :=
  interactionLift_add g
    (hsZero_interactionLift hd hs D hD.measurableSet hb
      (elliptic_exterior_correction hd hs hs1 D hD hb hK hlambda hΛ t F g))

theorem elliptic_exterior_solution_lift_toFun {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hΛ : «λ» ≤ Λ) (t : ℝ)
    (F : (HsZero d s D) →L[ℝ] ℝ) (g : InteractionLift d s D) :
    (elliptic_exterior_solution_lift hd hs hs1 D hD hb hK hlambda hΛ t F g :
      Space d → ℝ) = elliptic_exterior_solution hd hs hs1 D hD hb hK
        hlambda hΛ t F g := rfl

end MathLeanDirichletHeatKernelBounds.Internal.Variational
