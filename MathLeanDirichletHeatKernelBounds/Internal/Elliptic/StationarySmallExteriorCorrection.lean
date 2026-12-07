/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedEllipticBounds
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Exterior
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Removing small exterior data using an actual same-kernel stationary correction. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- Clipping and localizing the original profile yields a bounded
global-energy exterior lift that agrees with the small data on the cap. -/
theorem exists_clipped_stationary_exterior_lift
    {d : ℕ} (hd : 0 < d) {s R m : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hR : 0 < R) (hm : 0 ≤ m) (Ω : Set (Space d)) (v : Space d → ℝ)
    (hLocal : MemLocalEnergy s (ball (0 : Space d) (2 * (2 * R))) (ball 0 (2 * (2 * R))) v)
    (hSmall : ∀ x ∈ ball (0 : Space d) R \ Ω, |v x| ≤ m) :
    ∃ g : InteractionLift d s (Ω ∩ ball 0 R),
      (∀ x, |g x| ≤ m) ∧ ∀ x ∈ ball (0 : Space d) R \ Ω, g x = v x := by
  have hR₂ : 0 < 2 * R := mul_pos (by norm_num) hR
  let g₀ : Space d → ℝ := fun x => ballCutoff 0 (2 * R) hR₂ x * v x
  let g : Space d → ℝ := clip (-m) m ∘ g₀
  have hG₀ : MemHs s g₀ := hLocal.mul_cutoff_memHs hd hs hs₁ 0 (2 * R) hR₂
  have hG : MemHs s g := hG₀.clip s (neg_nonpos.mpr hm) hm
  obtain ⟨C, _, hTail⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hGT := (hTail g hG.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hG.1.eLpNorm_lt_top)
  have hGE : MemLocalEnergy s (Ω ∩ ball 0 R) univ g :=
    ⟨by simpa only [Measure.restrict_univ] using hG.1.aemeasurable,
      hG.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s g (subset_univ _) subset_rfl).trans_lt hG.2⟩
  refine ⟨⟨g, hGE, hGT⟩, ?_, ?_⟩
  · intro x
    change |max (min (g₀ x) m) (-m)| ≤ m
    exact abs_le.mpr ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith only [hm])⟩
  · intro x hx
    have hx' : x ∈ closedBall (0 : Space d) (2 * R / 2) := by
      rw [mul_div_cancel_left₀ R (by norm_num : (2 : ℝ) ≠ 0)]
      exact ball_subset_closedBall hx.1
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hSmall x hx)
    change max (min (ballCutoff 0 (2 * R) hR₂ x * v x) m) (-m) = v x
    rw [ballCutoff_one _ _ _ hx', one_mul, min_eq_left hhi, max_eq_left hlo]

/-- A stationary residual with small exterior values can be made exactly
zero outside the domain on the comparison ball. The bounded same-kernel
harmonic correction preserves the original source and changes the profile
by at most the exterior amplitude almost everywhere globally. -/
theorem exists_stationary_weak_small_exterior_correction
    {d : ℕ} (hd : 0 < d) {s lower upper R m : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hR : 0 < R) (hm : 0 ≤ m) (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (v f : Space d → ℝ)
    (hLocal : MemLocalEnergy s (ball (0 : Space d) (2 * (2 * R))) (ball 0 (2 * (2 * R))) v)
    (hSmall : ∀ x ∈ ball (0 : Space d) R \ Ω, |v x| ≤ m)
    (hWeak : ∀ a b : ℝ, a < b →
      IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) (Ω ∩ ball 0 R)
        (fun z => v z.2) (fun z => f z.2)) :
    ∃ u : Space d → ℝ, (∀ᵐ x ∂volume, |v x - u x| ≤ m) ∧
      u =ᵐ[volume.restrict (ball 0 R \ Ω)] 0 ∧
      ∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b) (Ω ∩ ball 0 R)
        (fun z => u z.2) (fun z => f z.2) := by
  let D := Ω ∩ ball (0 : Space d) R
  have hD : IsOpen D := hΩ.inter isOpen_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  obtain ⟨g, hG, hExact⟩ :=
    exists_clipped_stationary_exterior_lift hd hs hs₁ hR hm Ω v hLocal hSmall
  let K : Kernel d := fun _ => K₀
  let w := elliptic_exterior_solution_lift hd hs hs₁ D hD hDb hK hlower hupper 0
    (0 : HsZero d s D →L[ℝ] ℝ) g
  have hWFun : (w : Space d → ℝ) =
      elliptic_exterior_solution hd hs hs₁ D hD hDb hK hlower hupper 0 0 g :=
    elliptic_exterior_solution_lift_toFun hd hs hs₁ D hD hDb hK hlower hupper 0 0 g
  have hWEq : (w : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] g := by
    rw [hWFun]
    exact elliptic_exterior_solution_exterior_ae hd hs hs₁ D hD hDb hK hlower hupper 0 0 g
  have hForm (p : HsZero d s D) :
      energyForm K 0 w (Hs.toL2 s (p : Hs d s)) = 0 := by
    rw [hWFun]
    exact elliptic_exterior_solution_equation hd hs hs₁ D hD hDb hK hlower hupper 0 0 g p
  have hTest (p : HsZero d s D) : energyForm K 0 w (energyTestRep p) = 0 :=
    (energyForm_congr_ae K 0 Filter.EventuallyEq.rfl
      (energyTestRep_spec hD.measurableSet p).1).trans (hForm p)
  have hExtRange : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, -m ≤ w x ∧ w x ≤ m := by
    filter_upwards [hWEq] with x hx
    rw [hx]
    exact abs_le.mp (hG x)
  have hLo := orderedElliptic_const_le hd hs D hD hDb hK hlower hupper 0 (-m)
    w w.localEnergy (hExtRange.mono fun _ hx => hx.1) 0
    (fun _ _ => le_rfl) (fun p _ => (hTest p).symm.le)
  have hHi := orderedElliptic_le_const hd hs D hD hDb hK hlower hupper 0 m
    w w.localEnergy (hExtRange.mono fun _ hx => hx.2) 0
    (fun _ _ => le_rfl) (fun p _ => (hTest p).le)
  let u (x : Space d) := v x - w x
  refine ⟨u, ?_, ?_, ?_⟩
  · filter_upwards [hLo, hHi] with x hxL hxH
    change |v x - (v x - w x)| ≤ m
    rw [sub_sub_cancel]
    exact abs_le.mpr ⟨hxL, hxH⟩
  · have hSub : ball (0 : Space d) R \ Ω ⊆ Dᶜ := fun x hx hd => hx.2 hd.1
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff hΩ.measurableSet),
      ae_restrict_of_ae_restrict_of_subset hSub hWEq] with x hx hz
    change v x - w x = 0
    rw [hz, hExact x hx, sub_self]
  · intro a b hab
    have hSource : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
    have hEq (p : HsZero d s D) :
        energyForm K 0 w (Hs.toL2 s (p : Hs d s)) =
          (energyTriple hd s hs hs₁ D hD).pivot (hSource.toLp 0) p := by
      rw [hSource.toLp_zero, HilbertTriple.pivot_apply, inner_zero_left]
      exact hForm p
    have hW := stationary_isWeakSolution_of_energyForm_eq hd hs hs₁ hab D hD hDb
      K₀ hK hlower hupper 0 hSource w hEq
    simpa only [u, Pi.zero_apply, sub_zero] using publicWeakSolution_sub_sources (hWeak a b hab) hW

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
