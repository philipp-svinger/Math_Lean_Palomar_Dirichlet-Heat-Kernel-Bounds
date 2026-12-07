/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ExteriorCutoffData
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LpZeroDataSourceBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UniformL2SourceEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSourceSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.DimensionSafeLpSource
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual smooth-cutoff decomposition for a finite temporal ordinary tail.

The original forcing remains unchanged after subtraction. Only the constructed
zero-data solution has a continuous initial trace in this statement.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.WeakExteriorCutoff
open scoped ENNReal

/-- Subtract a zero-data solution for the exterior cutoff error. The residual keeps the original
source and local exterior values, and the finite tail controls the auxiliary solution. -/
theorem publicWeak_finiteLp_boundaryPatch_cutoff_decomposition_exists
    {d : ℕ} (hd : 0 < d) {s R lower : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (_hds : 2 * s < (d : ℝ))
    (hR : 0 < R) (hlower : 0 < lower) :
    ∃ Cenergy : ℝ, 0 < Cenergy ∧
      ∀ (x₀ : Space d) (D₀ : Set (Space d)) (upper : ℝ) (K : Kernel d),
        lower ≤ upper → IsEllipticKernel s lower upper K →
        ∀ (a b : ℝ), a < b →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo a b) D₀ u f →
          u =ᵐ[volume.restrict
            (Ioo a b ×ˢ (Metric.ball x₀ (R / 4) \ D₀))] 0 →
          ∀ (p : ℝ≥0∞), 2 ≤ p →
            eLpNorm (tail s (R / 2) x₀ u) p (volume.restrict (Ioo a b)) < ∞ →
            let D : Set (Space d) := D₀ ∩ Metric.ball x₀ (R / 4)
            let F : SpaceTime d → ℝ := fun z =>
              exteriorCutoffSource K (Metric.ball x₀ (R / 2))
                (ballCutoff x₀ R hR) u z.1 z.2
            let M : ℝ := (upper * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
              (2 : ℝ) ^ (2 * s)) * R ^ (-(2 * s))
            ∃ (w : SpaceTime d → ℝ) (H : ℝ → Lp ℝ 2 (volume.restrict D)),
              IsWeakSolution s K (Ioo a b) D w F ∧
              (∀ t x, x ∉ D → w (t, x) = 0) ∧
              ContinuousOn H (Icc a b) ∧ H a = 0 ∧
              (∀ t ∈ Icc a b,
                ∃ hm : MemLp (fun x => w (t, x)) 2 (volume.restrict D),
                  hm.toLp (fun x => w (t, x)) = H t) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                (H t : Space d → ℝ) =ᵐ[volume.restrict D]
                  (fun x => w (t, x))) ∧
              (∫⁻ t in Ioo a b,
                fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
              (∀ t ∈ Icc a b,
                ‖H t‖ ^ 2 +
                  (∫⁻ τ in Ioo a b,
                    fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤
                  Cenergy * (eLpNorm F 2
                    (volume.restrict (Ioo a b ×ˢ D))).toReal ^ 2) ∧
              AEStronglyMeasurable F (volume.restrict (Ioo a b ×ˢ D)) ∧
              mixedLpNorm p ∞ (Ioo a b) D F < ∞ ∧
              mixedLpNorm p ∞ (Ioo a b) D F ≤
                ENNReal.ofReal M *
                  eLpNorm (tail s (R / 2) x₀ u) p (volume.restrict (Ioo a b)) ∧
              eLpNorm w ∞
                (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) ≤
                ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * M *
                  (eLpNorm (tail s (R / 2) x₀ u) p
                    (volume.restrict (Ioo a b))).toReal) ∧
              IsWeakSolution s K (Ioo a b) D
                (fun z => ballCutoff x₀ R hR z.2 * u z - w z) f ∧
              (fun z => ballCutoff x₀ R hR z.2 * u z - w z)
                =ᵐ[volume.restrict
                  (Ioo a b ×ˢ (Metric.ball x₀ (R / 4) \ D₀))] 0 := by
  obtain ⟨Cenergy, hCenergy, hsolve⟩ :=
    uniform_l2_source_weak_solution_energy_bound hd hs hs1 hR hlower
  refine ⟨Cenergy, hCenergy, ?_⟩
  intro x₀ D₀ upper K hupper hK a b hab u f hsol hboundary p hp htail
  let D : Set (Space d) := D₀ ∩ Metric.ball x₀ (R / 4)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (Metric.ball x₀ (R / 2))
      (ballCutoff x₀ R hR) u z.1 z.2
  let M : ℝ := (upper * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
    (2 : ℝ) ^ (2 * s)) * R ^ (-(2 * s))
  have hDopen : IsOpen D := hsol.2.1.inter Metric.isOpen_ball
  have hDquarter : D ⊆ Metric.ball x₀ (R / 4) := inter_subset_right
  have hDB : D ⊆ Metric.ball x₀ R :=
    hDquarter.trans (Metric.ball_subset_ball (by linarith only [hR]))
  have hDbounded : Bornology.IsBounded D := Metric.isBounded_ball.subset hDB
  have hη : ∀ y ∈ Metric.ball x₀ (R / 2), ballCutoff x₀ R hR y = 1 := by
    intro y hy
    exact ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hy)
  have hformula := exteriorCutoffSource_eq_integral K (Metric.ball x₀ (R / 2))
    (ballCutoff x₀ R hR) hη u
  have hcut := boundary_patch_exterior_equation_and_data hd hs hK hlower hupper
    p hp (Ioo a b) measure_Ioo_lt_top D₀ u f hsol x₀ R hR htail
  have hcutWeak : IsWeakSolution s K (Ioo a b) D
      (fun z => ballCutoff x₀ R hR z.2 * u z) (fun z => f z + F z) := by
    simpa only [D, F, hformula] using hcut.1
  have hcutBallBound : mixedLpNorm p ∞ (Ioo a b) (Metric.ball x₀ (R / 4)) F ≤
      ENNReal.ofReal M *
        eLpNorm (tail s (R / 2) x₀ u) p (volume.restrict (Ioo a b)) := by
    simpa only [F, M, hformula] using hcut.2
  -- Recover measurability on D from the actual cutoff source f + F and f.
  have hfD : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)) :=
    hsol.2.2.2.2.1.mono_measure
      (Measure.restrict_mono (Set.prod_mono Subset.rfl inter_subset_left) le_rfl)
  have hFmeas : AEStronglyMeasurable F (volume.restrict (Ioo a b ×ˢ D)) := by
    have hdiff : AEStronglyMeasurable (fun z => (f z + F z) - f z)
        (volume.restrict (Ioo a b ×ˢ D)) := hcutWeak.2.2.2.2.1.sub hfD
    simpa only [add_sub_cancel_left] using hdiff
  -- Restrict the norm using an a.e. measurable temporal slice norm. No
  -- globally measurable representative of the actual source is assumed.
  have hsliceMeas : AEStronglyMeasurable
      (fun t => eLpNorm (fun x => F (t, x)) ∞ (volume.restrict D))
      (volume.restrict (Ioo a b)) := by
    have hm := measurable_spatial_eLpNorm ∞ D (hFmeas.mk F) hFmeas.measurable_mk
    apply hm.aestronglyMeasurable.congr
    filter_upwards [ae_slices_of_ae_spacetime_restrict hFmeas.ae_eq_mk] with t ht
    exact (eLpNorm_congr_ae (p := ∞) ht).symm
  have hrestrict : mixedLpNorm p ∞ (Ioo a b) D F ≤
      mixedLpNorm p ∞ (Ioo a b) (Metric.ball x₀ (R / 4)) F := by
    unfold mixedLpNorm
    apply eLpNorm_mono_eNorm hsliceMeas
    intro t
    simpa only [eNorm_eq_self] using
      mixedLpNorm_spatial_slice_mono ∞ hDquarter F t
  have hsourceBound : mixedLpNorm p ∞ (Ioo a b) D F ≤
      ENNReal.ofReal M *
        eLpNorm (tail s (R / 2) x₀ u) p (volume.restrict (Ioo a b)) :=
    hrestrict.trans hcutBallBound
  have hbudgetFinite : ENNReal.ofReal M *
      eLpNorm (tail s (R / 2) x₀ u) p (volume.restrict (Ioo a b)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  have hsourceFinite : mixedLpNorm p ∞ (Ioo a b) D F < ∞ :=
    hsourceBound.trans_lt hbudgetFinite
  have hsourceL2 : MemLp F 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    Applications.finiteLpTimeSup_memLp_two p hp (Ioo a b) measure_Ioo_lt_top
      D hDbounded.measure_lt_top F hFmeas hsourceFinite
  obtain ⟨w, H, hw, hwzero, hcont, hinitial, hsections, henergy, henergyBound⟩ :=
    hsolve x₀ D hDopen hDB upper K hupper hK a b hab F hsourceL2
  have hzero : w =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hDopen.measurableSet.compl)]
      with z hz
    exact hwzero z.1 z.2 hz.2
  have htrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => w (t, x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Applications.domainL2Sections_eq_ae w H hsections t ⟨ht.1.le, ht.2.le⟩
  have hwSup := publicWeak_zeroData_mixedLp_source_bound hd hs hs1 hab
    D hDopen hDbounded lower upper hlower hupper K hK w F hw hzero
    H hcont htrace hinitial p hp hsourceFinite
  have hupperNonneg : 0 ≤ upper := hlower.le.trans hupper
  have hM : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hsourceReal : (mixedLpNorm p ∞ (Ioo a b) D F).toReal ≤
      M * (eLpNorm (tail s (R / 2) x₀ u) p
        (volume.restrict (Ioo a b))).toReal := by
    have h := ENNReal.toReal_mono hbudgetFinite.ne hsourceBound
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using h
  have htime : 0 ≤ (b - a) ^ (1 - invExponent p) :=
    Real.rpow_nonneg (sub_nonneg.mpr hab.le) _
  have hwTailBound : eLpNorm w ∞
      (volume.restrict (Ioo a b ×ˢ (univ : Set (Space d)))) ≤
      ENNReal.ofReal ((b - a) ^ (1 - invExponent p) * M *
        (eLpNorm (tail s (R / 2) x₀ u) p
          (volume.restrict (Ioo a b))).toReal) := by
    refine hwSup.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      (b - a) ^ (1 - invExponent p) *
          (mixedLpNorm p ∞ (Ioo a b) D F).toReal ≤
          (b - a) ^ (1 - invExponent p) *
            (M * (eLpNorm (tail s (R / 2) x₀ u) p
              (volume.restrict (Ioo a b))).toReal) :=
        mul_le_mul_of_nonneg_left hsourceReal htime
      _ = _ := (mul_assoc _ _ _).symm
  have hv : IsWeakSolution s K (Ioo a b) D
      (fun z => ballCutoff x₀ R hR z.2 * u z - w z) f := by
    simpa only [add_sub_cancel_right] using
      publicWeakSolution_sub_sources hcutWeak hw
  have hvzero : (fun z => ballCutoff x₀ R hR z.2 * u z - w z)
      =ᵐ[volume.restrict
        (Ioo a b ×ˢ (Metric.ball x₀ (R / 4) \ D₀))] 0 := by
    have hmem : ∀ᵐ z ∂volume.restrict
        (Ioo a b ×ˢ (Metric.ball x₀ (R / 4) \ D₀)),
        z ∈ Ioo a b ×ˢ (Metric.ball x₀ (R / 4) \ D₀) :=
      ae_restrict_mem (measurableSet_Ioo.prod
        (Metric.isOpen_ball.measurableSet.diff hsol.2.1.measurableSet))
    filter_upwards [hboundary, hmem] with z hz hzm
    have hzD : z.2 ∉ D := fun hx => hzm.2.2 hx.1
    change ballCutoff x₀ R hR z.2 * u z - w z = 0
    simp only [hz, hwzero z.1 z.2 hzD, Pi.zero_apply, mul_zero, sub_self]
  exact ⟨w, H, hw, hwzero, hcont, hinitial, hsections, htrace, henergy,
    henergyBound, hFmeas, hsourceFinite, hsourceBound, hwTailBound, hv, hvzero⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
