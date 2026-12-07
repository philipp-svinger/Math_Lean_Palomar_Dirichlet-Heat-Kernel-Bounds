/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffInitialCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoli
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicExistence
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorTailLp

/-! Actual mixed-source solutions consuming initial and level Caccioppoli bounds. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

/-- Construct a zero-initial, zero-exterior solution for every finite strict
mixed source, derive its ordinary tail membership from its genuine continuous
trace, and apply both the full-interval zero-initial and positive-level estimates.
The two constants precede geometry/data and the level constant is uniform in κ. -/
theorem mixedSource_zeroInitial_ballCutoff_caccioppoli_solution
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Ci Cl : ℝ, 0 < Ci ∧ 0 < Cl ∧
      ∀ (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
        (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
        (_hK : IsEllipticKernel s lambda Lambda K)
        (f : SpaceTime d → ℝ),
        let t₀ : ℝ := R ^ (2 * s)
        let I : Set ℝ := Ioo 0 t₀
        let B : Set (Space d) := Metric.ball x₀ R
        let D : Set (Space d) := Ω ∩ B
        let Ih : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
        let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
        AEStronglyMeasurable f (volume.restrict (I ×ˢ D)) →
        mixedLpNorm q r I D f < ∞ →
        ∃ u : SpaceTime d → ℝ,
          IsWeakSolution s K I D u f ∧
          (∀ t x, x ∉ D → u (t, x) = 0) ∧
          HasInitialTrace D u (0 : Space d → ℝ) ∧
          MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict I) ∧
          ((mixedLpNorm ∞ 2 I Bh u) ^ 2 +
              (∫⁻ t in I, fractionalEnergy s Bh Bh
                (fun x => u (t, x))) ≤
            ENNReal.ofReal Ci *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2)) ∧
          ∀ κ : ℝ, 0 ≤ κ →
          let v : SpaceTime d → ℝ := fun z => levelPositivePart κ (u z)
          (mixedLpNorm ∞ 2 Ih Bh v) ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => v (t, x))) ≤
            ENNReal.ofReal Cl *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm v 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  have hiData := publicWeak_mixed_ballCutoff_zeroInitial_caccioppoli_sq_finiteTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let Ci : ℝ := Classical.choose hiData
  have hCi : 0 < Ci := (Classical.choose_spec hiData).1
  have hiBound := (Classical.choose_spec hiData).2
  have hlData := publicWeak_mixed_ballCutoff_positiveLevel_caccioppoli_sq_finiteTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let Cl : ℝ := Classical.choose hlData
  have hCl : 0 < Cl := (Classical.choose_spec hlData).1
  have hlBound := (Classical.choose_spec hlData).2
  have hsData := mixedSource_bounded_publicSolution_exists_interval
    ⟨hs0, hs1⟩ hds q r hq hr hgap
  have hsGeometry := (Classical.choose_spec hsData).2
  refine ⟨Ci, Cl, hCi, hCl, ?_⟩
  intro x₀ R hR Ω hΩ K hK f t₀ I B D Ih Bh hf hN
  have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos hR _
  have hD : IsOpen D := hΩ.inter Metric.isOpen_ball
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball.subset inter_subset_right
  have hgeometry := hsGeometry 0 t₀ ht₀ D hD hbD
  have hkernel := (Classical.choose_spec hgeometry).2.2.2
  have henergy := hkernel lambda Lambda K hK hlambda hLambda
  have hforcing := (Classical.choose_spec henergy).2
  have hsolution := hforcing f hf hN (0 : Space d → ℝ) MemLp.zero
  let u : SpaceTime d → ℝ := Classical.choose hsolution
  have htraceData := Classical.choose_spec hsolution
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose htraceData
  have hp := Classical.choose_spec htraceData
  have hu : IsWeakSolution s K I D u f := hp.1
  have hu0 : ∀ t x, x ∉ D → u (t, x) = 0 := hp.2.1
  have hh : ContinuousOn h (Icc 0 t₀) := hp.2.2.1
  have hsections : ∀ t ∈ Icc 0 t₀,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t := hp.2.2.2.2.1
  have hi : HasInitialTrace D u (0 : Space d → ℝ) := by
    intro E _ hED
    exact hp.2.2.2.2.2.2 E hED
  have htail : MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
      (volume.restrict I) :=
    zeroExterior_trace_tail_memLp hd hs0 D hD.measurableSet hbD u
      hu.2.2.2.1 h hh hu0 hsections x₀ (R / 2) (by positivity) 2
  have hzero : u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    filter_upwards [ae_restrict_mem (isOpen_Ioo.measurableSet.prod
      (Metric.isOpen_ball.measurableSet.diff hΩ.measurableSet))] with z hz
    apply hu0 z.1 z.2
    intro hzD
    exact hz.2.2 hzD.1
  refine ⟨u, hu, hu0, hi, htail, ?_, ?_⟩
  · have hstart : R ^ (2 * s) - R ^ (2 * s) = 0 := sub_self _
    have hb := hiBound x₀ R hR Ω hΩ K hK u f
      (by simpa only [hstart] using hu)
      (by simpa only [hstart] using hzero)
      (by simpa only [hstart] using hN)
      (by simpa only [hstart] using htail) hi
    simp only [hstart] at hb
    exact hb
  · intro κ hκ
    have hb := hlBound t₀ x₀ R hR Ω hΩ K hK u f
      (by simpa only [t₀, sub_self] using hu)
      (by simpa only [t₀, sub_self] using hzero)
      (by simpa only [t₀, sub_self] using hN)
      (by simpa only [t₀, sub_self] using htail) κ hκ
    simpa only [t₀, sub_self] using hb

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
