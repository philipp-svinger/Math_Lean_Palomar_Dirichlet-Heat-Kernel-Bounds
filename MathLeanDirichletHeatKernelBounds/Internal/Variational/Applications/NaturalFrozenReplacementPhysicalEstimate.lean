/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.NaturalFrozenReplacementEstimate
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceSectionSup

/-! Natural-data physical estimate for the correction produced by the frozen
replacement adapter. The time supremum is the literal supremum of spatial
norms of the actual correction sections. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal Interval

/-- The frozen correction satisfies a supremum-plus-energy bound, with the supremum over the
spatial sections on the open time interval. -/
theorem frozenReplacement_physical_estimate_exists_of_tail
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 ≤ alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R M : ℝ),
        t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ Metric.ball (0 : Space d) (1 / 2) →
        0 < R → R ≤ 1 / 8 → 0 ≤ M →
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
          (Ω ∩ Metric.ball x₀ (4 * R)) u f →
        u =ᵐ[volume.restrict
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ (Metric.ball x₀ (4 * R) \ Ω))] 0 →
        mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
          (Ω ∩ Metric.ball x₀ (4 * R)) f < ∞ →
        (∀ᵐ z ∂volume.restrict
          (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ Metric.ball (0 : Space d) 1), |u z| ≤ M) →
        tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1 (0 : Space d) u < ∞ →
      let a := t₀ - R ^ (2 * s)
      let I := Ioo a t₀
      let E := Ω ∩ Metric.ball x₀ R
      let K₀ := frozenKernel K t₀ x₀
      ∃ w : SpaceTime d → ℝ,
        IsWeakSolution s K₀ I E (fun z => u z - w z) 0 ∧
        (∀ t x, x ∉ E → w (t, x) = 0) ∧
        (∀ A : Set (Space d), A ⊆ E →
          Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
            (volume.restrict A)) (𝓝[>] a) (𝓝 0)) ∧
        (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
        ((⨆ t : ℝ, ⨆ (_ht : t ∈ I),
            (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (Metric.ball x₀ R))) ^ 2) +
          ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) ≤
        ENNReal.ofReal (C * (R ^ (2 * alpha) *
            (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
              (Metric.ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
          R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
            (∫ t in I, (modifiedTail s alpha (Metric.ball (0 : Space d) 1) R x₀
              (fun z => u z - (⨍ y in Metric.ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
          R ^ ((d : ℝ) + 4 * s) * (M + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1 (0 : Space
            d) u).toReal) ^ 2 +
          R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q) * (mixedLpNorm q r I E f).toReal ^ 2)) := by
  have hbase := frozenReplacement_estimate_exists_of_tail
    hd hs0 hs1 hds halpha halpha2s hlambda hLambda q r hq hr hgap
  let C : ℝ := Classical.choose hbase
  have hC : 0 < C := (Classical.choose_spec hbase).1
  have hbaseData := (Classical.choose_spec hbase).2
  refine ⟨C, hC, ?_⟩
  intro K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM Ω hΩ u f hu hzero hsourceN huBound huTail
    a I E K₀
  have hIend : a < t₀ := sub_lt_self _ (Real.rpow_pos_of_pos hR _)
  obtain ⟨w, _vGood, _uGood, h, hEquation, _hGoodV, _hGoodU, _hvAE, _huAE,
      hwzero, _huAdd, hcont, _hInitial, hsections, hzeroTrace, hfullEnergy,
      hrealEstimate⟩ :=
    hbaseData K hK hHolder t₀ x₀ R M ht₀ hx₀ hR hRsmall hM Ω hΩ u f hu hzero
      hsourceN huBound huTail
  have hEmeas : MeasurableSet E := (hΩ.inter Metric.isOpen_ball).measurableSet
  have htrace := traceSectionSup_localZero_spatial_eLpNorm_sq_bound
    (le_of_lt hIend) E (Metric.ball x₀ R) hEmeas w h hcont hsections hwzero
  have hspec := traceWeightedSup_spec (le_of_lt hIend)
    (fun _ : ℝ => (1 : ℝ)) continuous_const h hcont
  let X : ℝ := traceWeightedSup a t₀ (fun _ => (1 : ℝ)) h
  have hX : 0 ≤ X := by
    simpa only [X] using hspec.1
  let Y : ℝ≥0∞ := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
  have hYfinite : Y < ∞ := by
    simpa only [Y] using hfullEnergy
  have hYofReal : ENNReal.ofReal Y.toReal = Y :=
    ENNReal.ofReal_toReal hYfinite.ne
  have hsupI :
      (⨆ t : ℝ, ⨆ (_ht : t ∈ I),
        (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (Metric.ball x₀ R))) ^ 2) ≤
      ENNReal.ofReal (2 * X) := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    exact htrace.1 t (Ioo_subset_Icc_self ht)
  have hrealEstimate' : 2 * X + Y.toReal ≤
      C * (R ^ (2 * alpha) *
          (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
            (Metric.ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
        R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
          (∫ t in I, (modifiedTail s alpha (Metric.ball (0 : Space d) 1) R x₀
            (fun z => u z - (⨍ y in Metric.ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
        R ^ ((d : ℝ) + 4 * s) * (M + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1 (0 : Space d)
          u).toReal) ^ 2 +
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I E f).toReal ^ 2) := by
    exact hrealEstimate
  have hphysical :
      (⨆ t : ℝ, ⨆ (_ht : t ∈ I),
        (eLpNorm (fun x => w (t, x)) 2 (volume.restrict (Metric.ball x₀ R))) ^ 2) + Y ≤
      ENNReal.ofReal (C * (R ^ (2 * alpha) *
          (∫⁻ t in I, fractionalEnergy s (Metric.ball x₀ (2 * R))
            (Metric.ball x₀ (2 * R)) (fun x => u (t, x))).toReal +
        R ^ ((d : ℝ) - 2 * s + 2 * alpha) *
          (∫ t in I, (modifiedTail s alpha (Metric.ball (0 : Space d) 1) R x₀
            (fun z => u z - (⨍ y in Metric.ball x₀ R, u (t, y) ∂volume)) t).toReal ^ 2) +
        R ^ ((d : ℝ) + 4 * s) * (M + (tailTimeNorm ∞ (Ioo (t₀ - R ^ (2 * s)) t₀) s 1 (0 : Space d)
          u).toReal) ^ 2 +
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * (mixedLpNorm q r I E f).toReal ^ 2)) := by
    calc
      _ ≤ ENNReal.ofReal (2 * X) + Y := add_le_add hsupI le_rfl
      _ = ENNReal.ofReal (2 * X) + ENNReal.ofReal Y.toReal :=
        congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (2 * X) + z) hYofReal.symm
      _ = ENNReal.ofReal (2 * X + Y.toReal) :=
        (ENNReal.ofReal_add (mul_nonneg (by norm_num) hX) ENNReal.toReal_nonneg).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hrealEstimate'
  exact ⟨w, hEquation, hwzero, hzeroTrace, hfullEnergy, hphysical⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
