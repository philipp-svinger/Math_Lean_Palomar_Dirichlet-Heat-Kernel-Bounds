/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedPublicTestingFinite

/-! One finite-tensor approximation sequence retaining the actual public
test derivative, uniform trace convergence, and both mixed-source test norms. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology ENNReal

/-- A single sequence of finite tensor tests approximates each weak test in integrated energy,
time derivative, and the uniform-in-time L² norm. -/
theorem publicTest_finiteTensor_full_approximation
    {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) {φ φt : SpaceTime d → ℝ}
    (hφ : IsWeakTestFunction s (Ioo a b) D φ φt) :
    letI : NormedAddCommGroup (HsZero d s D) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s D) := inferInstance
    ∃ (v : ℝ → HsZero d s D)
      (h : ℝ → Lp ℝ 2 (volume.restrict D))
      (k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)))
      (N : ℕ → ℕ) (w : (n : ℕ) → Fin (N n) → HsZero d s D)
      (η : (n : ℕ) → Fin (N n) → ℝ → ℝ),
      MemLp v 2 (volume.restrict (Ioo a b)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (Hs.toL2 s (v t : Hs d s) : Space d → ℝ) =ᵐ[volume]
          (fun x => φ (t, x))) ∧
      ContinuousOn h (Icc a b) ∧ h a = 0 ∧ h b = 0 ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => φ (t, x))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ((k : ℝ → Lp ℝ 2 (volume.restrict D)) t : Space d → ℝ)
          =ᵐ[volume.restrict D] (fun x => φt (t, x))) ∧
      (∀ n i, ContDiff ℝ (↑(⊤ : ℕ∞)) (η n i) ∧ HasCompactSupport (η n i) ∧
        tsupport (η n i) ⊆ Ioo a b) ∧
      (∀ n, IsWeakTestFunction s (Ioo a b) D
        (fun z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2)
        (fun z => ∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2)) ∧
      (∀ n, IsWeakTestFunction s (Ioo a b) D
        (fun z => (∑ i, η n i z.1 * energyTestRep (w n i) z.2) - φ z)
        (fun z => (∑ i, deriv (η n i) z.1 * energyTestRep (w n i) z.2) - φt z)) ∧
      (∀ n, MemLp (fun t => ∑ i, η n i t • w n i) 2 volume) ∧
      (∀ n, MemLp (fun t => HsZero.toL2Domain s D
        (∑ i, deriv (η n i) t • w n i)) 2 volume) ∧
      Tendsto (fun n => ∫ t, ‖(∑ i, η n i t • w n i) -
        (Ioo a b).indicator v t‖ ^ 2) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (fun n => ∫ t, ‖HsZero.toL2Domain s D
        (∑ i, deriv (η n i) t • w n i) -
          (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2)
        atTop (𝓝 (0 : ℝ)) ∧
      (∀ n, (∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x))) < ⊤) ∧
      Tendsto (fun n => ∫⁻ t in Ioo a b, fractionalEnergy s univ univ
        (fun x => (∑ i, η n i t * energyTestRep (w n i) x) - φ (t, x)))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      Tendsto (fun n => mixedLpNorm ⊤ 2 (Ioo a b) univ
        (fun z => (∑ i, η n i z.1 * energyTestRep (w n i) z.2) - φ z))
        atTop (𝓝 (0 : ℝ≥0∞)) ∧
      TendstoUniformlyOn
        (fun n t => HsZero.toL2Domain s D (∑ i, η n i t • w n i))
        h atTop (Icc a b) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hex := publicTest_finiteTensor_uniform_approximation hd hs0 hs1 hab hD hφ
  let v : ℝ → HsZero d s D := Classical.choose hex
  have hexv := Classical.choose_spec hex
  let h : ℝ → Lp ℝ 2 (volume.restrict D) := Classical.choose hexv
  have hexh := Classical.choose_spec hexv
  let k : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)) :=
    Classical.choose hexh
  have hexk := Classical.choose_spec hexh
  let N : ℕ → ℕ := Classical.choose hexk
  have hexN := Classical.choose_spec hexk
  let w : (n : ℕ) → Fin (N n) → HsZero d s D := Classical.choose hexN
  have hexw := Classical.choose_spec hexN
  let η : (n : ℕ) → Fin (N n) → ℝ → ℝ := Classical.choose hexw
  have hp := Classical.choose_spec hexw
  have hvL := hp.1
  have hv := hp.2.1
  have hc := hp.2.2.1
  have ha := hp.2.2.2.1
  have hb := hp.2.2.2.2.1
  have hrep := hp.2.2.2.2.2.1
  have hkrep := hp.2.2.2.2.2.2.1
  have hη := hp.2.2.2.2.2.2.2.1
  have hlim := hp.2.2.2.2.2.2.2.2.1
  have hu := hp.2.2.2.2.2.2.2.2.2
  have ht n := energyFiniteTensor_isWeakTestFunction hD.measurableSet hbD
    (Ioo a b) (w n) (η n) (hη n)
  have he n := publicTest_sub (ht n) hφ
  have hU (n) : MemLp (fun t => ∑ i, η n i t • w n i) 2 volume := by
    apply memLp_finsetSum
    intro i _
    exact ((hη n i).1.continuous.smul continuous_const).memLp_of_hasCompactSupport
      ((hη n i).2.1.comp_left (g := fun r : ℝ => r • w n i) (zero_smul ℝ _))
  have hDU (n) : MemLp (fun t => ∑ i, deriv (η n i) t • w n i) 2 volume := by
    apply memLp_finsetSum
    intro i _
    have hder : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv (η n i)) :=
      (contDiff_infty_iff_deriv.mp (hη n i).1).2
    exact (hder.continuous.smul continuous_const).memLp_of_hasCompactSupport
      ((hη n i).2.1.deriv.comp_left (g := fun r : ℝ => r • w n i) (zero_smul ℝ _))
  have hDUH (n) : MemLp (fun t => HsZero.toL2Domain s D
      (∑ i, deriv (η n i) t • w n i)) 2 volume := by
    simpa only [Function.comp_def, HsZero.toL2DomainCLM_apply] using
      (HsZero.toL2DomainCLM s D).comp_memLp' (hDU n)
  have hlimV : Tendsto (fun n => ∫ t, ‖(∑ i, η n i t • w n i) -
      (Ioo a b).indicator v t‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
    intro n
    exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))
  have hlimD : Tendsto (fun n => ∫ t, ‖HsZero.toL2Domain s D
      (∑ i, deriv (η n i) t • w n i) -
        (Ioo a b).indicator (k : ℝ → Lp ℝ 2 (volume.restrict D)) t‖ ^ 2)
      atTop (𝓝 (0 : ℝ)) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ hlim
    intro n
    exact le_add_of_nonneg_left (integral_nonneg (fun _ => sq_nonneg _))
  have henergy := energyPath_L2_energy_convergence measurableSet_Ioo v hvL
    (fun n t => ∑ i, η n i t • w n i) hU φ
    (fun n z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2) hv
    (fun n => Eventually.of_forall fun t =>
      energyFiniteTensor_rep hD.measurableSet (w n) (fun i => η n i t)) hlimV
  have hm : AEStronglyMeasurable h (volume.restrict (Ioo a b)) :=
    hc.aestronglyMeasurable_of_subset_isCompact isCompact_Icc
      measurableSet_Ioo Ioo_subset_Icc_self
  have hUm (n) : AEStronglyMeasurable
      (fun t => HsZero.toL2Domain s D (∑ i, η n i t • w n i))
      (volume.restrict (Ioo a b)) := by
    apply Continuous.aestronglyMeasurable
    apply (HsZero.toL2DomainCLM s D).continuous.comp
    exact continuous_finsetSum _ (fun i _ => (hη n i).1.continuous.smul continuous_const)
  have hUr (n) : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (HsZero.toL2Domain s D (∑ i, η n i t • w n i) : Space d → ℝ)
        =ᵐ[volume.restrict D] (fun x => ∑ i, η n i t * energyTestRep (w n i) x) := by
    apply Eventually.of_forall
    intro t
    exact (LpToLpRestrictCLM_coeFn ℝ D
      (Hs.toL2 s ((∑ i, η n i t • w n i : HsZero d s D) : Hs d s))).trans
        ((energyFiniteTensor_rep hD.measurableSet (w n) (fun i => η n i t)).filter_mono
          (ae_mono Measure.restrict_le_self))
  have hconv := uniform_L2_sections_mixedNorm_convergence h _ hm hUm φ
    (fun n z => ∑ i, η n i z.1 * energyTestRep (w n i) z.2) hrep hUr hu
  have heq (n) := mixedLpNorm_univ_eq_of_zero_exterior ⊤ 2 (Ioo a b) D
    hD.measurableSet _ (he n).2.1
  have hmix : Tendsto (fun n => mixedLpNorm ⊤ 2 (Ioo a b) univ
      (fun z => (∑ i, η n i z.1 * energyTestRep (w n i) z.2) - φ z))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [heq] using hconv
  exact ⟨v, h, k, N, w, η, hvL, hv, hc, ha, hb, hrep, hkrep, hη, ht, he,
    hU, hDUH, hlimV, hlimD, henergy.1, henergy.2, hmix, hu⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
