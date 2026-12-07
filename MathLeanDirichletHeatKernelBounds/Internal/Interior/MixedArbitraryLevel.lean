/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedGlobalCoercivity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.Ring

/-! Spatial mixed global coercivity at arbitrary real levels.
A literal constant shift reduces the result to the established zero-level
case. The output tail is the ordinary tail of that same shifted function;
it is derived finite from the original weighted tail. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal

/-- The full global cutoff energy and exact regional mixed-sign mass are
controlled by the original global form at every real level. Both shifted
tails and every global pairing class are derived from the original regional
data. The far error deliberately retains the shifted ordinary tail.
This spatial statement has no restriction `2*s < d` and no time-PDE claim. -/
theorem givenCutoff_arbitraryLevel_global_mixed_coercivity
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (Cchi : ℝ) (hCchi : 0 ≤ Cchi)
    (x0 : Space d) (R rho sigma : ℝ)
    (hR : 0 < R) (hRrho : R / 2 ≤ rho)
    (hrhosigma : rho < sigma) (hSigmaR : sigma ≤ R)
    (eta : Space d → ℝ)
    (heta : ContDiff ℝ (↑(⊤ : ℕ∞)) eta)
    (hrange : ∀ x, eta x ∈ Icc (0 : ℝ) 1)
    (hone : ∀ x ∈ Metric.closedBall x0 rho, eta x = 1)
    (houter : tsupport eta ⊆ Metric.ball x0 ((rho + sigma) / 2))
    (hlip : LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta)
    {lambda Lambda : ℝ} {K : Kernel d}
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (hK : IsEllipticKernel s lambda Lambda K)
    (t : ℝ) (u : SpaceTime d → ℝ) (k : ℝ)
    (hu : MemLocalEnergy s (Metric.ball x0 sigma) (Metric.ball x0 sigma)
      (fun x => u (t, x)))
    (hext : AEMeasurable (fun y : Space d => u (t, y))
      (volume.restrict (Metric.ball x0 sigma)ᶜ))
    (hweighted : weightedTailNorm s (fun y : Space d => u (t, y)) < ∞) :
    let Cnear : ℝ := (Cchi ^ 2 + 1) *
      ((d : ℝ) * (volume : Measure (Space d)).real
        (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
    weightedTailNorm s (fun x => u (t, x) - k) < ∞ ∧
    tail s (R / 2) x0 (fun z => u z - k) t < ∞ ∧
    MemHs s (fun x => eta x * levelPositivePart k (u (t, x))) ∧
    MemHs s (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) ∧
    fractionalEnergy s Set.univ Set.univ
      (fun x => eta x * levelPositivePart k (u (t, x))) < ∞ ∧
    Integrable (energyIntegrand K t (fun x => u (t, x))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
    Integrable (energyIntegrand K t (fun x => levelPositivePart k (u (t, x)))
      (fun x => eta x ^ 2 * levelPositivePart k (u (t, x)))) volume ∧
    Integrable (energyIntegrand K t (fun x => eta x * levelPositivePart k (u (t, x)))
      (fun x => eta x * levelPositivePart k (u (t, x)))) volume ∧
    (lambda / 2) * (fractionalEnergy s Set.univ Set.univ
        (fun x => eta x * levelPositivePart k (u (t, x)))).toReal +
      (lambda / (2 * rho) ^ ((d : ℝ) + 2 * s)) *
        (∫ x in Metric.ball x0 rho, levelPositivePart k (u (t, x))) *
        (∫ y in Metric.ball x0 rho, negativePart (u (t, y) - k)) ≤
      energyForm K t (fun x => u (t, x))
        (fun x => eta x ^ 2 * levelPositivePart k (u (t, x))) +
      Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
        (∫ x in Metric.ball x0 sigma, (levelPositivePart k (u (t, x))) ^ 2) +
      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
        (∫ x in Metric.ball x0 sigma, |levelPositivePart k (u (t, x))|) *
        ((R / 2) ^ (-2 * s) * (tail s (R / 2) x0 (fun z => u z - k) t).toReal) := by
  intro Cnear
  let B := Metric.ball x0 sigma
  let v : SpaceTime d → ℝ := fun z => u z - k
  let P : Space d → ℝ := fun x => levelPositivePart k (u (t, x))
  let w : Space d → ℝ := fun x => eta x * P x
  let g : Space d → ℝ := fun x => eta x ^ 2 * P x
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hshiftMeas : AEMeasurable (fun x => v (t, x)) (volume.restrict B) :=
    hu.1.sub aemeasurable_const
  have hshiftLp : MemLp (fun x => v (t, x)) 2 (volume.restrict B) :=
    hu.2.1.sub (memLp_const k)
  have hshiftEnergy : fractionalEnergy s B B (fun x => v (t, x)) < ∞ := by
    change fractionalEnergy s B B (fun x => u (t, x) - k) < ∞
    rw [fractionalEnergy_sub_const_eq s k B B (fun x => u (t, x))]
    exact hu.2.2
  have hshiftLocal : MemLocalEnergy s B B (fun x => v (t, x)) :=
    ⟨hshiftMeas, hshiftLp, hshiftEnergy⟩
  have hshiftExt : AEMeasurable (fun x => v (t, x)) (volume.restrict Bᶜ) :=
    hext.sub aemeasurable_const
  have huGlobal : AEMeasurable (fun x => u (t, x)) volume :=
    localEnergy_aemeasurable_global s B B (fun x => u (t, x)) hu hext
  have hconstantTail : weightedTailNorm s (fun _ : Space d => -k) < ∞ := by
    calc
      weightedTailNorm s (fun _ : Space d => -k) =
          ENNReal.ofReal |-k| * weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
        simpa only [mul_one] using
          weightedTailNorm_smul s (-k) (fun _ : Space d => (1 : ℝ))
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (weightedTailNorm_one_lt_top hd hs0)
  have hshiftWeightedLe : weightedTailNorm s (fun x => v (t, x)) ≤
      weightedTailNorm s (fun x => u (t, x)) +
        weightedTailNorm s (fun _ : Space d => -k) := by
    simpa only [v, sub_eq_add_neg] using
      weightedTailNorm_add_le_ae s huGlobal
        (aemeasurable_const : AEMeasurable (fun _ : Space d => -k) volume)
  have hshiftWeighted : weightedTailNorm s (fun x => v (t, x)) < ∞ :=
    hshiftWeightedLe.trans_lt (ENNReal.add_lt_top.mpr ⟨hweighted, hconstantTail⟩)
  have hshiftTail : tail s (R / 2) x0 v t < ∞ := by
    have ht := tail_lt_top_of_weightedTailNorm_lt_top hd s hs0 hshiftWeighted
      x0 (R / 2) (half_pos hR)
    simpa only [tail, v] using ht
  have data := givenCutoff_level_global_mixed_coercivity hd hs0 hs1 Cchi hCchi
    x0 R rho sigma hR hRrho hrhosigma hSigmaR eta heta hrange hone houter hlip
    hlambda hLambda hK t v 0 (le_refl 0) hshiftLocal hshiftExt hshiftWeighted hshiftTail
  simp only [levelPositivePart, v, sub_zero] at data
  have hw : MemHs s w := data.1
  have hg : MemHs s g := data.2.1
  have hshiftRaw : Integrable
      (energyIntegrand K t (fun x => v (t, x)) g) volume := data.2.2.1
  have hPraw : Integrable (energyIntegrand K t P g) volume := data.2.2.2.1
  have hSelf : Integrable (energyIntegrand K t w w) volume := data.2.2.2.2.1
  have hpairEq : energyIntegrand K t (fun x => u (t, x)) g =
      energyIntegrand K t (fun x => v (t, x)) g := by
    funext z
    dsimp only [energyIntegrand, v]
    ring
  have hRaw : Integrable (energyIntegrand K t (fun x => u (t, x)) g) volume := by
    rw [hpairEq]
    exact hshiftRaw
  have hformEq : energyForm K t (fun x => v (t, x)) g =
      energyForm K t (fun x => u (t, x)) g := by
    unfold energyForm
    apply congrArg (fun q : ℝ => (1 / 2 : ℝ) * q)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    dsimp only [v]
    ring
  refine ⟨hshiftWeighted, hshiftTail, hw, hg, hw.2, hRaw, hPraw, hSelf, ?_⟩
  rw [← hformEq]
  exact data.2.2.2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Interior
