/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedPotentialGrowth
import MathLeanDirichletHeatKernelBounds.Internal.Interior.TruncatedTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform closed-trace growth for the negative deficit `(M-u)₊`.
The actual unforced equation is negated, and its positive truncation is taken
at level `-M`. The supplied negative-part tail controls the actual deficit
tail, with a dimensional constant independent of the geometry and height.
The closed-time upper bound concerns the constructed continuous trace only;
no pointwise initial value of the original public representative is asserted. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- Actual negative-deficit potential growth with a uniform quadratic height
factor. The constants and supplied cutoff precede the solution and height.
The same genuine shifted trace also has the upper bound `M` at every closed
trace time. This does not assert measure persistence or positivity expansion. -/
theorem publicWeak_interiorCutoff_negativeDeficit_growth_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∃ Cchi : ℝ, 0 < Cchi ∧
      ∃ Cnear : ℝ, 0 < Cnear ∧
        Cnear = (Cchi ^ 2 + 1) *
          ((d : ℝ) * (volume : Measure (Space d)).real
            (Metric.ball (0 : Space d) 1) * ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) ∧
      ∃ Ctail : ℝ, 0 < Ctail ∧
      ∀ (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        let theta := (rho + 3 * sigma) / 4
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + theta) / 2) ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ∀ (a b : ℝ), a < b →
          ∀ (lambda Lambda : ℝ) (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → 0 < lambda → lambda ≤ Lambda →
          ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0) →
            MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
              (volume.restrict (Ioo a b)) →
          ∀ M : ℝ, 0 ≤ M →
            (∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ sigma), 0 ≤ u z) →
            (∀ᵐ t ∂volume.restrict (Ioo a b),
              tail s (R / 2) x₀ (fun z => negativePart (u z)) t ≤ ENNReal.ofReal M) →
            let I := Ioo a b
            let E := Metric.ball x₀ theta
            letI : NormedAddCommGroup (HsZero d s E) := inferInstance
            letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
            ∃ (hdef : ℝ → Lp ℝ 2 (volume.restrict E))
              (P : ParabolicEnergy d s E I),
              ContinuousOn hdef (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict I,
                (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * (M - u (t, x)))) ∧
              (∀ᵐ t ∂volume.restrict I,
                (positivePartL2 (hdef t) : Space d → ℝ) =ᵐ[volume.restrict E]
                  (fun x => eta x * positivePart (M - u (t, x)))) ∧
              ParabolicEnergy.Represents P
                (fun z => eta z.2 * positivePart (M - u z)) ∧
              (∀ᵐ t ∂volume.restrict I,
                HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hdef t)) ∧
              AbsolutelyContinuousOnInterval (fun t => positivePartPotential (hdef t)) a b ∧
              (∀ t ∈ Icc a b,
                ∀ᵐ x ∂volume.restrict E, (hdef t : Space d → ℝ) x ≤ M) ∧
              ∀ c e : ℝ, c ∈ Icc a b → e ∈ Icc a b → c ≤ e →
                positivePartPotential (hdef e) ≤ positivePartPotential (hdef c) +
                  (e - c) * M ^ 2 *
                    (volume : Measure (Space d)).real (Metric.ball x₀ sigma) *
                    (Cnear * Lambda * (sigma - rho) ^ (-2 * s) +
                      Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
                        ((R / 2) ^ (-2 * s) * (1 + Ctail))) := by
  have growth := publicWeak_interiorCutoff_truncated_potential_growth_exists hd hs0 hs1 hds
  refine growth.elim ?_
  intro Cchi afterChi
  refine afterChi.2.elim ?_
  intro Cnear nearData
  have tails := ordinaryTail_positivePart_sub_le_negativePart_add_constant hd hs0
  refine tails.elim ?_
  intro Ctail tailData
  refine ⟨Cchi, afterChi.1, Cnear, nearData.1, nearData.2.1, Ctail, tailData.1, ?_⟩
  intro x₀ R rho sigma hR hhalf hrs hsigmaR theta
  have geometry := nearData.2.2 x₀ R rho sigma hR hhalf hrs hsigmaR
  refine geometry.elim ?_
  intro eta heta
  rcases heta with ⟨hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, hpaths⟩
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupport, hsupport', hlip, ?_⟩
  intro a b hab lambda Lambda K hK hlambda hLambda u hu hTail2 M hM hNonneg hTailMinus I E
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  let v : SpaceTime d → ℝ := fun z => -u z
  have hv : IsWeakSolution s K (Ioo a b) (Metric.ball x₀ R) v (fun _ => 0) := by
    simpa only [neg_zero] using
      publicWeak_neg s K (Ioo a b) (Metric.ball x₀ R) u (fun _ => 0) hu
  have hTailNeg (t : ℝ) : tail s (R / 2) x₀ v t = tail s (R / 2) x₀ u t := by
    unfold tail
    simp only [v, abs_neg]
  have hTail2Neg : MemLp (fun t => (tail s (R / 2) x₀ v t).toReal) 2
      (volume.restrict (Ioo a b)) := by
    simpa only [hTailNeg] using hTail2
  have hShift (z : SpaceTime d) : v z - (-M) = M - u z := by
    dsimp only [v]
    ring
  have hPart (z : SpaceTime d) :
      levelPositivePart (-M) (v z) = positivePart (M - u z) := by
    change max (v z - (-M)) 0 = max (M - u z) 0
    rw [hShift]
  have hBound : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ Metric.ball x₀ sigma),
      levelPositivePart (-M) (v z) ≤ M := by
    filter_upwards [hNonneg] with z hz
    rw [hPart]
    change max (M - u z) 0 ≤ M
    exact max_le (sub_le_self M hz) hM
  have hT : 0 ≤ (1 + Ctail) * M :=
    mul_nonneg (add_nonneg zero_le_one tailData.1.le) hM
  have hTailDeficit : ∀ᵐ t ∂volume.restrict (Ioo a b),
      tail s (R / 2) x₀ (fun z => positivePart (M - u z)) t ≤
        ENNReal.ofReal ((1 + Ctail) * M) := by
    filter_upwards [hTailMinus] with t ht
    calc
      _ ≤ tail s (R / 2) x₀ (fun z => negativePart (u z)) t +
          ENNReal.ofReal (Ctail * M) :=
        tailData.2 (R / 2) (half_pos hR) x₀ M hM u t
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal (Ctail * M) := add_le_add ht le_rfl
      _ = ENNReal.ofReal ((1 + Ctail) * M) := by
        rw [← ENNReal.ofReal_add hM (mul_nonneg tailData.1.le hM)]
        congr 1
        ring
  have hHeight : ∀ᵐ t ∂volume.restrict (Ioo a b),
      tail s (R / 2) x₀ (fun z => levelPositivePart (-M) (v z)) t ≤
        ENNReal.ofReal ((1 + Ctail) * M) := by
    simpa only [hPart] using hTailDeficit
  have paths := hpaths a b hab lambda Lambda K hK hlambda hLambda v hv hTail2Neg
    (-M) M ((1 + Ctail) * M) hM hT hBound hHeight
  refine paths.elim ?_
  intro hdef afterH
  refine afterH.elim ?_
  intro P pdata
  rcases pdata with ⟨hcont, hshift, hpositive, hPrep, hPdomain, hAC, hGrowth⟩
  have hshiftDef : ∀ᵐ t ∂volume.restrict I,
      (hdef t : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * (M - u (t, x))) := by
    filter_upwards [hshift] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun y : ℝ => eta x * y) (hShift (t, x)))
  have hpositiveDef : ∀ᵐ t ∂volume.restrict I,
      (positivePartL2 (hdef t) : Space d → ℝ) =ᵐ[volume.restrict E]
        (fun x => eta x * positivePart (M - u (t, x))) := by
    filter_upwards [hpositive] with t ht
    filter_upwards [ht] with x hx
    exact hx.trans (congrArg (fun y : ℝ => eta x * y) (hPart (t, x)))
  have hRepDef : ParabolicEnergy.Represents P
      (fun z => eta z.2 * positivePart (M - u z)) := by
    simpa only [hPart] using hPrep
  have htheta : theta ≤ sigma := by
    dsimp only [theta]
    linarith only [hrs]
  have hEN : E ⊆ Metric.ball x₀ sigma := Metric.ball_subset_ball htheta
  have hNonnegE : ∀ᵐ z ∂volume.restrict (I ×ˢ E), 0 ≤ u z :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) hEN) hNonneg
  have hNonnegProd : ∀ᵐ z ∂((volume.restrict I).prod (volume.restrict E)), 0 ≤ u z := by
    rw [← spacetime_restrict_eq_prod]
    exact hNonnegE
  have hNonnegSlices := Measure.ae_ae_of_ae_prod hNonnegProd
  have hUpperAE : ∀ᵐ t ∂volume.restrict I,
      ∀ᵐ x ∂volume.restrict E, (hdef t : Space d → ℝ) x ≤ M := by
    filter_upwards [hshiftDef, hNonnegSlices] with t ht hn
    filter_upwards [ht, hn] with x hx hnx
    rw [hx]
    calc
      eta x * (M - u (t, x)) ≤ eta x * M :=
        mul_le_mul_of_nonneg_left (sub_le_self M hnx) (hrange x).1
      _ ≤ M := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hrange x).2 hM
  let : IsFiniteMeasure (volume.restrict E) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hUpperClosed : ∀ t ∈ Icc a b,
      ∀ᵐ x ∂volume.restrict E, (hdef t : Space d → ℝ) x ≤ M :=
    continuousOn_lp_ae_upper_bound (volume.restrict E) hab hdef hcont hUpperAE
  refine ⟨hdef, P, hcont, hshiftDef, hpositiveDef, hRepDef, hPdomain, hAC, hUpperClosed, ?_⟩
  intro c e hc he hce
  have hg := hGrowth c e hc he hce
  have hfactor :
      (e - c) *
        (Cnear * Lambda * (sigma - rho) ^ (-2 * s) * M ^ 2 *
            (volume : Measure (Space d)).real (Metric.ball x₀ sigma) +
          Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) * M *
            (volume : Measure (Space d)).real (Metric.ball x₀ sigma) *
            ((R / 2) ^ (-2 * s) * ((1 + Ctail) * M))) =
      (e - c) * M ^ 2 *
        (volume : Measure (Space d)).real (Metric.ball x₀ sigma) *
        (Cnear * Lambda * (sigma - rho) ^ (-2 * s) +
          Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
            ((R / 2) ^ (-2 * s) * (1 + Ctail))) := by ring
  rw [hfactor] at hg
  exact hg

end MathLeanDirichletHeatKernelBounds.Internal.Interior
