/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousPositiveRawEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitHomogeneousPositiveRhs
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual dimension-free homogeneous positive-level Caccioppoli estimate on
the unit cylinder. The original PDE constructs the continuous shifted trace
and both represented paths; the literal energy response is then bounded by
the actual level mass and tail-times-mass integrals. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

/-- Actual homogeneous unit-cylinder positive-level Caccioppoli estimate.
The spatial and temporal cutoffs, and their geometric constants, precede the
original PDE and level. The common shifted trace, the two represented paths,
and the finite mixed-infinity/energy response are constructed from that PDE.
The dimension-free bound uses the actual squared level mass plus `k` times
the actual unsquared level mass on the outer cylinder. -/
theorem publicWeak_unit_homogeneous_positiveLevel_caccioppoli_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧ ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Ctime : ℝ, 0 < Ctime ∧
      ∀ rho sigma : ℝ, 1 / 2 ≤ rho → rho < sigma → sigma ≤ 1 →
      ∃ (eta : Space d → ℝ) (zeta : ℝ → ℝ),
        ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
        (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Metric.closedBall (0 : Space d) rho, eta x = 1) ∧
        HasCompactSupport eta ∧
        tsupport eta ⊆ Metric.ball (0 : Space d) ((rho + sigma) / 2) ∧
        LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
        ContDiff ℝ (↑(⊤ : ℕ∞)) zeta ∧ (∀ t, zeta t ∈ Icc (0 : ℝ) 1) ∧
        (∀ t, t ≤ -sigma ^ (2 * s) → zeta t = 0) ∧
        (∀ t, -rho ^ (2 * s) ≤ t → zeta t = 1) ∧
        (∀ t, |deriv zeta t| ≤ Ctime / (sigma - rho) ^ 2) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ Metric.ball (0 : Space d) 1) u
          (0 : SpaceTime d → ℝ) →
        u =ᵐ[volume.restrict
          (Ioo (-1) 0 ×ˢ (Metric.ball (0 : Space d) 1 \ Ω))] 0 →
      ∀ k : ℝ, 0 < k →
        (∀ᵐ t ∂volume.restrict (Ioo (-1) 0),
          tail s (1 / 2) (0 : Space d) u t ≤ ENNReal.ofReal k) →
      let a := -sigma ^ (2 * s)
      let I := Ioo a 0
      let N := Metric.ball (0 : Space d) sigma
      let E := Ω ∩ Metric.ball (0 : Space d) ((rho + 3 * sigma) / 4)
      letI : NormedAddCommGroup (HsZero d s E) := inferInstance
      letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
      ∃ (hlevel : ℝ → Lp ℝ 2 (volume.restrict E))
        (P W : ParabolicEnergy d s E I),
        ContinuousOn hlevel (Icc a 0) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => eta x * (u (t, x) - k))) ∧
        ParabolicEnergy.Represents P
          (fun z => eta z.2 * levelPositivePart k (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        ParabolicEnergy.Represents W
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) ∧
        mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) < ∞ ∧
        (∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) < ∞ ∧
        (mixedLpNorm ∞ 2 I univ
          (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z)))) ^ 2 +
          (∫⁻ t in I, fractionalEnergy s univ univ
            (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) ≤
        ENNReal.ofReal (C * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) *
          ((∫ z in I ×ˢ N, levelPositivePart k (u z) ^ 2) +
            k * (∫ z in I ×ˢ N, |levelPositivePart k (u z)|))) := by
  have raw := publicWeak_unit_homogeneous_positiveLevel_raw_energy_exists
    hd hs0 hs1
  refine raw.elim ?_
  intro Cchi hCchi
  refine hCchi.2.elim ?_
  intro Cnear hCnear
  refine hCnear.2.2.elim ?_
  intro Ctime hCtime
  have hLambda0 : 0 ≤ Lambda := le_trans hlambda.le hLambda
  have rhs := unit_homogeneous_positiveLevel_raw_rhs_bound
    hd s hs0 hs1 Lambda Cnear Ctime hLambda0 hCnear.1.le hCtime.1.le
  refine rhs.elim ?_
  intro C0 hC0
  let acoef : ℝ := 2 + 2 / lambda
  have hacoef : 0 < acoef := by
    dsimp [acoef]
    positivity
  let C : ℝ := acoef * C0
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos hacoef hC0.1
  refine ⟨C, hC, Cchi, hCchi.1, Ctime, hCtime.1, ?_⟩
  intro rho sigma hhalf hrs hsigma
  have geometry := hCtime.2 rho sigma hhalf hrs hsigma
  refine geometry.elim ?_
  intro eta afterEta
  refine afterEta.elim ?_
  intro zeta cutoffData
  rcases cutoffData with ⟨hsmooth, hrange, hone, hcompact, hsupport, hlip,
    hzeta, hzrange, hzzero, hzone, hzderiv, hactual⟩
  refine ⟨eta, zeta, hsmooth, hrange, hone, hcompact, hsupport, hlip,
    hzeta, hzrange, hzzero, hzone, hzderiv, ?_⟩
  intro Ω hΩ K hK u hu hzero k hk htailheight a I N E
  let B1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let D1 : Set (Space d) := Ω ∩ B1
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have htheta : (rho + 3 * sigma) / 4 < sigma := by
    linarith only [hrs]
  have hmid : (rho + sigma) / 2 < sigma := by
    linarith only [hrs]
  have hEN : E ⊆ N := by
    intro x hx
    exact Metric.ball_subset_ball htheta.le hx.2
  have hE : MeasurableSet E := by
    exact (hΩ.inter Metric.isOpen_ball).measurableSet
  have hetaSupport : Function.support eta ⊆ N :=
    (subset_tsupport eta).trans
      (hsupport.trans (Metric.ball_subset_ball hmid.le))
  have hzeroB1 :
      u =ᵐ[volume.restrict (Ioo (-1) 0 ×ˢ (B1 \ D1))] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.rfl : Ioo (-1 : ℝ) 0 ⊆ Ioo (-1 : ℝ) 0) ?_) hzero
    intro x hx
    exact ⟨hx.1, fun hxΩ => hx.2 ⟨hxΩ, hx.1⟩⟩
  have localData := publicWeak_localZero_regionalData hd hs0 (-1) 0 K
    D1 B1 u (0 : SpaceTime d → ℝ) hu Metric.isOpen_ball.measurableSet hzeroB1
  have huMeas : AEStronglyMeasurable u
      (volume.restrict (Ioo (-1) 0 ×ˢ univ)) := hu.2.2.2.1
  have actual := hactual Ω hΩ lambda Lambda K hK hlambda hLambda
    u hu hzero k hk htailheight
  refine actual.elim ?_
  intro hlevel afterH
  refine afterH.elim ?_
  intro P afterP
  refine afterP.elim ?_
  intro W actualData
  rcases actualData with ⟨hcont, hshift, hPrep, hPdomain, hWrep,
    hNormFinite, hEnergyFinite, hraw⟩
  refine ⟨hlevel, P, W, hcont, hshift, hPrep, hPdomain, hWrep,
    hNormFinite, hEnergyFinite, ?_⟩
  have rhsData := hC0.2 rho sigma hhalf hrs hsigma E hE hEN
    eta hsmooth.continuous.measurable hrange hetaSupport
    zeta (hzeta.of_le (by norm_num)) hzrange hzderiv
    u huMeas localData.1 k hk htailheight hlevel hcont hshift
  let D : ℝ :=
    (∫ t in a..0, |deriv (fun t => zeta t ^ 2) t| *
      positivePartPotential (hlevel t)) +
    Cnear * Lambda * (sigma - rho) ^ (-2 * s) *
      (∫ t in a..0, zeta t ^ 2 *
        (∫ x in N, levelPositivePart k (u (t, x)) ^ 2)) +
    Lambda * (2 * sigma / (sigma - rho)) ^ ((d : ℝ) + 2 * s) *
      (∫ t in a..0, zeta t ^ 2 *
        ((∫ x in N, |levelPositivePart k (u (t, x))|) *
          ((1 / 2 : ℝ) ^ (-2 * s) *
            (tail s (1 / 2) (0 : Space d) u t).toReal)))
  let M : ℝ :=
    (∫ z in I ×ˢ N, levelPositivePart k (u z) ^ 2) +
      k * (∫ z in I ×ˢ N, |levelPositivePart k (u z)|)
  have hDmass : D ≤ C0 * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M := by
    exact rhsData.2.2.2
  have hRawBound :
      (mixedLpNorm ∞ 2 I univ
        (fun z => zeta z.1 * (eta z.2 * levelPositivePart k (u z))) ^ 2 +
        ∫⁻ t in I, fractionalEnergy s univ univ
          (fun x => zeta t * (eta x * levelPositivePart k (u (t, x))))) ≤
        ENNReal.ofReal (acoef * D) := by
    exact hraw.2
  have hscaled : acoef * D ≤
      C * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M := by
    calc
      acoef * D ≤
          acoef * (C0 * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M) :=
        mul_le_mul_of_nonneg_left hDmass hacoef.le
      _ = C * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M := by
        dsimp [C]
        ring
  calc
    _ ≤ ENNReal.ofReal (acoef * D) := hRawBound
    _ ≤ ENNReal.ofReal
        (C * (sigma - rho) ^ (-((d : ℝ) + 2 * s + 2)) * M) :=
      ENNReal.ofReal_le_ofReal hscaled

end MathLeanDirichletHeatKernelBounds.Internal.Interior
