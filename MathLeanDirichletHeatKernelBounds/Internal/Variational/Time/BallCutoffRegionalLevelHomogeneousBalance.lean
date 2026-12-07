/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalLevelHomogeneous
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedUpperDualL1Form
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.PositivePartPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.BallCutoffRegionalLevelSupport
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The source-free, exact-radius balance
for a localized homogeneous level.

The tested function is the actual cutoff `ξ_R (u - κ)`. Its exterior values
are nonpositive and need not vanish. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

/-- The actual homogeneous positive-level balance for the exact-radius ball
cutoff, at every pair of closed trace times. The constructed energy path
represents `ξ_R (u - κ)⁺`; the original form is integrable after cancellation
of the actual near, constant-lift, and far corrections. No original endpoint
values of `u` are asserted. -/
theorem publicWeak_zero_ballCutoff_positiveLevel_balance_all_endpoints
    {d : ℕ} {s lambda Lambda : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    {a b : ℝ} (hab : a < b)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (x₀ : Space d)
    {R : ℝ} (hR : 0 < R) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b)
      (Ω ∩ Metric.ball x₀ R) u 0)
    (hzero : u =ᵐ[volume.restrict
      (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0)
    (κ : ℝ) (hκ : 0 ≤ κ) :
    let I : Set ℝ := Ioo a b
    let _D : Set (Space d) := Ω ∩ Metric.ball x₀ R
    let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
    let ξ : Space d → ℝ := ballCutoff x₀ R hR
    let _w : SpaceTime d → ℝ := fun z => ξ z.2 * (u z - κ)
    letI : NormedAddCommGroup (HsZero d s E) := inferInstance
    letI : InnerProductSpace ℝ (HsZero d s E) := inferInstance
    ∃ hlevel : ℝ → Lp ℝ 2 (volume.restrict E),
      ∃ P : ParabolicEnergy d s E I,
        ContinuousOn hlevel (Icc a b) ∧
        (∀ᵐ t ∂volume.restrict I,
          (hlevel t : Space d → ℝ) =ᵐ[volume.restrict E]
            (fun x => ξ x * (u (t, x) - κ))) ∧
        (∀ᵐ t ∂volume.restrict I,
          (positivePartL2 (hlevel t) : Space d → ℝ) =ᵐ[
            volume.restrict E]
            (fun x => ξ x * levelPositivePart κ (u (t, x)))) ∧
        ParabolicEnergy.Represents P
          (fun z => ξ z.2 * levelPositivePart κ (u z)) ∧
        (∀ᵐ t ∂volume.restrict I,
          HsZero.toL2Domain s E (P.val.1 t) = positivePartL2 (hlevel t)) ∧
        Integrable (fun t => energyForm K t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x))))
          (volume.restrict I) ∧
        ∀ r t, a ≤ r → r ≤ t → t ≤ b →
          positivePartPotential (hlevel t) - positivePartPotential (hlevel r) +
            (∫ τ in r..t, energyForm K τ (fun x => u (τ, x))
              (fun x => ξ x ^ 2 * levelPositivePart κ (u (τ, x)))) = 0 := by
  classical
  let I : Set ℝ := Ioo a b
  let N : Set (Space d) := Metric.ball x₀ R
  let D : Set (Space d) := Ω ∩ N
  let E : Set (Space d) := Ω ∩ Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let w : SpaceTime d → ℝ := fun z => ξ z.2 * (u z - κ)
  let : NormedAddCommGroup (HsZero d s E) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s E) := inferInstance
  have hEopen : IsOpen E := hΩ.inter Metric.isOpen_ball
  have hE : MeasurableSet E := hEopen.measurableSet
  obtain ⟨hwMeas, hwL2E, hwEnergyE, hwTail, hwExterior, hpositivePoint, hsections⟩ :=
    regional_level_cutoff_data hd hs0 hs1 hΩ.measurableSet x₀ hR hu hzero κ hκ
  obtain ⟨Gnear, Bκ, kfar, hlevel, _, hlevelCont, hlevelRep, hlevelPos,
    hkfar, hnear, _, hkfarPair, hBform, _, _, hraw⟩ :=
    publicWeak_zero_ballCutoff_level_tensor_equation_exactRadius hd hs0 hs1 hab Ω hΩ x₀ hR
      hK hlambda hLambda hu hzero κ hκ
  let T : HilbertTriple (HsZero d s E) (Lp ℝ 2 (volume.restrict E)) :=
    energyTriple hd s hs0 hs1 E hEopen
  let G : Lp (HsZero d s E →L[ℝ] ℝ) 2 (volume.restrict I) := Gnear + Bκ
  have hweak : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η →
      HasCompactSupport η → tsupport η ⊆ I → ∀ v : HsZero d s E,
        -(∫ τ in I, deriv η τ * T.pivot (hlevel τ) v) +
          (∫ τ in I, η τ * energyForm K τ (fun x => w (τ, x))
            (energyTestRep v)) =
        (∫ τ in I, η τ * G τ v) +
          (∫ τ in I, η τ * inner ℝ (kfar τ)
            (HsZero.toL2Domain s E v)) := by
    intro η hη hc hηI v
    have hfarEq : (∫ τ in I, η τ * T.pivot (kfar τ) v) =
        ∫ τ in I, η τ * inner ℝ (kfar τ) (HsZero.toL2Domain s E v) :=
      integral_congr_ae (Eventually.of_forall fun τ => congrArg (η τ * ·)
        (pivot_apply hd s hs0 hs1 E hEopen (kfar τ) v))
    exact (hraw η hη hc hηI v).trans (congrArg ((∫ τ in I, η τ * G τ v) + ·) hfarEq)
  obtain ⟨P, hPrep, hPdomain, _, hkPositive, hformWInt, hbalance⟩ :=
    orderedTimeMollify_positivePart_dualL1_upper_form_balance_all_endpoints
      hd s a b hs0 hs1 hab E hEopen w hwMeas hwL2E hwEnergyE hwTail hwExterior
      hlevel hlevelCont hlevelRep
      (le_trans hlambda.le hLambda) hK.1
      (fun τ x y hxy => (hK.2.2 τ x y hxy).2)
      G kfar hkfar hweak
  have hPfun : (fun z => positivePart (w z)) = fun z => ξ z.2 * levelPositivePart κ (u z) :=
    funext hpositivePoint
  have hPRep : ParabolicEnergy.Represents P (fun z => ξ z.2 * levelPositivePart κ (u z)) :=
    hPfun ▸ hPrep
  have hPtest : ∀ᵐ t ∂volume.restrict I,
      energyTestRep (P.val.1 t) =ᵐ[volume]
        (fun x => positivePart (w (t, x))) := by
    filter_upwards [hPrep.2] with t ht
    exact (energyTestRep_spec hE (P.val.1 t)).1.trans ht
  let formW : ℝ → ℝ := fun t => energyForm K t (fun x => w (t, x))
    (fun x => positivePart (w (t, x)))
  let rawForm : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => ξ x ^ 2 * levelPositivePart κ (u (t, x)))
  let nearPath : ℝ → ℝ := fun t => Gnear t (P.val.1 t)
  let constantPath : ℝ → ℝ := fun t => Bκ t (P.val.1 t)
  let farPath : ℝ → ℝ := fun t => T.pivot (kfar t) (P.val.1 t)
  have hformCorrection : formW =ᵐ[volume.restrict I]
      (fun t => ((rawForm t + nearPath t) + constantPath t) + farPath t) := by
    filter_upwards [hsections, hnear, hkfarPair, hBform, hPtest]
      with t hst hnearTime hfarTime hBTime htestTime
    exact regional_level_form_at hd hs0 hs1 hK hlambda hLambda t x₀ hR hE
      inter_subset_right u κ (P.val.1 t) hst.1 hst.2.1 hst.2.2 htestTime
      (fun x => hpositivePoint (t, x)) (hnearTime _) (hfarTime _).2 (hBTime _)
  have hnearInt : Integrable nearPath (volume.restrict I) :=
    dualPair_integrable Gnear P.val.1
  have hconstantInt : Integrable constantPath (volume.restrict I) :=
    dualPair_integrable Bκ P.val.1
  have hfarInnerInt : Integrable
      (fun t => inner ℝ (kfar t) (positivePartL2 (hlevel t)))
      (volume.restrict I) := hkPositive
  have hfarPathAE :
      (fun t => inner ℝ (kfar t) (positivePartL2 (hlevel t))) =ᵐ[
        volume.restrict I] farPath := by
    filter_upwards [hPdomain] with t ht
    change inner ℝ (kfar t) (positivePartL2 (hlevel t)) =
      T.pivot (kfar t) (P.val.1 t)
    exact (congrArg
      (fun z : Lp ℝ 2 (volume.restrict E) => inner ℝ (kfar t) z)
      ht.symm).trans (pivot_apply hd s hs0 hs1 E hEopen (kfar t)
        (P.val.1 t)).symm
  have hfarInt : Integrable farPath (volume.restrict I) :=
    hfarInnerInt.congr hfarPathAE
  have hrawInt := regional_level_raw_integrable hformWInt hnearInt hconstantInt hfarInt
    hformCorrection
  have hGpathAE :
      (fun t => G t (P.val.1 t)) =ᵐ[volume.restrict I]
        (fun t => nearPath t + constantPath t) := by
    filter_upwards [Lp.coeFn_add Gnear Bκ] with t ht
    have hpoint : (Gnear + Bκ) t (P.val.1 t) =
        Gnear t (P.val.1 t) + Bκ t (P.val.1 t) :=
      congrArg (fun F : HsZero d s E →L[ℝ] ℝ => F (P.val.1 t)) ht
    exact hpoint
  refine ⟨hlevel, P, hlevelCont, hlevelRep, hlevelPos, hPRep, hPdomain, hrawInt, ?_⟩
  intro r t har hrt htb
  exact regional_level_cancel_interval har htb hrt hrawInt hnearInt hconstantInt hfarInt
    hformCorrection hGpathAE hfarPathAE ((hbalance r t har hrt htb).trans (add_zero _).symm)

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
