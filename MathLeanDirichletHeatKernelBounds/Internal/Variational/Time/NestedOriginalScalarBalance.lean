/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.GivenMultiplierScalarTest
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.NestedBallCutoffMultiplier
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ReciprocalLocalization
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.WeightedEnergyBalance
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.AffinePotentialChain
import Mathlib.Tactic.Linarith

/-! Nested-cutoff signed scalar balance for natural homogeneous weak solutions.
One canonical localized L² trace precedes every scalar primitive and gradient.
No sign condition on the solution or strong time derivative is imposed. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped NNReal ENNReal Topology InnerProductSpace Interval

/-- Data-only constants and an actual nested cutoff precede the original PDE.
One continuous outer-cutoff trace precedes all bounded Lipschitz scalar tests. -/
theorem publicWeak_nested_original_scalar_balance
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ Cchi : ℝ, 0 < Cchi ∧ ∃ Cenergy : ℝ, 0 < Cenergy ∧
      ∀ (x₀ : Space d) (r : ℝ) (hr : 0 < r),
        ∀ rho sigma : ℝ, 0 ≤ rho → rho < sigma → sigma ≤ r / 2 →
        ∃ eta : Space d → ℝ,
          ContDiff ℝ (↑(⊤ : ℕ∞)) eta ∧
          (∀ x, eta x ∈ Icc (0 : ℝ) 1) ∧
          (∀ x ∈ Metric.closedBall x₀ rho, eta x = 1) ∧
          HasCompactSupport eta ∧
          tsupport eta ⊆ Metric.ball x₀ ((rho + sigma) / 2) ∧
          LipschitzWith (Real.toNNReal (Cchi / (sigma - rho))) eta ∧
          (∀ v : Space d → ℝ,
            MemLocalEnergy s (Metric.ball x₀ sigma) (Metric.ball x₀ sigma) v →
            MemHs s (fun x => eta x * v x) ∧
              (∫ z : Space d × Space d,
                (gagliardoDifference s (fun x => eta x * v x) z) ^ 2) ≤
                2 * (∫ z : Space d × Space d in
                  Metric.ball x₀ sigma ×ˢ Metric.ball x₀ sigma,
                  (gagliardoDifference s v z) ^ 2) +
                Cenergy * (sigma - rho) ^ (-2 * s) *
                  (∫ y : Space d in Metric.ball x₀ sigma, (v y) ^ 2)) ∧
          ∀ (a b : ℝ), a < b → ∀ (K : Kernel d),
            IsEllipticKernel s lambda Lambda K → ∀ u : SpaceTime d → ℝ,
            IsWeakSolution s K (Ioo a b) (Metric.ball x₀ (16 * r / 7)) u 0 →
            ∀ p : ℝ≥0∞, 2 ≤ p →
            tailTimeNorm p (Ioo a b) s (8 * r / 7) x₀ u < ∞ →
            ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Metric.ball x₀ (2 * r))),
              ContinuousOn h (Icc a b) ∧
              (∀ᵐ t ∂volume.restrict (Ioo a b),
                (h t : Space d → ℝ) =ᵐ[volume.restrict (Metric.ball x₀ (2 * r))]
                  (fun x => ballCutoff x₀ (16 * r / 7) (by positivity) x * u (t, x))) ∧
              ∀ (Φ g : ℝ → ℝ) (L B : ℝ≥0),
                (∀ q, HasDerivAt Φ (g q) q) → LipschitzWith L g →
                (∀ q, ‖g q‖ ≤ (B : ℝ)) →
                Integrable (fun t => energyForm K t (fun x => u (t, x))
                  (fun x => eta x ^ 2 * g (u (t, x)))) (volume.restrict (Ioo a b)) ∧
                (∀ᵐ t ∂volume.restrict (Ioo a b),
                  Integrable (energyIntegrand K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * g (u (t, x)))) volume) ∧
                AbsolutelyContinuousOnInterval
                  (fun t => weightedScalarPotential Φ (fun x => eta x ^ 2) (h t)) a b ∧
                ∀ rtime ttime : ℝ,
                  rtime ∈ Icc a b → ttime ∈ Icc a b → rtime ≤ ttime →
                  weightedScalarPotential Φ (fun x => eta x ^ 2) (h ttime) -
                  weightedScalarPotential Φ (fun x => eta x ^ 2) (h rtime) +
                  (∫ t in rtime..ttime, energyForm K t (fun x => u (t, x))
                    (fun x => eta x ^ 2 * g (u (t, x)))) = 0 := by
  obtain ⟨Cchi, hCchi, Cenergy, hCenergy, hfamily⟩ :=
    exists_nested_ball_cutoff_energy_multiplier hd hs0 hs1
  refine ⟨Cchi, hCchi, Cenergy, hCenergy, ?_⟩
  intro x₀ r hr rho sigma hrho hrs hsig
  obtain ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, hregional,
    Mfull, hMfull, hMfullBound, hdomains⟩ := hfamily x₀ rho sigma hrho hrs
  refine ⟨eta, hsmooth, hrange, hone, hcompact, hsupp, hlip, hregional, ?_⟩
  intro a b hab K hK u hu p hp htail
  have hcore : ∀ x, eta x ≠ 0 → dist x x₀ < r / 2 := by
    intro x hx
    have hxt : x ∈ tsupport eta := subset_closure hx
    have hdist := Metric.mem_ball.mp (hsupp hxt)
    linarith only [hdist, hrs, hsig]
  have htau : ∀ x, eta x ≠ 0 → ballCutoff x₀ r hr x = 1 := by
    intro x hx
    exact ballCutoff_one x₀ r hr (Metric.mem_closedBall.mpr (hcore x hx).le)
  let D : Set (Space d) := Metric.ball x₀ (2 * r)
  let I : Set ℝ := Ioo a b
  let energyGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let energyInner : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let pivotGroup : NormedAddCommGroup (Lp ℝ 2 (volume.restrict D)) := inferInstance
  let pivotInner : InnerProductSpace ℝ (Lp ℝ 2 (volume.restrict D)) := inferInstance
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs0 hs1 D Metric.isOpen_ball
  have hR : 0 < 16 * r / 7 := by positivity
  have hxi : ∀ x, eta x ≠ 0 → ballCutoff x₀ (16 * r / 7) hR x = 1 := by
    intro x hx
    apply ballCutoff_one
    apply Metric.mem_closedBall.mpr
    have hxcore := hcore x hx
    linarith only [hxcore, hr]
  obtain ⟨M, hM, hMbound, hMrestrict, hweakTests⟩ := hdomains D
  let vfixed : HsZero d s D := ballCutoff_HsZero hd s hs0 hs1 x₀ r hr
  let e : HsZero d s D := M vfixed
  have hvfixed : (Hs.toL2 s (vfixed : Hs d s) : Space d → ℝ) =ᵐ[volume]
      ballCutoff x₀ r hr :=
    Hs.ofMemHs_ae s _ (ballCutoff_memHs hd s hs0 hs1 x₀ r hr)
  have he : (Hs.toL2 s (e : Hs d s) : Space d → ℝ) =ᵐ[volume] eta := by
    filter_upwards [hM vfixed, hvfixed] with x hm hv
    change Hs.toL2 s (M vfixed : Hs d s) x = eta x
    rw [hm, hv]
    by_cases hx : eta x = 0
    · simp only [hx, zero_mul]
    · rw [htau x hx, mul_one]
  have hdata := publicWeak_reciprocal_localization hd hs0 hs1
    hab x₀ hr hK hlambda hLambda hu p hp htail
  obtain ⟨W, G, hW, hw, haction, hspatial⟩ := hdata
  let h : ℝ → Lp ℝ 2 (volume.restrict D) :=
    energyTraceRep T a b hab ⟨(W, G), hw⟩
  have hspec := energyTraceRep_spec T a b hab ⟨(W, G), hw⟩
  have htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => ballCutoff x₀ (16 * r / 7) hR x * u (t, x)) := by
    filter_upwards [hspec.2, hW] with t ht hWt
    change h t = T.inclusion (W t) at ht
    rw [ht]
    change (HsZero.toL2Domain s D (W t) : Space d → ℝ) =ᵐ[volume.restrict D] _
    exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (W t : Hs d s))).trans
      (ae_restrict_of_ae hWt)
  refine ⟨h, hspec.1, htrace, ?_⟩
  intro Φ g L B hΦ hg hB
  let finiteBall : IsFiniteMeasure (volume.restrict D) :=
    scalarTestBall_finiteMeasure x₀ r hr
  let weight : Space d → ℝ := fun x => eta x ^ 2
  have hη : Measurable eta := hsmooth.continuous.measurable
  have hweight := givenScalarWeight_sq_mem_Icc eta hrange
  let P := givenMultiplierScalarTest s D M e hg
  let PH : Lp ℝ 2 (volume.restrict D) → Lp ℝ 2 (volume.restrict D) :=
    weightedScalarGradientL2 weight (hη.pow_const 2)
      hweight hg hB
  let J : Lp ℝ 2 (volume.restrict D) → ℝ := weightedScalarPotential Φ weight
  let v₀ := givenMultiplierScalarBase s D M e g
  let C := givenMultiplierScalarGrowthConstant s D M L
  have hP : Continuous P := givenMultiplierScalarTest_continuous s D M e hg
  have hC : 0 < C := givenMultiplierScalarGrowthConstant_pos s D M L
  have hgrowth : ∀ v, ‖P v - v₀‖ ≤ C * ‖v‖ :=
    givenMultiplierScalarTest_growth s D M e hg
  have hcompat : ∀ v, T.inclusion (P v) = PH (T.inclusion v) :=
    energyTriple_inclusion_givenMultiplierScalarTest s D M e hg eta hM he
      hη hrange hB hd hs0 hs1 Metric.isOpen_ball
  have hJcont : Continuous J := continuous_weightedScalarPotential weight
    (hη.pow_const 2) hweight hΦ hg hB
  have hJ : ∀ x, HasFDerivAt J (innerSL ℝ (PH x)) x :=
    hasFDerivAt_weightedScalarPotential weight (hη.pow_const 2)
      hweight hΦ hg hB
  let E : ℝ → ℝ := fun t => energyForm K t (fun x => u (t, x))
    (fun x => eta x ^ 2 * g (u (t, x)))
  have htest : ∀ᵐ t ∂volume.restrict I,
      (fun x => ballCutoff x₀ (16 * r / 7) hR x * energyTestRep (P (W t)) x)
        =ᵐ[volume] (fun x => eta x ^ 2 * g (u (t, x))) := by
    filter_upwards [hW] with t hWt
    filter_upwards [(energyTestRep_spec Metric.isOpen_ball.measurableSet (P (W t))).1,
      givenMultiplierScalarTest_ae s D M e hg eta hM he (W t), hWt]
      with x hrep hP hraw
    rw [hrep, hP]
    by_cases hx : eta x = 0
    · simp only [hx, zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero]
    · simp only [hraw, hxi x hx, one_mul]
  have hpair : (fun t => G t (P (W t))) =ᵐ[volume.restrict I] (fun t => -E t) := by
    filter_upwards [haction, htest] with t hact htt
    have hform : energyForm K t (fun x => u (t, x))
        (fun x => ballCutoff x₀ (16 * r / 7) hR x * energyTestRep (P (W t)) x) = E t :=
      energyForm_congr_ae K t Filter.EventuallyEq.rfl htt
    have heq := hact (P (W t))
    have hs : G t (P (W t)) + E t = 0 :=
      ((congrArg (fun z : ℝ => G t (P (W t)) + z) hform).symm).trans heq
    exact eq_neg_of_add_eq_zero_left hs
  have hpairInt : Integrable (fun t => G t (P (W t))) (volume.restrict I) :=
    affineComposition_pair_integrable P hP v₀ C hC hgrowth a b W G
  have hEInt : Integrable E (volume.restrict I) := by
    have hneg : Integrable (fun t => -E t) (volume.restrict I) := hpairInt.congr hpair
    simpa only [Pi.neg_def, neg_neg] using hneg.neg
  refine ⟨hEInt, ?_, ?_, ?_⟩
  · filter_upwards [hspatial, htest] with t hst htt
    apply (hst (P (W t))).congr
    filter_upwards [ae_pair_difference_product
      (Filter.EventuallyEq.rfl : (fun x => u (t, x)) =ᵐ[volume] (fun x => u (t, x))) htt] with z hz
    exact congrArg (fun q : ℝ => q * (K t z.1 z.2).toReal) hz
  · have hpairI : IntervalIntegrable (fun t => G t (P (W t))) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).2 hpairInt
    apply energyBalance_absolutelyContinuous (fun t => J (h t))
      (fun t => G t (P (W t))) hpairI
    intro t ht
    have htI : t ∈ Icc a b := by simpa only [uIcc_of_le hab.le] using ht
    have hc := energy_affine_potential_chain_rule T P hP PH J hJcont hJ hcompat
      v₀ C hC hgrowth a b hab W G hw a t ⟨le_rfl, hab.le⟩ htI htI.1
    change (∫ q in a..t, G q (P (W q))) = J (h t) - J (h a) at hc
    linarith only [hc]
  · intro rtime ttime hrtI httI hrt
    have hchain := energy_affine_potential_chain_rule T P hP PH J hJcont hJ hcompat
      v₀ C hC hgrowth a b hab W G hw rtime ttime hrtI httI hrt
    have hsub : Ioo rtime ttime ⊆ I := fun t ht =>
      ⟨lt_of_le_of_lt hrtI.1 ht.1, lt_of_lt_of_le ht.2 httI.2⟩
    have hOn := ae_restrict_of_ae_restrict_of_subset hsub hpair
    have hμeq : (volume : Measure ℝ).restrict (Ioo rtime ttime) =
        volume.restrict (Ι rtime ttime) := by
      simpa only [uIoc_of_le hrt] using
        (restrict_Ioo_eq_restrict_Ioc : (volume : Measure ℝ).restrict (Ioo rtime ttime) =
          volume.restrict (Ioc rtime ttime))
    have hOn' : (fun t => G t (P (W t))) =ᵐ[volume.restrict (Ι rtime ttime)]
        (fun t => -E t) := by rwa [← hμeq]
    have hintegral : (∫ t in rtime..ttime, G t (P (W t))) =
        -(∫ t in rtime..ttime, E t) := by
      calc
        _ = ∫ t in rtime..ttime, -E t :=
          intervalIntegral.integral_congr_ae_restrict hOn'
        _ = _ := intervalIntegral.integral_neg
    change J (h ttime) - J (h rtime) + (∫ t in rtime..ttime, E t) = 0
    linarith only [hchain.symm.trans hintegral]


end MathLeanDirichletHeatKernelBounds.Internal.Variational
