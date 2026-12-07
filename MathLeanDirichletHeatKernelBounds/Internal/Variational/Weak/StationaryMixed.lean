/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Stationary
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineTimeData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicSolutions
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedSourceIntervalFunctional
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TensorRepresentatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedForcing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev

/-! Stationary elliptic solutions for actual strict mixed-class sources.

The spatial functional is built from the actual `Lʳ` source by the Sobolev
pairing theorem. A separate interval functional supplies the physical source
integral for every represented public test, including exponents equal to
infinity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace

private def stationaryMixedScalarPath (a b c : ℝ) : FiniteIntervalC1ScalarPath a b where
  value := fun _ => c
  derivative := fun _ => 0
  derivative_hasDerivAt := fun t _ => hasDerivAt_const t c
  derivative_continuousOn := continuousOn_const

private theorem stationaryMixed_scalar_time_pairing_zero {a b c : ℝ} (hab : a < b)
    (h : ℝ → ℝ) (he : h =ᵐ[volume.restrict (Ioo a b)] (fun _ => c))
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hc : HasCompactSupport η) (hηI : tsupport η ⊆ Ioo a b) :
    -(∫ t in Ioo a b, deriv η t * h t) = 0 := by
  have hp := finite_interval_scalar_product_rule hab (fun _ => c) (fun _ => 0) η
    (fun t _ => hasDerivAt_const t c) continuousOn_const hη hc hηI
  have hi : (∫ t in Ioo a b, deriv η t * h t) =
      ∫ t in Ioo a b, deriv η t * c := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact congrArg (fun r : ℝ => deriv η t * r) ht
  exact (congrArg Neg.neg hi).trans
    (by simpa only [mul_zero, integral_zero] using hp)

private theorem stationaryMixed_spatialDual
    {d : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) (hdcrit : 2 * s < (d : ℝ))
    (D : Set (Space d)) (hbD : Bornology.IsBounded D)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : Space d → ℝ) (hf : MemLp f r (volume.restrict D)) :
    ∃ Fsp : HsZero d s D →L[ℝ] ℝ, ∀ v : HsZero d s D,
      Integrable (fun x => f x * Hs.toL2 s (v : Hs d s) x) (volume.restrict D) ∧
      Fsp v = ∫ x in D, f x * Hs.toL2 s (v : Hs d s) x := by
  let : ENNReal.HolderConjugate q q.conjExponent :=
    ENNReal.HolderConjugate.conjExponent hq
  let : ENNReal.HolderConjugate r r.conjExponent :=
    ENNReal.HolderConjugate.conjExponent hr
  let : Fact (1 ≤ r) := ⟨hr⟩
  obtain ⟨_, _, _, _, _, hrP, hPcrit, _, _, _⟩ :=
    parabolic_forcing_conjugate_exponents hs.1 hdcrit q q.conjExponent
      r r.conjExponent hgap
  obtain ⟨Bsp, hBsp⟩ := mixedForcing_spatialDual hs hdcrit D hbD.measure_lt_top
    r r.conjExponent (hrP.trans hPcrit)
  let Fsp : HsZero d s D →L[ℝ] ℝ := Bsp (hf.toLp f)
  have hFsp : ∀ v : HsZero d s D,
      Integrable (fun x => f x * Hs.toL2 s (v : Hs d s) x)
        (volume.restrict D) ∧
      Fsp v = ∫ x in D, f x * Hs.toL2 s (v : Hs d s) x := by
    intro v
    exact hBsp f hf v
  exact ⟨Fsp, hFsp⟩

private theorem stationaryMixed_sourceFunctional
    {d : ℕ} {s a b : ℝ} (hs : 0 < s ∧ s < 1) (hdcrit : 2 * s < (d : ℝ))
    (hab : a < b) (D : Set (Space d)) (hbD : Bornology.IsBounded D)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : Space d → ℝ) (hf : MemLp f r (volume.restrict D)) :
    AEStronglyMeasurable (fun z : SpaceTime d => f z.2)
      (volume.restrict (Ioo a b ×ˢ D)) ∧
    ∃ Psource : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ,
      ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
        ParabolicEnergy.Represents W φ →
        Integrable (fun z => f z.2 * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
        Psource W = ∫ z in Ioo a b ×ˢ D, f z.2 * φ z := by
  let I : Set ℝ := Ioo a b
  let fSt : SpaceTime d → ℝ := fun z => f z.2
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hsectionFinite : eLpNorm f r (volume.restrict D) < ∞ := hf.eLpNorm_lt_top
  have hsectionEnorm : ‖eLpNorm f r (volume.restrict D)‖ₑ ≠ (∞ : ℝ≥0∞) := by
    simpa only [eNorm_eq_self] using (ne_of_lt hsectionFinite)
  have houter : MemLp (fun _ : ℝ => eLpNorm f r (volume.restrict D)) q
      (volume.restrict I) := memLp_const_eNorm hsectionEnorm
  have hN : mixedLpNorm q r I D fSt < ∞ := by
    change eLpNorm (fun t => eLpNorm (fun x => fSt (t, x)) r
      (volume.restrict D)) q (volume.restrict I) < ∞
    simpa only [fSt, Prod.snd] using houter.eLpNorm_lt_top
  have hfProd : MemLp fSt r ((volume.restrict I).prod (volume.restrict D)) := by
    exact hf.comp_snd (volume.restrict I)
  have hfSt : AEStronglyMeasurable fSt (volume.restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact hfProd.aestronglyMeasurable
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hp : 0 < 2 * s := mul_pos (by norm_num : (0 : ℝ) < 2) hs.1
  let ρ : ℝ := (b - a) ^ ((2 * s)⁻¹)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hlen _
  obtain ⟨R, hρR, hDBall⟩ := hbD.subset_ball_lt ρ (0 : Space d)
  have hR : 0 < R := lt_trans hρ hρR
  have hρpower : ρ ^ (2 * s) = b - a := by
    dsimp only [ρ]
    exact Real.rpow_inv_rpow hlen.le hp.ne'
  have htime : b - a < R ^ (2 * s) := by
    rw [← hρpower]
    exact Real.rpow_lt_rpow hρ.le hρR hp
  have hleft : b - R ^ (2 * s) < a := by
    linarith only [htime]
  have hIball : I ⊆ Ioo (b - R ^ (2 * s)) b := by
    intro t ht
    exact ⟨hleft.trans ht.1, ht.2⟩
  obtain ⟨_, _, hinterval⟩ :=
    mixedSource_interval_energyFunctional_approximation hs hdcrit q r hq hr hgap
  obtain ⟨Psource, _, _, _, hPpair, _, _⟩ :=
    hinterval R hR b (0 : Space d) D hDBall I measurableSet_Ioo hIball
      fSt hfSt hN
  exact ⟨hfSt, Psource, hPpair⟩

private theorem stationaryMixed_zero_dual_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure ℝ) (W : ℝ → V) :
    (∫ t, (0 : Lp (V →L[ℝ] ℝ) 2 μ) t (W t) ∂μ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ] with t ht
  exact (congrArg (fun L : V →L[ℝ] ℝ => L (W t)) ht).trans (by simp)

private theorem stationaryMixed_negative_const_pair {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (μ : Measure ℝ)
    (B : Lp (V →L[ℝ] ℝ) 2 μ) (F : V →L[ℝ] ℝ)
    (hB : B =ᵐ[μ] (fun _ => F)) (η : ℝ → ℝ) (v : V) :
    (∫ t, η t * ((0 : Lp (V →L[ℝ] ℝ) 2 μ) - B) t v ∂μ) =
      -(∫ t, η t * F v ∂μ) := by
  calc
    _ = ∫ t, -(η t * F v) ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (0 : Lp (V →L[ℝ] ℝ) 2 μ) B,
        Lp.coeFn_zero (V →L[ℝ] ℝ) 2 μ, hB] with t hsub hz ht
      rw [hsub]
      simp only [Pi.sub_apply]
      rw [hz, ht]
      simp only [Pi.zero_apply, zero_sub, neg_apply, mul_neg]
    _ = _ := integral_neg _

private theorem stationaryMixed_pivot_zero_integral {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (μ : Measure ℝ) (W : ℝ → V) :
    (∫ t, T.pivot (0 : H) (W t) ∂μ) = 0 := by
  simp only [HilbertTriple.pivot_apply, inner_zero_left, integral_zero]

private theorem stationaryMixed_embed
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s ∧ s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : Space d → ℝ) (Fsp : HsZero d s D →L[ℝ] ℝ)
    (hFsp : ∀ v : HsZero d s D,
      Integrable (fun x => f x * Hs.toL2 s (v : Hs d s) x) (volume.restrict D) ∧
      Fsp v = ∫ x in D, f x * Hs.toL2 s (v : Hs d s) x)
    (hfSt : AEStronglyMeasurable (fun z : SpaceTime d => f z.2)
      (volume.restrict (Ioo a b ×ˢ D)))
    (Psource : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
    (hPpair : ∀ (W : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents W φ →
      Integrable (fun z => f z.2 * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      Psource W = ∫ z in Ioo a b ×ˢ D, f z.2 * φ z)
    (ψLift : InteractionLift d s D)
    (helliptic : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 ψLift (Hs.toL2 s (v : Hs d s)) = Fsp v) :
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => ψLift z.2) (fun z => f z.2) := by
  let I : Set ℝ := Ioo a b
  let fSt : SpaceTime d → ℝ := fun z => f z.2
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs.1 hs.2 D hD
  let ψH : Lp ℝ 2 (volume.restrict D) := ψLift.localEnergy.2.1.toLp ψLift
  have hUm : MemLp (fun _ : ℝ => ψH) 2 (volume.restrict I) := memLp_const ψH
  let U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict I) :=
    hUm.toLp (fun _ => ψH)
  have hUconst : ∀ᵐ t ∂volume.restrict I, U t = ψH := hUm.coeFn_toLp
  have hU : ∀ᵐ t ∂volume.restrict I,
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => ψLift x) := by
    filter_upwards [hUconst] with t ht
    rw [ht]
    exact ψLift.localEnergy.2.1.coeFn_toLp
  have hBm : MemLp (fun _ : ℝ => Fsp) 2 (volume.restrict I) := memLp_const Fsp
  let Benergy : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) :=
    hBm.toLp (fun _ => Fsp)
  have hBconst : ∀ᵐ t ∂volume.restrict I, Benergy t = Fsp := hBm.coeFn_toLp
  have hBenergy : ∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s D,
      Benergy t v = energyForm (fun _ => K0) t ψLift
        (Hs.toL2 s (v : Hs d s)) := by
    filter_upwards [hBconst] with t ht
    intro v
    rw [ht]
    exact (helliptic v).symm
  have hdata :
      AEStronglyMeasurable (fun z : SpaceTime d => ψLift z.2)
        (volume.restrict (I ×ˢ univ)) ∧
      mixedLpNorm ∞ 2 I D (fun z => ψLift z.2) < ∞ ∧
      mixedLpNorm 2 2 I D (fun z => ψLift z.2) < ∞ ∧
      (∫⁻ t in I, fractionalEnergy s D univ (fun x => ψLift x)) < ∞ ∧
      (∫⁻ t in I, weightedTailNorm s (fun x => ψLift x)) < ∞ := by
    simpa only [stationaryMixedScalarPath, one_mul, zero_mul, add_zero] using
      interactionLift_affine_time_data D (stationaryMixedScalarPath a b 1)
        (stationaryMixedScalarPath a b 0) ψLift ψLift
  have hspatialRep (v : HsZero d s D) :
      (∫ x in D, f x * energyTestRep v x) = Fsp v := by
    have hspec := energyTestRep_spec hD.measurableSet v
    have hspecD : energyTestRep v =ᵐ[volume.restrict D]
        Hs.toL2 s (v : Hs d s) :=
      hspec.1.filter_mono (ae_mono Measure.restrict_le_self)
    calc
      (∫ x in D, f x * energyTestRep v x) =
          ∫ x in D, f x * Hs.toL2 s (v : Hs d s) x := by
        apply integral_congr_ae
        filter_upwards [hspecD] with x hx
        rw [hx]
      _ = Fsp v := (hFsp v).2.symm
  have hPtensor (η : ℝ → ℝ) (hη : Continuous η) (hc : HasCompactSupport η)
      (v : HsZero d s D) :
      Psource (EnergyIntersection.smoothTensor (V := HsZero d s D)
        (parabolicEnergyInclusion d s D) I η hη hc v) =
        ∫ t in I, η t * Fsp v := by
    calc
      _ = ∫ t in I, η t * ∫ x in D,
          fSt (t, x) * energyTestRep v x :=
        parabolicEnergy_smoothTensor_source_eq hD.measurableSet Psource fSt
          hPpair v η hη hc
      _ = ∫ t in I, η t * Fsp v := by
        apply integral_congr_ae
        filter_upwards [] with t
        change η t * ∫ x in D, f x * energyTestRep v x = η t * Fsp v
        exact congrArg (fun z : ℝ => η t * z) (hspatialRep v)
  have hzeroIntegral (W : ParabolicEnergy d s D I) :=
    stationaryMixed_zero_dual_integral (volume.restrict I) (fun t => W.val.1 t)
  have hkzeroIntegral (W : ParabolicEnergy d s D I) :=
    stationaryMixed_pivot_zero_integral T (volume.restrict I) (fun t => W.val.1 t)
  have hminus (η : ℝ → ℝ) (v : HsZero d s D) :=
    stationaryMixed_negative_const_pair (volume.restrict I) Benergy Fsp hBconst η v
  have hweakLift : IsWeakSolution s (fun _ => K0) I D
      (fun z => ψLift z.2) fSt := by
    apply pivotTensor_isWeakSolution_of_represented_source hd hs.1 hs.2 hab D hD hbD
      T rfl (fun _ => K0) (le_trans hlambda.le hΛ) hK.1
      (fun t x y hxy => (hK.2.2 t x y hxy).2)
      U Benergy (0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I))
      (fun _ => 0) (integrable_zero _ _ _)
      Psource (fun z => ψLift z.2) fSt
      hdata.1 hfSt hdata.2.1 hdata.2.2.1 hdata.2.2.2.1 hdata.2.2.2.2 hU hBenergy
    · intro W φ hrep
      have hp := hPpair W φ hrep
      refine ⟨hp.1, ?_⟩
      calc
        _ = Psource W := by
          have hz := congrArg₂ (fun x y : ℝ => x + y) (hzeroIntegral W) (hkzeroIntegral W)
          exact (congrArg (fun x : ℝ => x + Psource W) hz).trans (by simp only [zero_add])
        _ = ∫ z in I ×ˢ D, fSt z * φ z := hp.2
    · intro η hη hc hηI v
      have hconst :
          (fun t => T.pivot (U t) v) =ᵐ[volume.restrict I]
            (fun _ => T.pivot ψH v) := by
        filter_upwards [hUconst] with t ht
        exact congrArg (fun h : Lp ℝ 2 (volume.restrict D) => T.pivot h v) ht
      have hleft := stationaryMixed_scalar_time_pairing_zero hab _ hconst η hη hc hηI
      have hkzero : (∫ t in I, η t * T.pivot ((fun _ => 0) t) v) = 0 := by
        simp only [HilbertTriple.pivot_apply, inner_zero_left,
          mul_zero, integral_zero]
      calc
        _ = 0 := hleft
        _ = _ := by
          have hz := congrArg₂ (fun x y : ℝ => x + y) (hminus η v) hkzero
          have hr := congrArg₂ (fun x y : ℝ => x + y) hz (hPtensor η hη.continuous hc v)
          exact (hr.trans (by ring)).symm
  exact hweakLift

/-- For a time-independent actual `Lʳ` source in the strict mixed class,
construct the continuous spatial source functional, solve the exterior
elliptic problem with that functional, and obtain its actual stationary public
and local weak solutions. The source and solution retain their literal
pointwise representatives. -/
theorem elliptic_stationary_isWeakSolution_of_mixed_source
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s ∧ s < 1) (hdcrit : 2 * s < (d : ℝ)) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : Space d → ℝ) (hf : MemLp f r (volume.restrict D))
    (g : InteractionLift d s D) :
    ∃ F : HsZero d s D →L[ℝ] ℝ,
      (∀ v : HsZero d s D,
        Integrable (fun x => f x * Hs.toL2 s (v : Hs d s) x)
          (volume.restrict D) ∧
        F v = ∫ x in D, f x * Hs.toL2 s (v : Hs d s) x) ∧
      let ψ := elliptic_exterior_solution hd hs.1 hs.2 D hD hbD hK hlambda hΛ
        0 F g
      IsWeakSolution s (fun _ => K0) (Ioo a b) D
        (fun z => ψ z.2) (fun z => f z.2) ∧
      IsLocalWeakSolution s (fun _ => K0) (Ioo a b) D
        (fun z => ψ z.2) (fun z => f z.2) ∧
      HasInitialTrace D (fun z => ψ z.2) ψ := by
  obtain ⟨Fsp, hFsp⟩ := stationaryMixed_spatialDual hs hdcrit D hbD q r hq hr hgap f hf
  obtain ⟨hfSt, Psource, hPpair⟩ :=
    stationaryMixed_sourceFunctional hs hdcrit hab D hbD q r hq hr hgap f hf
  let I : Set ℝ := Ioo a b
  let fSt : SpaceTime d → ℝ := fun z => f z.2
  let : IsFiniteMeasure (volume.restrict I) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs.1 hs.2 D hD
  let ψLift : InteractionLift d s D :=
    elliptic_exterior_solution_lift hd hs.1 hs.2 D hD hbD hK hlambda hΛ
      0 Fsp g
  let ψ : Space d → ℝ := elliptic_exterior_solution hd hs.1 hs.2 D hD hbD
    hK hlambda hΛ 0 Fsp g
  have hψLift : (ψLift : Space d → ℝ) = ψ :=
    elliptic_exterior_solution_lift_toFun hd hs.1 hs.2 D hD hbD hK
      hlambda hΛ 0 Fsp g
  have helliptic : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 ψLift (Hs.toL2 s (v : Hs d s)) = Fsp v := by
    intro v
    exact (congrArg (fun w : Space d → ℝ =>
      energyForm (fun _ => K0) 0 w (Hs.toL2 s (v : Hs d s))) hψLift).trans
        (elliptic_exterior_solution_equation hd hs.1 hs.2 D hD hbD hK
          hlambda hΛ 0 Fsp g v)
  have hweakLift : IsWeakSolution s (fun _ => K0) I D
      (fun z => ψLift z.2) fSt :=
    stationaryMixed_embed hd hs hab D hD hbD K0 hK hlambda hΛ
      f Fsp hFsp hfSt Psource hPpair ψLift helliptic
  have hweak : IsWeakSolution s (fun _ => K0) I D
      (fun z => ψ z.2) fSt := by
    simpa only [hψLift] using hweakLift
  refine ⟨Fsp, hFsp, ?_⟩
  refine ⟨?_, ?_, stationary_hasInitialTrace D ψ⟩
  · simpa only [I, fSt] using hweak
  · simpa only [I, fSt] using
      (localWeak_public_adapter s (fun _ => K0) I D
        (fun z => ψ z.2) fSt hweak)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
