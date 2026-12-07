/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineStationaryBarrierPath
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedSubSupComparison
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource

/-! Positive-part comparison with an affine time correction of a stationary
barrier, including the terminal value of the actual L² trace. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

/-- The parabolic comparison step for a truncated solution with a pivot source
and a stationary weak supersolution. A real slope is allowed, and the
comparison holds in the cylinder and at every time of the continuous trace. -/
theorem parabolic_compare_affine_stationary_barrier_all_times
    {d : ℕ} (hd : 0 < d) {s lower upper a b m ρ c : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b) (hm : 0 ≤ m)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)))
    (huEnergy : (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞)
    (huTail : (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hh : ContinuousOn h (Icc a b))
    (hTrace : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (hk : Integrable k (volume.restrict (Ioo a b)))
    (hkBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      (k t : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => m * c - ρ))
    (huForm : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ p : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * ∫ x in D, u (t, x) * energyTestRep p x) +
        (∫ t in Ioo a b, η t * energyForm (fun _ : ℝ => K₀) t
          (fun x => u (t, x)) (energyTestRep p)) =
        ∫ t in Ioo a b, η t * ⟪k t, HsZero.toL2Domain s D p⟫_ℝ)
    (W : Space d → ℝ) (hW : Measurable W)
    (hWLocal : MemLocalEnergy s D univ W) (hWTail : weightedTailNorm s W < ∞)
    (hWForm : ∀ p : HsZero d s D, (∀ᵐ x ∂volume.restrict D, 0 ≤ HsZero.toL2Domain s D p x) →
      c * (∫ x in D, energyTestRep p x) ≤ energyForm (fun _ : ℝ => K₀) 0 W (energyTestRep p))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Dᶜ)]
      (fun z => m * W z.2 + ρ * (b - z.1)))
    (hInitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun x => m * W x + ρ * (b - a))) :
    (∀ t ∈ Icc a b, (h t : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (fun x => m * W x + ρ * (b - t))) ∧
    u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)]
      (fun z => m * W z.2 + ρ * (b - z.1)) := by
  let I := Ioo a b
  let v : SpaceTime d → ℝ := fun z => m * W z.2 + ρ * (b - z.1)
  obtain ⟨hv, hvL2, hvEnergy, hvTail, hV, hhV, htV⟩ :=
    affine_stationary_barrier_path_data_of_real_slope (m := m) hd hs hab D hbD W hW hWLocal hWTail
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I) := 0
  let V : Lp ℝ 2 (volume.restrict D) := boundedDomainConstantL2 D hbD (m * c - ρ)
  let kv : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => V
  have hkv : Integrable kv (volume.restrict I) := by
    let : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    exact integrable_const V
  have hKVrep (t : ℝ) : (kv t : Space d → ℝ) =ᵐ[volume.restrict D] fun _ => m * c - ρ :=
    boundedDomainConstantL2_ae D hbD _
  have htV' : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (hV t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => v (t, x)) :=
    Eventually.of_forall htV
  have hkOrder : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (k t : Space d → ℝ) ≤ᵐ[volume.restrict D] kv t := by
    filter_upwards [hkBound] with t ht
    filter_upwards [ht, hKVrep t] with x hx he
    exact he ▸ hx
  have hInit : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D] hV a := by
    filter_upwards [hInitial, htV a] with x hx he
    exact he ▸ hx
  let T := energyTriple hd s hs hs₁ D hD
  have hPivotEq (w : SpaceTime d → ℝ) (h₀ : ℝ → Lp ℝ 2 (volume.restrict D))
      (ht₀ : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        (h₀ t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => w (t, x)))
      (p : HsZero d s D) (η : ℝ → ℝ) :
      (∫ t in I, deriv η t * T.pivot (h₀ t) p) =
        ∫ t in I, deriv η t * ∫ x in D, w (t, x) * energyTestRep p x := by
    apply integral_congr_ae
    filter_upwards [ht₀] with t ht
    exact congrArg (fun z : ℝ => deriv η t * z)
      (domainL2_energyTest_pairing hD.measurableSet (h₀ t) (fun x => w (t, x)) ht p).2
  have hZero (η : ℝ → ℝ) (p : HsZero d s D) :
      (∫ t in I, η t * G t p) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict I)]
      with t ht
    have hGt : G t = 0 := ht
    rw [hGt, zero_apply, mul_zero]
    rfl
  have hCompare := orderedPhysical_dualL1_sub_sup_comparison hd s a b hs hs₁ hab D hD
    u v hu hv huL2 hvL2 huEnergy hvEnergy huTail hvTail hExterior h hV hh hhV.continuousOn
    hTrace htV' (K := fun _ => K₀) (hlower.le.trans hupper) hK.1
    (fun t x y hxy => (hK.2.2 t x y hxy).2) G G k kv hk hkv
    (Eventually.of_forall (fun _ _ _ => le_rfl)) hkOrder hInit
  have hLeft (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (hηI : tsupport η ⊆ I) (p : HsZero d s D) :
      -(∫ t in I, deriv η t * T.pivot (h t) p) +
        (∫ t in I, η t * energyForm (fun _ : ℝ => K₀) t (fun x => u (t, x)) (energyTestRep p)) ≤
      (∫ t in I, η t * G t p) + ∫ t in I, η t * ⟪k t, HsZero.toL2Domain s D p⟫_ℝ := by
    let A := ∫ t in I, η t * energyForm (fun _ : ℝ => K₀) t (fun x => u (t, x)) (energyTestRep p)
    let B := ∫ t in I, η t * ⟪k t, HsZero.toL2Domain s D p⟫_ℝ
    calc
      _ = -(∫ t in I, deriv η t * ∫ x in D, u (t, x) * energyTestRep p x) + A :=
        congrArg (fun r : ℝ => -r + A) (hPivotEq u h hTrace p η)
      _ = B := huForm η hη hc hηI p
      _ ≤ _ := (show (∫ t in I, η t * G t p) + B = B from by rw [hZero, zero_add]).symm.le
  have hRight (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
      (hc : HasCompactSupport η) (hηI : tsupport η ⊆ I) (hη₀ : ∀ t, 0 ≤ η t)
      (p : HsZero d s D) (hp : ∀ᵐ x ∂volume.restrict D, 0 ≤ HsZero.toL2Domain s D p x) :
      (∫ t in I, η t * G t p) + (∫ t in I, η t * ⟪kv t, HsZero.toL2Domain s D p⟫_ℝ) ≤
      -(∫ t in I, deriv η t * T.pivot (hV t) p) +
        ∫ t in I, η t * energyForm (fun _ : ℝ => K₀) t (fun x => v (t, x)) (energyTestRep p) := by
    have hPV : (∫ t in I, η t * ⟪kv t, HsZero.toL2Domain s D p⟫_ℝ) =
        ∫ t in I, η t * ((m * c - ρ) * ∫ x in D, energyTestRep p x) := by
      apply integral_congr_ae
      filter_upwards [] with t
      have h := (domainL2_energyTest_pairing hD.measurableSet (kv t)
        (fun _ => m * c - ρ) (hKVrep t) p).2
      rw [integral_const_mul] at h
      exact congrArg (fun z : ℝ => η t * z) h
    let A := ∫ t in I, η t * energyForm (fun _ : ℝ => K₀) t (fun x => v (t, x)) (energyTestRep p)
    calc
      _ = ∫ t in I, η t * ((m * c - ρ) * ∫ x in D, energyTestRep p x) := by
        rw [hZero, zero_add, hPV]
      _ ≤ -(∫ t in I, deriv η t * ∫ x in D, v (t, x) * energyTestRep p x) + A :=
        affine_stationary_barrier_tensor_lower_bound hab hm D hD.measurableSet hbD
          K₀ W hWLocal.2.1 p (hWForm p hp) η hη hc hηI hη₀
      _ = _ := congrArg (fun r : ℝ => -r + A) (hPivotEq v hV htV' p η).symm
  have hComparison := hCompare
    (fun η hη hc hηI _ p _ => hLeft η hη hc hηI p)
    (fun η hη hc hηI hη₀ p hp => hRight η hη hc hηI hη₀ p hp)
  refine ⟨fun t ht => ?_, hComparison.2⟩
  filter_upwards [hComparison.1 t ht, htV t] with x hx he
  exact he ▸ hx

/-- The terminal trace of the affine comparison, where the affine
correction vanishes. -/
theorem parabolic_compare_affine_stationary_barrier
    {d : ℕ} (hd : 0 < d) {s lower upper a b m ρ c : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b) (hm : 0 ≤ m) (_hρ : 0 ≤ ρ)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b ×ˢ univ)))
    (huL2 : MemLp u 2 (volume.restrict (Ioo a b ×ˢ D)))
    (huEnergy : (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => u (t, x))) < ∞)
    (huTail : (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => u (t, x))) < ∞)
    (h : ℝ → Lp ℝ 2 (volume.restrict D)) (hh : ContinuousOn h (Icc a b))
    (hTrace : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      (h t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D)) (hk : Integrable k (volume.restrict (Ioo a b)))
    (hkBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      (k t : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => m * c - ρ))
    (huForm : ∀ (η : ℝ → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b → ∀ p : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t * ∫ x in D, u (t, x) * energyTestRep p x) +
        (∫ t in Ioo a b, η t * energyForm (fun _ : ℝ => K₀) t
          (fun x => u (t, x)) (energyTestRep p)) =
        ∫ t in Ioo a b, η t * ⟪k t, HsZero.toL2Domain s D p⟫_ℝ)
    (W : Space d → ℝ) (hW : Measurable W)
    (hWLocal : MemLocalEnergy s D univ W) (hWTail : weightedTailNorm s W < ∞)
    (hWForm : ∀ p : HsZero d s D, (∀ᵐ x ∂volume.restrict D, 0 ≤ HsZero.toL2Domain s D p x) →
      c * (∫ x in D, energyTestRep p x) ≤ energyForm (fun _ : ℝ => K₀) 0 W (energyTestRep p))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ Dᶜ)]
      (fun z => m * W z.2 + ρ * (b - z.1)))
    (hInitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun x => m * W x + ρ * (b - a))) :
    (h b : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun x => m * W x) := by
  have hComparison := parabolic_compare_affine_stationary_barrier_all_times
    hd hs hs₁ hab hm hlower hupper D hD hbD K₀ hK u hu huL2 huEnergy huTail
    h hh hTrace k hk hkBound huForm W hW hWLocal hWTail hWForm hExterior hInitial
  simpa only [sub_self, mul_zero, add_zero] using hComparison.1 b ⟨hab.le, le_rfl⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
