/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.FixedBallCutoffTensor
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.L2SlicePath
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual bounded forcing and the separated cutoff source as one pivot path. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

private theorem integrable_smooth_inner_const
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (η : ℝ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (q : ℝ → V) (hq : Integrable q μ) (v : V) :
    Integrable (fun t => η t * ⟪q t, v⟫_ℝ) μ := by
  exact (hq.inner_const v).mul_of_top_right (hη.memLp_of_hasCompactSupport hηc)

/-- Localization to a ball gives the original bounded forcing plus the
literal separated interaction as one integrable L² pivot path. -/
theorem publicWeak_fixed_ball_cutoff_forced_pivot_exists
    {d : ℕ} (hd : 0 < d) {s lower upper r R : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hrR : r < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ)
      (D : Set (Space d)), D ⊆ ball (0 : Space d) r →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (u f : SpaceTime d → ℝ), IsWeakSolution s K (Ioo a b) D u f →
      ∀ (M T L : ℝ), 0 ≤ M → 0 ≤ T →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ ball (0 : Space d) R), |u z| ≤ M) →
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
        weightedTailNorm s (fun y => u (t, y)) ≤ ENNReal.ofReal T) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D), |f z| ≤ L) →
      let U := ball (0 : Space d) R
      let w := ((univ : Set ℝ) ×ˢ U).indicator u
      AEStronglyMeasurable w (volume.restrict (Ioo a b ×ˢ univ)) ∧
        MemLp w 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ univ), |w z| ≤ M) ∧
        (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => w (t, x))) < ⊤ ∧
        (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => w (t, x))) < ⊤ ∧
      ∃ k : ℝ → Lp ℝ 2 (volume.restrict D),
        Integrable k (volume.restrict (Ioo a b)) ∧
        (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
          ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, |k t x| ≤ C * T + L) ∧
        ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
          tsupport η ⊆ Ioo a b → ∀ p : HsZero d s D,
          -(∫ t in Ioo a b, deriv η t * ∫ x in D, w (t, x) * energyTestRep p x) +
            (∫ t in Ioo a b, η t * energyForm K t (fun x => w (t, x)) (energyTestRep p)) =
            ∫ t in Ioo a b, η t * ⟪k t, HsZero.toL2Domain s D p⟫_ℝ := by
  obtain ⟨C, hC, hCut⟩ := publicWeak_fixed_ball_cutoff_tensor_exists hd hs hlower hupper hrR
  refine ⟨C, hC, ?_⟩
  intro a b D hDr K hK u f hu M T L hM hT hU hTail hF U w
  let I := Ioo a b
  let μ := (volume : Measure ℝ).restrict I
  let ν := (volume : Measure (Space d)).restrict D
  let F (t : ℝ) (x : Space d) := ∫ y in Uᶜ, u (t, y) * (K t x y).toReal
  have hD := hu.2.1.measurableSet
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    ((measure_mono hDr).trans_lt measure_ball_lt_top).ne
  have : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    change IsFiniteMeasure (μ.prod ν)
    infer_instance
  obtain ⟨hw, hwL2, hwBound, hwEnergy, hwTail, _, hFarBound, k, hk, hkRep, hTensor⟩ :=
    hCut a b D hDr K hK u f hu M T hM hT hU hTail
  have hfLp : MemLp f 2 (μ.prod ν) := by
    change MemLp f 2 (((volume : Measure ℝ).restrict I).prod
      ((volume : Measure (Space d)).restrict D))
    rw [← spacetime_restrict_eq_prod]
    exact MemLp.of_bound hu.2.2.2.2.1 L (by simpa only [Real.norm_eq_abs] using hF)
  obtain ⟨ℓ, hℓRep⟩ := exists_l2SlicePath_of_memLp μ ν f hfLp
  have hℓ : Integrable (ℓ : ℝ → Lp ℝ 2 ν) μ := (Lp.memLp ℓ).integrable (by norm_num)
  let kTotal (t : ℝ) := k t + ℓ t
  have hTotal : Integrable kTotal μ := hk.add hℓ
  have hSrc : ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, |kTotal t x| ≤ C * T + L := by
    filter_upwards [hkRep, hℓRep, hFarBound, ae_slices_of_ae_spacetime_restrict hF]
      with t ht htℓ htFar htF
    filter_upwards [Lp.coeFn_add (k t) (ℓ t), ht, htℓ, htF, ae_restrict_mem hD]
      with x hx hxF hxℓ hxf hxD
    rw [show kTotal t x = k t x + ℓ t x from hx, hxF, hxℓ]
    exact (abs_add_le _ _).trans (add_le_add (htFar x hxD) hxf)
  refine ⟨hw, hwL2, hwBound, hwEnergy, hwTail, kTotal, hTotal, hSrc, ?_⟩
  intro η hη hηc hηI p
  let q := HsZero.toL2Domain s D p
  have hKPair : (∫ t in I, η t * ∫ x in D, F t x * energyTestRep p x) =
      ∫ t in I, η t * ⟪k t, q⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hkRep] with t ht
    exact congrArg (η t * ·) (domainL2_energyTest_pairing hD (k t) (F t) ht p).2.symm
  have hLPair : (∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep p x) =
      ∫ t in I, η t * ⟪ℓ t, q⟫_ℝ := by
    apply integral_congr_ae
    filter_upwards [hℓRep] with t ht
    exact congrArg (η t * ·)
      (domainL2_energyTest_pairing hD (ℓ t) (fun x => f (t, x)) ht p).2.symm
  have hKInt := integrable_smooth_inner_const μ η hη.continuous hηc k hk q
  have hLInt := integrable_smooth_inner_const μ η hη.continuous hηc ℓ hℓ q
  have hEq := hTensor η hη hηc hηI p
  change _ = (∫ t in I, η t * ∫ x in D, F t x * energyTestRep p x) +
    ∫ t in I, η t * ∫ x in D, f (t, x) * energyTestRep p x at hEq
  rw [hEq, hKPair, hLPair, ← integral_add hKInt hLInt]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [kTotal, q, inner_add_left, mul_add]

end MathLeanDirichletHeatKernelBounds.Internal.Variational
