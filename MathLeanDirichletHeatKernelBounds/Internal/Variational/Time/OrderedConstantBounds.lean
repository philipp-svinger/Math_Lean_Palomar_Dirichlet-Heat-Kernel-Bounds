/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConstantPhysicalData

/-! Constant barriers for one actual physical kernel-equation solution with
ordered dual and interior pivot sources. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ContDiff ENNReal Interval InnerProductSpace

private theorem zeroTensorSource_eqzero {d : ℕ} (s : ℝ) (D : Set (Space d))
    (a b : ℝ) (η : ℝ → ℝ) (w : HsZero d s D) :
    (∫ τ in Ioo a b, η τ *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) τ) w) +
      (∫ τ in Ioo a b, η τ * inner ℝ
        (0 : Lp ℝ 2 (volume.restrict D))
        (HsZero.toL2Domain s D w)) = 0 := by
  have hGzero :
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) :
          ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[
            volume.restrict (Ioo a b)] 0 := by
    exact Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict (Ioo a b))
  have hGintegrand : (fun τ : ℝ => η τ *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) τ) w) =ᵐ[
          volume.restrict (Ioo a b)] (fun _ => (0 : ℝ)) := by
    filter_upwards [hGzero] with τ hτ
    exact (congrArg (fun F : HsZero d s D →L[ℝ] ℝ => η τ * F w) hτ).trans
      (mul_zero _)
  have hG : (∫ τ in Ioo a b, η τ *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) τ) w) = 0 := by
    calc
      _ = ∫ τ in Ioo a b, (0 : ℝ) := integral_congr_ae hGintegrand
      _ = 0 := integral_zero ℝ ℝ
  have hkintegrand : (fun τ : ℝ => η τ * inner ℝ
      (0 : Lp ℝ 2 (volume.restrict D))
      (HsZero.toL2Domain s D w)) =ᵐ[volume.restrict (Ioo a b)]
        (fun _ => (0 : ℝ)) := by
    filter_upwards [] with τ
    simp
  have hk : (∫ τ in Ioo a b, η τ * inner ℝ
      (0 : Lp ℝ 2 (volume.restrict D))
      (HsZero.toL2Domain s D w)) = 0 := by
    calc
      _ = ∫ τ in Ioo a b, (0 : ℝ) := integral_congr_ae hkintegrand
      _ = 0 := integral_zero ℝ ℝ
  rw [hG, hk]
  simp

private theorem boundedConstant_zeroSource_tensorEquation {d : ℕ}
    (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (c : ℝ) (K : Kernel d) :
    ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η →
      tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot
            (boundedDomainConstantL2 D hDbounded c) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun _ : Space d => c) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ *
          ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
            (volume.restrict (Ioo a b))) τ) w) +
          (∫ τ in Ioo a b, η τ * inner ℝ
            (0 : Lp ℝ 2 (volume.restrict D))
            (HsZero.toL2Domain s D w)) := by
  intro η hη hc hηI w
  have hconstant := boundedConstant_tensorEquation hd s a b hs0 hs1 hab
    D hD hDbounded c K η hη hc hηI w
  have hzero := zeroTensorSource_eqzero s D a b η w
  calc
    _ = 0 := hconstant
    _ = (∫ τ in Ioo a b, η τ *
          ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
            (volume.restrict (Ioo a b))) τ) w) +
        (∫ τ in Ioo a b, η τ * inner ℝ
          (0 : Lp ℝ 2 (volume.restrict D))
          (HsZero.toL2Domain s D w)) := hzero.symm

/-- An actual physical kernel-equation solution bounded above by an arbitrary
literal spatial constant remains below it at every trace time and almost
 everywhere in the interior cylinder. -/
theorem orderedPhysical_dualL1_le_const
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (c : ℝ)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (huEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (huTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] (fun _ => c))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    {K : Kernel d} {Lambda : ℝ}
    (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hGnonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → G τ w ≤ 0)
    (hknonpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (k τ : Space d → ℝ) ≤ᵐ[volume.restrict D] 0)
    (hinitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (fun _ => c))
    (hweak : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ * G τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D w))) :
    (∀ t ∈ Icc a b,
      (h t : Space d → ℝ) ≤ᵐ[volume.restrict D] (fun _ => c)) ∧
      u ≤ᵐ[(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)]
        (fun _ => c) := by
  let uConst : SpaceTime d → ℝ := fun _ => c
  let hConst : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ =>
    boundedDomainConstantL2 D hDbounded c
  let Gzero : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := 0
  let kzero : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hconstData := boundedConstant_physicalData hd s a b hs0 D hDbounded c
  have hconstTrace := boundedConstant_trace D hDbounded c a b
  have huConstMeas : AEStronglyMeasurable uConst
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := by
    simpa [uConst] using hconstData.1
  have huConstL2 : MemLp uConst 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) := by
    simpa [uConst] using hconstData.2.1
  have huConstEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => uConst (τ, x))) < (∞ : ℝ≥0∞) := by
    simpa [uConst] using hconstData.2.2.2.1
  have huConstTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => uConst (τ, x))) < (∞ : ℝ≥0∞) := by
    simpa [uConst] using hconstData.2.2.2.2
  have hConstContinuous : ContinuousOn hConst (Icc a b) := by
    simpa [hConst] using hconstTrace.1
  have hConstTraceAE : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hConst τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun _ => c) := by
    exact Filter.Eventually.of_forall hconstTrace.2
  have hConstInitial : (h a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (hConst a : Space d → ℝ) := by
    filter_upwards [hinitial, hconstTrace.2 a] with x hx hcx
    exact hx.trans hcx.ge
  have hGzero : (Gzero : ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[
      volume.restrict (Ioo a b)] 0 := by
    exact Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict (Ioo a b))
  have hGorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → G τ w ≤ Gzero τ w := by
    filter_upwards [hGnonpos, hGzero] with τ hτ hτzero
    intro w hw
    have hz : Gzero τ w = 0 :=
      congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F w) hτzero
    exact (hτ w hw).trans_eq hz.symm
  have hzeroSpatial : ((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[
      volume.restrict D] 0 := by
    exact Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := volume.restrict D)
  have hKorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (k τ : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (kzero τ : Space d → ℝ) := by
    filter_upwards [hknonpos] with τ hτ
    have hτzero : (kzero τ : Space d → ℝ) =ᵐ[volume.restrict D] 0 := by
      simpa [kzero] using hzeroSpatial
    filter_upwards [hτ, hτzero] with x hx hz
    rw [hz]
    exact hx
  have hkzero : Integrable kzero (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  have hweakConst : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hConst τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => uConst (τ, x)) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) := by
    intro η hη hc hηI w
    have hlaw := boundedConstant_zeroSource_tensorEquation
      hd s a b hs0 hs1 hab D hD hDbounded c K η hη hc hηI w
    simpa [uConst, hConst, Gzero, kzero] using hlaw
  have hcompare := orderedPhysical_dualL1_comparison
    hd s a b hs0 hs1 hab D hD u uConst hu huConstMeas huL2 huConstL2
    huEnergy huConstEnergy huTail huConstTail hExterior h hConst hcont
    hConstContinuous htrace hConstTraceAE hLambda hKm hK G Gzero k kzero
    hk hkzero hGorder hKorder hConstInitial hweak hweakConst
  rcases hcompare with ⟨htraceOrder, hspaceOrder⟩
  refine ⟨?_, hspaceOrder⟩
  intro t ht
  have htraceT := htraceOrder t ht
  filter_upwards [htraceT, hconstTrace.2 t] with x hx hcx
  exact hx.trans hcx.le

/-- An actual physical kernel-equation solution bounded below by an arbitrary
literal spatial constant remains above it at every trace time and almost
everywhere in the interior cylinder. -/
theorem orderedPhysical_dualL1_const_le
    {d : ℕ} (hd : 0 < d) (s a b : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hab : a < b) (D : Set (Space d)) (hD : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (c : ℝ)
    (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))))
    (huL2 : MemLp u 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)))
    (huEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (huTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => u (τ, x))) < (∞ : ℝ≥0∞))
    (hExterior : (fun _ => c) ≤ᵐ[(volume : Measure (SpaceTime d)).restrict
      (Ioo a b ×ˢ Dᶜ)] u)
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcont : ContinuousOn h (Icc a b))
    (htrace : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (h τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (τ, x)))
    {K : Kernel d} {Lambda : ℝ}
    (hLambda : 0 ≤ Lambda)
    (hKm : Measurable (fun z : ℝ × Space d × Space d =>
      K z.1 z.2.1 z.2.2))
    (hK : ∀ t x y, x ≠ y →
      K t x y ≤ ENNReal.ofReal
        (Lambda / ‖x - y‖ ^ ((d : ℝ) + 2 * s)))
    (G : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (hGnonneg : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → 0 ≤ G τ w)
    (hknonneg : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (0 : Space d → ℝ) ≤ᵐ[volume.restrict D] (k τ : Space d → ℝ))
    (hinitial : (fun _ => c) ≤ᵐ[volume.restrict D]
      (h a : Space d → ℝ))
    (hweak : ∀ (η : ℝ → ℝ) (_hη : ContDiff ℝ ∞ η)
      (_hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (h τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => u (τ, x)) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ * G τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (k τ)
            (HsZero.toL2Domain s D w))) :
    (∀ t ∈ Icc a b,
      (fun _ : Space d => c) ≤ᵐ[volume.restrict D]
        (h t : Space d → ℝ)) ∧
      (fun _ : SpaceTime d => c) ≤ᵐ[
        (volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)] u := by
  let uConst : SpaceTime d → ℝ := fun _ => c
  let hConst : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ =>
    boundedDomainConstantL2 D hDbounded c
  let Gzero : Lp (HsZero d s D →L[ℝ] ℝ) 2
      (volume.restrict (Ioo a b)) := 0
  let kzero : ℝ → Lp ℝ 2 (volume.restrict D) := fun _ => 0
  have hconstData := boundedConstant_physicalData hd s a b hs0 D hDbounded c
  have hconstTrace := boundedConstant_trace D hDbounded c a b
  have huConstMeas : AEStronglyMeasurable uConst
      ((volume : Measure (SpaceTime d)).restrict
        (Ioo a b ×ˢ (Set.univ : Set (Space d)))) := by
    simpa [uConst] using hconstData.1
  have huConstL2 : MemLp uConst 2
      ((volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D)) := by
    simpa [uConst] using hconstData.2.1
  have huConstEnergy : (∫⁻ τ in Ioo a b,
      fractionalEnergy s D univ (fun x => uConst (τ, x))) < (∞ : ℝ≥0∞) := by
    simpa [uConst] using hconstData.2.2.2.1
  have huConstTail : (∫⁻ τ in Ioo a b,
      weightedTailNorm s (fun x => uConst (τ, x))) < (∞ : ℝ≥0∞) := by
    simpa [uConst] using hconstData.2.2.2.2
  have hConstContinuous : ContinuousOn hConst (Icc a b) := by
    simpa [hConst] using hconstTrace.1
  have hConstTraceAE : ∀ᵐ τ ∂(volume.restrict (Ioo a b)),
      (hConst τ : Space d → ℝ) =ᵐ[volume.restrict D] (fun _ => c) := by
    exact Filter.Eventually.of_forall hconstTrace.2
  have hConstInitial : (hConst a : Space d → ℝ) ≤ᵐ[volume.restrict D]
      (h a : Space d → ℝ) := by
    filter_upwards [hconstTrace.2 a, hinitial] with x hcx hx
    exact hcx.le.trans hx
  have hGzero : (Gzero : ℝ → (HsZero d s D →L[ℝ] ℝ)) =ᵐ[
      volume.restrict (Ioo a b)] 0 := by
    exact Lp.coeFn_zero (E := HsZero d s D →L[ℝ] ℝ) (p := 2)
      (μ := volume.restrict (Ioo a b))
  have hGorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      ∀ w : HsZero d s D,
        (0 : Space d → ℝ) ≤ᵐ[volume]
          Hs.toL2 s (w : Hs d s) → Gzero τ w ≤ G τ w := by
    filter_upwards [hGnonneg, hGzero] with τ hτ hτzero
    intro w hw
    have hz : Gzero τ w = 0 :=
      congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F w) hτzero
    exact hz.le.trans (hτ w hw)
  have hzeroSpatial : ((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[
      volume.restrict D] 0 := by
    exact Lp.coeFn_zero (E := ℝ) (p := 2)
      (μ := volume.restrict D)
  have hKorder : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      (kzero τ : Space d → ℝ) ≤ᵐ[volume.restrict D]
        (k τ : Space d → ℝ) := by
    filter_upwards [hknonneg] with τ hτ
    have hτzero : (kzero τ : Space d → ℝ) =ᵐ[volume.restrict D] 0 := by
      simpa [kzero] using hzeroSpatial
    filter_upwards [hτzero, hτ] with x hz hx
    rw [hz]
    exact hx
  have hkzero : Integrable kzero (volume.restrict (Ioo a b)) := by
    exact integrable_zero ℝ (Lp ℝ 2 (volume.restrict D)) _
  have hweakConst : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
      (hc : HasCompactSupport η), tsupport η ⊆ Ioo a b →
      ∀ w : HsZero d s D,
        -(∫ τ in Ioo a b, deriv η τ *
          (energyTriple hd s hs0 hs1 D hD).pivot (hConst τ) w) +
          (∫ τ in Ioo a b, η τ * energyForm K τ
            (fun x => uConst (τ, x)) (energyTestRep w)) =
        (∫ τ in Ioo a b, η τ * Gzero τ w) +
          (∫ τ in Ioo a b, η τ * inner ℝ (kzero τ)
            (HsZero.toL2Domain s D w)) := by
    intro η hη hc hηI w
    have hlaw := boundedConstant_zeroSource_tensorEquation
      hd s a b hs0 hs1 hab D hD hDbounded c K η hη hc hηI w
    simpa [uConst, hConst, Gzero, kzero] using hlaw
  have hcompare := orderedPhysical_dualL1_comparison
    hd s a b hs0 hs1 hab D hD uConst u huConstMeas hu huConstL2 huL2
    huConstEnergy huEnergy huConstTail huTail hExterior hConst h hConstContinuous
    hcont hConstTraceAE htrace hLambda hKm hK Gzero G kzero k hkzero hk
    hGorder hKorder hConstInitial hweakConst hweak
  rcases hcompare with ⟨htraceOrder, hspaceOrder⟩
  refine ⟨?_, hspaceOrder⟩
  intro t ht
  have htraceT := htraceOrder t ht
  filter_upwards [hconstTrace.2 t, htraceT] with x hcx hx
  exact hcx.symm.le.trans hx

end MathLeanDirichletHeatKernelBounds.Internal.Variational
