/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.IntermediateTailL2Closure
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedL2Embedding
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.MixedNormAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.SpacetimeLpAffine
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderOscillationScaling
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.OrdinaryTailAffineData
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakTailL2
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakExtendedTailL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed half-scale data producer for the modified-level local estimate.
The output is derived from the original homogeneous weak equation and its
original extended p-tail; no rescaled estimate is an input. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Interval

private theorem halfScale_interval_subset {s r : ℝ} (hs : 0 < s) (hr : 0 ≤ r) (hr₁ : r ≤ 1) :
    backwardInterval s 0 r ⊆ Ioo (-1) 0 := by
  apply Ioo_subset_Ioo _ le_rfl
  rw [zero_sub, neg_le_neg_iff]
  exact Real.rpow_le_one hr hr₁ (by positivity)

private theorem halfScale_solution_data
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ} (hs : 0 < s) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (Metric.ball (0 : Space d) (16 / 7)) u 0)
    (hn : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))), 0 ≤ u z)
    {p : ℝ≥0∞} (hp : 2 ≤ p)
    (htail : tailTimeNorm p (Ioo (-1 : ℝ) 0) s (8 / 7) (0 : Space d) u < ∞) :
    let R : ℝ := 1 / 2
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let P := spacetimeAffine 0 (0 : Space d) R s (by positivity) O
    let uHalf : SpaceTime d → ℝ := fun z => u (P z)
    let Khalf := rescaleKernel K s 0 0 R (by positivity) O
    IsEllipticKernel s lambda Lambda Khalf ∧
    IsWeakSolution s Khalf (Ioo (-1) 0) (Metric.ball (0 : Space d) (16 / 7)) uHalf 0 ∧
    (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (univ : Set (Space d))), 0 ≤ uHalf z) ∧
    tailTimeNorm 2 (Ioo (-1) 0) s (8 / 7) (0 : Space d) uHalf < ∞ := by
  intro R O P uHalf Khalf
  have hR : 0 < R := by dsimp [R]; norm_num
  let I := backwardInterval s 0 R
  let J := Ioo (-1 : ℝ) 0
  let B := Metric.ball (0 : Space d) (8 / 7)
  let T := timeAffine 0 R s hR
  let S := spatialAffine 0 R hR O
  have hIJ : I ⊆ J := halfScale_interval_subset hs hR.le (by norm_num [R])
  have hWeak := IsWeakSolution.restrict s K J I (Metric.ball 0 (16 / 7)) B u 0
    hu isOpen_Ioo hIJ Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
  have hTime : T ⁻¹' I = J := timeAffine_preimage_backwardInterval 0 R s hR
  have hBall : S ⁻¹' B = Metric.ball (0 : Space d) (16 / 7) := by
    have hRadius : R * (16 / 7 : ℝ) = 8 / 7 := by norm_num [R]
    simpa only [S, B, spatialAffine_apply, map_zero, smul_zero, add_zero, hRadius] using
      spatialAffine_preimage_ball (0 : Space d) R hR O 0 (16 / 7)
  have hRescaled := IsWeakSolution.rescale hd s hs K I B u 0 hWeak
    0 (0 : Space d) R 1 hR one_pos O
  change IsWeakSolution s Khalf (T ⁻¹' I) (S ⁻¹' B) (fun z => (1 : ℝ)⁻¹ * u (P z)) _
    at hRescaled
  rw [hTime, hBall] at hRescaled
  have hUnit : IsWeakSolution s Khalf J (Metric.ball 0 (16 / 7)) uHalf 0 := by
    simpa only [uHalf, inv_one, one_mul, Pi.zero_apply, mul_zero, Pi.zero_def] using hRescaled
  have hPre : P ⁻¹' (I ×ˢ (univ : Set (Space d))) = J ×ˢ univ := by
    change (T ⁻¹' I) ×ˢ (S ⁻¹' (univ : Set (Space d))) = _
    rw [hTime, preimage_univ]
  have hNonneg := spacetimeAffine_ae_pull 0 (0 : Space d) R s hR O (I ×ˢ univ)
    (ae_mono (Measure.restrict_mono (prod_mono_left hIJ) le_rfl) hn)
  change ∀ᵐ z ∂volume.restrict (P ⁻¹' (I ×ˢ univ)), 0 ≤ uHalf z at hNonneg
  rw [hPre] at hNonneg
  have huI := hu.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono_left hIJ) le_rfl)
  have hTail := publicWeak_physical_tailTimeNorm_two_lt_top hd hs (-1) 0 (0 : Space d)
    (16 / 7) (by norm_num) K u 0 hu p hp
    (by simpa only [show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using htail) 0 (4 / 7) (by norm_num)
  have hTailI : tailTimeNorm 2 I s (4 / 7) (0 : Space d) u < ∞ :=
    (eLpNorm_mono_measure _ (Measure.restrict_mono_set volume hIJ)).trans_lt hTail
  have hScale := ordinary_tail_time_norm_affine hd hs 2 0 (0 : Space d) hR O
    (show 0 < (8 / 7 : ℝ) by norm_num) u huI
  change tailTimeNorm 2 J s (8 / 7) (0 : Space d) uHalf = _ at hScale
  have hRadius : R * (8 / 7 : ℝ) = 4 / 7 := by norm_num [R]
  rw [hScale, hRadius]
  exact ⟨IsEllipticKernel.rescale hK 0 0 R hR O, hUnit, hNonneg,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hTailI⟩

private theorem halfScale_square_mass {d : ℕ} {s R r : ℝ} (hs : 0 < s) (hR : 0 < R)
    (hr : 0 < r) (hRr : R * r ≤ 1) (O : Space d ≃ₗᵢ[ℝ] Space d) (u : SpaceTime d → ℝ)
    (hu : Integrable (fun z => u z ^ 2)
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1))) :
    let P := spacetimeAffine 0 (0 : Space d) R s hR O
    let Q := Ioo (-(r ^ (2 * s))) 0 ×ˢ Metric.ball (0 : Space d) r
    Integrable (fun z => (u (P z)) ^ 2) (volume.restrict Q) ∧
    (∫ z in Q, u (P z) ^ 2) ≤ R ^ (-((d : ℝ) + 2 * s)) *
      ∫ z in Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1, u z ^ 2 := by
  intro P Q
  let Qphys := centeredCylinder s (univ : Set (Space d)) 0 0 (R * r)
  have hSub : Qphys ⊆ Ioo (-1 : ℝ) 0 ×ˢ Metric.ball (0 : Space d) 1 := by
    simpa only [Qphys, centeredCylinder, univ_inter] using
      prod_mono (halfScale_interval_subset hs (mul_nonneg hR.le hr.le) hRr)
        (Metric.ball_subset_ball (x := (0 : Space d)) hRr)
  have hPre : P ⁻¹' Qphys = Q := by
    simpa only [P, Qphys, Q, centeredCylinder, backwardInterval, zero_sub, univ_inter] using
      spacetimeAffine_preimage_centeredCylinder_mul_radius 0 (0 : Space d) R s hR O hr
  have hMeas : MeasurableSet Qphys := by
    simpa only [Qphys, centeredCylinder, backwardInterval, univ_inter] using
      (measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet :
        MeasurableSet (Ioo (0 - (R * r) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (R * r)))
  have huPhys := hu.mono_measure (Measure.restrict_mono hSub le_rfl)
  have hMap := spacetimeAffine_map_restrict 0 (0 : Space d) R s hR O Qphys hMeas
  change Measure.map P (volume.restrict (P ⁻¹' Qphys)) = _ at hMap
  have hInt : Integrable (fun z => u z ^ 2) (Measure.map P (volume.restrict (P ⁻¹' Qphys))) := by
    rw [hMap]
    exact huPhys.smul_measure ENNReal.ofReal_ne_top
  refine ⟨?_, ?_⟩
  · simpa only [hPre, Function.comp_def] using hInt.comp_measurable P.continuous.measurable
  · have hScale := spacetimeAffine_integral_restrict_of_aestronglyMeasurable 0 (0 : Space d)
      (s := s) hR O hMeas huPhys.aestronglyMeasurable
    change (∫ z in P ⁻¹' Qphys, u (P z) ^ 2) = _ at hScale
    rw [hPre, ← Real.rpow_neg hR.le] at hScale
    exact hScale.le.trans (mul_le_mul_of_nonneg_left
      (integral_mono_measure (Measure.restrict_mono hSub le_rfl)
        (Eventually.of_forall fun _ => sq_nonneg _) hu) (Real.rpow_nonneg hR.le _))

/-- The exact fixed half-scale local data used to remove the annular mixed
norm from the later modified-level bound. The constant is chosen before the
kernel, solution, and original tail exponent. -/
theorem publicWeak_halfScale_tail_local_data_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ)) :
    ∀ (lambda Lambda : ℝ), 0 < lambda → lambda ≤ Lambda →
      ∃ Cdata : ℝ, 0 < Cdata ∧
        ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
          ∀ (u : SpaceTime d → ℝ),
            IsWeakSolution s K (Ioo (-1) 0)
              (Metric.ball (0 : Space d) (16 / 7)) u (fun _ => 0) →
            (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
              (Ioo (-1 : ℝ) 0 ×ˢ (Set.univ : Set (Space d))), 0 ≤ u z) →
            ∀ (pTail : ℝ≥0∞), 2 ≤ pTail →
              tailTimeNorm pTail (Ioo (-1) 0) s (8 / 7)
                (0 : Space d) u < ⊤ →
              let R : ℝ := 1 / 2
              let O : Space d ≃ₗᵢ[ℝ] Space d :=
                LinearIsometryEquiv.refl ℝ (Space d)
              let P : SpaceTime d ≃ₜ SpaceTime d :=
                spacetimeAffine 0 (0 : Space d) R s (by positivity) O
              let uHalf : SpaceTime d → ℝ := fun z => u (P z)
              let Khalf : Kernel d := rescaleKernel K s 0 0 R (by positivity) O
              let Iunit : Set ℝ := Ioo (-1) 0
              let Bunit : Set (Space d) := Metric.ball (0 : Space d) 1
              let Qunit : Set (SpaceTime d) := Iunit ×ˢ Bunit
              let A : ℝ := ∫ z in Qunit, u z ^ 2
              let tailHalf : ℝ → ℝ := fun t =>
                (tail s (1 / 2) (0 : Space d) u t).toReal
              let T : ℝ := ∫ t in Iunit, tailHalf t
              let Ihalf : Set ℝ := Ioo (-(R ^ (2 * s))) 0
              let BparentHalf : Set (Space d) :=
                Metric.ball (0 : Space d) (1 / 2)
              let _QparentHalf : Set (SpaceTime d) := Ihalf ×ˢ BparentHalf
              let IthreeQuartersUnit : Set ℝ :=
                Ioo (-(3 / 4 : ℝ) ^ (2 * s)) 0
              let BthreeQuartersUnit : Set (Space d) :=
                Metric.ball (0 : Space d) (3 / 4)
              let QthreeQuartersUnit : Set (SpaceTime d) :=
                IthreeQuartersUnit ×ˢ BthreeQuartersUnit
              let Ahalf : ℝ := ∫ z in QthreeQuartersUnit, uHalf z ^ 2
              let Thalf : ℝ := ∫ t in Iunit,
                (tail s 1 (0 : Space d) uHalf t).toReal
              let IinnerUnit : Set ℝ := Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0
              let BinnerUnit : Set (Space d) :=
                Metric.ball (0 : Space d) (1 / 2)
              let QinnerUnit : Set (SpaceTime d) := IinnerUnit ×ˢ BinnerUnit
              let Iquarter : Set ℝ := Ioo (-(1 / 4 : ℝ) ^ (2 * s)) 0
              let Bquarter : Set (Space d) :=
                Metric.ball (0 : Space d) (1 / 4)
              let Qquarter : Set (SpaceTime d) := Iquarter ×ˢ Bquarter
              Integrable (fun z : SpaceTime d => u z ^ 2)
                  (volume.restrict Qunit) ∧
              (∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
                tail s (1 / 2) (0 : Space d) u t < ⊤) ∧
              MemLp tailHalf 2 (volume.restrict Iunit) ∧
              Integrable tailHalf (volume.restrict Iunit) ∧
              0 ≤ A ∧ 0 ≤ T ∧
              IsEllipticKernel s lambda Lambda Khalf ∧
              IsWeakSolution s Khalf Iunit (Metric.ball (0 : Space d) (16 / 7))
                uHalf (fun _ => 0) ∧
              (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
                (Iunit ×ˢ (Set.univ : Set (Space d))), 0 ≤ uHalf z) ∧
              tailTimeNorm 2 Iunit s (8 / 7) (0 : Space d) uHalf < ⊤ ∧
              mixedLpNorm ∞ 2 Iunit Bunit uHalf < ⊤ ∧
              mixedLpNorm ∞ 2 Iunit Bunit uHalf ≤
                ENNReal.ofReal (Cdata * (Real.sqrt A + T)) ∧
              Integrable (fun z : SpaceTime d => uHalf z ^ 2)
                (volume.restrict QthreeQuartersUnit) ∧
              0 ≤ Ahalf ∧ Ahalf ≤ Cdata * A ∧
              Integrable (fun t : ℝ =>
                (tail s 1 (0 : Space d) uHalf t).toReal)
                  (volume.restrict Iunit) ∧
              (∀ᵐ t ∂(volume : Measure ℝ).restrict Iunit,
                tail s 1 (0 : Space d) uHalf t < ⊤) ∧
              0 ≤ Thalf ∧ Thalf ≤ Cdata * T ∧
              eLpNorm uHalf ∞ (volume.restrict QinnerUnit) =
                eLpNorm u ∞ (volume.restrict Qquarter) := by
  intro lambda Lambda hlambda hLambda
  obtain ⟨Cunit, hCunit, hunitClosure⟩ :=
    publicWeak_intermediateTail_l2_closure_exists hd hs0 hs1 hds lambda Lambda hlambda hLambda
  let R : ℝ := 1 / 2
  have hR : 0 < R := by dsimp [R]; norm_num
  let cN : ℝ := R ^ (-(d : ℝ) / 2)
  let cA : ℝ := R ^ (-((d : ℝ) + 2 * s))
  let cT : ℝ := R ^ (-2 * s)
  let Cdata := Cunit * cN + cA + cT + 1
  have hcN : 0 ≤ cN := Real.rpow_nonneg hR.le _
  have hcA : 0 ≤ cA := Real.rpow_nonneg hR.le _
  have hcT : 0 ≤ cT := Real.rpow_nonneg hR.le _
  have hCdata : 0 < Cdata := by dsimp [Cdata]; positivity
  have hCoeffN : cN * Cunit ≤ Cdata := by dsimp [Cdata]; nlinarith only [hcA, hcT]
  have hCoeffA : cA ≤ Cdata := by dsimp [Cdata]; linarith only [mul_nonneg hCunit.le hcN, hcT]
  have hCoeffT : cT ≤ Cdata := by dsimp [Cdata]; linarith only [mul_nonneg hCunit.le hcN, hcA]
  refine ⟨Cdata, hCdata, ?_⟩
  intro K hK u hweak hnonneg pTail hpTail htail
  obtain ⟨hAint, hTailAE, hTailMem, hTInt, hAnonneg, hTnonneg, _, _, hNorigBound⟩ :=
    hunitClosure K hK u hweak hnonneg pTail hpTail htail
  obtain ⟨hKhalf, hUnitWeak, hnonnegHalf, hTailTwo⟩ :=
    halfScale_solution_data hd hs0 hK hweak hnonneg hpTail htail
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let P := spacetimeAffine 0 (0 : Space d) R s hR O
  let uHalf : SpaceTime d → ℝ := fun z => u (P z)
  let J := Ioo (-1 : ℝ) 0
  let I := backwardInterval s 0 R
  let B := Metric.ball (0 : Space d) R
  let A := ∫ z in J ×ˢ Metric.ball (0 : Space d) 1, u z ^ 2
  let tailReal : ℝ → ℝ := fun t => (tail s (1 / 2) (0 : Space d) u t).toReal
  let T := ∫ t in J, tailReal t
  have hIJ : I ⊆ J := halfScale_interval_subset hs0 hR.le (by norm_num [R])
  have huI : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hweak.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono_left hIJ) le_rfl)
  have huB := huI.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ B)) le_rfl)
  have hScale : mixedLpNorm ∞ 2 (timeAffine 0 R s hR ⁻¹' I)
      (spatialAffine 0 R hR O ⁻¹' B) uHalf =
      ENNReal.ofReal cN * mixedLpNorm ∞ 2 I B u :=
    mixedLpNorm_top_two_affine 0 (0 : Space d) (s := s) hR O
      measurableSet_Ioo Metric.isOpen_ball.measurableSet huB
  have hBall : spatialAffine 0 R hR O ⁻¹' B = Metric.ball (0 : Space d) 1 := by
    simpa only [B, spatialAffine_apply, map_zero, smul_zero, add_zero, mul_one] using
      spatialAffine_preimage_ball (0 : Space d) R hR O 0 1
  have hTime : timeAffine 0 R s hR ⁻¹' I = J := timeAffine_preimage_backwardInterval 0 R s hR
  rw [hTime, hBall] at hScale
  have hNunitBound : mixedLpNorm ∞ 2 J (Metric.ball (0 : Space d) 1) uHalf ≤
      ENNReal.ofReal (Cdata * (Real.sqrt A + T)) := by
    have hOrig : mixedLpNorm ∞ 2 I B u ≤ ENNReal.ofReal (Cunit * (Real.sqrt A + T)) := by
      simpa only [I, B, R, backwardInterval, zero_sub, A, T, J, tailReal] using hNorigBound
    rw [hScale]
    refine (mul_le_mul_of_nonneg_left hOrig bot_le).trans ?_
    rw [← ENNReal.ofReal_mul hcN, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCoeffN
      (add_nonneg (Real.sqrt_nonneg _) hTnonneg))
  obtain ⟨hMassInt, hMassLe⟩ := halfScale_square_mass hs0 hR
    (show 0 < (3 / 4 : ℝ) by norm_num) (by norm_num [R]) O u hAint
  have hMassBound := hMassLe.trans (mul_le_mul_of_nonneg_right hCoeffA hAnonneg)
  have hMass0 : 0 ≤ ∫ z in Ioo (-(3 / 4 : ℝ) ^ (2 * s)) 0 ×ˢ
      Metric.ball (0 : Space d) (3 / 4), uHalf z ^ 2 := integral_nonneg (fun _ => sq_nonneg _)
  obtain ⟨hUnitTailAE, hUnitTailMem⟩ := publicWeak_physical_ordinaryTail_memLp_two
    hd hs0 (-1) 0 0 (16 / 7) (by norm_num) _ uHalf 0 hUnitWeak 2 le_rfl
    (by simpa only [show (16 / 7 : ℝ) / 2 = 8 / 7 by norm_num] using hTailTwo) 0 1 one_pos
  have hUnitTailInt := hUnitTailMem.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hTailI : ∀ᵐ t ∂volume.restrict I, tail s (1 / 2) (0 : Space d) u t < ∞ :=
    ae_mono (Measure.restrict_mono hIJ le_rfl) hTailAE
  have hTIntI : Integrable tailReal (volume.restrict I) :=
    hTInt.mono_measure (Measure.restrict_mono hIJ le_rfl)
  have hTailScale := ordinary_tail_time_integral_affine hd hs0 0 (0 : Space d) hR O
    (ρ := 1) one_pos u huI
    (by simpa only [mul_one, R, I] using hTailI) hUnitTailAE
    (by simpa only [mul_one, R, I, tailReal] using hTIntI) hUnitTailInt
  have hTle : (∫ t in I, tailReal t) ≤ T :=
    integral_mono_measure (Measure.restrict_mono hIJ le_rfl)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hTInt
  have hTbound : (∫ t in J, (tail s 1 (0 : Space d) uHalf t).toReal) ≤ Cdata * T := by
    change (∫ t in J, (tail s 1 (0 : Space d) uHalf t).toReal) = _ at hTailScale
    rw [hTailScale]
    exact (mul_le_mul_of_nonneg_left
      (by simpa only [mul_one, R, tailReal, I] using hTle) hcT).trans
      (mul_le_mul_of_nonneg_right hCoeffT hTnonneg)
  let Qquarter := centeredCylinder s (univ : Set (Space d)) 0 0 (1 / 4)
  have hQquarterSub : Qquarter ⊆ J ×ˢ univ :=
    prod_mono (halfScale_interval_subset hs0 (by norm_num) (by norm_num)) (subset_univ _)
  have hQuarterMeas : MeasurableSet Qquarter :=
    measurableSet_Ioo.prod (MeasurableSet.univ.inter Metric.isOpen_ball.measurableSet)
  have hQuarterNorm := spacetime_eLpNorm_affine_of_aestronglyMeasurable 0 (0 : Space d)
    (s := s) hR O hQuarterMeas
    (hweak.2.2.2.1.mono_measure (Measure.restrict_mono hQquarterSub le_rfl)) ∞
  have hPre : P ⁻¹' Qquarter =
      Ioo (-(1 / 2 : ℝ) ^ (2 * s)) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2) := by
    have hRadius : R * (1 / 2 : ℝ) = 1 / 4 := by norm_num [R]
    simpa only [P, Qquarter, centeredCylinder, backwardInterval, zero_sub, univ_inter,
      hRadius] using
      spacetimeAffine_preimage_centeredCylinder_mul_radius 0 (0 : Space d) R s hR O
        (ρ := 1 / 2) (by norm_num)
  change eLpNorm uHalf ∞ (volume.restrict (P ⁻¹' Qquarter)) = _ at hQuarterNorm
  rw [hPre, invExponent_top, ENNReal.rpow_zero, one_mul] at hQuarterNorm
  exact ⟨hAint, hTailAE, hTailMem, hTInt, hAnonneg, hTnonneg,
    hKhalf, hUnitWeak, hnonnegHalf, hTailTwo, hNunitBound.trans_lt ENNReal.ofReal_lt_top,
    hNunitBound, hMassInt, hMass0, hMassBound, hUnitTailInt, hUnitTailAE,
    integral_nonneg (fun _ => ENNReal.toReal_nonneg), hTbound,
    by
      simpa only [Qquarter, centeredCylinder, backwardInterval, zero_sub, univ_inter] using
        hQuarterNorm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
