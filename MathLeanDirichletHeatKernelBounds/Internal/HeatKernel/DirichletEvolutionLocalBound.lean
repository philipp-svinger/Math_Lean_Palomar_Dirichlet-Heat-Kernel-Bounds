/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalL2LocalBound
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.MixedTailMassCauchy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailTimeL1Split
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded-domain homogeneous evolution has a local ambient L²-to-L∞ bound
from its uniform spatial L² energy bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open scoped ENNReal

private theorem dirichlet_evolution_section_norm_two {I : Set ℝ} {R s M : ℝ}
    (hR : 0 < R) (hImeasure : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)))
    {F : ℝ → ℝ≥0∞} (hFstrong : AEStronglyMeasurable F (volume.restrict I))
    (hFbound : ∀ᵐ t ∂volume.restrict I, F t ≤ ENNReal.ofReal M) :
    eLpNorm F 2 (volume.restrict I) ≤ ENNReal.ofReal (R ^ s * M) := by
  have h := eLpNorm_le_of_ae_eNorm_bound (p := 2) hFstrong hFbound
  have hhalf : (volume : Measure ℝ) I ^ (1 / 2 : ℝ) = ENNReal.ofReal (R ^ s) := by
    rw [hImeasure, ENNReal.ofReal_rpow_of_nonneg
      (Real.rpow_nonneg hR.le _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [← Real.rpow_mul hR.le, show (2 * s) * (1 / 2 : ℝ) = s by ring]
  calc
    _ ≤ (volume : Measure ℝ) I ^ (1 / 2 : ℝ) * ENNReal.ofReal M := by
      simpa [ENNReal.smul_def, one_div, mul_comm] using h
    _ = ENNReal.ofReal (R ^ s) * ENNReal.ofReal M := by rw [hhalf]
    _ = ENNReal.ofReal (R ^ s * M) := by rw [ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]

/-- Uniform section energy controls both the full physical cap L² norm and
the actual ordinary tail, with the scale factors displayed explicitly. -/
theorem dirichlet_evolution_local_data
    {d : ℕ} {s : ℝ} (hs0 : 0 < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (η T t₀ R : ℝ) (x₀ : Space d) (hR : 0 < R)
    (hwindow : backwardInterval s t₀ R ⊆ Ioo η T)
    (u : SpaceTime d → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hu : AEStronglyMeasurable u
      (volume.restrict (Ioo η T ×ˢ (Set.univ : Set (Space d)))))
    (hzero : ∀ z, z.2 ∉ Ω → u z = 0)
    (hsections : ∀ t ∈ Ioo η T,
      MemLp (fun x => u (t, x)) 2 (volume.restrict Ω) ∧
        (eLpNorm (fun x => u (t, x)) 2 (volume.restrict Ω)).toReal ≤ M) :
    let I := backwardInterval s t₀ R
    let B := (R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M
    eLpNorm u 2 (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R)) ≤
        ENNReal.ofReal (R ^ s * M) ∧
      tailTimeNorm ∞ I s (R / 2) x₀ u ≤ ENNReal.ofReal B ∧
      ∀ᵐ t ∂volume.restrict I, tail s (R / 2) x₀ u t ≤ ENNReal.ofReal B := by
  dsimp only
  have hΩfinite : (volume : Measure (Space d)) Ω < ∞ := hΩbounded.measure_lt_top
  let I : Set ℝ := backwardInterval s t₀ R
  let μΩ : Measure (Space d) := volume.restrict Ω
  let μI : Measure ℝ := volume.restrict I
  let μQ : Measure (SpaceTime d) := volume.restrict (I ×ˢ ball x₀ R)
  let uModel : SpaceTime d → ℝ := hu.mk u
  have huModel : Measurable uModel := hu.measurable_mk
  have huModelEq : u =ᵐ[volume.restrict (Ioo η T ×ˢ (Set.univ : Set (Space d)))] uModel :=
    hu.ae_eq_mk
  have hIopen : IsOpen I := isOpen_Ioo
  have hIsub : I ⊆ Ioo η T := hwindow
  have hImeasure : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
    change (volume : Measure ℝ) (backwardInterval s t₀ R) = _
    rw [backwardInterval, Real.volume_Ioo]
    congr 1
    ring
  have huModelSlices : ∀ᵐ t ∂volume.restrict I,
      (fun x => u (t, x)) =ᵐ[volume.restrict Ω] (fun x => uModel (t, x)) := by
    have h := ae_slices_of_ae_spacetime_restrict
      (I := Ioo η T) (D := (Set.univ : Set (Space d))) huModelEq
    have h' : ∀ᵐ t ∂volume.restrict (Ioo η T),
        (fun x => u (t, x)) =ᵐ[volume.restrict Ω] (fun x => uModel (t, x)) := by
      filter_upwards [h] with t ht
      have ht' : (fun x => u (t, x)) =ᵐ[volume] (fun x => uModel (t, x)) := by
        change (fun x => u (t, x)) =ᵐ[volume.restrict (Set.univ : Set (Space d))] _ at ht
        simpa only [Measure.restrict_univ] using ht
      exact ae_restrict_of_ae ht'
    exact ae_restrict_of_ae_restrict_of_subset hIsub h'
  let F : ℝ → ℝ≥0∞ := fun t => eLpNorm (fun x => uModel (t, x)) 2 μΩ
  have hFmeas : Measurable F := by
    dsimp [F, μΩ]
    exact measurable_spatial_eLpNorm_two Ω uModel huModel
  have hFstrong : AEStronglyMeasurable F μI := hFmeas.aestronglyMeasurable
  have hFbound : ∀ᵐ t ∂μI, F t ≤ ENNReal.ofReal M := by
    filter_upwards [huModelSlices, ae_restrict_mem hIopen.measurableSet] with t hslice ht
    have hsec := hsections t (hIsub ht)
    have hnormEq : F t = eLpNorm (fun x => u (t, x)) 2 μΩ := by
      dsimp [F, μΩ]
      exact eLpNorm_congr_ae hslice.symm
    rw [hnormEq]
    have hfinite := hsec.1.eLpNorm_lt_top
    rw [← ENNReal.ofReal_toReal hfinite.ne]
    exact ENNReal.ofReal_le_ofReal hsec.2
  have hFsup : mixedLpNorm ∞ 2 I Ω uModel ≤ ENNReal.ofReal M := by
    change eLpNorm F ∞ μI ≤ ENNReal.ofReal M
    have h := eLpNorm_le_of_ae_eNorm_bound (p := ∞) hFstrong hFbound
    simpa [μI, ENNReal.smul_def] using h
  have hFtwo : mixedLpNorm 2 2 I Ω uModel ≤ ENNReal.ofReal (R ^ s * M) :=
    dirichlet_evolution_section_norm_two hR hImeasure hFstrong hFbound
  have huIΩ : u =ᵐ[volume.restrict (I ×ˢ Ω)] uModel :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIsub (Set.subset_univ Ω)) huModelEq
  have hFsupActual : mixedLpNorm ∞ 2 I Ω u ≤ ENNReal.ofReal M := by
    rw [mixedLpNorm_congr_ae ∞ 2 I Ω huIΩ]
    exact hFsup
  have hFsupFinite : mixedLpNorm ∞ 2 I Ω u < ∞ :=
    hFsupActual.trans_lt ENNReal.ofReal_lt_top
  have hFsupReal : (mixedLpNorm ∞ 2 I Ω u).toReal ≤ M := by
    calc
      _ ≤ (ENNReal.ofReal M).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hFsupActual
      _ = M := ENNReal.toReal_ofReal hM
  have hΩmeas : MeasurableSet Ω := hΩ.measurableSet
  have huIΩmeas : AEStronglyMeasurable u (volume.restrict (I ×ˢ Ω)) :=
    hu.mono_measure
      (Measure.restrict_mono_set _ (Set.prod_mono hIsub (Set.subset_univ Ω)))
  have hmass := mixedTailMass_spatialL1_bound
    hIopen.measurableSet hΩmeas hΩfinite u huIΩmeas hFsupFinite
  have huModelEqQ : u =ᵐ[μQ] (I ×ˢ Ω).indicator uModel := by
    have hEq := ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hIsub (Set.subset_univ (ball x₀ R))) huModelEq
    have hQmeas : MeasurableSet (I ×ˢ ball x₀ R) :=
      hIopen.measurableSet.prod measurableSet_ball
    filter_upwards [hEq, ae_restrict_mem hQmeas] with z hz hzQ
    have hzI : z.1 ∈ I := hzQ.1
    by_cases hzΩ : z.2 ∈ Ω
    · simp [hzI, hzΩ, hz]
    · simp [hzI, hzΩ, hzero z hzΩ]
  have hindicatorNorm : eLpNorm ((I ×ˢ Ω).indicator uModel) 2 volume =
      eLpNorm uModel 2 (volume.restrict (I ×ˢ Ω)) :=
    eLpNorm_indicator_eq_eLpNorm_restrict (hIopen.measurableSet.prod hΩmeas).nullMeasurableSet
  have hparentNorm : eLpNorm u 2 μQ ≤ ENNReal.ofReal (R ^ s * M) := by
    calc
      _ = eLpNorm ((I ×ˢ Ω).indicator uModel) 2 μQ := eLpNorm_congr_ae huModelEqQ
      _ ≤ eLpNorm ((I ×ˢ Ω).indicator uModel) 2 volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ = eLpNorm uModel 2 (volume.restrict (I ×ˢ Ω)) := hindicatorNorm
      _ = mixedLpNorm 2 2 I Ω uModel :=
        (mixedLpNorm_two_two_eq_prod I Ω uModel huModel).symm
      _ ≤ ENNReal.ofReal (R ^ s * M) := hFtwo
  have hParent : eLpNorm u 2
      (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R)) ≤
        ENNReal.ofReal (R ^ s * M) := by
    simpa only [μQ, I, centeredCylinder, univ_inter] using hparentNorm
  have htailheight : 0 ≤ (R / 2) ^ (-(d : ℝ)) *
      Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M := by positivity
  have htail : ∀ᵐ t ∂volume.restrict I,
      tail s (R / 2) x₀ u t ≤ ENNReal.ofReal
        ((R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M) := by
    filter_upwards [hmass] with t ht
    rcases ht with ⟨hmem2, hmassBound⟩
    let μΩ : Measure (Space d) := volume.restrict Ω
    let : IsFiniteMeasure μΩ :=
      MeasureTheory.isFiniteMeasure_restrict.mpr (ne_of_lt hΩfinite)
    have hmem1 : MemLp (fun x => u (t, x)) 1 μΩ := hmem2.mono_exponent (by norm_num)
    have hIntAbs : Integrable (fun y => |u (t, y)|) μΩ := by
      simpa only [Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hmem1).norm
    obtain ⟨S, hS⟩ := hΩbounded.subset_ball (0 : Space d)
    let Rbig : ℝ := max S 0 + ‖x₀‖ + R + 1
    have hRbig : 0 < Rbig := by dsimp [Rbig]; positivity
    have hΩball : Ω ⊆ ball x₀ Rbig := by
      intro y hy
      have hyS : ‖y‖ < S := by
        simpa only [mem_ball, dist_zero_right] using hS hy
      have hdist : ‖y - x₀‖ ≤ ‖y‖ + ‖x₀‖ := by
        calc
          ‖y - x₀‖ = ‖y + -x₀‖ := by rw [sub_eq_add_neg]
          _ ≤ ‖y‖ + ‖-x₀‖ := norm_add_le _ _
          _ = ‖y‖ + ‖x₀‖ := by rw [norm_neg]
      have hdist' : ‖y - x₀‖ < Rbig := by
        dsimp [Rbig]
        have hSle : S ≤ max S 0 := le_max_left _ _
        linarith
      simpa only [mem_ball, dist_eq_norm] using hdist'
    have hRbigHalf : R / 2 ≤ Rbig := by
      dsimp [Rbig]
      have hx : 0 ≤ ‖x₀‖ := norm_nonneg x₀
      have hmax : 0 ≤ max S 0 := le_max_right _ _
      linarith
    have htailOuter : tail s Rbig x₀ u t = 0 := by
      have hlinzero :
          (fun y => ENNReal.ofReal
            (|u (t, y)| / ‖y - x₀‖ ^ ((d : ℝ) + 2 * s))) =ᵐ[
              volume.restrict (ball x₀ Rbig)ᶜ] 0 := by
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
        have hyΩ : y ∉ Ω := by
          intro hyΩ
          exact hy (hΩball hyΩ)
        simp [hzero (t, y) hyΩ]
      unfold tail
      rw [lintegral_eq_zero_of_ae_eq_zero hlinzero]
      simp
    have hmassEq :
        (∫⁻ y in ball x₀ Rbig, ENNReal.ofReal |u (t, y)|) =
          ∫⁻ y in Ω, ENNReal.ofReal |u (t, y)| := by
      rw [← lintegral_indicator measurableSet_ball,
        ← lintegral_indicator hΩmeas]
      apply lintegral_congr_ae
      filter_upwards [] with y
      by_cases hy : y ∈ Ω
      · simp [hy, hΩball hy]
      · simp [hy, hzero (t, y) hy]
    have hlinMass :
        (∫⁻ y in Ω, ENNReal.ofReal |u (t, y)|) =
          ENNReal.ofReal (∫ y in Ω, |u (t, y)|) := by
      exact (ofReal_integral_eq_lintegral_ofReal hIntAbs
        (Filter.Eventually.of_forall fun y => abs_nonneg _)).symm
    have hsplit := tail_le_radius_split_add_ball_mass s (R / 2) Rbig
      hs0 (by positivity) hRbig hRbigHalf x₀ u t
    rw [htailOuter, mul_zero, zero_add, hmassEq, hlinMass] at hsplit
    have hmassReal := hmassBound.trans
      (mul_le_mul_of_nonneg_left hFsupReal (Real.sqrt_nonneg _))
    have htailBound : tail s (R / 2) x₀ u t ≤ ENNReal.ofReal
        ((R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M) := by
      calc
        _ ≤ ENNReal.ofReal ((R / 2) ^ (-(d : ℝ))) *
            ENNReal.ofReal (∫ y in Ω, |u (t, y)|) := hsplit
        _ = ENNReal.ofReal ((R / 2) ^ (-(d : ℝ)) *
            (∫ y in Ω, |u (t, y)|)) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
        _ ≤ ENNReal.ofReal ((R / 2) ^ (-(d : ℝ)) *
            (Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hmassReal
            (Real.rpow_nonneg (by positivity) _))
        _ = _ := by ring_nf
    exact htailBound
  have hLocalM : AEStronglyMeasurable u (volume.restrict (I ×ˢ (univ : Set (Space d)))) :=
    hu.mono_measure (Measure.restrict_mono (Set.prod_mono hIsub le_rfl) le_rfl)
  exact ⟨hParent, ordinaryTailTimeNorm_top_le_of_ae_bound I s (R / 2) x₀ u hLocalM
    _ htailheight htail, htail⟩

/-- Local ambient boundedness for a homogeneous bounded-domain Dirichlet
evolution, with the constant fixed before the kernel, solution, center, time,
and energy bound. -/
theorem dirichletEvolution_local_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩbounded : Bornology.IsBounded Ω)
    (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η T t₀ : ℝ) (x₀ : Space d) (K : Kernel d),
        IsEllipticKernel s lambda Lambda K →
        backwardInterval s t₀ R ⊆ Ioo η T →
        ∀ (u : SpaceTime d → ℝ) (M : ℝ),
          0 ≤ M →
          IsWeakSolution s K (Ioo η T) Ω u (fun _ => 0) →
          (∀ z, z.2 ∉ Ω → u z = 0) →
          (∀ t ∈ Ioo η T,
            MemLp (fun x => u (t, x)) 2 (volume.restrict Ω) ∧
              (eLpNorm (fun x => u (t, x)) 2 (volume.restrict Ω)).toReal ≤ M) →
          tailTimeNorm ∞ (backwardInterval s t₀ R) s (R / 2) x₀ u < ∞ ∧
          (∀ᵐ z ∂volume.restrict
            (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2)),
            |u z| ≤ C * M) := by
  obtain ⟨C₀, hC₀, hlocal⟩ :=
    publicWeak_physical_signed_L2_local_bound hd hs0 hs1 hds
      ∞ ∞ 1 1 (by simp) (by simp)
      (by
        simp only [invExponent_top, mul_zero, add_zero]
        linarith)
      lambda Lambda hlambda hLambda
  refine ⟨C₀ * (R ^ (-(d : ℝ) / 2 - s) * R ^ s +
      (R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal), ?_, ?_⟩
  · have hbase : 0 < R ^ (-(d : ℝ) / 2 - s) * R ^ s := by positivity
    have htail : 0 ≤ (R / 2) ^ (-(d : ℝ)) *
        Real.sqrt ((volume : Measure (Space d)) Ω).toReal := by positivity
    exact mul_pos (lt_of_lt_of_le (by norm_num) hC₀) (by linarith)
  intro η T t₀ x₀ K hK hwindow u M hM hweak hzero hsections
  let I := backwardInterval s t₀ R
  let D := Ω ∩ ball x₀ R
  have hIopen : IsOpen I := isOpen_Ioo
  have hIsub : I ⊆ Ioo η T := hwindow
  have hΩmeas := hΩ.measurableSet
  obtain ⟨hParent, hTailNorm, htail⟩ := dirichlet_evolution_local_data hs0 Ω hΩ hΩbounded
    η T t₀ R x₀ hR hwindow u M hM hweak.2.2.2.1 hzero hsections
  have hparentReal : (eLpNorm u 2
      (volume.restrict (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal ≤
        R ^ s * M := by
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hParent).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hR.le _) hM))
  have htailheight : 0 ≤ (R / 2) ^ (-(d : ℝ)) *
      Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M := by positivity
  refine ⟨hTailNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hDopen : IsOpen D := hΩ.inter isOpen_ball
  have hDsubset : D ⊆ Ω := inter_subset_left
  have hweakLocal := IsWeakSolution.restrict s K (Ioo η T) I Ω D u
    (fun _ => 0) hweak hIopen hIsub hDopen hDsubset
  have hzeroLocal : u =ᵐ[volume.restrict
      (I ×ˢ (ball x₀ R \ Ω))] 0 := by
    have hZeroSet : MeasurableSet (I ×ˢ (ball x₀ R \ Ω)) :=
      hIopen.measurableSet.prod (measurableSet_ball.diff hΩmeas)
    filter_upwards [ae_restrict_mem hZeroSet] with z hz
    exact hzero z hz.2.2
  have hsourceZero : mixedLpNorm ∞ ∞ I D (fun _ : SpaceTime d => 0) < ∞ := by
    simp [mixedLpNorm]
  have hlocalAE := hlocal Ω hΩ K hK t₀ x₀ R hR u (fun _ => 0)
    hweakLocal hzeroLocal
    ((R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M)
    htailheight hsourceZero htail
  have hlocalReduced : ∀ᵐ z ∂volume.restrict
      (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ (R / 2)),
      |u z| ≤ C₀ * (R ^ (-(d : ℝ) / 2 - s) *
        (eLpNorm u 2 (volume.restrict
          (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal +
        (R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M) := by
    filter_upwards [hlocalAE] with z hz
    have hZeroMixed : mixedLpNorm ∞ ∞ (backwardInterval s t₀ R) (Ω ∩ ball x₀ R)
        (fun _ : SpaceTime d => 0) = 0 := by simp [mixedLpNorm]
    simpa only [hZeroMixed, ENNReal.toReal_zero, mul_zero, add_zero, add_assoc] using hz
  filter_upwards [hlocalReduced] with z hz
  have hA : (eLpNorm u 2 (volume.restrict
      (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal ≤ R ^ s * M := hparentReal
  have hcoef : 0 ≤ R ^ (-(d : ℝ) / 2 - s) := Real.rpow_nonneg hR.le _
  have htailcoef : 0 ≤ (R / 2) ^ (-(d : ℝ)) *
      Real.sqrt ((volume : Measure (Space d)) Ω).toReal := by positivity
  have hbracket : R ^ (-(d : ℝ) / 2 - s) *
      (eLpNorm u 2 (volume.restrict
        (centeredCylinder s (Set.univ : Set (Space d)) t₀ x₀ R))).toReal +
      (R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M ≤
      (R ^ (-(d : ℝ) / 2 - s) * R ^ s +
        (R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal) * M := by
    calc
      _ ≤ R ^ (-(d : ℝ) / 2 - s) * (R ^ s * M) +
          (R / 2) ^ (-(d : ℝ)) * Real.sqrt ((volume : Measure (Space d)) Ω).toReal * M :=
        add_le_add (mul_le_mul_of_nonneg_left hA hcoef) le_rfl
      _ = _ := by ring
  have hfinal := mul_le_mul_of_nonneg_left hbracket ((zero_le_one : (0 : ℝ) ≤ 1).trans hC₀)
  change |u z| ≤ _ at hz
  exact hz.trans (by
    simpa [mul_assoc] using hfinal)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
