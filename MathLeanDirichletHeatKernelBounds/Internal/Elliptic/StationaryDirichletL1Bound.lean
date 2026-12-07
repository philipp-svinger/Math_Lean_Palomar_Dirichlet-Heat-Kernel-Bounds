/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActualLpInterpolation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitL1LocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! Linear local boundedness for the actual stationary Dirichlet replacement
used in the boundary Morrey argument. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

private theorem stationary_unit_strip_l1_toReal {d : ℕ} (v : Space d → ℝ)
    (hv : IntegrableOn v (ball (0 : Space d) 1) volume) :
    (eLpNorm (fun z : SpaceTime d => v z.2) 1
      (volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1))).toReal =
      ∫ y in ball (0 : Space d) 1, |v y| := by
  let μ : Measure ℝ := volume.restrict (Ioo (-1) 0)
  let ν : Measure (Space d) := volume.restrict (ball 0 1)
  have hμ : μ univ = 1 := by
    simp only [μ, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
    norm_num
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  have hv' : Integrable v ν := hv
  have hInt : Integrable (fun z : SpaceTime d => v z.2) (μ.prod ν) := hv'.comp_snd μ
  rw [spacetime_restrict_eq_prod]
  change (eLpNorm (fun z : SpaceTime d => v z.2) 1 (μ.prod ν)).toReal = _
  rw [eLpNorm_one_eq_lintegral_eNorm hInt.aestronglyMeasurable]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hInt.abs (Eventually.of_forall fun _ => abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => abs_nonneg _), integral_prod _ hInt.abs]
  change (∫ _ : ℝ, (∫ y, |v y| ∂ν) ∂μ) = ∫ y, |v y| ∂ν
  rw [integral_const, Measure.real_def, hμ, ENNReal.toReal_one, one_smul]

/-- The signed unit-ball estimate uses the actual local spatial L¹ mass and
the ordinary tail. It applies to every global-energy harmonic replacement
without an assumption of continuity. -/
theorem stationary_harmonic_dirichlet_unit_l1_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ v : Space d → ℝ, MemHs s v →
        v =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω)] 0 →
        (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
          energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ᵐ y ∂(volume.restrict (ball (0 : Space d) (1 / 2))),
          |v y| ≤ C * ((∫ x in ball (0 : Space d) 1, |v x|) +
            (tail s (1 / 2) 0 (fun z : SpaceTime d => v z.2) 0).toReal) := by
  have hGap : 2 * s * invExponent ∞ + (d : ℝ) * invExponent ∞ < 2 * s := by
    simpa only [invExponent_top, mul_zero, add_zero] using (mul_pos (by norm_num : (0 : ℝ) < 2) hs)
  obtain ⟨C, hC, hBound⟩ := Interior.publicWeak_unit_L1_local_bound hd hs hs₁ hds
    ∞ ∞ 1 1 (by simp) (by simp) hGap lower upper hlower hupper
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ K hK v hv hvZero hForm
  let I := Ioo (-1 : ℝ) 0
  let B := ball (0 : Space d) 1
  let U := fun z : SpaceTime d => v z.2
  let T := (tail s (1 / 2) 0 U 0).toReal
  have hvWeak : IsWeakSolution s (fun _ => K) I (Ω ∩ B) U 0 :=
    stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper
      K hK (Ω ∩ B) (hΩ.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)
      v hv hForm (-1) 0 (by norm_num)
  have hZero : U =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    rw [spacetime_restrict_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae hvZero
  obtain ⟨A, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hWFin := (hWeight v hv.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.1.eLpNorm_lt_top)
  have hTFin := tail_lt_top_of_weightedTailNorm_lt_top hd s hs hWFin (0 : Space d)
    (1 / 2) (by norm_num)
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hTail : ∀ᵐ t ∂volume.restrict I, tail s (1 / 2) 0 U t ≤ ENNReal.ofReal T := by
    apply Eventually.of_forall
    intro t
    exact le_of_eq (ENNReal.ofReal_toReal hTFin.ne).symm
  have hf : mixedLpNorm ∞ ∞ I (Ω ∩ B) (0 : SpaceTime d → ℝ) ≤ ENNReal.ofReal T := by
    simp [mixedLpNorm]
  have hEst := hBound Ω hΩ (fun _ => K) hK U 0 hvWeak hZero T hT hf hTail
  have hLocal : IntegrableOn v B volume := weightedTailNorm_integrableOn_ball
    hd s hs hv.1.aemeasurable hWFin 0 1 (by norm_num)
  rw [stationary_unit_strip_l1_toReal v hLocal] at hEst
  let H := C * ((∫ x in B, |v x|) + T)
  have hH : 0 ≤ H := mul_nonneg (zero_le_one.trans hC)
    (add_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _) hT)
  have hFin := hEst.trans_lt ENNReal.ofReal_lt_top
  have hReal := (ENNReal.toReal_le_toReal hFin.ne ENNReal.ofReal_ne_top).mpr hEst
  rw [ENNReal.toReal_ofReal hH] at hReal
  have hAE := (Interior.ae_abs_le_eLpNorm_top_toReal _ U hFin).mono fun _ hz => hz.trans hReal
  have hJ : -(1 / 2 : ℝ) ^ (2 * s) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  exact ae_spatial_of_stationary_ae_on_cylinder hJ _ (p := fun x => |v x| ≤ H) hAE

/-- The same linear local estimate with a single weighted full-space datum.
The result is for the original measurable profile. -/
theorem stationary_harmonic_dirichlet_unit_weighted_bound_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω →
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ v : Space d → ℝ, MemHs s v →
        v =ᵐ[volume.restrict (ball (0 : Space d) 1 \ Ω)] 0 →
        (∀ p : HsZero d s (Ω ∩ ball (0 : Space d) 1),
          energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
        ∀ᵐ y ∂(volume.restrict (ball (0 : Space d) (1 / 2))),
          |v y| ≤ C * (weightedTailNorm s v).toReal := by
  obtain ⟨C, hC, hLocal⟩ := stationary_harmonic_dirichlet_unit_l1_bound_exists
    hd hs hs₁ hds hlower hupper
  obtain ⟨A, hA, hCompare⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs
  let B := A * (1 / 2 : ℝ) ^ (-(d : ℝ))
  have hB : 0 ≤ B := mul_nonneg hA.le (Real.rpow_nonneg (by norm_num) _)
  refine ⟨C * (A + B), mul_pos (one_pos.trans_le hC) (add_pos_of_pos_of_nonneg hA hB), ?_⟩
  intro Ω hΩ K hK v hv hvZero hvForm
  obtain ⟨P, _, hWeight⟩ := weightedTailNorm_le_of_memLp_two hd hs
  have hFin := (hWeight v hv.1).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv.1.eLpNorm_lt_top)
  obtain ⟨_, hMass, hTail⟩ := hCompare v hv.1.aemeasurable hFin
  have hTail₀ := (hTail (0 : Space d) (by simp) (1 / 2) (by norm_num) (by norm_num)).2.1
  filter_upwards [hLocal Ω hΩ K hK v hv hvZero hvForm] with x hx
  refine hx.trans ?_
  calc
    _ ≤ C * (A * (weightedTailNorm s v).toReal + B * (weightedTailNorm s v).toReal) :=
      mul_le_mul_of_nonneg_left (add_le_add hMass hTail₀) (zero_le_one.trans hC)
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
