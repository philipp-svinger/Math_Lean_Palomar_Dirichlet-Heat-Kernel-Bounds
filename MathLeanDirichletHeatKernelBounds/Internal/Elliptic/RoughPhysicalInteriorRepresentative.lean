/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHolderBootstrap
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHolderShiftedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuantitativeWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PhysicalStationaryForcedMeanOscillation
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Physical interior Hölder representatives for raw bounded stationary
forced profiles, with the original local weak tests and physical tail. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set Variational
open scoped ENNReal

/-- A raw globally a.e.-measurable stationary forced weak solution has a
measurable representative that is Hölder continuous on a physical interior
ball. The weak equation is tested on every finite time interval, while the
height and forcing are measured on the original double ball. -/
theorem stationary_publicWeak_forced_physical_interior_holder_representative_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (α : ℝ) (hα : 0 < α) (hαmax : α < min (2 * s) 1) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (x₀ : Space d) (R : ℝ), 0 < R →
      ∀ (u f : Space d → ℝ), AEMeasurable u volume →
        MemLp f ⊤ (volume.restrict (ball x₀ (2 * R))) →
        (∀ a b : ℝ, a < b → IsWeakSolution s (fun _ : ℝ => K₀) (Ioo a b)
          (ball x₀ (2 * R)) (fun z => u z.2) (fun z => f z.2)) →
      ∀ M : ℝ, 0 ≤ M →
        (∀ᵐ y ∂volume.restrict (ball x₀ (2 * R)), |u y| ≤ M) →
      tail s R x₀ (fun z => u z.2) 0 < ⊤ ∧
        ∃ v : Space d → ℝ, Measurable v ∧ u =ᵐ[volume] v ∧
          ContinuousOn v (ball x₀ (ρ * R)) ∧
          ∀ x ∈ ball x₀ (ρ * R), ∀ y ∈ ball x₀ (ρ * R),
            |v x - v y| ≤ C * (M + (tail s R x₀ (fun z => u z.2) 0).toReal +
              R ^ (2 * s) * (eLpNorm f ⊤
                (volume.restrict (ball x₀ (2 * R)))).toReal) *
              (‖x - y‖ / R) ^ α := by
  obtain ⟨C₀, ρ, hC₀, hρ, hρsmall, hboot⟩ :=
    stationary_bounded_holder_bootstrap_exists hd hs hs₁ hlower hupper α hα hαmax
  obtain ⟨B, _, hweighted⟩ := weighted_tail_local_mass_and_tail_comparisons_exists hd hs
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let P := max (1 + V) (max B 1)
  have hP : 0 < P := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ρ, C₀ * P, hρ, hρsmall, mul_pos hC₀ hP, ?_⟩
  intro K₀ hK htrans x₀ R hR u f hu hf hweak M hM hbound
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine x₀ R hR O
  let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
  let uᵣ : Space d → ℝ := fun x => u (S x)
  let uᵣmodel : Space d → ℝ := fun y => hu.mk u (S y)
  let fᵣ : Space d → ℝ := fun x => R ^ (2 * s) * f (S x)
  have hSzero : S (0 : Space d) = x₀ := by
    simp only [S, spatialAffine_apply, map_zero, smul_zero, add_zero]
  have hSball (r : ℝ) : S ⁻¹' ball x₀ (R * r) = ball 0 r := by
    have h := spatialAffine_preimage_ball x₀ R hR O (0 : Space d) r
    change S ⁻¹' ball (S 0) (R * r) = ball 0 r at h
    rwa [hSzero] at h
  have huᵣmodelMeas : Measurable uᵣmodel := by
    dsimp only [uᵣmodel]
    exact hu.measurable_mk.comp S.continuous.measurable
  have huᵣmodelAE : uᵣ =ᵐ[volume] uᵣmodel := by
    have h := spatialAffine_ae_pull x₀ R hR O (Set.univ : Set (Space d))
      (p := fun y => u y = hu.mk u y) (by
        simpa only [Filter.EventuallyEq, Measure.restrict_univ] using hu.ae_eq_mk)
    simpa only [Filter.EventuallyEq, uᵣ, uᵣmodel, S, preimage_univ, Measure.restrict_univ] using h
  have huᵣ : AEMeasurable uᵣ volume :=
    huᵣmodelMeas.aemeasurable.congr huᵣmodelAE.symm
  have hboundᵣ : ∀ᵐ y ∂volume.restrict (ball (0 : Space d) 2), |uᵣ y| ≤ M := by
    have h := spatialAffine_ae_pull x₀ R hR O (ball x₀ (2 * R)) hbound
    change ∀ᵐ y ∂volume.restrict (S ⁻¹' ball x₀ (2 * R)), |uᵣ y| ≤ M at h
    rwa [mul_comm 2 R, hSball] at h
  have hdata := stationary_publicWeak_affine_source_data hd hs hs₁ hlower hupper
    K₀ hK htrans x₀ R hR f hf u hweak
  obtain ⟨hKᵣ, htransᵣ, hfᵣ, hFnorm, hweakᵣ⟩ := hdata
  obtain ⟨w, hw, huw, huᵣTail, hpair⟩ :=
    hboot Kᵣ hKᵣ htransᵣ uᵣ fᵣ M hM hboundᵣ hfᵣ hweakᵣ
  obtain ⟨vᵣ, hvᵣMeas, huvᵣ, hvw⟩ :=
    measurable_spatial_patch_of_representative huᵣ measurableSet_ball w hw huw
  have hvᵣOn : ContinuousOn vᵣ (ball (0 : Space d) ρ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (ball (0 : Space d) ρ).domRestrict vᵣ = w := funext hvw
    rw [heq]
    exact hw
  have heq (y : ball (0 : Space d) ρ) : vᵣ y.val = w y := hvw y
  let v : Space d → ℝ := fun y => vᵣ (S.symm y)
  have hvMeas : Measurable v := by
    dsimp only [v]
    exact hvᵣMeas.comp S.symm.continuous.measurable
  have hInv {z : Space d} (hz : z ∈ ball x₀ (ρ * R)) :
      S.symm z ∈ ball (0 : Space d) ρ := by
    rw [← hSball]
    change S (S.symm z) ∈ ball x₀ (R * ρ)
    rwa [S.apply_symm_apply, mul_comm R ρ]
  have hvOn : ContinuousOn v (ball x₀ (ρ * R)) := by
    dsimp only [v]
    apply hvᵣOn.comp'
    · exact S.symm.continuous.continuousOn
    · intro z hz
      exact hInv hz
  have huvᵣPreimage :
      ∀ᵐ y ∂volume.restrict (S ⁻¹' (Set.univ : Set (Space d))), uᵣ y = vᵣ y := by
    simpa only [Filter.EventuallyEq, preimage_univ, Measure.restrict_univ] using huvᵣ
  have huvPhysical :
      ∀ᵐ y ∂(volume : Measure (Space d)), uᵣ (S.symm y) = vᵣ (S.symm y) := by
    simpa only [Measure.restrict_univ] using
      (spatialAffine_ae_push x₀ R hR O Set.univ
        (p := fun z => uᵣ z = vᵣ z) huvᵣPreimage)
  have hvAE : u =ᵐ[volume] v := by
    filter_upwards [huvPhysical] with y hy
    change u y = vᵣ (S.symm y)
    simpa only [uᵣ, S.apply_symm_apply] using hy
  let U : SpaceTime d → ℝ := fun z => u z.2
  let Umodel : SpaceTime d → ℝ := fun z => hu.mk u z.2
  have hTailRawModel : tail s R x₀ U 0 = tail s R x₀ Umodel 0 := by
    exact tail_congr_ae s R x₀ 0 hu.ae_eq_mk
  have hTailAffine : tail s 1 (0 : Space d) (fun z => uᵣmodel z.2) 0 =
      tail s R x₀ Umodel 0 := by
    have h := tail_spatialAffine hd s hs Umodel
      (hu.measurable_mk.comp measurable_snd) 0 x₀ R hR O 0 (0 : Space d) 1 zero_lt_one
    change tail s 1 (0 : Space d) (fun z => uᵣmodel z.2) 0 =
      tail s (R * 1) (S 0) Umodel 0 at h
    rwa [mul_one, hSzero] at h
  have hTailRep : tail s 1 (0 : Space d) (fun z => uᵣ z.2) 0 =
      tail s 1 (0 : Space d) (fun z => uᵣmodel z.2) 0 :=
    tail_congr_ae s 1 0 0 huᵣmodelAE
  let T := tail s R x₀ U 0
  have hTail : tail s 1 (0 : Space d) (fun z => uᵣ z.2) 0 = T := by
    calc
      _ = tail s 1 (0 : Space d) (fun z => uᵣmodel z.2) 0 := hTailRep
      _ = tail s R x₀ Umodel 0 := hTailAffine
      _ = T := hTailRawModel.symm
  obtain ⟨hInt, _, hnorm⟩ := hweighted uᵣ huᵣ huᵣTail
  obtain ⟨hTfinite, _, hWeight⟩ :=
    hnorm (0 : Space d) (by simp) 1 zero_lt_one le_rfl
  rw [hTail, Real.one_rpow, mul_one] at hWeight
  refine ⟨by rwa [hTail] at hTfinite, ?_⟩
  refine ⟨v, hvMeas, hvAE, hvOn, ?_⟩
  have hmass : (∫ y in ball (0 : Space d) 1, |uᵣ y|) ≤ V * M := by
    let _ : IsFiniteMeasure (volume.restrict (ball (0 : Space d) 1)) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    calc
      _ ≤ ∫ _ in ball (0 : Space d) 1, M := by
        apply integral_mono_ae hInt.abs (integrable_const M)
        exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by norm_num)) hboundᵣ
      _ = _ := by rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ]
  let F := R ^ (2 * s) * (eLpNorm f ⊤
    (volume.restrict (ball x₀ (2 * R)))).toReal
  have hsource : (eLpNorm fᵣ ⊤
      (volume.restrict (ball (0 : Space d) 2))).toReal = F := by
    change eLpNorm fᵣ ⊤ (volume.restrict (ball (0 : Space d) 2)) =
      ENNReal.ofReal (R ^ (2 * s)) *
        eLpNorm f ⊤ (volume.restrict (ball x₀ (2 * R))) at hFnorm
    rw [hFnorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
  have hF : 0 ≤ F := mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg
  have hbudget : M + (weightedTailNorm s uᵣ).toReal +
      (eLpNorm fᵣ ⊤ (volume.restrict (ball (0 : Space d) 2))).toReal ≤
        P * (M + T.toReal + F) := by
    rw [hsource]
    calc
      _ ≤ (1 + V) * M + B * T.toReal + F := by linarith only [hWeight, hmass]
      _ ≤ _ := by
        have hBP : B ≤ P := (le_max_left _ _).trans (le_max_right _ _)
        have honeP : 1 ≤ P := (le_max_right _ _).trans (le_max_right _ _)
        rw [mul_add, mul_add]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hM)
          (mul_le_mul_of_nonneg_right hBP ENNReal.toReal_nonneg))
          (le_mul_of_one_le_left hF honeP)
  intro x hx y hy
  have hxInv : S.symm x ∈ ball (0 : Space d) ρ := hInv hx
  have hyInv : S.symm y ∈ ball (0 : Space d) ρ := hInv hy
  let x' : ball (0 : Space d) ρ := ⟨S.symm x, hxInv⟩
  let y' : ball (0 : Space d) ρ := ⟨S.symm y, hyInv⟩
  have hx' : w x' = v x := by
    calc
      w x' = vᵣ x'.val := (heq x').symm
      _ = v x := rfl
  have hy' : w y' = v y := by
    calc
      w y' = vᵣ y'.val := (heq y').symm
      _ = v y := rfl
  have hdist : ‖x'.val - y'.val‖ = ‖x - y‖ / R := by
    apply (eq_div_iff hR.ne').mpr
    have h : ‖x - y‖ = R * ‖S.symm x - S.symm y‖ := by
      have hscaled := spatialAffine_dist x₀ R hR O (S.symm x) (S.symm y)
      change dist (S (S.symm x)) (S (S.symm y)) =
        R * dist (S.symm x) (S.symm y) at hscaled
      simpa only [S.apply_symm_apply, dist_eq_norm] using hscaled
    simpa only [mul_comm R] using h.symm
  have h := hpair x' y'
  rw [hx', hy', hdist] at h
  refine h.trans ?_
  have hpow : 0 ≤ (‖x - y‖ / R) ^ α :=
    Real.rpow_nonneg (div_nonneg (norm_nonneg _) hR.le) _
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hbudget hC₀.le) hpow
  simpa only [← mul_assoc] using hb

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
