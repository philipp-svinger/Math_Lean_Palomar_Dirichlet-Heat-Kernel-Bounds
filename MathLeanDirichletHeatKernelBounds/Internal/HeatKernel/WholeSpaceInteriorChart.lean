/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CanonicalWholeSpaceEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.RoughOpenEvaluationGluing
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.SharpL2Tail
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalHomogeneousLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakHolderClosedTop
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNormsMeasurableL2
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ContinuousAEBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ParabolicDepthRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.RelativeRepresentativeGluing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicNegation
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffLevelCaccioppoliConsequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interior point evaluations of the signed whole-space energy evolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational Interior Foundations.Regularity
open scoped ENNReal Topology

private theorem global_cylinder_l2_bound
    {d : ℕ} {s t R M : ℝ} (hR : 0 < R)
    (x : Space d) (u : SpaceTime d → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (backwardInterval s t R ×ˢ univ)))
    (hSec : ∀ τ ∈ backwardInterval s t R,
      eLpNorm (fun y => u (τ, y)) 2 volume ≤ ENNReal.ofReal M) :
    eLpNorm u 2 (volume.restrict
      (centeredCylinder s (univ : Set (Space d)) t x R)) ≤ ENNReal.ofReal (R ^ s * M) := by
  let I := backwardInterval s t R
  let v := hu.mk u
  have hv := hu.measurable_mk
  have hSlices : ∀ᵐ τ ∂volume.restrict I,
      (fun y => u (τ, y)) =ᵐ[volume] (fun y => v (τ, y)) := by
    have hslices := ae_slices_of_ae_spacetime_restrict (I := I)
      (D := (univ : Set (Space d))) hu.ae_eq_mk
    rw [Measure.restrict_univ] at hslices
    exact hslices
  let F (τ : ℝ) := eLpNorm (fun y => v (τ, y)) 2 (volume.restrict univ)
  have hF : Measurable F := measurable_spatial_eLpNorm_two univ v hv
  have hBound : ∀ᵐ τ ∂volume.restrict I, F τ ≤ ENNReal.ofReal M := by
    filter_upwards [hSlices, ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)]
      with τ hτ hτI
    rw [show F τ = eLpNorm (fun y => v (τ, y)) 2 volume by simp only [F, Measure.restrict_univ],
      ← eLpNorm_congr_ae hτ]
    exact hSec τ hτI
  have hTime : (volume : Measure ℝ) I ^ (1 / 2 : ℝ) = ENNReal.ofReal (R ^ s) := by
    rw [show (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) by
      change volume (Ioo (t - R ^ (2 * s)) t) = _
      rw [Real.volume_Ioo]
      congr 1
      ring,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hR.le _) (by norm_num),
      ← Real.rpow_mul hR.le, show (2 * s) * (1 / 2 : ℝ) = s by ring]
  have hMixed : mixedLpNorm 2 2 I univ v ≤ ENNReal.ofReal (R ^ s * M) := by
    change eLpNorm F 2 (volume.restrict I) ≤ _
    have h := eLpNorm_le_of_ae_eNorm_bound (p := 2) hF.aestronglyMeasurable hBound
    calc
      _ ≤ (volume : Measure ℝ) I ^ (1 / 2 : ℝ) * ENNReal.ofReal M := by
        simpa [ENNReal.smul_def, one_div, mul_comm] using h
      _ = _ := by rw [hTime, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _)]
  have hSub : centeredCylinder s (univ : Set (Space d)) t x R ⊆ I ×ˢ univ := by
    rw [centeredCylinder]
    exact Set.prod_mono Subset.rfl (subset_univ _)
  calc
    _ ≤ eLpNorm u 2 (volume.restrict (I ×ˢ univ)) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hSub)
    _ = eLpNorm v 2 (volume.restrict (I ×ˢ univ)) := eLpNorm_congr_ae hu.ae_eq_mk
    _ = mixedLpNorm 2 2 I univ v := (mixedLpNorm_two_two_eq_prod I univ v hv).symm
    _ ≤ _ := hMixed

/-- A closed-top interior chart from whole-space section energy and public
weak equations on bounded subdomains. Both constants are uniform in the
spatial center and scale as the global (L^2) section bound allows. -/
theorem wholeSpace_weak_interior_chart_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ β C : ℝ, 0 < β ∧ β < min 1 (2 * s) ∧ 0 < C ∧
      ∀ (a b t : ℝ) (x : Space d) (r : ℝ), 0 < r →
        a < t - (2 * r) ^ (2 * s) → t ≤ b →
        ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        ∀ (u : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
          (∀ D : Set (Space d), IsOpen D → Bornology.IsBounded D →
            IsWeakSolution s K (Ioo a b) D u 0) →
          (∀ τ ∈ Ioo a b,
            MemLp (fun y => u (τ, y)) 2 volume ∧
              eLpNorm (fun y => u (τ, y)) 2 volume ≤ ENNReal.ofReal M) →
          let D := Ioc (t - (1 / 4 : ℝ) * r ^ (2 * s)) t ×ˢ ball x (r / 4)
          ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn D u v ∧
            (∀ z ∈ D, |v z| ≤ C * r ^ (-(d : ℝ) / 2) * M) ∧
            ∀ z ∈ D, ∀ w ∈ D, |v z - v w| ≤ C * r ^ (-(d : ℝ) / 2) * M *
              ((‖z.2 - w.2‖ / r) ^ β +
                (|z.1 - w.1| / r ^ (2 * s)) ^ (β / (2 * s))) := by
  obtain ⟨C₀, hC₀, hLocal⟩ :=
    publicWeak_physical_homogeneous_positive_local_bound_exists hd hs hs₁ hlower hupper
  obtain ⟨C₁, hC₁, hTail⟩ := ordinary_tail_global_l2_bound_exists hd hs
  obtain ⟨β, H, hβ, hβcap, hH, hHolder⟩ :=
    publicWeak_physical_bounded_parabolic_holder_closedTop_exists hd hs hs₁ lower upper hlower
      hupper
  let e : ℝ := -(d : ℝ) / 2
  let B := C₀ * ((2 : ℝ) ^ e + C₁)
  let F := C₁ * (1 / 2 : ℝ) ^ e
  have hB : 0 < B := mul_pos (zero_lt_one.trans_le hC₀)
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos zero_lt_two _) hC₁)
  have hF : 0 ≤ F := mul_nonneg hC₁ (Real.rpow_nonneg (by norm_num) _)
  let C := B + H * (B + F)
  have hHC : 0 ≤ H * (B + F) := mul_nonneg hH.le (add_nonneg hB.le hF)
  have hC : 0 < C := add_pos_of_pos_of_nonneg hB hHC
  refine ⟨β, C, hβ, hβcap, hC, ?_⟩
  intro a b t x r hr hStart hTop K hK u M hM hu hSections D
  let I := backwardInterval s t (2 * r)
  let J := backwardInterval s t r
  have hR : 0 < 2 * r := mul_pos zero_lt_two hr
  have hp : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hIJ : J ⊆ I := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow hr.le (by linarith) (by positivity)) t) le_rfl
  have hI : I ⊆ Ioo a b := fun _ h => ⟨hStart.trans h.1, h.2.trans_le hTop⟩
  have hOuter0 := hu (ball x (2 * r)) isOpen_ball isBounded_ball
  have hOuter : IsWeakSolution s K I (ball x (2 * r)) u 0 :=
    IsWeakSolution.restrict_time s K (Ioo a b) I (ball x (2 * r)) u 0
      hOuter0 isOpen_Ioo hI
  have hInner : IsWeakSolution s K J (ball x r) u 0 :=
    IsWeakSolution.restrict s K I J (ball x (2 * r)) (ball x r) u 0
      hOuter isOpen_Ioo hIJ isOpen_ball (ball_subset_ball (by linarith))
  have hTailAt (ρ : ℝ) (hρ : 0 < ρ) (τ : ℝ) (hτ : τ ∈ Ioo a b) :
      tail s ρ x u τ ≤ ENNReal.ofReal (C₁ * ρ ^ e * M) := by
    have hcoef : 0 ≤ C₁ * ρ ^ e := mul_nonneg hC₁ (Real.rpow_nonneg hρ.le _)
    calc
      _ ≤ ENNReal.ofReal (C₁ * ρ ^ e) * eLpNorm (fun y => u (τ, y)) 2 volume :=
        hTail ρ hρ x (fun y => u (τ, y)) (hSections τ hτ).1
      _ ≤ ENNReal.ofReal (C₁ * ρ ^ e) * ENNReal.ofReal M :=
        mul_le_mul_right (hSections τ hτ).2 _
      _ = _ := (ENNReal.ofReal_mul hcoef).symm
  have hTailI : ∀ᵐ τ ∂volume.restrict I,
      tail s ((2 * r) / 2) x u τ ≤ ENNReal.ofReal (C₁ * r ^ e * M) := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioo)] with τ hτ
    rw [show 2 * r / 2 = r by ring]
    exact hTailAt r hr τ (hI hτ)
  have hOuterL2 := global_cylinder_l2_bound hR x u hOuter.2.2.2.1
    (fun τ hτ => (hSections τ (hI hτ)).2)
  have hL2 : (eLpNorm u 2 (volume.restrict
      (centeredCylinder s (univ : Set (Space d)) t x (2 * r)))).toReal ≤ (2 * r) ^ s * M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hOuterL2).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg hR.le _) hM))
  have hLocalSigned (v : SpaceTime d → ℝ)
      (hv : IsWeakSolution s K I (ball x (2 * r)) v 0)
      (hTv : ∀ᵐ τ ∂volume.restrict I,
          tail s ((2 * r) / 2) x v τ ≤ ENNReal.ofReal (C₁ * r ^ e * M)) :
      v ≤ᵐ[volume.restrict (J ×ˢ ball x r)] fun _ =>
        C₀ * ((2 * r) ^ (e - s) * (eLpNorm v 2 (volume.restrict
          (centeredCylinder s (univ : Set (Space d)) t x (2 * r)))).toReal + C₁ * r ^ e * M) := by
    have hZero : v =ᵐ[volume.restrict
        (I ×ˢ (ball x (2 * r) \ (univ : Set (Space d))))] 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
        (measurableSet_ball.diff MeasurableSet.univ))] with z hz
      exact (hz.2.2 (mem_univ z.2)).elim
    have h := hLocal univ isOpen_univ K hK t x (2 * r) hR v
      (by rw [univ_inter]; exact hv) hZero _ (by positivity) hTv
    simpa only [centeredCylinder, univ_inter, show 2 * r / 2 = r by ring] using h
  have hU := hLocalSigned u hOuter hTailI
  have hNeg := hLocalSigned (-u)
    (by
      have hn := publicWeak_neg s K I (ball x (2 * r)) u (fun _ => 0) hOuter
      simp only [neg_zero] at hn
      exact hn)
    (by
      filter_upwards [hTailI] with τ hτ
      exact (tail_neg s (2*r/2) x u τ).le.trans hτ)
  simp only [eLpNorm_neg] at hNeg
  have hHeight : ∀ᵐ z ∂volume.restrict (J ×ˢ ball x r), |u z| ≤ B * r ^ e * M := by
    filter_upwards [hU, hNeg] with z hz hneg
    refine (abs_le.mpr ⟨neg_le.mp hneg, hz⟩).trans ?_
    calc
      _ ≤ C₀ * ((2 * r) ^ (e - s) * ((2 * r) ^ s * M) + C₁ * r ^ e * M) := by
        gcongr
      _ = B * r ^ e * M := by
        rw [← mul_assoc ((2 * r) ^ (e - s)), ← Real.rpow_add hR, sub_add_cancel,
          Real.mul_rpow zero_lt_two.le hr.le]
        dsimp [B]
        ring
  have hTailJ : tailTimeNorm ∞ J s (r / 2) x u ≤ ENNReal.ofReal (F * r ^ e * M) := by
    apply ordinaryTailTimeNorm_top_le_of_ae_bound J s (r / 2) x u hInner.2.2.2.1
      _ (by positivity)
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)] with τ hτ
    have h := hTailAt (r / 2) (half_pos hr) τ (hI (hIJ hτ))
    refine h.trans_eq (congrArg ENNReal.ofReal ?_)
    rw [show r / 2 = r * (1 / 2 : ℝ) by ring, Real.mul_rpow hr.le (by norm_num)]
    dsimp only [F]
    ring
  have hTailReal : (tailTimeNorm ∞ J s (r / 2) x u).toReal ≤ F * r ^ e * M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTailJ).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  obtain ⟨vD, hvD, hAgree, hPair⟩ := hHolder t x r hr K hK u hInner
    (hTailJ.trans_lt ENNReal.ofReal_lt_top) (B * r ^ e * M) (by positivity) hHeight
  classical
  have hDmeas : MeasurableSet D := measurableSet_Ioc.prod measurableSet_ball
  let v (z : SpaceTime d) := if hz : z ∈ D then vD ⟨z, hz⟩ else 0
  have hvOn (z : SpaceTime d) (hz : z ∈ D) : v z = vD ⟨z, hz⟩ := dite_eq_left hz
  have hv : ContinuousOn v D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : D.domRestrict v = vD := funext fun z => hvOn z.val z.property
    rw [hEq]
    exact hvD
  have hDep : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D,
      ∀ hz : z ∈ D, u z = vD ⟨z, hz⟩ :=
    (ae_restrict_iff_subtype hDmeas).mpr (by
      filter_upwards [hAgree] with z hz using fun _ => hz)
  have hRep : u =ᵐ[volume.restrict D] v := by
    filter_upwards [hDep, ae_restrict_mem hDmeas] with z hz hzD
    exact (hz hzD).trans (hvOn z hzD).symm
  let l := t - (1 / 4 : ℝ) * r ^ (2 * s)
  have hBefore : Ioo l t ×ˢ ball x (r / 4) ⊆ J ×ˢ ball x r := by
    refine Set.prod_mono ?_ (ball_subset_ball (by linarith))
    exact Ioo_subset_Ioo_left (show t - r ^ (2 * s) ≤ l by dsimp [l]; linarith)
  have hHeightD : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D, |u z| ≤ B * r ^ e * M := by
    have h := ae_restrict_of_ae_restrict_of_subset hBefore hHeight
    rw [spacetime_volume_restrict_Ioo_eq_Ioc l t (ball x (r / 4))] at h
    exact h
  have hHeightSub : ∀ᵐ z : D ∂(volume : Measure (SpaceTime d)).comap
      (Subtype.val : D → SpaceTime d), |vD z| ≤ B * r ^ e * M := by
    have h := (ae_restrict_iff_subtype hDmeas).mp
      (show ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D,
        ∀ _ : z ∈ D, |u z| ≤ B * r ^ e * M by
          filter_upwards [hHeightD] with z hz using fun _ => hz)
    filter_upwards [h, hAgree] with z hz hvz
    rw [← hvz]
    exact hz z.property
  have hl : l < t := sub_lt_self _ (mul_pos (by norm_num) hp)
  have hBound := continuous_abs_le_closedTopCylinder l t hl x (r / 4)
    (by positivity) vD hvD _ hHeightSub
  refine ⟨v, ⟨hv, hRep⟩, ?_, ?_⟩
  · intro z hz
    rw [hvOn z hz]
    exact (hBound ⟨z, hz⟩).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hHC) (Real.rpow_nonneg hr.le _)) hM)
  · intro z hz w hw
    rw [hvOn z hz, hvOn w hw]
    let G := (‖z.2 - w.2‖ / r) ^ β +
      (|z.1 - w.1| / r ^ (2 * s)) ^ (β / (2 * s))
    have hG : 0 ≤ G := by dsimp [G]; positivity
    calc
      _ ≤ H * G * (B * r ^ e * M + (tailTimeNorm ∞ J s (r / 2) x u).toReal) :=
        hPair ⟨z, hz⟩ ⟨w, hw⟩
      _ ≤ H * G * (B * r ^ e * M + F * r ^ e * M) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) hTailReal) (mul_nonneg hH.le hG)
      _ = H * (B + F) * r ^ e * M * G := by ring
      _ ≤ C * r ^ e * M * G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le)
            (Real.rpow_nonneg hr.le _)) hM) hG

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
