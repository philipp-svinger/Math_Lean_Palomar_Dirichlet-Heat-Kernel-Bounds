/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryProfileFactors
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryUpperCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MixedNorms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance

/-! Adding one upper boundary factor to the rough kernel envelope. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A uniform physical terminal growth estimate on fitted small cylinders.
For a reflected kernel, its Hölder hypothesis is imposed in original time. -/
def UniformBoundaryTerminalGrowthOn
    {d : ℕ} (s σ lower upper R₀ C : ℝ) (Ω Ωbuf : Set (Space d)) : Prop :=
  ∀ R : ℝ, 0 < R → R ≤ R₀ →
    ∀ (t : ℝ) (x : Ω), boundaryDistance Ω x.val ≤ 2 * R →
    let a := t - R ^ (2 * s)
    let I := Ioo a t
    let E := Ω ∩ ball x.val R
    ∀ (K : Kernel d),
      ((IsEllipticKernel s lower upper K ∧ IsHolderKernelOn s σ upper (Icc a t ×ˢ Ωbuf) K) ∨
        ∃ (A B : ℝ) (K₀ : Kernel d), K = reverseKernel A B K₀ ∧
          IsEllipticKernel s lower upper K₀ ∧
          IsHolderKernelOn s σ upper (Icc (A + B - t) (A + B - a) ×ˢ Ωbuf) K₀) →
    ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
      let F := mixedLpNorm ∞ ∞ I E f
      IsWeakSolution s K I E u f →
      u =ᵐ[volume.restrict (I ×ˢ (ball x.val R \ Ω))] 0 →
      (∀ᵐ z ∂volume.restrict (I ×ˢ univ), |u z| ≤ M) →
      F < ∞ →
      ContinuousWithinAt u (Ioc a t ×ˢ Ω) (t, x.val) →
      |u (t, x.val)| ≤ C * R ^ (-s) * (M + R ^ (2 * s) * F.toReal) *
        boundaryDistance Ω x.val ^ s

private theorem mixed_top_top_le_of_bound_on_region {d : ℕ} (I : Set ℝ)
    (hI : MeasurableSet I) (E : Set (Space d)) (hE : MeasurableSet E)
    (f : SpaceTime d → ℝ) (hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ E)))
    (B : ℝ) (hBound : ∀ t ∈ I, ∀ x ∈ E, |f (t, x)| ≤ B) :
    mixedLpNorm ∞ ∞ I E f ≤ ENNReal.ofReal B := by
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  rw [mixedLpNorm_congr_ae ∞ ∞ I E hf.ae_eq_mk]
  unfold mixedLpNorm
  rw [eLpNorm_exponent_top (measurable_spatial_eLpNorm ∞ E g hg).aestronglyMeasurable]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [ae_restrict_mem hI, ae_slices_of_ae_spacetime_restrict hf.ae_eq_mk] with t ht htEq
  have htMeas : AEStronglyMeasurable (fun x : Space d => g (t, x)) (volume.restrict E) :=
    (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  rw [eNorm_eq_self, eLpNorm_exponent_top htMeas]
  apply eLpNormEssSup_le_of_ae_eNorm_bound
  filter_upwards [ae_restrict_mem hE, htEq] with x hx he
  have he' : f (t, x) = g (t, x) := he
  rw [← he', Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hBound t ht x hx)

private theorem boundaryUpperFactor_source_budget
    {s ρ R D Ecost A Ψ source : ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hρR : ρ ≤ R) (hs₂ : 0 < 2 * s)
    (hEcost : 0 ≤ Ecost) (hA : 0 ≤ A) (hΨ : 0 ≤ Ψ)
    (hfReal : source ≤ Ecost * A * R ^ (-2 * s) * Ψ) :
    D * A * Ψ + ρ ^ (2 * s) * source ≤ (D + Ecost) * A * Ψ := by
  let M := D * A * Ψ
  let B := Ecost * A * R ^ (-2 * s) * Ψ
  have hPow : ρ ^ (2 * s) * R ^ (-2 * s) ≤ 1 := by
    rw [show -2 * s = -(2 * s) by ring, Real.rpow_neg hR.le]
    calc
      _ ≤ R ^ (2 * s) * (R ^ (2 * s))⁻¹ :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hρ.le hρR hs₂.le)
          (inv_nonneg.mpr (Real.rpow_nonneg hR.le _))
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos hR _).ne'
  have hSourceScale : ρ ^ (2 * s) * B ≤ Ecost * A * Ψ := by
    calc
      _ = (Ecost * A * Ψ) * (ρ ^ (2 * s) * R ^ (-2 * s)) := by dsimp only [B]; ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg hEcost hA) hΨ) hPow
  have hBudget : M + ρ ^ (2 * s) * source ≤ (D + Ecost) * A * Ψ := by
    calc
      _ ≤ M + ρ ^ (2 * s) * B := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hfReal (Real.rpow_nonneg hρ.le _))
      _ ≤ M + Ecost * A * Ψ := add_le_add le_rfl hSourceScale
      _ = _ := by dsimp only [M]; ring
  exact hBudget

/-- The cutoff argument adds the boundary factor at the observation point.
Its input envelope has a free nonnegative amplitude, which can already
contain the second boundary factor. -/
theorem terminal_upper_boundary_factor_of_uniform_growth_exists
    {d : ℕ} (hd : 0 < d) {s σ lower upper R₀ G : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {Ω Ωbuf : Set (Space d)} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (hR₀ : 0 < R₀) (hG : 0 < G)
    (hGrowth : UniformBoundaryTerminalGrowthOn s σ lower upper R₀ G Ω Ωbuf) :
    ∃ η C : ℝ, 0 < η ∧ η ≤ 1 ∧ η ^ (2 * s) ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (a t : ℝ), a < t → t - a ≤ 1 →
      let ℓ := t - a
      let L := ℓ ^ (1 / (2 * s))
      let R := η * L
      let ρ := R / 8
      let c := t - ρ ^ (2 * s)
      let I := Ioo c t
      ∀ (K : Kernel d),
        ((IsEllipticKernel s lower upper K ∧ IsHolderKernelOn s σ upper (Icc c t ×ˢ Ωbuf) K) ∨
          ∃ (A B : ℝ) (K₀ : Kernel d), K = reverseKernel A B K₀ ∧
            IsEllipticKernel s lower upper K₀ ∧
            IsHolderKernelOn s σ upper (Icc (A + B - t) (A + B - c) ×ˢ Ωbuf) K₀) →
      ∀ (x : Ω) (y : Space d) (u : SpaceTime d → ℝ) (A : ℝ), 0 ≤ A →
        IsWeakSolution s K I Ω u 0 →
        (∀ v z, z ∉ Ω → u (v, z) = 0) →
        ContinuousWithinAt u (Ioc c t ×ˢ Ω) (t, x.val) →
        (∀ v ∈ Ioc c t, Measurable (fun z => u (v, z)) ∧
          ∀ z, 0 ≤ u (v, z) ∧ u (v, z) ≤ A * wholeSpaceHeatKernelProfile s (v - a) z y) →
        u (t, x.val) ≤ C * A * heatKernelBoundaryFactor s Ω ℓ x.val *
          wholeSpaceHeatKernelProfile s ℓ x.val y := by
  let η := min R₀ (min 1 ((1 / 2 : ℝ) ^ (1 / (2 * s))))
  have hη : 0 < η := lt_min hR₀ (lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _))
  have hη₁ : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₀ : η ≤ R₀ := min_le_left _ _
  have hs₂ : 0 < 2 * s := mul_pos zero_lt_two hs
  have hηTime : η ^ (2 * s) ≤ 1 / 2 := by
    have h := (min_le_right R₀ _).trans (min_le_right 1 ((1 / 2 : ℝ) ^ (1 / (2 * s))))
    refine (Real.rpow_le_rpow hη.le h hs₂.le).trans_eq ?_
    simpa only [one_div] using Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hs₂.ne'
  let D := max 1 (boundaryUpperProfileDonorCoefficient d s)
  let Ecost := max 1 (boundaryUpperCutoffSourceCoefficient d s upper η)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have hEcost : 0 < Ecost := zero_lt_one.trans_le (le_max_left _ _)
  let Cnear := G * (D + Ecost) * (η / 8) ^ (-s)
  let Cfar := (η / 4) ^ (-s)
  let C := Cnear + Cfar
  have hCnear : 0 < Cnear :=
    mul_pos (mul_pos hG (add_pos hD hEcost)) (Real.rpow_pos_of_pos (div_pos hη (by norm_num)) _)
  have hCfar : 0 < Cfar := Real.rpow_pos_of_pos (div_pos hη (by norm_num)) _
  refine ⟨η, C, hη, hη₁, hηTime, add_pos hCnear hCfar, ?_⟩
  intro a t hat hℓ₁ ℓ L R ρ c I K hKdata x y u A hA hu huZero huCont hEnvelope
  let Ψ := wholeSpaceHeatKernelProfile s ℓ x.val y
  let F₀ := heatKernelBoundaryFactor s Ω ℓ x.val
  have hℓ : 0 < ℓ := sub_pos.mpr hat
  have hL : 0 < L := Real.rpow_pos_of_pos hℓ _
  have hL₁ : L ≤ 1 := Real.rpow_le_one hℓ.le hℓ₁ (by positivity)
  have hLpow : L ^ (2 * s) = ℓ := by
    dsimp only [L]
    rw [← Real.rpow_mul hℓ.le, div_mul_cancel₀ 1 hs₂.ne', Real.rpow_one]
  have hR : 0 < R := mul_pos hη hL
  have hρ : 0 < ρ := div_pos hR (by norm_num)
  have hρR : ρ ≤ R := by dsimp only [ρ]; linarith only [hR]
  have hRη : R ≤ η := mul_le_of_le_one_right hη.le hL₁
  have hρCap := hρR.trans (hRη.trans hη₀)
  have hRpow : R ^ (2 * s) ≤ ℓ / 2 := by
    dsimp only [R]
    rw [Real.mul_rpow hη.le hL.le, hLpow]
    have h := mul_le_mul_of_nonneg_right hηTime hℓ.le
    linarith only [h]
  have hρpow : ρ ^ (2 * s) ≤ ℓ / 2 :=
    (Real.rpow_le_rpow hρ.le hρR hs₂.le).trans hRpow
  have hct : c < t := sub_lt_self _ (Real.rpow_pos_of_pos hρ _)
  have hElapsed : ∀ v ∈ I, ℓ / 2 ≤ v - a ∧ v - a ≤ ℓ := by
    intro v hv
    have hcV : t - ρ ^ (2 * s) < v := hv.1
    exact ⟨by dsimp only [ℓ] at *; linarith only [hcV, hρpow], sub_le_sub_right hv.2.le _⟩
  have hΨ : 0 ≤ Ψ := by
    dsimp only [Ψ]
    rw [wholeSpaceHeatKernelProfile_eq_div_max hs hℓ]
    exact div_nonneg hℓ.le (Real.rpow_nonneg (hL.le.trans (le_max_left _ _)) _)
  have hF₀ : 0 ≤ F₀ := heatKernelBoundaryFactor_nonneg s Ω ℓ hℓ x.val
  have hAΨ : 0 ≤ A * Ψ := mul_nonneg hA hΨ
  have hTop := ((hEnvelope t ⟨hct, le_rfl⟩).2 x.val).2
  change u (t, x.val) ≤ A * Ψ at hTop
  have hDepth : 0 ≤ boundaryDistance Ω x.val := boundaryDistance_nonneg Ω _
  by_cases hx : boundaryDistance Ω x.val ≤ R / 4
  · obtain ⟨z, hz, hzx⟩ := exists_nearest_frontier x.property hΩc
    have hK : IsEllipticKernel s lower upper K := by
      rcases hKdata with hK | ⟨a₀, b₀, K₀, rfl, hK₀, _⟩
      · exact hK.1
      · exact IsEllipticKernel.reverse hK₀ a₀ b₀
    have hDist : dist x.val z ≤ R / 4 := hzx.symm.trans_le hx
    have hEnv (v : ℝ) (hv : v ∈ I) := hEnvelope v (Ioo_subset_Ioc_self hv)
    have huZeroAE : u =ᵐ[volume.restrict (I ×ˢ Ωᶜ)] 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hΩ.measurableSet.compl)]
        with v hv
      exact huZero _ _ hv.2
    obtain ⟨_, hCut, hCutZero, hCutSource, hCutHeight, _⟩ :=
      boundaryUpper_smooth_cutoff hd ⟨hs, hs₁⟩ hK hlower hupper hu huZeroAE
        a hℓ hη hη₁ hA rfl hDist hElapsed
        (fun v hv => (hEnv v hv).1)
        (fun v hv w => ((hEnv v hv).2 w).1)
        (fun v hv w => ((hEnv v hv).2 w).2)
    let χ := ballCutoff z (2 * R) (mul_pos zero_lt_two hR)
    let w (v : SpaceTime d) := χ v.2 * u v
    let f (v : SpaceTime d) := exteriorCutoffSource K (ball z R) χ u v.1 v.2
    let S := Ω ∩ ball x.val ρ
    let M := D * A * Ψ
    let B := Ecost * A * R ^ (-2 * s) * Ψ
    have hM : 0 ≤ M := mul_nonneg (mul_nonneg hD.le hA) hΨ
    have hB : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg hEcost.le hA)
      (Real.rpow_nonneg hR.le _)) hΨ
    have hBall : ball x.val ρ ⊆ ball z (R / 2) := by
      intro v hv
      exact mem_ball.mpr ((dist_triangle v x.val z).trans_lt (by
        have hNear := mem_ball.mp hv
        dsimp only [ρ] at hNear
        linarith only [hNear, hDist, hR]))
    have hSub : S ⊆ Ω ∩ ball z (R / 2) := inter_subset_inter_right _ hBall
    have hw : IsWeakSolution s K I S w f := IsWeakSolution.restrict_space s K I
      (Ω ∩ ball z (R / 2)) S w f hCut (hΩ.inter isOpen_ball) hSub
    have hZero : w =ᵐ[volume.restrict (I ×ˢ (ball x.val ρ \ Ω))] 0 :=
      ae_restrict_of_ae_restrict_of_subset (prod_mono_right (fun _ hv => hv.2)) hCutZero
    have hHeight : ∀ᵐ v ∂volume.restrict (I ×ˢ univ), |w v| ≤ M := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with v hv
      exact (hCutHeight v.1 hv.1 v.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) hΨ)
    have hf : mixedLpNorm ∞ ∞ I S f ≤ ENNReal.ofReal B := by
      apply mixed_top_top_le_of_bound_on_region I measurableSet_Ioo S
        (hΩ.measurableSet.inter measurableSet_ball) f hw.2.2.2.2.1 B
      intro v hv z' hz'
      have hh := hCutSource v hv z' (hSub hz')
      change |f (v, z')| ≤ B
      rw [abs_of_nonneg hh.1]
      exact hh.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hA) (Real.rpow_nonneg hR.le _)) hΨ)
    have hfFin := hf.trans_lt ENNReal.ofReal_lt_top
    have hfReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq (ENNReal.toReal_ofReal
      hB)
    have hwCont : ContinuousWithinAt w (Ioc c t ×ˢ Ω) (t, x.val) :=
      ((ballCutoff_contDiff z (2 * R) (mul_pos zero_lt_two hR)).continuous.comp
        continuous_snd).continuousWithinAt.mul huCont
    have hNear : boundaryDistance Ω x.val ≤ 2 * ρ := by
      simpa only [ρ, show 2 * (R / 8) = R / 4 by ring] using hx
    have hEstimate := hGrowth ρ hρ hρCap t x hNear K hKdata w f M hM
      hw hZero hHeight hfFin hwCont
    have hχOne : χ x.val = 1 := by
      apply ballCutoff_one
      exact Metric.mem_closedBall.mpr (by linarith only [hDist, hR])
    have hwPoint : w (t, x.val) = u (t, x.val) := by simp only [w, hχOne, one_mul]
    have hBudget := boundaryUpperFactor_source_budget (D := D)
      hρ hR hρR hs₂ hEcost.le hA hΨ hfReal
    have hRatio : boundaryDistance Ω x.val / L ≤ 1 := by
      apply (div_le_one₀ hL).mpr
      have h := mul_le_of_le_one_left hL.le hη₁
      change R ≤ L at h
      linarith only [hx, h, hL]
    have hFactor : F₀ = (boundaryDistance Ω x.val / L) ^ s := by
      unfold F₀ heatKernelBoundaryFactor
      rw [min_eq_right hRatio]
    have hRescale : ρ ^ (-s) * boundaryDistance Ω x.val ^ s = (η / 8) ^ (-s) * F₀ := by
      have hρL : ρ = (η / 8) * L := by dsimp only [ρ, R]; ring
      rw [hρL, Real.mul_rpow (div_nonneg hη.le (by norm_num)) hL.le, hFactor,
        Real.div_rpow hDepth hL.le, Real.rpow_neg hL.le]
      ring
    rw [hwPoint] at hEstimate
    calc
      _ ≤ |u (t, x.val)| := le_abs_self _
      _ ≤ G * ρ ^ (-s) * (M + ρ ^ (2 * s) * (mixedLpNorm ∞ ∞ I S f).toReal) *
          boundaryDistance Ω x.val ^ s := hEstimate
      _ ≤ G * ρ ^ (-s) * ((D + Ecost) * A * Ψ) * boundaryDistance Ω x.val ^ s :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hBudget (mul_nonneg hG.le (Real.rpow_nonneg hρ.le _)))
          (Real.rpow_nonneg hDepth _)
      _ = Cnear * A * F₀ * Ψ := by
        calc
          _ = G * (D + Ecost) * A * Ψ * (ρ ^ (-s) * boundaryDistance Ω x.val ^ s) := by ring
          _ = _ := by rw [hRescale]; dsimp only [Cnear]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCfar.le) hA) hF₀) hΨ
  · have hsmall : η / 4 ≤ boundaryDistance Ω x.val / L := by
      apply (le_div_iff₀ hL).mpr
      have hEq : η / 4 * L = R / 4 := by dsimp only [R]; ring
      rw [hEq]
      exact le_of_lt (lt_of_not_ge hx)
    have hf : (η / 4) ^ s ≤ F₀ := by
      apply Real.rpow_le_rpow (div_nonneg hη.le (by norm_num)) _ hs.le
      exact le_min (by linarith only [hη₁]) hsmall
    have hProd : 1 ≤ Cfar * F₀ := by
      calc
        _ = Cfar * (η / 4) ^ s := by
          dsimp only [Cfar]
          rw [← Real.rpow_add (div_pos hη (by norm_num)), neg_add_cancel, Real.rpow_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hf hCfar.le
    calc
      _ ≤ A * Ψ := hTop
      _ ≤ (Cfar * F₀) * (A * Ψ) := le_mul_of_one_le_left hAΨ hProd
      _ = Cfar * A * F₀ * Ψ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCnear.le) hA) hF₀) hΨ

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
