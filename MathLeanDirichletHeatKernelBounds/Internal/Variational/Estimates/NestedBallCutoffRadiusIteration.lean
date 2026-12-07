/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffInnerEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.InterpolationIteration
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalZeroRegionalEnergy

/-! Radius iteration absorbs the outer-radius terms to control the physical mixed norm and
regional energy. The original local L² data bound the terminal remainder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval

variable {d : ℕ}

/-- The finite L²-time-tail Caccioppoli bound, obtained by actual radius
absorption of the stronger two-radius estimate. The iterated function is the
original physical mixed norm squared plus the integrated regional energy.
All constants precede the geometry, kernel, solution, and source. -/
theorem publicWeak_nestedBallCutoff_radius_iteration_bound_exists
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ), 0 < R →
        ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (t₀ - R ^ (2 * s)) t₀)
            (Ω ∩ Metric.ball x₀ R) u f →
          u =ᵐ[volume.restrict
            (Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
              (Metric.ball x₀ R \ Ω))] 0 →
          MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
            (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)) →
          mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
            (Ω ∩ Metric.ball x₀ R) f < ∞ →
          (mixedLpNorm ∞ 2 (Ioo (t₀ - (R / 2) ^ (2 * s)) t₀)
              (Metric.ball x₀ (R / 2)) u < ∞ ∧
            (∫⁻ t in Ioo (t₀ - (R / 2) ^ (2 * s)) t₀,
              fractionalEnergy s (Metric.ball x₀ (R / 2))
                (Metric.ball x₀ (R / 2)) (fun x => u (t, x))) < ∞ ∧
            (mixedLpNorm ∞ 2 (Ioo (t₀ - (R / 2) ^ (2 * s)) t₀)
                (Metric.ball x₀ (R / 2)) u).toReal ^ 2 +
              (∫⁻ t in Ioo (t₀ - (R / 2) ^ (2 * s)) t₀,
                fractionalEnergy s (Metric.ball x₀ (R / 2))
                  (Metric.ball x₀ (R / 2)) (fun x => u (t, x))).toReal ≤
              C *
                (((R ^ (-2 * s)) *
                    (∫ z in Ioo (t₀ - R ^ (2 * s)) t₀ ×ˢ
                      Metric.ball x₀ R, (u z) ^ 2)) +
                  (R ^ ((d : ℝ) - 2 * s) *
                    (∫ t in Ioo (t₀ - R ^ (2 * s)) t₀,
                      (tail s (R / 2) x₀ u t).toReal ^ 2)) +
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                      4 * s * invExponent q) *
                    (mixedLpNorm q r (Ioo (t₀ - R ^ (2 * s)) t₀)
                      (Ω ∩ Metric.ball x₀ R) f).toReal ^ 2))) := by
  obtain ⟨Cstep, hCstep, hstep⟩ :=
    publicWeak_nestedBallCutoff_inner_energy_bound_exists
      hd hs0 hs1 hds q r hq hr hgap lambda Lambda hlambda hLambda
  let P : ℝ := 2 * (d : ℝ) + 2 * s + 2
  have hdc : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hP : 0 ≤ P := by dsimp [P]; linarith only [hdc, hs0]
  let theta : ℝ := 1 / (2 * (2 : ℝ) ^ P)
  have htheta : 0 ≤ theta := by dsimp [theta]; positivity
  let C : ℝ := 2 * Cstep * (4 : ℝ) ^ P
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f hu hzero htail hf
  let I : ℝ → Set ℝ := fun rho => Ioo (t₀ - rho ^ (2 * s)) t₀
  let B : ℝ → Set (Space d) := fun rho => Metric.ball x₀ rho
  let D : Set (Space d) := Ω ∩ B R
  let N : ℝ → ℝ≥0∞ := fun rho => mixedLpNorm ∞ 2 (I rho) (B rho) u
  let E : ℝ → ℝ≥0∞ := fun rho =>
    ∫⁻ t in I rho, fractionalEnergy s (B rho) (B rho) (fun x => u (t, x))
  have hD : MeasurableSet D := (hΩ.inter Metric.isOpen_ball).measurableSet
  have hBR : MeasurableSet (B R) := Metric.isOpen_ball.measurableSet
  have hdiff : B R \ D = B R \ Ω := by
    ext x
    simp only [D, Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  have hzeroD : u =ᵐ[volume.restrict (I R ×ˢ (B R \ D))] 0 := by
    simpa only [hdiff] using hzero
  have hregional := publicWeak_localZero_regionalData hd hs0
    (t₀ - R ^ (2 * s)) t₀ K D (B R) u f hu hBR hzeroD
  have hEouter : E R < ∞ := hregional.2.1
  -- A measurable representative is used only to justify mixed-norm monotonicity.
  -- The function being bounded and iterated below remains the original `u`.
  have huMeas : AEMeasurable u (volume.restrict (I R ×ˢ univ)) :=
    hu.2.2.2.1.aemeasurable
  let v : SpaceTime d → ℝ := huMeas.mk u
  have hv : Measurable v := huMeas.measurable_mk
  have huv : u =ᵐ[volume.restrict (I R ×ˢ univ)] v := huMeas.ae_eq_mk
  have hEqOn (J : Set ℝ) (G : Set (Space d)) (hJ : J ⊆ I R) :
      u =ᵐ[volume.restrict (J ×ˢ G)] v :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hJ (subset_univ G)) huv
  have hvzero : v =ᵐ[volume.restrict (I R ×ˢ (B R \ D))] 0 :=
    (hEqOn (I R) (B R \ D) (Subset.rfl)).symm.trans hzeroD
  have hvnorm : mixedLpNorm ∞ 2 (I R) (B R) v ≤
      mixedLpNorm ∞ 2 (I R) D v := by
    unfold mixedLpNorm
    apply eLpNorm_mono_eNorm_ae
      (((measurable_spatial_eLpNorm_two (B R) v hv).aestronglyMeasurable).mono_measure
        Measure.restrict_le_self)
    filter_upwards [ae_slices_of_ae_spacetime_restrict hvzero] with t ht
    simpa only [eNorm_eq_self] using
      eLpNorm_localZero_le D (B R) hD (fun x => v (t, x)) ht
  have hNouter : N R < ∞ := by
    calc
      N R = mixedLpNorm ∞ 2 (I R) (B R) v :=
        mixedLpNorm_congr_ae ∞ 2 (I R) (B R) (hEqOn (I R) (B R) (Subset.rfl))
      _ ≤ mixedLpNorm ∞ 2 (I R) D v := hvnorm
      _ = mixedLpNorm ∞ 2 (I R) D u :=
        (mixedLpNorm_congr_ae ∞ 2 (I R) D (hEqOn (I R) D (Subset.rfl))).symm
      _ < ∞ := hu.2.2.2.2.2.1
  have hI (rho : ℝ) (hrho : R / 2 ≤ rho) (hrhoR : rho ≤ R) : I rho ⊆ I R := by
    have hrho0 : 0 ≤ rho := le_trans (by positivity : 0 ≤ R / 2) hrho
    have hp : rho ^ (2 * s) ≤ R ^ (2 * s) :=
      Real.rpow_le_rpow hrho0 hrhoR (by positivity)
    intro t ht
    exact ⟨(sub_le_sub_left hp t₀).trans_lt ht.1, ht.2⟩
  have hrestrict (rho : ℝ) (hrho : R / 2 ≤ rho) (hrhoR : rho ≤ R) :
      N rho ≤ N R ∧ E rho ≤ E R := by
    have htime := hI rho hrho hrhoR
    have hball : B rho ⊆ B R := Metric.ball_subset_ball hrhoR
    constructor
    · calc
        N rho = mixedLpNorm ∞ 2 (I rho) (B rho) v :=
          mixedLpNorm_congr_ae ∞ 2 (I rho) (B rho) (hEqOn (I rho) (B rho) htime)
        _ ≤ mixedLpNorm ∞ 2 (I rho) (B R) v :=
          mixedLpNorm_mono_space_two ∞ (I rho) hball v hv
        _ ≤ mixedLpNorm ∞ 2 (I R) (B R) v :=
          mixedLpNorm_mono_time ∞ 2 htime (B R) v
        _ = N R :=
          (mixedLpNorm_congr_ae ∞ 2 (I R) (B R)
            (hEqOn (I R) (B R) (Subset.rfl))).symm
    · calc
        E rho ≤ ∫⁻ t in I rho,
            fractionalEnergy s (B R) (B R) (fun x => u (t, x)) :=
          lintegral_mono (fun t => fractionalEnergy_mono s (fun x => u (t, x))
            hball hball)
        _ ≤ E R := lintegral_mono_set htime
  have hfinite (rho : ℝ) (hrho : R / 2 ≤ rho) (hrhoR : rho ≤ R) :
      N rho < ∞ ∧ E rho < ∞ :=
    ⟨lt_of_le_of_lt (hrestrict rho hrho hrhoR).1 hNouter,
      lt_of_le_of_lt (hrestrict rho hrho hrhoR).2 hEouter⟩
  -- Both original outer quantities, and their restrictions, are finite before conversion.
  let F : ℝ → ℝ := fun rho => (N rho).toReal ^ 2 + (E rho).toReal
  have hFnonneg (rho : ℝ) : 0 ≤ F rho :=
    add_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hFbound (rho : ℝ) (hrho : R / 2 ≤ rho) (hrhoR : rho ≤ R) : F rho ≤ F R := by
    have hh := hrestrict rho hrho hrhoR
    have hn : (N rho).toReal ^ 2 ≤ (N R).toReal ^ 2 := by
      apply (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).2
      exact ENNReal.toReal_mono hNouter.ne hh.1
    exact add_le_add hn (ENNReal.toReal_mono hEouter.ne hh.2)
  let base : ℝ :=
    R ^ (-2 * s) * (∫ z in I R ×ˢ B R, (u z) ^ 2) +
      R ^ ((d : ℝ) - 2 * s) *
        (∫ t in I R, (tail s (R / 2) x₀ u t).toReal ^ 2) +
      R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
        4 * s * invExponent q) * (mixedLpNorm q r (I R) D f).toReal ^ 2
  have hbase : 0 ≤ base := by
    dsimp [base]
    exact add_nonneg
      (add_nonneg
        (mul_nonneg (Real.rpow_nonneg hR.le _) (integral_nonneg (fun _ => sq_nonneg _)))
        (mul_nonneg (Real.rpow_nonneg hR.le _) (integral_nonneg (fun _ => sq_nonneg _))))
      (mul_nonneg (Real.rpow_nonneg hR.le _) (sq_nonneg _))
  let A : ℝ := Cstep * R ^ P * base
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hCstep.le (Real.rpow_nonneg hR.le _)) hbase
  have hrec : ∀ x y, R / 2 ≤ x → x < y → y < R →
      F x ≤ theta * F y + A * (y - x) ^ (-P) + 0 := by
    intro x y hx hxy hy
    obtain ⟨_, _, hxbound⟩ :=
      hstep t₀ x₀ R x y hR hx hxy hy.le Ω hΩ K hK u f hu hzero htail hf
    have hdelta : 0 < y - x := sub_pos.mpr hxy
    have hscale : Cstep * (R / (y - x)) ^ P * base = A * (y - x) ^ (-P) := by
      rw [Real.div_rpow hR.le hdelta.le, Real.rpow_neg hdelta.le P]
      dsimp [A]
      ring
    have hh : F x ≤ Cstep * (R / (y - x)) ^ P * base := hxbound
    rw [hscale] at hh
    have houter : 0 ≤ theta * F y := mul_nonneg htheta (hFnonneg y)
    linarith only [hh, houter]
  have hiter := radius_interpolation_iteration P A 0 (F R) (R / 2) R theta F
    hP hA (le_refl 0) (hFnonneg R) (by positivity) (by linarith only [hR])
    htheta (le_refl _)
    (fun rho _ _ => hFnonneg rho)
    (fun rho hrho hrhoR => hFbound rho hrho hrhoR.le) hrec
  have hcancel : R ^ P * (R / 4) ^ (-P) = (4 : ℝ) ^ P := by
    rw [Real.rpow_neg (by positivity : 0 ≤ R / 4) P,
      Real.div_rpow hR.le (by norm_num : 0 ≤ (4 : ℝ)), inv_div]
    have hRP : R ^ P ≠ 0 := (Real.rpow_pos_of_pos hR P).ne'
    field_simp [hRP]
  have hnormal : 2 * (A * ((R - R / 2) / 2) ^ (-P) + 0) = C * base := by
    rw [show (R - R / 2) / 2 = R / 4 by ring]
    calc
      2 * (A * (R / 4) ^ (-P) + 0) =
          2 * Cstep * (R ^ P * (R / 4) ^ (-P)) * base := by dsimp [A]; ring
      _ = C * base := by rw [hcancel]
  rw [hnormal] at hiter
  have hhalf := hfinite (R / 2) (le_refl _) (by linarith only [hR])
  exact ⟨hhalf.1, hhalf.2, hiter⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
