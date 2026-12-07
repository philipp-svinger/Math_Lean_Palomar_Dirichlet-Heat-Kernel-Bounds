/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyExcessAllRadii
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.LocalMeanOscillation

/-! The Campanato oscillation on cylinders within two radii of the boundary. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- At a boundary-scale center the true Campanato oscillation is bounded
by the weighted mass with the physical factor `ρ^s`. -/
theorem morrey_boundary_scale_oscillation_le_weighted_mass
    {d : ℕ} {s t₀ ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (x₀ : Space d)
    (hDepth : boundaryDistance Ω x₀ ≤ 2 * ρ) (u : SpaceTime d → ℝ) :
    let Q := centeredCylinder s Ω t₀ x₀ ρ
    AEStronglyMeasurable u (volume.restrict Q) →
    IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) Q volume →
    IntegrableOn u Q volume ∧
    (∫ z in Q, |u z - cylinderAverage s Ω t₀ x₀ ρ u|) ≤
      (2 * (3 : ℝ) ^ s) * ρ ^ s * ∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s := by
  intro Q hu hWeight
  let c := (3 * ρ) ^ s
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hQ : MeasurableSet Q := measurableSet_Ioo.prod (hΩ.measurableSet.inter measurableSet_ball)
  have hFin : (volume : Measure (SpaceTime d)) Q < ∞ := by
    change (volume : Measure (SpaceTime d)) (backwardInterval s t₀ ρ ×ˢ (Ω ∩ ball x₀ ρ)) < ∞
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioo_lt_top
      ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top)
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr hFin.ne
  have hPoint : ∀ᵐ z ∂volume.restrict Q, ‖u z‖ ≤ c *
      (|u z| / boundaryDistance Ω z.2 ^ s) := by
    filter_upwards [ae_restrict_mem hQ] with z hz
    have hPos := boundaryDistance_pos hΩ hΩc hz.2.1
    have hDist : dist z.2 x₀ < ρ := hz.2.2
    have hδ := boundaryDistance_le_add_dist Ω z.2 x₀
    have hBound : boundaryDistance Ω z.2 ≤ 3 * ρ := by linarith only [hDist, hδ, hDepth]
    rw [Real.norm_eq_abs, ← mul_div_assoc, le_div_iff₀ (Real.rpow_pos_of_pos hPos _), mul_comm c]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hPos.le hBound hs.le) (abs_nonneg _)
  have hInt : IntegrableOn u Q volume := (hWeight.const_mul c).mono' hu hPoint
  have hMass : (∫ z in Q, |u z|) ≤ c * ∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s := by
    have hn : IntegrableOn (fun z => |u z|) Q volume := by
      change Integrable (fun z => |u z|) (volume.restrict Q)
      simpa only [Real.norm_eq_abs] using hInt.norm
    have he := integral_mono_ae hn (hWeight.const_mul c)
      (hPoint.mono fun _ hz => by simpa only [Real.norm_eq_abs] using hz)
    exact he.trans_eq (integral_const_mul c (fun z : SpaceTime d => |u z| / boundaryDistance Ω z.2
      ^ s))
  refine ⟨hInt, ?_⟩
  have h := integral_abs_sub_average_le_twice_abs_sub_const (volume.restrict Q) u hInt 0
  simp only [sub_zero] at h
  refine h.trans ((mul_le_mul_of_nonneg_left hMass (by norm_num)).trans_eq ?_)
  dsimp only [c]
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hρ.le]
  ring

/-- The boundary-scale case in the Campanato proof, with the original
weighted excess, actual cylinder mean, and both forcing regimes. -/
theorem morrey_boundary_campanato_on_compact_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 < σ) (hσs : σ < s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧ R₀ ≤ 1 / 16 ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (u f : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
        let I := backwardInterval s t₀ R₀
        let D := Ω ∩ ball x₀ R₀
        let S := tailTimeNorm ∞ I s 1 (0 : Space d) u
        let F := (mixedLpNorm q r I D f).toReal
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let β := min (s - ε) (2 * s - k)
        IsWeakSolution s K I D u f →
        u =ᵐ[volume.restrict (I ×ˢ (ball x₀ R₀ \ Ω))] 0 →
        mixedLpNorm q r I D f < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ → boundaryDistance Ω x₀ ≤ 2 * ρ →
          (∫ z in centeredCylinder s Ω t₀ x₀ ρ, |u z - cylinderAverage s Ω t₀ x₀ ρ u|) ≤
            C * ρ ^ ((d : ℝ) + 2 * s + β) * (M + S.toReal + F) := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hR₀fit, hMorrey⟩ := morrey_excess_all_radii_on_compact_patch_exists
    hd hs hs₁ hds hα hσ hσs hε hεs hlambda hLambda hq hr hgap hΩ hΩc
  let C := 2 * (3 : ℝ) ^ s * C₀
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hC₀
  refine ⟨C, R₀, hC, hR₀, hR₀fit, ?_⟩
  intro K hK hHolder t₀ x₀ ht₀ hx₀ u f M hM I D S F k β hu hZero hF hHeight hS ρ hρ hρfit hDepth
  obtain ⟨hInt, _, hBound⟩ := hMorrey K hK hHolder t₀ x₀ ht₀ hx₀ u f M hM
    hu hZero hF hHeight hS ρ hρ hρfit
  let Q := centeredCylinder s Ω t₀ x₀ ρ
  have hI : backwardInterval s t₀ ρ ⊆ I := by
    apply backwardInterval_subset _ le_rfl
    exact sub_le_sub_left (Real.rpow_le_rpow hρ.le hρfit (by positivity)) _
  have huQ : AEStronglyMeasurable u (volume.restrict Q) := hu.2.2.2.1.mono_measure
    (Measure.restrict_mono_set _ (prod_mono hI (subset_univ _)))
  obtain ⟨_, hOsc⟩ := morrey_boundary_scale_oscillation_le_weighted_mass hs hρ
    Ω hΩ.1 hΩc x₀ hDepth u huQ hInt
  have hMass : (∫ z in Q, |u z| / boundaryDistance Ω z.2 ^ s) ≤
      morreyExcess s σ Ω t₀ x₀ ρ u := by
    unfold morreyExcess
    exact le_add_of_nonneg_right (by positivity)
  refine hOsc.trans ((mul_le_mul_of_nonneg_left (hMass.trans hBound) (by positivity)).trans_eq ?_)
  have hExponent : s + ((d : ℝ) + 2 * s + min (s - k) (-ε)) = (d : ℝ) + 2 * s + β := by
    dsimp only [β]
    rcases le_total (s - k) (-ε) with h | h
    · rw [min_eq_left h, min_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, min_eq_left (by linarith)]
      ring
  dsimp only [C]
  rw [show (2 * (3 : ℝ) ^ s * ρ ^ s) *
      (C₀ * ρ ^ ((d : ℝ) + 2 * s + min (s - k) (-ε)) * (M + S.toReal + F)) =
      (2 * (3 : ℝ) ^ s * C₀) * (ρ ^ s * ρ ^ ((d : ℝ) + 2 * s + min (s - k) (-ε))) *
      (M + S.toReal + F) by ring, ← Real.rpow_add hρ, hExponent]

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
