/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.InteriorBoundedCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderTimeContinuity

/-! Terminal-center form of the bounded-data interior Campanato estimate. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

/-- The interior cylinder can end at the original terminal time. The
genuine mean and oscillation are taken on the original backward cylinder. -/
theorem publicWeak_bounded_interior_campanato_closedTop_exists
    {d : ℕ} {s σ lower upper γ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hσ : 0 < σ) (hσs : σ < 2 * s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hγ : 0 < γ) (hγmax : γ < min (2 * s) 1)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hγF : γ ≤ 2 * s - ((d : ℝ) * invExponent r + 2 * s * invExponent q)) :
    ∃ R₀ C : ℝ, 0 < R₀ ∧ R₀ ≤ 1 / 2 ∧ R₀ ^ (2 * s) ≤ 1 / 2 ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
        let I := Ioo (-1 : ℝ) 0
        let B := ball (0 : Space d) 1
        let F := mixedLpNorm q r I B f
        IsWeakSolution s K I B u f →
        F < ∞ →
        (∀ᵐ z ∂volume.restrict (I ×ˢ B), |u z| ≤ M) →
        (∀ᵐ t ∂volume.restrict I, tail s 1 (0 : Space d) u t ≤ ENNReal.ofReal T) →
        ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioc (-1 / 4 : ℝ) 0 →
          x₀ ∈ ball (0 : Space d) (1 / 2) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ R₀ →
          cylinderMeanOscillation s univ t₀ x₀ ρ u ≤ C * (M + T + F.toReal) * ρ ^ γ := by
  have hTwoS : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hTwoS.trans hds
  obtain ⟨R₀, C, hR₀, hR₀₁, hR₀s, hC, hOpen⟩ :=
    publicWeak_bounded_interior_campanato_exists (d := d) hs hs₁ hds hσ hσs hlower hupper
      hγ hγmax hq hr hγF
  refine ⟨R₀, C, hR₀, hR₀₁, hR₀s, hC, ?_⟩
  intro K hK hKH u f M T hM hT I B F hu hf hHeight hTail t₀ x₀ ht₀ hx₀ ρ hρ hρR
  have hopen := hOpen K hK hKH u f M T hM hT hu hf hHeight hTail
  rcases lt_or_eq_of_le ht₀.2 with ht | rfl
  · exact hopen t₀ x₀ ⟨ht₀.1, ht⟩ hx₀ ρ hρ hρR
  let L := I ×ˢ B
  have hL : MeasurableSet L := measurableSet_Ioo.prod measurableSet_ball
  have hLfin : (volume : Measure (SpaceTime d)) L ≠ ∞ := by
    change (volume : Measure (SpaceTime d)) (I ×ˢ B) ≠ ∞
    rw [spacetime_volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_Ioo_lt_top.ne measure_ball_lt_top.ne
  have huL : IntegrableOn u L volume := by
    let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict L) :=
      isFiniteMeasure_restrict.mpr hLfin
    have hm := hu.2.2.2.1.mono_measure (Measure.restrict_mono_set _
      (prod_mono_right (subset_univ B)))
    exact memLp_one_iff_integrable.1 (MemLp.of_bound hm M
      (by simpa only [Real.norm_eq_abs] using hHeight))
  have hFit (t : ℝ) (ht : t ∈ Ioc (-1 / 4 : ℝ) 0) :
      centeredCylinder s univ t x₀ ρ ⊆ L := by
    have hp := (Real.rpow_le_rpow hρ.le hρR hTwoS.le).trans hR₀s
    have hx : ‖x₀‖ < (1 / 2 : ℝ) := by simpa only [mem_ball, dist_zero_right] using hx₀
    have hTime : backwardInterval s t ρ ⊆ I :=
      Ioo_subset_Ioo (by linarith only [ht.1, hp]) ht.2
    have hSpace : ball x₀ ρ ⊆ B := by
      apply ball_subset_of_center_distance
      simp only [sub_zero]
      linarith only [hx, hρR, hR₀₁]
    simpa only [centeredCylinder, univ_inter, L] using prod_mono hTime hSpace
  let l := 𝓝[Ioo (-1 / 4 : ℝ) 0] (0 : ℝ)
  let : NeBot l := right_nhdsWithin_Ioo_neBot (by norm_num)
  have hMem : ∀ᶠ t in l, t ∈ Ioo (-1 / 4 : ℝ) 0 := eventually_mem_nhdsWithin
  have hEvent : ∀ᶠ t in l, centeredCylinder s univ t x₀ ρ ⊆ L :=
    hMem.mono fun t ht => hFit t ⟨ht.1, ht.2.le⟩
  have hLimit := tendsto_cylinderMeanOscillation_time_of_fit hd s 0 x₀ hρ u L hL hLfin huL
    l nhdsWithin_le_nhds hEvent (hFit 0 (by norm_num))
  exact le_of_tendsto hLimit (hMem.mono fun t ht => hopen t x₀ ht hx₀ ρ hρ hρR)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
