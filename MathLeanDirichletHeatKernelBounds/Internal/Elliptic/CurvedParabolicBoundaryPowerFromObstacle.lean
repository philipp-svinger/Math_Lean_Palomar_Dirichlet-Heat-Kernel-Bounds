/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicBoundaryEnlargementLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TranslatedBarrierObstacle
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryPowerSupersolution
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BufferedSymmetricKernelEnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.NormalizedClosedExteriorCap
import Mathlib.Analysis.SpecificLimits.Basic

/-! The enlarged distance powers that supply the curved-cap comparison. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- A closed exterior cap satisfying the normalized chart and density
conditions gives the crude boundary power bound for the original weak
equation. The powers of the translated auxiliary domains are the actual
supersolutions used before any limiting comparison. -/
theorem parabolic_boundary_power_from_closed_obstacle_exists
    {d : ℕ} {s lower upper c r₀ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hc : 0 < c) (hr₀ : 0 < r₀) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ s ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (g : Space d → ℝ), LipschitzOnWith (1 / 2) g (ball 0 1) →
        (∀ x ∈ ball (0 : Space d) 1, x ∈ H ↔ g x < inner ℝ x ν) →
      ∀ (F : Set (Space d)), IsClosed F → F ⊆ closedBall 0 (31 / 128) →
        (∀ x ∈ F, inner ℝ x ν ≤ g x) →
        Hᶜ ∩ ball (0 : Space d) (1 / 8) ⊆ F →
        ExteriorMeasureDensity Fᶜ c r₀ →
      let I := Ioo (-1 : ℝ) 0
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T L : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
          |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 16)),
          |u z| ≤ C * (M + T + L) * boundaryDistance H z.2 ^ κ := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  let b := min (min c (1 / 4) * min r₀ 2 / (4 * 2)) (1 / 8)
  have hb : 0 < b := by
    dsimp only [b]
    positivity
  obtain ⟨κ, γ, hκ, hκs, hγ, hPower⟩ :=
    exists_small_regularized_boundaryDistance_power_supersolution hd hs hs₁ hlower hupper hb
  let A := ((2 / 3 : ℝ) * (1 / 256)) ^ κ
  let B := (γ / 2) * (4 : ℝ) ^ (κ - 2 * s)
  let Cb := (2 : ℝ) ^ κ
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < B := mul_pos (half_pos hγ) (Real.rpow_pos_of_pos (by norm_num) _)
  have hCb : 0 < Cb := Real.rpow_pos_of_pos (by norm_num) _
  obtain ⟨C, hC, hComparison⟩ := parabolic_boundary_power_of_enlarging_supersolutions_exists
    hd hs hs₁ hds hlower hupper hκ hA hB hCb
  refine ⟨κ, C, hκ, hκs, hC, ?_⟩
  intro K₀ hK hTrans H hH hOrigin ν hν g hLip hGraph F hF hSmall hBelow hNear hDensity
  let ε (n : ℕ) : ℝ := (1 / 1024 : ℝ) * (1 / ((n : ℝ) + 1))
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hεSmall (n : ℕ) : ε n ≤ 1 / 512 := by
    have h : 1 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
    exact (mul_le_of_le_one_right (by norm_num) h).trans (by norm_num)
  have hεZero : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 1024 : ℝ)
  let D := H ∩ ball (0 : Space d) (1 / 4)
  have hD : MeasurableSet D := hH.measurableSet.inter measurableSet_ball
  have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hEach (n : ℕ) :
      ∃ W : Space d → ℝ, Measurable W ∧ (∀ x, 0 ≤ W x) ∧ MemLocalEnergy s D univ W ∧
        weightedTailNorm s W < ⊤ ∧
        (∀ x ∈ H, x ∈ ball (0 : Space d) (3 / 4) → x ∉ ball (0 : Space d) (1 / 4) →
          A ≤ W x) ∧
        (∀ x ∈ H ∩ ball (0 : Space d) (1 / 16),
          W x ≤ Cb * (boundaryDistance H x + ε n) ^ κ) ∧
        ∀ p : HsZero d s D, (∀ᵐ x ∂volume.restrict D, 0 ≤ HsZero.toL2Domain s D p x) →
          B * (∫ x in D, energyTestRep p x) ≤ energyForm (fun _ => K₀) 0 W (energyTestRep p) := by
    let a := ε n • ν
    let Ω := ball (0 : Space d) 2 \ (Homeomorph.addLeft a) ⁻¹' F
    obtain ⟨hΩ, hΩBdd, hExterior, hDΩ, hShell, hNearDepth⟩ :=
      translated_closed_obstacle_barrier_geometry H hH hOrigin ν hν
        g hLip hGraph F hF hSmall hBelow hNear (ε n) (hε n) (hεSmall n)
    have hDensityΩ : ExteriorMeasureDensityAllScales Ω b :=
      exteriorMeasureDensityAllScales_ball_sdiff_translate hd F hF (by norm_num) hDensity a
    obtain ⟨δ, hδLip, hδSmooth, hδCompare, hOp⟩ :=
      hPower Ω hΩ hΩBdd hExterior hDensityΩ
    let W (x : Space d) := δ x ^ κ
    have hδ (x : Space d) : 0 ≤ δ x :=
      (mul_nonneg (by norm_num) (boundaryDistance_nonneg Ω x)).trans (hδCompare x).1
    have hWNonneg (x : Space d) : 0 ≤ W x := Real.rpow_nonneg (hδ x) _
    have hCont : Continuous W := (Real.continuous_rpow_const hκ.le).comp hδLip.continuous
    have hSmooth : ContDiffOn ℝ ∞ W Ω :=
      hδSmooth.rpow_const_of_ne (fun x hx =>
        ((mul_pos (by norm_num) (boundaryDistance_pos hΩ hExterior hx)).trans_le
          (hδCompare x).1).ne')
    have hOutNorm : ‖(3 : ℝ) • ν‖ = 3 := by simp [norm_smul, hν]
    have hOut : (3 : ℝ) • ν ∈ Ωᶜ := by
      intro h
      exact (by norm_num : ¬ (3 : ℝ) < 2) (hOutNorm ▸ mem_ball_zero_iff.mp h.1)
    have hDepthUpper (x : Space d) : boundaryDistance Ω x ≤ ‖x‖ + 3 := by
      refine (infDist_le_dist_of_mem hOut).trans ?_
      simpa only [dist_eq_norm, hOutNorm] using norm_sub_le x ((3 : ℝ) • ν)
    have hBoundW (x : Space d) : |W x| ≤ (10 : ℝ) ^ κ := by
      rw [abs_of_nonneg (hWNonneg x)]
      by_cases hx : x ∈ Ω
      · have hNorm := mem_ball_zero_iff.mp hx.1
        exact Real.rpow_le_rpow (hδ x) ((hδCompare x).2.trans
          (by linarith only [hDepthUpper x, hNorm])) hκ.le
      · have hZero : δ x = 0 := le_antisymm
          (by simpa only [boundaryDistance_zero_of_compl hx, mul_zero] using (hδCompare x).2)
          (hδ x)
        change δ x ^ κ ≤ _
        rw [hZero, Real.zero_rpow hκ.ne']
        positivity
    have hSource (x : Space d) (hx : x ∈ D) :
        2 * B ≤ symmetricKernelOperator (fun _ => K₀) 0 W x := by
      have hxΩ : x ∈ Ω := hDΩ (subset_closure hx)
      have hNorm := mem_ball_zero_iff.mp hx.2
      have hD4 : boundaryDistance Ω x ≤ 4 := by linarith only [hNorm, hDepthUpper x]
      have hDpos := boundaryDistance_pos hΩ hExterior hxΩ
      have hExp : κ - 2 * s ≤ 0 := by linarith only [hκs, hs]
      have h := (hOp (fun _ => K₀) hK 0 κ hκ le_rfl x hxΩ).2
      change γ * boundaryDistance Ω x ^ (κ - 2 * s) ≤
        symmetricKernelOperator (fun _ => K₀) 0 W x at h
      calc
        _ = γ * (4 : ℝ) ^ (κ - 2 * s) := by dsimp only [B]; ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hDpos hD4 hExp) hγ.le).trans h
    obtain ⟨hEnergy, hTailW, hForm⟩ := buffered_symmetricKernelOperator_supersolution
      hd hs hs₁ hlower hupper K₀ hK hTrans D Ω hD hDb hΩ hDΩ W hCont hSmooth
      ((10 : ℝ) ^ κ) (by positivity) hBoundW hSource
    refine ⟨W, hCont.measurable, hWNonneg, hEnergy, hTailW, ?_, ?_, hForm⟩
    · intro x _ hx hx'
      apply Real.rpow_le_rpow (by positivity) _ hκ.le
      exact (mul_le_mul_of_nonneg_left (hShell x hx hx') (by norm_num)).trans (hδCompare x).1
    · intro x hx
      have he := (hδCompare x).2.trans (mul_le_mul_of_nonneg_left (hNearDepth x hx) (by norm_num))
      exact (Real.rpow_le_rpow (hδ x) he hκ.le).trans_eq
        (Real.mul_rpow (by norm_num) (add_nonneg (boundaryDistance_nonneg H _) (hε n).le))
  choose W hW using hEach
  exact hComparison H hH K₀ hK (1 / 16) (by norm_num) W ε (fun n => (hε n).le) hεZero hW

/-- On the normalized small-slope graph, the actual closed exterior cap
and its translates give the crude boundary power estimate uniformly
in the geometry and the original weak solution. -/
theorem parabolic_boundary_power_from_normalized_graph_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ s ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (H : Set (Space d)), IsOpen H → (0 : Space d) ∈ frontier H →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      ∀ (g : Space d → ℝ), g 0 = 0 → LipschitzOnWith (1 / 32) g (ball 0 1) →
        (∀ x ∈ ball (0 : Space d) 1, x ∈ H ↔ g x < inner ℝ x ν) →
      let I := Ioo (-1 : ℝ) 0
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s (fun _ => K₀) I (H ∩ ball 0 1) u f →
        u =ᵐ[(volume : Measure (SpaceTime d)).restrict (I ×ˢ (ball 0 1 \ H))] 0 →
      ∀ (M T L : ℝ), 0 ≤ M → 0 ≤ T → 0 ≤ L →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ ball (0 : Space d) (3 / 4)),
          |u z| ≤ M) →
        (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
          weightedTailNorm s (fun x => u (t, x)) ≤ ENNReal.ofReal T) →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I ×ˢ (H ∩ ball 0 1)), |f z| ≤ L) →
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 / 2 : ℝ) 0 ×ˢ ball (0 : Space d) (1 / 16)),
          |u z| ≤ C * (M + T + L) * boundaryDistance H z.2 ^ κ := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨κ, C, hκ, hκs, hC, hPower⟩ := parabolic_boundary_power_from_closed_obstacle_exists
    (d := d) (c := 1 / 32) (r₀ := 3 / 16) hs hs₁ hds hlower hupper (by norm_num) (by norm_num)
  refine ⟨κ, C, hκ, hκs, hC, ?_⟩
  intro K₀ hK hTrans H hH hOrigin ν hν g hZero hLip hGraph
  obtain ⟨F, hF, hSmall, hBelow, hNear, hDensity⟩ :=
    exists_normalized_closed_exterior_cap hd H hH ν hν g hZero hLip hGraph
  have hSlope : (1 / 32 : NNReal) ≤ 1 / 2 := by
    exact_mod_cast (by norm_num : (1 / 32 : ℝ) ≤ 1 / 2)
  exact hPower K₀ hK hTrans H hH hOrigin ν hν g (hLip.weaken hSlope) hGraph
    F hF hSmall hBelow hNear hDensity

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
