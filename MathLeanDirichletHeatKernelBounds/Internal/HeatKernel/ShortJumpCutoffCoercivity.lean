/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CutoffFractionalCross
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ShortJumpLevelForm
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedLipschitzMultiplier
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffNearBounds

/-! The full cutoff energy bound from regional short-jump coercivity. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal

/-- The regional coercivity and separated far loss control the full
energy of the actual positive-level cutoff. The far loss is an upper
bound for the integral over the original oriented exterior pairs. -/
theorem shortJump_positiveLevel_cutoff_coercivity_of_far_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Cχ : ℝ) (hCχ : 0 ≤ Cχ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (r R ρ : ℝ), r < R → R ≤ ρ / 2 →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (u : Space d → ℝ), MemHs s u → ∀ k : ℝ, 0 ≤ k →
      ∀ ξ : Space d → ℝ, (∀ x, ξ x ∈ Icc (0 : ℝ) 1) →
      tsupport ξ ⊆ ball x₀ ((r + R) / 2) →
      LipschitzWith (Real.toNNReal (Cχ / (R - r))) ξ →
      let N := ball x₀ R
      let w : Space d → ℝ := fun x => levelPositivePart k (u x)
      let q : Space d → ℝ := fun x => ξ x * w x
      let p : Space d → ℝ := fun x => ξ x ^ 2 * w x
      let J := jumpTruncatedKernel K ρ
      ∀ B : ℝ,
      -(B * ∫ x in N, w x) ≤ ∫ z in N ×ˢ Nᶜ, energyIntegrand J t u p z →
      (lower / 2) * (fractionalEnergy s univ univ q).toReal ≤
        energyForm J t u p +
          C * (R - r) ^ (-2 * s) * (∫ x in N, w x ^ 2) + B * ∫ x in N, w x := by
  obtain ⟨Cf, hCf, hFractional⟩ := cutoff_fractional_energy_from_regional_exists hd hs
  let Cn := (Cχ ^ 2 + 1) *
    ((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
      ((2 - 2 * s)⁻¹ + (2 * s)⁻¹))
  have hUpper : 0 < upper := hlower.trans_le hupper
  have hV := unit_ball_volume_real_pos hd
  have hCn : 0 < Cn := by
    dsimp only [Cn]
    have hD : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have hA : 0 < 2 - 2 * s := by linarith only [hs₁]
    positivity
  let C := Cn * upper + lower * Cf * (1 / 2 : ℝ) ^ (-2 * s)
  have hC : 0 < C :=
    add_pos (mul_pos hCn hUpper)
      (mul_pos (mul_pos hlower hCf) (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨C, hC, ?_⟩
  intro x₀ r R ρ hrR hRρ K hK t u hu k hk ξ hξRange hξSupp hξLip
    N w q p J B hFar
  let g := (R - r) / 2
  have hg : 0 < g := half_pos (sub_pos.mpr hrR)
  have hCut (x : Space d) (hx : x ∉ ball x₀ (R - g)) : ξ x = 0 := by
    apply Function.notMem_support.mp
    intro hx'
    apply hx
    have hEq : R - g = (r + R) / 2 := by dsimp only [g]; ring
    rw [hEq]
    exact hξSupp (subset_tsupport ξ hx')
  have hCutN (x : Space d) (hx : x ∉ N) : ξ x = 0 :=
    hCut x (fun h => hx (ball_subset_ball (sub_le_self R hg.le) h))
  have hξBound (x : Space d) : |ξ x| ≤ 1 := by
    rw [abs_of_nonneg (hξRange x).1]
    exact (hξRange x).2
  have hw : MemHs s w := hu.levelPositivePart s hk
  have hq : MemHs s q := (MemHs.mul_boundedLipschitz hd hs hs₁ hξBound hξLip hw).1
  have hp : MemHs s p := by
    have heq : p = (fun x => ξ x * q x) := by funext x; dsimp only [p, q]; ring
    rw [heq]
    exact (MemHs.mul_boundedLipschitz hd hs hs₁ hξBound hξLip hq).1
  have hWlp : MemLp w 2 (volume.restrict N) := hw.1.mono_measure Measure.restrict_le_self
  have hqZero (x : Space d) (hx : x ∉ ball x₀ (R - g)) : q x = 0 := by
    simp only [q, hCut x hx, zero_mul]
  have hpZero (x : Space d) (hx : x ∉ N) : p x = 0 := by
    simp only [p, hCutN x hx, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
  have hw0 (x : Space d) : 0 ≤ w x := le_max_right _ _
  have hqSquare (x : Space d) : q x ^ 2 ≤ w x ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (hξRange x).1 (hw0 x))
      (mul_le_of_le_one_left (hw0 x) (hξRange x).2) 2
  have hGFull := hFractional x₀ R g hg q w hq hWlp hqZero hqSquare
  have hReg := shortJump_positiveLevel_regional_cutoff_integral
    hd hK hlower hupper t x₀ hRρ u hu k hk ξ hq hp
  let E : Space d × Space d → ℝ := fun z =>
    w z.1 * w z.2 * (ξ z.1 - ξ z.2) ^ 2 * (J t z.1 z.2).toReal
  have hJMeas : Measurable (fun z : Space d × Space d => J t z.1 z.2) := by
    let f : ℝ × Space d × Space d → ℝ≥0∞ := fun z => J z.1 z.2.1 z.2.2
    have hf : Measurable f := jumpTruncatedKernel_measurable hK ρ
    let H : Space d × Space d → ℝ × Space d × Space d := fun z => (t, z)
    have hmap : Measurable H := measurable_const.prodMk measurable_id
    change Measurable (f ∘ H)
    exact hf.comp hmap
  have hJUpper (x y : Space d) (hxy : x ≠ y) :
      J t x y ≤ ENNReal.ofReal (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
    jumpTruncatedKernel_upper hK ρ t hxy
  obtain ⟨_, hNear⟩ := givenCutoff_near_error_bound hd hs hs₁ hCχ x₀ hrR
    (Cnear := Cn) rfl ξ hξRange hξLip upper J hUpper.le t hJMeas hJUpper w hWlp
  have hS := energyForm_eq_regional_add_cross_of_symmetric J t
    (jumpTruncatedKernel_symmetric hK ρ t) N measurableSet_ball u p hpZero
    (shortJump_integrand_integrable_of_memHs hd hK hlower hupper ρ t hu hp)
  have hNear' : (1 / 2 : ℝ) * (∫ z in N ×ˢ N, E z) ≤
      Cn * upper * (R - r) ^ (-2 * s) * (∫ x in N, w x ^ 2) :=
    (le_abs_self _).trans hNear
  have hPow : g ^ (-2 * s) = (1 / 2 : ℝ) ^ (-2 * s) * (R - r) ^ (-2 * s) := by
    change ((R - r) / 2) ^ (-2 * s) = _
    rw [show (R - r) / 2 = (1 / 2) * (R - r) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (sub_nonneg.mpr hrR.le)]
  let A := ∫ x in N, w x ^ 2
  let G := ∫ z in N ×ˢ N, (gagliardoDifference s q z) ^ 2
  let S := ∫ z in N ×ˢ N, energyIntegrand J t u p z
  let Z := ∫ z in N ×ˢ Nᶜ, energyIntegrand J t u p z
  change lower * G ≤ S + (∫ z in N ×ˢ N, E z) at hReg
  change _ ≤ G + 2 * (Cf * g ^ (-2 * s) * A) at hGFull
  change energyForm J t u p = (1 / 2 : ℝ) * S + Z at hS
  have hF := mul_le_mul_of_nonneg_left hGFull (div_nonneg hlower.le zero_le_two)
  rw [hPow] at hF
  change (lower / 2) * (fractionalEnergy s univ univ q).toReal ≤
    energyForm J t u p + C * (R - r) ^ (-2 * s) * A + B * ∫ x in N, w x
  dsimp only [C]
  nlinarith only [hF, hReg, hNear', hS, hFar]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
