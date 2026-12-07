/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.MovingBarrierQuotientHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools

/-! The bounded moving quotient gives sharp growth of the original weak solution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The true bounded quotient and the sharp upper bound of the stationary
barrier yield `d_Ω^s` growth. The exterior-zero data give the same growth
bound almost everywhere on the whole physical eighth patch. -/
theorem sharp_boundary_growth_on_fixed_cap_exists
    {d : ℕ} {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ C : ℝ, 0 < C ∧
      let J := Ioo (-1 : ℝ) 0
      let A := cylinder s Ω (1 / 8)
      let P := cylinder s (univ : Set (Space d)) (1 / 8)
      ∀ K : Kernel d, IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (J ×ˢ univ) K →
      ∀ (u f : SpaceTime d → ℝ),
        let B := Ω ∩ ball (0 : Space d) 1
        let M := eLpNorm u ∞ (volume.restrict (J ×ˢ univ))
        let F := mixedLpNorm q r J B f
        let N := M.toReal + F.toReal
        IsWeakSolution s K J B u f →
        u =ᵐ[volume.restrict (J ×ˢ (ball 0 1 \ Ω))] 0 →
        M < ∞ → F < ∞ →
        (∀ᵐ z ∂volume.restrict P, |u z| ≤ C * N * boundaryDistance Ω z.2 ^ s) ∧
        ∃ v : SpaceTime d → ℝ, IsContinuousRepresentativeOn A u v ∧
          ∀ z ∈ A, |v z| ≤ C * N * boundaryDistance Ω z.2 ^ s := by
  let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
  have hk : k < s := hGap
  let β := min σ (s - k) / 2
  have hGap' : 0 < s - k := sub_pos.mpr hk
  have hβ : 0 < β := half_pos (lt_min hσ hGap')
  have hβσ : β < σ := by
    dsimp only [β]
    linarith only [hσ, min_le_left σ (s - k)]
  have hβk : β ≤ s - k := by
    dsimp only [β]
    linarith only [hGap', min_le_right σ (s - k)]
  obtain ⟨_, b, H, A₀, hb, hH, hA₀, _, _, _, _, _, _, hQuotient⟩ :=
    moving_frozen_barrier_quotient_holder_on_fixed_cap_exists hs hs₁ hds hα hαs
      hβ hβσ hσs hlower hupper hq hr hβk Ω D hΩ hD h₀ hIn hOut
  let C := A₀ * H
  refine ⟨C, mul_pos hA₀ hH, ?_⟩
  intro J A P K hK hKH u f B M F N hu huZero hM hF
  obtain ⟨ψ, hBarrier, hψCont, hQuotient⟩ := hQuotient K hK hKH
  obtain ⟨v, hRep, hvCont, hNorm⟩ := hQuotient u f hu huZero hM hF
  let U (z : SpaceTime d) := v z * ψ z z.2
  have hΩc : Ωᶜ.Nonempty := by
    have h := h₀
    rw [hΩ.1.frontier_eq] at h
    exact ⟨0, h.2⟩
  have hN : 0 ≤ N := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hSup := (parabolicHolder_pointwise_of_finite s β (closure A) v
    (hNorm.trans_lt ENNReal.ofReal_lt_top).ne).1
  have hNormReal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hA₀.le hN))
  have hAP : A ⊆ cylinder s Ω (1 / 4) := by
    change cylinder s Ω (1 / 8) ⊆ cylinder s Ω (1 / 4)
    rw [← centeredCylinder_zero_eq s Ω (1 / 8), ← centeredCylinder_zero_eq s Ω (1 / 4)]
    exact centeredCylinder_mono hs (by norm_num) (by norm_num)
  have hAmeas : MeasurableSet A := measurableSet_Ioo.prod (hΩ.1.measurableSet.inter
    measurableSet_ball)
  have hBarrierAt (z : SpaceTime d) (hz : z ∈ A) :
      0 < ψ z z.2 ∧ ψ z z.2 ≤ H * boundaryDistance Ω z.2 ^ s := by
    obtain ⟨_, _, _, _, _, _, _, _, hPowers⟩ := hBarrier z
    obtain ⟨hLower, hUpper⟩ := hPowers z.2 (hAP hz).2
    exact ⟨(mul_pos hb (Real.rpow_pos_of_pos (boundaryDistance_pos hΩ.1 hΩc hz.2.1) _)).trans_le
      hLower, hUpper⟩
  have hPoint : ∀ z ∈ A, |U z| ≤ C * N * boundaryDistance Ω z.2 ^ s := by
    intro z hz
    obtain ⟨hPos, hUpper⟩ := hBarrierAt z hz
    change |v z * ψ z z.2| ≤ _
    rw [abs_mul, abs_of_pos hPos]
    exact (mul_le_mul ((hSup z (subset_closure hz)).trans hNormReal) hUpper hPos.le
      (mul_nonneg hA₀.le hN)).trans_eq (by dsimp only [C]; ring)
  have hUEq : u =ᵐ[volume.restrict A] U := by
    filter_upwards [hRep.2, ae_restrict_mem hAmeas] with z hz hzA
    change u z / ψ z z.2 = v z at hz
    change u z = v z * ψ z z.2
    exact (div_eq_iff (hBarrierAt z hzA).1.ne').mp hz
  refine ⟨?_, ⟨U, ⟨(hvCont.mono subset_closure).mul (hψCont.mono hAP), hUEq⟩, hPoint⟩⟩
  let I := Ioo (-((1 / 8 : ℝ) ^ (2 * s))) 0
  let E := I ×ˢ (ball (0 : Space d) (1 / 8) \ Ω)
  have hEmeas : MeasurableSet E := measurableSet_Ioo.prod (measurableSet_ball.diff
    hΩ.1.measurableSet)
  have hPmeas : MeasurableSet P := by
    dsimp only [P, cylinder]
    rw [univ_inter]
    exact measurableSet_Ioo.prod measurableSet_ball
  have hI : I ⊆ J := by
    have hTime : (1 / 8 : ℝ) ^ (2 * s) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
    exact Ioo_subset_Ioo (by linarith only [hTime]) le_rfl
  have hEZero : u =ᵐ[volume.restrict E] 0 :=
    ae_restrict_of_ae_restrict_of_subset
      (prod_mono hI (Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num)))) huZero
  have hInt : ∀ᵐ z ∂volume.restrict A, |u z| ≤ C * N * boundaryDistance Ω z.2 ^ s := by
    filter_upwards [hUEq, ae_restrict_mem hAmeas] with z hz hzA
    rw [hz]
    exact hPoint z hzA
  apply (ae_restrict_iff' hPmeas).2
  filter_upwards [(ae_restrict_iff' hAmeas).1 hInt, (ae_restrict_iff' hEmeas).1 hEZero]
    with z hzI hzE hzP
  by_cases hx : z.2 ∈ Ω
  · exact hzI ⟨hzP.1, hx, hzP.2.2⟩
  · have hzero : u z = 0 := hzE ⟨hzP.1, hzP.2.2, hx⟩
    rw [hzero, abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hA₀.le hH.le) hN)
      (Real.rpow_nonneg (boundaryDistance_nonneg _ _) _)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
