/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SymmetricKernelLocalSmoothness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundaryDistancePowerBounds
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import Mathlib.Tactic.FieldSimp

/-! The exterior mass dominates the signed error in the small-power operator. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The two radial moments of the signed error, at one sixth of the
boundary depth, both have the operator's scale `D ^ (-2*s)`. -/
private theorem boundaryPower_radial_error_integrals
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (x : Space d) (D : ℝ), 0 < D →
      let N := ball x (D / 6)
      IntegrableOn (fun y => ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s)) N ∧
      IntegrableOn (fun y => ‖y - x‖ ^ (s - (d : ℝ) - 2 * s)) Nᶜ ∧
      (∫ y in N, ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s)) / D ^ (2 : ℕ) ≤
        A * D ^ (-2 * s) ∧
      (∫ y in Nᶜ, ‖y - x‖ ^ (s - (d : ℝ) - 2 * s)) / D ^ s ≤
        B * D ^ (-2 * s) := by
  obtain ⟨A, hA, hNear⟩ := integral_norm_rpow_ball_bound hd
    (show -(d : ℝ) < 2 - (d : ℝ) - 2 * s by linarith only [hs₁])
  obtain ⟨B, hB, hFar⟩ := integral_norm_rpow_compl_ball_bound hd
    (show s - (d : ℝ) - 2 * s < -(d : ℝ) by linarith only [hs])
  have hSix : 0 < (1 / 6 : ℝ) := by norm_num
  refine ⟨A * (1 / 6 : ℝ) ^ (2 - 2 * s), B * (1 / 6 : ℝ) ^ (-s),
    mul_pos hA (Real.rpow_pos_of_pos hSix _), mul_pos hB (Real.rpow_pos_of_pos hSix _), ?_⟩
  intro x D hD N
  have hr : 0 < D / 6 := div_pos hD (by norm_num)
  obtain ⟨hNint, hN⟩ := hNear x (D / 6) hr
  obtain ⟨hFint, hF⟩ := hFar x (D / 6) hr
  refine ⟨hNint, hFint, ?_, ?_⟩
  · have hExp : (d : ℝ) + (2 - (d : ℝ) - 2 * s) = 2 - 2 * s := by ring
    rw [hExp] at hN
    change (∫ y in ball x (D / 6), ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s)) / D ^ (2 : ℕ) ≤ _
    refine (div_le_div_of_nonneg_right hN (sq_nonneg D)).trans_eq ?_
    calc
      _ = (A * (1 / 6 : ℝ) ^ (2 - 2 * s)) * (D ^ (2 - 2 * s) / D ^ (2 : ℝ)) := by
        rw [show D / 6 = (1 / 6 : ℝ) * D by ring, Real.mul_rpow hSix.le hD.le, Real.rpow_two]
        ring
      _ = _ := by rw [← Real.rpow_sub hD, show 2 - 2 * s - 2 = -2 * s by ring]
  · have hExp : (d : ℝ) + (s - (d : ℝ) - 2 * s) = -s := by ring
    rw [hExp] at hF
    change (∫ y in (ball x (D / 6))ᶜ, ‖y - x‖ ^ (s - (d : ℝ) - 2 * s)) / D ^ s ≤ _
    refine (div_le_div_of_nonneg_right hF (Real.rpow_nonneg hD.le _)).trans_eq ?_
    calc
      _ = (B * (1 / 6 : ℝ) ^ (-s)) * (D ^ (-s) / D ^ s) := by
        rw [show D / 6 = (1 / 6 : ℝ) * D by ring, Real.mul_rpow hSix.le hD.le]
        ring
      _ = _ := by rw [← Real.rpow_sub hD, show -s - s = -2 * s by ring]

/-- Lower-bound the actual symmetric integral by the exterior mass times
the central height, less the two error integrals of size proportional to
the exponent. The supported exterior contribution of one reflected term
already suffices. -/
theorem boundaryPower_operator_lower_of_secondDifference_exists
    {d : ℕ} (hd : 0 < d) {s lower upper C₀ : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Space d)), IsOpen Ω → Ωᶜ.Nonempty →
      ∀ (δ : Space d → ℝ), LipschitzWith 2 δ →
      (∀ y, (2 / 3) * boundaryDistance Ω y ≤ δ y ∧ δ y ≤ 2 * boundaryDistance Ω y) →
      (∀ x ∈ Ω, ∀ h : Space d, ‖h‖ ≤ boundaryDistance Ω x / 6 →
        |δ (x + h) + δ (x - h) - (δ x + δ x)| ≤ C₀ * ‖h‖ ^ 2 / boundaryDistance Ω x) →
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t κ : ℝ), 0 < κ → κ ≤ s → ∀ x ∈ Ω,
        let W (y : Space d) := δ y ^ κ
        let G (y : Space d) := symmetricKernelIncrement W x y * (K t x y).toReal
        Integrable G → W x * (∫ y in Ωᶜ, (K t x y).toReal) -
          C * κ * W x * boundaryDistance Ω x ^ (-2 * s) ≤ ∫ y, G y := by
  obtain ⟨A, B, hA, hB, hRadial⟩ := boundaryPower_radial_error_integrals (d := d) hd hs hs₁
  have hU : 0 < upper := hlower.trans_le hupper
  let Cn := (3 / 2 : ℝ) * C₀ * upper * A
  let Cf := (2 / s) * (9 : ℝ) ^ s * upper * B
  have hCn : 0 < Cn := by dsimp only [Cn]; positivity
  have hCf : 0 < Cf := by dsimp only [Cf]; positivity
  refine ⟨Cn + Cf, add_pos hCn hCf, ?_⟩
  intro Ω hΩ hExterior δ hLip hCompare hQuad K hK t κ hκ hκs x hx W G hIntegrable
  classical
  let D := boundaryDistance Ω x
  let N := ball x (D / 6)
  let E := Ωᶜ
  let a := δ x
  have hD : 0 < D := boundaryDistance_pos hΩ hExterior hx
  have hRad : 0 < D / 6 := div_pos hD (by norm_num)
  have ha : (2 / 3 : ℝ) * D ≤ a := (hCompare x).1
  have ha' : 0 < a := (mul_pos (by norm_num) hD).trans_le ha
  have hδ (y : Space d) : 0 ≤ δ y :=
    (mul_nonneg (by norm_num) (boundaryDistance_nonneg Ω y)).trans (hCompare y).1
  have hW : 0 ≤ W x := Real.rpow_nonneg ha'.le _
  have hZero (y : Space d) (hy : y ∈ E) : W y = 0 := by
    have h := hCompare y
    rw [boundaryDistance_zero_of_compl hy, mul_zero, mul_zero] at h
    change δ y ^ κ = 0
    rw [le_antisymm h.2 h.1, Real.zero_rpow hκ.ne']
  have hEsub : E ⊆ Nᶜ := compl_subset_compl.mpr
    ((ball_subset_ball (by linarith only [hD])).trans
      (ball_boundaryDistance_subset hx hΩ hExterior))
  have hEmeas : MeasurableSet E := hΩ.measurableSet.compl
  have hEval :=
    (real_kernel_integrableOn_compl_ball hd hs hlower hupper K hK t x hRad).mono_set hEsub
  let Pn := (3 / 2 : ℝ) * C₀ * κ * W x * upper
  let Pf := 2 * (κ / s) * W x * (9 : ℝ) ^ s * upper
  have hPn : 0 ≤ Pn := by dsimp only [Pn]; positivity
  have hPf : 0 ≤ Pf := by dsimp only [Pf]; positivity
  let en (y : Space d) := (Pn / D ^ (2 : ℕ)) * ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s)
  let ef (y : Space d) := (Pf / D ^ s) * ‖y - x‖ ^ (s - (d : ℝ) - 2 * s)
  let j (y : Space d) := E.indicator (fun z => W x * (K t x z).toReal) y
  obtain ⟨hnInt, hfInt, hnRad, hfRad⟩ := hRadial x D hD
  have hen : IntegrableOn en N := hnInt.const_mul _
  have hef : IntegrableOn ef Nᶜ := hfInt.const_mul _
  have hRestrict :
      ((volume : Measure (Space d)).restrict Nᶜ).restrict E = volume.restrict E := by
    rw [Measure.restrict_restrict hEmeas, inter_eq_left.mpr hEsub]
  have hj : IntegrableOn j Nᶜ := by
    change Integrable (E.indicator (fun y => W x * (K t x y).toReal)) (volume.restrict Nᶜ)
    rw [integrable_indicator_iff hEmeas]
    simpa only [IntegrableOn, hRestrict] using hEval.const_mul (W x)
  have hjEq : (∫ y in Nᶜ, j y) = W x * (∫ y in E, (K t x y).toReal) := by
    dsimp only [j]
    rw [integral_indicator hEmeas, hRestrict, integral_const_mul]
  have hnPoint : ∀ᵐ y ∂volume.restrict N, -en y ≤ G y := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    by_cases hxy : x = y
    · subst y
      have hnonneg : 0 ≤ en x := by dsimp only [en]; positivity
      simpa only [G, symmetricKernelIncrement, sub_self, sub_zero, zero_mul]
        using neg_nonpos.mpr hnonneg
    have hy' : ‖y - x‖ ≤ D / 6 :=
      (by simpa only [N, mem_ball, dist_eq_norm] using hy : ‖y - x‖ < D / 6).le
    have hPower := boundaryDistance_power_near_secondDifference_le hκ.le
      (hκs.trans hs₁.le) hD hC₀.le ha (hδ y) (hδ (x - (y - x))) (by
        have h := le_abs_self _ |>.trans (hQuad x hx (y - x) hy')
        rwa [add_sub_cancel] at h)
    apply neg_le.mp
    calc
      -G y = (W y + W (x - (y - x)) - (W x + W x)) * (K t x y).toReal := by
        dsimp only [G, symmetricKernelIncrement]; ring
      _ ≤ ((3 / 2 : ℝ) * C₀ * κ * W x * (‖y - x‖ / D) ^ 2) *
            (K t x y).toReal := mul_le_mul_of_nonneg_right hPower ENNReal.toReal_nonneg
      _ = (((3 / 2 : ℝ) * C₀ * κ * W x) / D ^ (2 : ℕ)) *
          (‖y - x‖ ^ (2 : ℝ) * (K t x y).toReal) := by rw [Real.rpow_two]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (kernel_toReal_mul_rpow_le hK hlower hupper t 2 hxy)
        (by positivity)).trans_eq (by dsimp only [Pn, en]; ring)
  have hfPoint : ∀ᵐ y ∂volume.restrict Nᶜ, j y - ef y ≤ G y := by
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hxy : x ≠ y := fun he => hy (he ▸ mem_ball_self hRad)
    have hy' : D / 6 ≤ ‖y - x‖ := by
      simpa only [N, mem_compl_iff, mem_ball, dist_eq_norm, not_lt] using hy
    let z := x - (y - x)
    have hz : ‖z - x‖ = ‖y - x‖ := by
      rw [show z - x = -(y - x) by dsimp only [z]; abel, norm_neg]
    let b := (κ / s) * W x * (9 : ℝ) ^ s * (‖y - x‖ / D) ^ s
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hUpper (p : Space d) (hp : D / 6 ≤ ‖p - x‖) :
        W p - W x ≤ (κ / s) * W x * (9 : ℝ) ^ s * (‖p - x‖ / D) ^ s := by
      apply boundaryDistance_power_far_increment_le hs hκ.le hκs hD hp ha (hδ p)
      have h := hLip.dist_le_mul p x
      rw [Real.dist_eq, dist_eq_norm] at h
      have hR : δ p - δ x ≤ (2 : ℝ) * ‖p - x‖ := (le_abs_self _).trans h
      change δ p ≤ δ x + 2 * ‖p - x‖
      linarith only [hR]
    have hY := hUpper y hy'
    have hZ := hUpper z (by rwa [hz])
    rw [hz] at hZ
    let v := E.indicator (fun _ : Space d => W x) y
    have hSign : W y + W z - (W x + W x) + v ≤ 2 * b := by
      change W y - W x ≤ b at hY
      change W z - W x ≤ b at hZ
      by_cases he : y ∈ E
      · have hv : v = W x := indicator_of_mem he _
        rw [hv, hZero y he]
        linarith only [hZ, hb]
      · have hv : v = 0 := indicator_of_notMem he _
        rw [hv]
        linarith only [hY, hZ]
    have hJ : j y = v * (K t x y).toReal := by
      by_cases he : y ∈ E
      · simp only [j, v, indicator_of_mem he]
      · simp only [j, v, indicator_of_notMem he, zero_mul]
    apply sub_le_comm.mp
    calc
      j y - G y =
          (W y + W z - (W x + W x) + v) * (K t x y).toReal := by
        rw [hJ]
        dsimp only [G, symmetricKernelIncrement, z]
        ring
      _ ≤ (2 * b) * (K t x y).toReal := mul_le_mul_of_nonneg_right hSign ENNReal.toReal_nonneg
      _ = ((2 * (κ / s) * W x * (9 : ℝ) ^ s) / D ^ s) *
        (‖y - x‖ ^ s * (K t x y).toReal) := by
          dsimp only [b]
          rw [Real.div_rpow (norm_nonneg _) hD.le]
          ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (kernel_toReal_mul_rpow_le hK hlower hupper t s hxy)
        (by positivity)).trans_eq (by dsimp only [Pf, ef]; ring)
  have hnError : (∫ y in N, en y) ≤ Cn * κ * W x * D ^ (-2 * s) := by
    dsimp only [en]
    rw [integral_const_mul]
    calc
      _ = Pn * ((∫ y in N, ‖y - x‖ ^ (2 - (d : ℝ) - 2 * s)) / D ^ (2 : ℕ)) := by ring
      _ ≤ Pn * (A * D ^ (-2 * s)) := mul_le_mul_of_nonneg_left hnRad hPn
      _ = _ := by dsimp only [Pn, Cn]; ring
  have hfError : (∫ y in Nᶜ, ef y) ≤ Cf * κ * W x * D ^ (-2 * s) := by
    dsimp only [ef]
    rw [integral_const_mul]
    calc
      _ = Pf * ((∫ y in Nᶜ, ‖y - x‖ ^ (s - (d : ℝ) - 2 * s)) / D ^ s) := by ring
      _ ≤ Pf * (B * D ^ (-2 * s)) := mul_le_mul_of_nonneg_left hfRad hPf
      _ = _ := by dsimp only [Pf, Cf]; ring
  have hNBound := integral_mono_ae hen.neg hIntegrable.integrableOn hnPoint
  have hFBound := integral_mono_ae (hj.sub hef) hIntegrable.integrableOn hfPoint
  change (∫ y in N, -en y) ≤ ∫ y in N, G y at hNBound
  change (∫ y in Nᶜ, j y - ef y) ≤ ∫ y in Nᶜ, G y at hFBound
  rw [integral_neg] at hNBound
  rw [integral_sub hj hef, hjEq] at hFBound
  change W x * (∫ y in E, (K t x y).toReal) - (Cn + Cf) * κ * W x * D ^ (-2 * s) ≤ _
  calc
    _ = -(Cn * κ * W x * D ^ (-2 * s)) +
        (W x * (∫ y in E, (K t x y).toReal) - Cf * κ * W x * D ^ (-2 * s)) := by ring
    _ ≤ -(∫ y in N, en y) + (W x * (∫ y in E, (K t x y).toReal) - ∫ y in Nᶜ, ef y) :=
      add_le_add (neg_le_neg hnError) (sub_le_sub_left hfError _)
    _ ≤ (∫ y in N, G y) + ∫ y in Nᶜ, G y := add_le_add hNBound hFBound
    _ = _ := integral_add_compl measurableSet_ball hIntegrable

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
