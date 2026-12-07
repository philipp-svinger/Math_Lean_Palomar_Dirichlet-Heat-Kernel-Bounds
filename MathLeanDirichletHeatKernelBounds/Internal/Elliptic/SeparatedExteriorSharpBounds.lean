/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorSharpUpper
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCurvedTangentExpansion
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryPositiveLeadingCoefficient
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorNearOrderLower
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TangentIntersectionNearestNormal

/-! The two sharp depth powers for the auxiliary stationary energy profile. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set DomainClosing
open scoped ENNReal InnerProductSpace Topology

private theorem tangent_expansion_coefficient_nonneg
    {d : ℕ} {s ε c E q : ℝ} (hε : 0 < ε) (hc : 0 < c)
    (ν : Space d) (hν : ‖ν‖ = 1) (u B : Space d → ℝ)
    (hu : ∀ x, 0 ≤ u x) (hB : ∀ t : ℝ, 0 < t → c * t ^ s ≤ B (t • ν))
    (hExpansion : ∀ x ∈ ball (0 : Space d) (1 / 2),
      |u x - q * B x| ≤ E * ‖x‖ ^ (s + ε)) : 0 ≤ q := by
  by_contra! hq
  have hBudget (t : ℝ) (ht : 0 < t) (ht' : t < 1 / 2) : -(q * c) ≤ E * t ^ ε := by
    have hNorm : ‖t • ν‖ = t := by rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos ht]
    have h := hExpansion (t • ν) (mem_ball_zero_iff.mpr (hNorm.trans_lt ht'))
    rw [hNorm, Real.rpow_add ht] at h
    have hProd := mul_le_mul_of_nonpos_left (hB t ht) hq.le
    have hL : -(q * c) * t ^ s ≤ (E * t ^ ε) * t ^ s := by
      nlinarith only [((abs_le.mp h).2), hProd, hu (t • ν)]
    exact le_of_mul_le_mul_right hL (Real.rpow_pos_of_pos ht _)
  let t (n : ℕ) := (1 / 4 : ℝ) * (1 / ((n : ℝ) + 1))
  have ht (n : ℕ) : 0 < t n := by dsimp only [t]; positivity
  have ht' (n : ℕ) : t n < 1 / 2 := by
    have h := (div_le_one (show 0 < (n : ℝ) + 1 by positivity)).mpr
      (le_add_of_nonneg_left (Nat.cast_nonneg n))
    exact (mul_le_of_le_one_right (by norm_num : 0 ≤ (1 / 4 : ℝ)) h).trans_lt (by norm_num)
  have htLim : Tendsto t atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
  have hLim : Tendsto (fun n => E * t n ^ ε) atTop (𝓝 0) := by
    simpa only [mul_zero] using (htLim.rpow_const_nhds_zero hε).const_mul E
  have h := ge_of_tendsto hLim (Eventually.of_forall fun n => hBudget (t n) (ht n) (ht' n))
  linarith only [h, mul_neg_of_neg_of_pos hq hc]

/-- The fixed smooth exterior problem has a globally spatial `C^s` representative with upper and
lower boundary depth bounds, uniform over translation-invariant elliptic kernels. -/
theorem separated_exterior_harmonic_sharp_bounds_exists
    {d : ℕ} {s lower upper α : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2) :
    ∃ (g : Space d → ℝ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
      HasCompactSupport g ∧ tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∃ u : Space d → ℝ, MemHs s u ∧ Continuous u ∧
        (∀ x ∉ D, u x = g x) ∧ (∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0) ∧
        (∀ x, 0 ≤ u x ∧ u x ≤ 1) ∧
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (p : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
          v =ᵐ[volume] u) ∧
        (∀ x y, |u x - u y| ≤ C * ‖x - y‖ ^ s) ∧
        ∀ x ∈ D, c * boundaryDistance D x ^ s ≤ u x ∧ u x ≤ C * boundaryDistance D x ^ s := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  have hExt : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd hDb
  obtain ⟨g, a, A, ha, hA, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hU⟩ :=
    separated_exterior_harmonic_sharp_upper_exists hs hs₁ hds hlower hupper hα hαs D hD hSmall
  have hgHs := memHs_of_contDiff_compact hd hs hs₁ g hg hgComp
  have hgZero (x : Space d) (hx : x ∈ ball (0 : Space d) 3) : g x = 0 := by
    by_contra hh
    exact (not_lt_of_ge ((hgSupp (subset_tsupport g hh)).1.le)) ((mem_ball_zero_iff.mp hx).trans
      (by norm_num))
  obtain ⟨γ₀, b, hγ₀, hγ₀s, hb, hLower⟩ :=
    stationary_harmonic_near_order_distance_lower_exists hd hs hs₁ hlower hupper hα ha D hD hDb
  let γ := γ₀ / 2
  let p := 2 * s - γ
  have hγ : 0 < γ := half_pos hγ₀
  have hγlim : γ ≤ γ₀ := by dsimp only [γ]; linarith only [hγ₀]
  have hsp : s < p := by dsimp only [p]; linarith only [hγlim.trans_lt hγ₀s]
  have hp₂ : p < 2 * s := by dsimp only [p]; linarith only [hγ]
  let ε := α * s / 2
  have hε : 0 < ε := half_pos (mul_pos hα hs)
  have hεα : ε < α * s := half_lt_self (mul_pos hα hs)
  obtain ⟨R, M, c, P, E, hR, _, _, hc, hP, hE, hExpansion⟩ :=
    bounded_stationary_harmonic_tangent_expansion_exists hs hs₁ hds hlower hupper hα hαs
      hε hεα D hD hSmall
  obtain ⟨m, hm, hCoefficients⟩ := stationary_fixed_exterior_leading_coefficient_lower_exists
    hs hs₁ hds hlower hupper ⟨hα, hαs.trans hs₁⟩ hsp hp₂
    (show s < s + ε by linarith only [hε]) hE.le hP.le hA.le hb D hD hSmall g hgHs hgComp hgZero
  let J := m * c / (2 * (E + 1))
  let η := min (1 / 4 : ℝ) (J ^ ε⁻¹)
  have hJ : 0 < J := by dsimp only [J]; positivity
  have hη : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos hJ _)
  have hηPow : η ^ ε ≤ J := by
    have h := Real.rpow_le_rpow hη.le (min_le_right (1 / 4 : ℝ) (J ^ ε⁻¹)) hε.le
    exact h.trans_eq (Real.rpow_inv_rpow hJ.le hε.ne')
  let L := min (m * c / 2) (b * η ^ (p - s))
  have hL : 0 < L := lt_min (half_pos (mul_pos hm hc))
    (mul_pos hb (Real.rpow_pos_of_pos hη _))
  refine ⟨g, L, A, hL, hA, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro K hK hTrans
  obtain ⟨u, hu, huC, huExt, huZero, huRange, huForm, huUniq, huHolder, huUpper, huInside⟩ :=
    hU K hK hTrans
  have huAbs (x : Space d) : |u x| ≤ 1 := by
    rw [abs_of_nonneg (huRange x).1]
    exact (huRange x).2
  have huLower : ∀ x ∈ D, b * boundaryDistance D x ^ p ≤ u x :=
    hLower K hK hTrans u hu huC (fun x => (huRange x).1) huForm huInside γ hγ hγlim
  refine ⟨u, hu, huC, huExt, huZero, huRange, huForm, huUniq, huHolder, ?_⟩
  intro x hx
  refine ⟨?_, huUpper x hx⟩
  let t := boundaryDistance D x
  have ht : 0 < t := boundaryDistance_pos hD.1 hExt hx
  by_cases hNear : t ≤ η
  · obtain ⟨z, hz, hdist⟩ := exists_nearest_frontier hx hExt
    obtain ⟨chart, b₀, -, -, -, hbZero, hbPow, hbHolder, -, -, -, q, -, hRem⟩ :=
      hExpansion K hK hTrans u hu huC huAbs huZero huForm z hz
    let B (y : Space d) := b₀ (PiLp.single 2 (0 : Fin 1) (inner ℝ y chart.normal))
    have hNorm (r : ℝ) (hr : 0 < r) : ‖r • chart.normal‖ = r := by
      rw [norm_smul, chart.normal_unit, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    have hBPow (r : ℝ) (hr : 0 < r) : c * r ^ s ≤ B (r • chart.normal) := by
      have hInner : inner ℝ (r • chart.normal) chart.normal = r := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, chart.normal_unit]
        ring
      have h := (hbPow (r • chart.normal) (by rwa [hInner])).1
      simpa only [B, hInner] using h
    have hq : 0 ≤ q := tangent_expansion_coefficient_nonneg hε hc
      chart.normal chart.normal_unit (fun y => u (z + y)) B (fun y => (huRange _).1)
      hBPow hRem
    have hBZero : B 0 = 0 := hbZero 0 (by simp)
    have hBAbs (y : Space d) : |B y| ≤ P * ‖y‖ ^ s := by
      have h : |B y - B 0| ≤ P * ‖y - 0‖ ^ s := hbHolder y 0
      simpa only [hBZero, sub_zero] using h
    have hqLower : m ≤ q := hCoefficients K hK hTrans u hu huRange huHolder huExt
      huForm huLower z hz B q hq hBAbs hRem
    have hxRay : x = z + t • chart.normal :=
      chart.eq_add_boundaryDistance_smul_of_nearest hR hα hD.1 hExt hx hdist
    have htBall : t • chart.normal ∈ ball (0 : Space d) (1 / 2) :=
      mem_ball_zero_iff.mpr ((hNorm t ht).trans_lt
        (hNear.trans_lt ((min_le_left _ _).trans_lt (by norm_num))))
    have hError : |u x - q * B (t • chart.normal)| ≤ E * t ^ (s + ε) := by
      have h : |u (z + t • chart.normal) - q * B (t • chart.normal)| ≤
          E * ‖t • chart.normal‖ ^ (s + ε) := hRem _ htBall
      rwa [← hxRay, hNorm t ht] at h
    have hBudget : E * t ^ (s + ε) ≤ (m * c / 2) * t ^ s := by
      have hT := (Real.rpow_le_rpow ht.le hNear hε.le).trans hηPow
      have hBnd : E * J ≤ m * c / 2 := calc
        _ ≤ (E + 1) * J := mul_le_mul_of_nonneg_right (by linarith) hJ.le
        _ = _ := by dsimp only [J]; field_simp
      rw [Real.rpow_add ht, show E * (t ^ s * t ^ ε) = (E * t ^ ε) * t ^ s by ring]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hT hE.le).trans hBnd)
        (Real.rpow_nonneg ht.le _)
    have hBarrier : m * c * t ^ s ≤ q * B (t • chart.normal) := calc
      _ = m * (c * t ^ s) := mul_assoc _ _ _
      _ ≤ q * (c * t ^ s) := mul_le_mul_of_nonneg_right hqLower (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hBPow t ht) hq
    have h := (abs_le.mp hError).1
    have hNearBound : (m * c / 2) * t ^ s ≤ u x := by
      linarith only [h, hBudget, hBarrier]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ht.le _)).trans hNearBound
  · have hpow : η ^ (p - s) ≤ t ^ (p - s) :=
      Real.rpow_le_rpow hη.le (le_of_not_ge hNear) (sub_nonneg.mpr hsp.le)
    calc
      L * t ^ s ≤ (b * η ^ (p - s)) * t ^ s :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ht.le _)
      _ ≤ (b * t ^ (p - s)) * t ^ s := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow hb.le) (Real.rpow_nonneg ht.le _)
      _ = b * t ^ p := by rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel]
      _ ≤ u x := huLower x hx

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
