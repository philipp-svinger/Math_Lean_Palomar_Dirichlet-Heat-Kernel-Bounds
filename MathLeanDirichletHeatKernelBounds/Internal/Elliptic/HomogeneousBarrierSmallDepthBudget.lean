/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NearestBoundaryDepthPower
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.CylinderAverages
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierDepthQuotientData
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierRemainderDepthTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierParentCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundedPatchDistanceMoment
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals

/-! Transfer the original excess to the actual interior depth cylinder. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem depth_remainder_scale_eq {p s ε b R : ℝ} (hb : 0 < b) (hR : 0 < R) :
    b ^ (p - s) * (b / R) ^ (s + ε) * R ^ (s - p) = (b / R) ^ (p + ε) := by
  rw [Real.div_rpow hb.le hR.le, Real.div_rpow hb.le hR.le]
  have hbPower : b ^ (p - s) * b ^ (s + ε) = b ^ (p + ε) := by
    rw [← Real.rpow_add hb, show (p - s) + (s + ε) = p + ε by ring]
  have hRPower : (R ^ (s + ε))⁻¹ * R ^ (s - p) = (R ^ (p + ε))⁻¹ := by
    rw [← Real.rpow_neg hR.le, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    rw [show -(s + ε) + (s - p) = -(p + ε) by ring]
  calc
    _ = (b ^ (p - s) * b ^ (s + ε)) * ((R ^ (s + ε))⁻¹ * R ^ (s - p)) := by ring
    _ = _ := by rw [hbPower, hRPower, div_eq_mul_inv]

/-- In the small positive-depth regime, the same boundary expansion
controls the excess at the genuine depth radius. Its centered tail uses
the actual new quotient mean and the ordinary cutoff at one quarter of
the depth, while the original far term remains at `R/4`. -/
theorem homogeneous_barrier_small_depth_budget_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper ε a₀ A b₀ H : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo 0 1)
    (hε : 0 < ε) (hεs : ε < s) (ha₀ : 0 < a₀) (hA : 0 < A) (hb₀ : 0 < b₀) (hH : 0 < H)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ κ C : ℝ, 0 < κ ∧ κ ≤ 1 / 8 ∧ 0 < C ∧
      ∀ (K : Space d → Space d → ℝ≥0∞), IsEllipticKernel s lower upper (fun _ : ℝ => K) →
      ∀ ψ : Space d → ℝ, Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b₀ * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) →
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) →
        HasPhysicalBoundaryExpansionOnPatch s ε a₀ A Ω (fun _ => K) ψ →
      ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
      ∀ (u : SpaceTime d → ℝ) (T : ℝ), 0 ≤ T →
        let b := boundaryDistance Ω x₀
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        let Q := I ×ˢ (Ω ∩ B)
        let q (z : SpaceTime d) := u z / ψ z.2
        let c := ⨍ z in Q, q z ∂volume
        let U (z : SpaceTime d) := u z - c * ψ z.2
        let p := (d : ℝ) + 2 * s
        let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 →
        u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
        IntegrableOn q Q volume →
        (∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T) →
        b ≤ κ * R / 4 →
        let J := backwardInterval s t₀ b
        let Qb := J ×ˢ ball x₀ b
        let cb := ⨍ z in Qb, q z ∂volume
        let Ub (z : SpaceTime d) := u z - cb * ψ z.2
        ∃ Tb : ℝ, 0 ≤ Tb ∧
          (∀ᵐ t ∂volume.restrict J, tail s (b / 4) x₀ Ub t ≤ ENNReal.ofReal Tb) ∧
          (∫ z in Qb, |q z - cb|) + b ^ (-s) * b ^ p * Tb ≤ C * (b / R) ^ (p + ε) * X := by
  obtain ⟨L, hL, hParent⟩ :=
    homogeneous_barrier_parent_cutoff_budget_exists hd hs hs₁ hds hlower hupper hb₀ hH
  obtain ⟨κ, P, hκ, hκ₈, hP, hDepthPower⟩ :=
    nearest_boundary_cutoff_depth_power_exists (d := d) hs hε ha₀ hA
  obtain ⟨F, hF, hRemainderTail⟩ :=
    barrier_remainder_tail_at_depth_exists hd hs hε hεs hκ hκ₈ hP hH
  obtain ⟨G, hG, hMoment⟩ :=
    DistanceIntegrals.integral_boundaryDistance_neg_rpow_on_bounded_patch_exists
      hd hΩ hα hΩc (1 / 8) (1 / 8) s ⟨hs, hs₁⟩
  obtain ⟨S, hS, hPsiTail⟩ := tail_le_of_holder_barrier_zero_exists hd hs
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let D := P * G / (b₀ * V)
  let Bψ := S * (H * (5 : ℝ) ^ s)
  let B := F + D * Bψ
  let C := (2 * (P * G / b₀) + B) * L
  have hV : 0 < V := unit_ball_volume_real_pos hd
  have hD : 0 < D := by dsimp only [D]; positivity
  have hBψ : 0 < Bψ := by dsimp only [Bψ]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨κ, C, hκ, hκ₈, hC, ?_⟩
  intro K hK ψ hψ hHold hPowers hψZero hExpand t₀ x₀ hx₀ R hR hR₈ u T hT
    b I B_R Q q c U p X hu hψWeak hZero hq hTail hSmall J Qb cb Ub
  let M := L * (R ^ (s - p) * X)
  let W := ((univ : Set ℝ) ×ˢ ball x₀ (R / 2)).indicator U
  let γ := s + ε
  have hb : 0 < b := boundaryDistance_pos hΩ.1 hΩc hx₀.1
  have hκR : κ * R ≤ R / 8 := (mul_le_mul_of_nonneg_right hκ₈ hR.le).trans_eq (by ring)
  have hbR : b ≤ R := by linarith only [hSmall, hκR, hR]
  obtain ⟨hTM, f, hWWeak, hWBound, hfBound, hWZero⟩ := hParent Ω hΩ.1 hΩc K hK ψ
    hPowers hψZero t₀ x₀ hx₀ R hR hR₈ hbR u T hT hu hψWeak hZero hq hTail
  have hM : 0 ≤ M := hT.trans hTM
  obtain ⟨k, hk, hBall, hAnn⟩ := hDepthPower Ω hΩ.1 hΩc (fun _ => K) ψ hExpand
    t₀ x₀ hx₀ R hR hR₈ W f M hM hWWeak hWZero hWBound hfBound hSmall
  have hW (z : SpaceTime d) (hz : z.2 ∈ ball x₀ (R / 2)) : W z = U z :=
    indicator_of_mem (mem_prod.mpr ⟨mem_univ _, hz⟩) U
  have hIn : ball x₀ b ⊆ Ω := ball_boundaryDistance_subset hx₀.1 hΩ.1 hΩc
  have hD : Ω ∩ ball x₀ b = ball x₀ b := inter_eq_right.mpr hIn
  have hJI : J ⊆ I := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow hb.le hbR (by positivity)) _) le_rfl
  have hQbQ : Qb ⊆ Q := by
    change J ×ˢ ball x₀ b ⊆ I ×ˢ (Ω ∩ B_R)
    exact prod_mono hJI (subset_inter hIn (ball_subset_ball hbR))
  have hQbI : IntegrableOn q Qb volume := hq.mono_set hQbQ
  have hBIn : ball x₀ b ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀.2, hbR, hR₈]
  have hBHalf : ball x₀ b ⊆ ball x₀ (R / 2) :=
    ball_subset_ball (by linarith only [hSmall, hκR, hR])
  have hQbRem : ∀ᵐ z ∂volume.restrict Qb, |u z - (c + k) * ψ z.2| ≤ P * M * (b / R) ^ γ := by
    filter_upwards [hBall, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball :
      MeasurableSet Qb)] with z hz hzQ
    have he : u z - (c + k) * ψ z.2 = W z - k * ψ z.2 := by
      rw [hW z (hBHalf hzQ.2)]
      dsimp only [U]
      ring
    rwa [he]
  obtain ⟨hDistInt, hDistBound⟩ := hMoment x₀ hx₀.2 b hb (hbR.trans hR₈)
  rw [hD] at hDistInt hDistBound
  obtain ⟨hMean, hMass⟩ := barrier_depth_quotient_data_of_remainder hd hR hb hP hb₀ hG hM
    Ω hΩ.1 hΩc x₀ hx₀.1 hIn u ψ (c + k) hQbI hDistInt hDistBound
    (fun x hx => (hPowers x ⟨hIn hx, hBIn hx⟩).1) hQbRem
  obtain ⟨y, hy, hyDist⟩ := exists_nearest_frontier hx₀.1 hΩc
  have hDist : dist x₀ y = b := hyDist.symm
  have hyB : y ∈ ball (0 : Space d) (1 / 4) := by
    apply mem_ball.mpr
    have hh := dist_triangle y x₀ (0 : Space d)
    rw [dist_comm y x₀, hDist] at hh
    linarith only [hh, mem_ball.mp hx₀.2, hSmall, hκR, hR₈]
  have hyZero : ψ y = 0 := by
    have hy' := hy
    rw [hΩ.1.frontier_eq] at hy'
    exact hψZero y ⟨hyB, hy'.2⟩
  have hJJ : J ⊆ backwardInterval s t₀ (R / 2) := backwardInterval_subset
    (sub_le_sub_left (Real.rpow_le_rpow hb.le (by linarith only [hSmall, hκR, hR])
      (by positivity)) _) le_rfl
  have hLocal : ∀ᵐ z ∂volume.restrict (J ×ˢ ball x₀ (R / 4)), |U z| ≤ M := by
    let E := J ×ˢ ball x₀ (R / 4)
    have hFit : E ⊆ backwardInterval s t₀ (R / 2) ×ˢ (univ : Set (Space d)) :=
      prod_mono hJJ (subset_univ _)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hFit hWBound,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball : MeasurableSet E)] with z hz hmem
    change |W z| ≤ M at hz
    rw [hW z (ball_subset_ball (by linarith only [hR]) hmem.2)] at hz
    exact hz
  have hFar : ∀ᵐ t ∂volume.restrict J, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal M :=
    (ae_restrict_of_ae_restrict_of_subset hJI hTail).mono
      fun _ hz => hz.trans (ENNReal.ofReal_le_ofReal hTM)
  let a := κ * R / 2
  let Z (z : SpaceTime d) := U z - k * ψ z.2
  have hZAnn : ∀ᵐ z ∂volume.restrict (J ×ˢ ((ball x₀ (b / 4))ᶜ ∩ ball x₀ a)),
      |Z z| ≤ P * M * R ^ (-γ) * ‖z.2 - x₀‖ ^ γ := by
    filter_upwards [hAnn, ae_restrict_mem (measurableSet_Ioo.prod
      (measurableSet_ball.compl.inter measurableSet_ball) :
        MeasurableSet (J ×ˢ ((ball x₀ (b / 4))ᶜ ∩ ball x₀ a)))] with z hz hmem
    have ha : a ≤ R / 2 := by dsimp only [a]; linarith only [hκR, hR]
    rw [hW z (ball_subset_ball ha hmem.2.2)] at hz
    exact hz
  have hZTail := hRemainderTail ψ hψ.measurable hHold t₀ x₀ y hyZero R b hR hb hSmall
    hDist.le U k M hM hk hLocal hFar hZAnn
  let T_b := B * M * (b / R) ^ γ
  have hT_b : 0 ≤ T_b := by dsimp only [T_b]; positivity
  refine ⟨T_b, hT_b, ?_, ?_⟩
  · filter_upwards [hZTail] with t ht
    have hPsi := hPsiTail ψ H 4 hH.le (by norm_num) hHold y hyZero x₀ (b / 4) (by positivity)
      (by rw [hDist]; linarith only [hb]) t
    rw [show (1 + 4 : ℝ) = 5 by norm_num] at hPsi
    have hPsib : tail s (b / 4) x₀ (fun z => ψ z.2) t ≤ ENNReal.ofReal (Bψ * b ^ s) :=
      hPsi.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [hb]) hs.le) hBψ.le))
    have hShift := tail_sub_stationary_le_of_real_bounds s (b / 4) t x₀ Z ψ hψ.measurable
      (cb - (c + k)) (F * M * (b / R) ^ γ) (Bψ * b ^ s) (D * M * R ^ (-γ) * b ^ ε)
      (by positivity) (by positivity) ht hPsib hMean
    have hEq : (fun z => Z z - (cb - (c + k)) * ψ z.2) = Ub := by
      funext z
      dsimp only [Z, U, Ub]
      ring
    rw [hEq] at hShift
    refine hShift.trans_eq ?_
    congr 1
    have hPow : b ^ ε * b ^ s = b ^ γ := by rw [← Real.rpow_add hb]; congr 1; ring
    have hDiv : R ^ (-γ) * b ^ γ = (b / R) ^ γ := by
      rw [Real.rpow_neg hR.le, Real.div_rpow hb.le hR.le, div_eq_mul_inv, mul_comm]
    calc
      _ = F * M * (b / R) ^ γ + D * Bψ * M * (R ^ (-γ) * (b ^ ε * b ^ s)) := by ring
      _ = _ := by rw [hPow, hDiv]; dsimp only [T_b, B]; ring
  have hDepthPow : b ^ (-s) * b ^ p = b ^ (p - s) := by
    rw [← Real.rpow_add hb, show -s + p = p - s by ring]
  calc
    _ ≤ (2 * (P * G / b₀)) * M * b ^ (p - s) * (b / R) ^ γ + b ^ (-s) * b ^ p * T_b :=
      add_le_add_left hMass _
    _ = C * (b ^ (p - s) * (b / R) ^ γ * R ^ (s - p)) * X := by
      rw [hDepthPow]
      dsimp only [C, T_b, M]
      ring
    _ = _ := by rw [depth_remainder_scale_eq hb hR]

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
