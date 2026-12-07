/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfInteriorPositivityStep
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SharpCutoffBoundedData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.Cylinders
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedOriginalDataWeightedTail

/-! Strict forward interior positivity from the positive trigger in the Hopf theorem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

private theorem positive_spatial_donor_ne
    {d : ℕ} (hd : 0 < d) {a : ℝ} {J : Set ℝ} {D B : Set (Space d)}
    (hJ : IsOpen J) (hD : IsOpen D) (hB : IsOpen B) (hDB : D ⊆ B)
    (ha : a ∈ J) (U : SpaceTime d → ℝ) (hU : ContinuousOn U (J ×ˢ B))
    {y₀ : Space d} (hy₀ : y₀ ∈ D) (hPos : 0 < U (a, y₀)) (x : Space d) :
    ∃ y ∈ D, y ≠ x ∧ 0 < U (a, y) := by
  by_cases hy : y₀ = x
  · have hc : ContinuousAt U (a, y₀) :=
      hU.continuousAt ((hJ.prod hB).mem_nhds ⟨ha, hDB hy₀⟩)
    have hSlice : ContinuousAt (fun y : Space d => U (a, y)) y₀ :=
      hc.comp (continuous_const.prodMk continuous_id).continuousAt
    have hN : D ∩ (fun y : Space d => U (a, y)) ⁻¹' Ioi 0 ∈ 𝓝 y₀ :=
      inter_mem (hD.mem_nhds hy₀) (hSlice (Ioi_mem_nhds hPos))
    obtain ⟨δ, hδ, hFit⟩ := Metric.mem_nhds_iff.mp hN
    let e : Space d := PiLp.single 2 (β := fun _ : Fin d => ℝ) (⟨0, hd⟩ : Fin d) (δ / 2)
    let y := y₀ + e
    have he : ‖e‖ = δ / 2 := by
      dsimp only [e]
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    have hDist : dist y y₀ = δ / 2 := by
      rw [dist_eq_norm, show y - y₀ = e by dsimp only [y]; abel, he]
    have hyv := hFit (mem_ball.mpr (hDist.trans_lt (half_lt_self hδ)))
    refine ⟨y, hyv.1, ?_, hyv.2⟩
    intro hh
    exact (half_pos hδ).ne' (hDist.symm.trans (dist_eq_zero.mpr (hh.trans hy.symm)))
  · exact ⟨y₀, hy₀, hy, hPos⟩

-- The same finite step must fit the two different buffered physical balls.
/-- A positive value at the earlier reference time gives strict positivity throughout the later
interior, even across disconnected components. Each positive-tail Harnack step uses whole-space
nonnegativity. -/
theorem hopf_strict_positivity_of_positive_earlier
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (u f U : SpaceTime d → ℝ) :
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let a := -((3 / 4 : ℝ) ^ (2 * s))
    IsWeakSolution s K J D u f →
    u =ᵐ[volume.restrict (J ×ˢ (B \ Ω))] 0 →
    mixedLpNorm q r J D f < ∞ → tailTimeNorm p J s (1 / 2) 0 u < ∞ →
    (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
    (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
    IsContinuousRepresentativeOn (cylinder s univ 1) u U →
    (∃ y ∈ Ω ∩ ball (0 : Space d) (1 / 2), 0 < U (a, y)) →
    ∀ z ∈ Ioo a 0 ×ˢ D, 0 < U z := by
  intro J B D a hu huZero hF hT hF₀ hU₀ hU hInit z hz
  obtain ⟨y₀, hy₀, hp₀⟩ := hInit
  have hs₂ : 0 < 2 * s := by positivity
  have hd : 0 < d := by exact_mod_cast hs₂.trans hds
  let τ : ℝ := 7 / 8
  let Jτ := backwardInterval s 0 τ
  have hτ₁ : τ < 1 := by norm_num [τ]
  have hτ₀ : 0 < τ := by norm_num [τ]
  have hτHalf : 1 / 2 ≤ τ := by norm_num [τ]
  have hτPow : τ ^ (2 * s) < 1 := Real.rpow_lt_one hτ₀.le hτ₁ hs₂
  have hJτ : Jτ ⊆ J := Ioo_subset_Ioo (by linarith only [hτPow]) le_rfl
  have haPast : -(τ ^ (2 * s)) < a :=
    neg_lt_neg (Real.rpow_lt_rpow (by norm_num) (by norm_num [τ]) hs₂)
  have haNeg : a < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have ha : a ∈ J := hJτ ⟨by simpa only [zero_sub] using haPast, haNeg⟩
  have hyD : y₀ ∈ D := ⟨hy₀.1, ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hy₀.2⟩
  have hU' : IsContinuousRepresentativeOn (J ×ˢ B) u U := by
    simpa only [J, B, cylinder, univ_inter, Real.one_rpow] using hU
  have hD : IsOpen D := hΩ.inter isOpen_ball
  let x := z.2
  let b := z.1
  have hx : x ∈ D := hz.2
  have hab : a < b := hz.1.1
  have hb₀ : b < 0 := hz.1.2
  obtain ⟨y, hy, hyx, hyPos⟩ := positive_spatial_donor_ne hd isOpen_Ioo hD isOpen_ball
    inter_subset_right ha U hU'.1 hyD hp₀ x
  have hDist : 0 < dist y x := dist_pos.mpr hyx
  obtain ⟨rx, hrx, hBx⟩ := Metric.isOpen_iff.mp hD x hx
  obtain ⟨ry, hry, hBy⟩ := Metric.isOpen_iff.mp hD y hy
  let r₀ := min 1 (min rx (min ry (dist y x))) / 8
  have hr₀ : 0 < r₀ := div_pos (lt_min one_pos (lt_min hrx (lt_min hry hDist))) (by norm_num)
  have hr₁ : r₀ ≤ 1 / 8 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hrx' : r₀ ≤ rx / 8 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hry' : r₀ ≤ ry / 8 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
  have hrd : r₀ ≤ dist y x / 8 := div_le_div_of_nonneg_right
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
  let δ := min (r₀ ^ (2 * s)) (min (a + τ ^ (2 * s)) (-b))
  have hδ : 0 < δ := lt_min (Real.rpow_pos_of_pos hr₀ _)
    (lt_min (by linarith only [haPast]) (neg_pos.mpr hb₀))
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  let N : ℝ := 2 * (n : ℝ) + 1
  have hN : 0 < N := by dsimp only [N]; positivity
  let Δ := (b - a) / N
  have hΔ : 0 < Δ := div_pos (sub_pos.mpr hab) hN
  have hΔδ : Δ < δ := by
    apply (div_lt_iff₀ hN).mpr
    have h := (div_lt_iff₀ hδ).mp hn
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnN : (n : ℝ) ≤ N := by dsimp only [N]; linarith only [hn₀]
    exact (h.trans_le (mul_le_mul_of_nonneg_right hnN hδ.le)).trans_eq (mul_comm _ _)
  let R := Δ ^ (2 * s)⁻¹
  have hR : 0 < R := Real.rpow_pos_of_pos hΔ _
  have hRPow : R ^ (2 * s) = Δ := Real.rpow_inv_rpow hΔ.le hs₂.ne'
  have hRR : R ≤ r₀ := by
    by_contra! h
    have hPow := Real.rpow_lt_rpow hr₀.le h hs₂
    rw [hRPow] at hPow
    exact hPow.not_ge (hΔδ.le.trans (min_le_left _ _))
  have hR₁ : 16 * R / 7 ≤ 1 := by linarith only [hRR.trans hr₁]
  have hBigX : ball x (32 * R / 7) ⊆ D :=
    (ball_subset_ball (by linarith only [hRR.trans hrx', hrx])).trans hBx
  have hBigY : ball y (32 * R / 7) ⊆ D :=
    (ball_subset_ball (by linarith only [hRR.trans hry', hry])).trans hBy
  have hSep : 16 * R / 7 < dist y x := by linarith only [hRR.trans hrd, hDist]
  have hTime (a' b' : ℝ) (ha' : a ≤ a') (hb' : b' ≤ b) :
      Ioo (a' - R ^ (2 * s) / 2) (b' + R ^ (2 * s) / 2) ⊆ Jτ := by
    have hLeft := hΔδ.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hRight := hΔδ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [hRPow]
    exact Ioo_subset_Ioo (by linarith only [ha', hLeft, hΔ]) (by linarith only [hb', hRight, hΔ])
  have hGap' : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s := by
    linarith only [hGap, hs]
  obtain ⟨_, _, hWeighted⟩ := Interior.publicWeak_buffered_weightedTail_original_L2_bound
    hd hs hs₁ hds q r hq hr hGap' lower upper hlower hupper
  obtain ⟨hMass, hMassFin⟩ := unit_weak_l2_norm_eq_and_finite Ω hΩ K u f hu huZero
  have hDataFin : eLpNorm u 2 (volume.restrict (J ×ˢ B)) +
      tailTimeNorm p J s (1 / 2) 0 u + mixedLpNorm q r J D f < ∞ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hMass.trans_lt hMassFin, hT⟩, hF⟩
  have hW : eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p
      (volume.restrict Jτ) < ∞ :=
    (hWeighted τ hτHalf hτ₁ p hp Ω hΩ K hK u f hu huZero hF hT).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDataFin)
  have hStep := nonnegative_solution_positive_at_short_forward_step hs hs₁ hds
    hlower hupper hp hq hr hGap Ω K hK u f U hu hF hF₀ hU₀ hU' Jτ hJτ hW
  have hxStep (a' b' : ℝ) (ha' : a ≤ a') (hb' : b' ≤ b)
      (hStepTime : b' = a' + Δ) (hPos : 0 < U (a', y)) : 0 < U (b', x) :=
    hStep a' b' x y R hR hR₁ (hRPow.symm ▸ hStepTime) (hTime a' b' ha' hb')
      hBigX hy.2 hSep hPos
  have hyStep (a' b' : ℝ) (ha' : a ≤ a') (hb' : b' ≤ b)
      (hStepTime : b' = a' + Δ) (hPos : 0 < U (a', x)) : 0 < U (b', y) :=
    hStep a' b' y x R hR hR₁ (hRPow.symm ▸ hStepTime) (hTime a' b' ha' hb')
      hBigY hx.2 (by simpa only [dist_comm x y] using hSep) hPos
  have hEnd : a + N * Δ = b := by
    dsimp only [Δ]
    rw [mul_comm N, div_mul_cancel₀ _ hN.ne']
    ring
  let t (k : ℕ) := a + (2 * (k : ℝ)) * Δ
  have hStart (k : ℕ) : a ≤ t k := le_add_of_nonneg_right (by positivity)
  have hStop (k : ℕ) (hk : k ≤ n) : t k + Δ ≤ b := by
    have hk' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
    rw [← hEnd]
    dsimp only [t, N]
    nlinarith only [mul_le_mul_of_nonneg_right hk' hΔ.le]
  have hTimeSucc (k : ℕ) : t (k + 1) = t k + Δ + Δ := by
    simp only [t, Nat.cast_add, Nat.cast_one]
    ring
  have hPosY (k : ℕ) : k ≤ n → 0 < U (t k, y) := by
    induction k with
    | zero =>
        intro _
        simpa only [t, Nat.cast_zero, mul_zero, zero_mul, add_zero] using hyPos
    | succ k ih =>
        intro hk
        have hk' : k ≤ n := (Nat.le_succ k).trans hk
        have hX := hxStep (t k) (t k + Δ) (hStart k) (hStop k hk') rfl (ih hk')
        have hYtime : t (k + 1) ≤ b := (le_add_of_nonneg_right hΔ.le).trans (hStop (k + 1) hk)
        exact hyStep (t k + Δ) (t (k + 1)) ((hStart k).trans (le_add_of_nonneg_right hΔ.le))
          hYtime (hTimeSucc k) hX
  have hLast : b = t n + Δ := by rw [← hEnd]; dsimp only [N, t]; ring
  exact hxStep (t n) b (hStart n) le_rfl hLast (hPosY n le_rfl)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
