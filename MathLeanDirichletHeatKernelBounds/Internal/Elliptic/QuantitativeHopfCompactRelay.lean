/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfForwardStep
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfRelay
import Mathlib.Tactic.FieldSimp

/-! Uniform quantitative propagation to a buffered compact interior slab. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

private theorem hopf_relay_donor_budget_eq
    {d : ℕ} {s R e w c M C : ℝ} (hR : 0 < R) (hw : 0 < w)
    (hc : 0 < c) (hM : 0 < M) (hC : 0 < C) (a : ℝ) (y : Space d) :
    (ENNReal.ofReal ((R / 8) ^ (2 * s)) *
        (ENNReal.ofReal (c / M ^ ((d : ℝ) + 2 * s)) * volume (ball y e)) *
        volume (Ioo (a - w) (a + w))).toReal / (C * R ^ (2 * s)) =
      (((1 / 8 : ℝ) ^ (2 * s) * (volume : Measure (Space d)).real (ball 0 e) * (2 * w)) /
        (C * M ^ ((d : ℝ) + 2 * s))) * c := by
  have hK : 0 < M ^ ((d : ℝ) + 2 * s) := Real.rpow_pos_of_pos hM _
  have hScale : (R / 8) ^ (2 * s) = R ^ (2 * s) * (1 / 8 : ℝ) ^ (2 * s) := by
    rw [show R / 8 = R * (1 / 8) by ring, Real.mul_rpow hR.le (by norm_num)]
  have hTime : (volume : Measure ℝ).real (Ioo (a - w) (a + w)) = 2 * w := by
    rw [measureReal_def, Real.volume_Ioo, show a + w - (a - w) = 2 * w by ring,
      ENNReal.toReal_ofReal (mul_nonneg zero_le_two hw.le)]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _),
    ENNReal.toReal_ofReal (div_nonneg hc.le hK.le), hScale]
  change _ * (_ * (volume : Measure (Space d)).real (ball y e)) *
    (volume : Measure ℝ).real (Ioo (a - w) (a + w)) / _ = _
  rw [hTime, Measure.addHaar_real_ball_center (volume : Measure (Space d)) y e]
  field_simp [hK.ne', hC.ne', (Real.rpow_pos_of_pos hR (2 * s)).ne']

/-- The quantitative short-step estimate can be iterated with a uniform
factor between one known positive seed neighborhood and any point in a
buffered interior slab. Both the seed and the target have a fixed spatial
margin inside the true equation patch. -/
theorem nonnegative_solution_quantitative_lower_on_buffered_interior_slab_exists
    {d : ℕ} {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {p q r : ℝ≥0∞} (hp : 2 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s)
    (Ω : Set (Space d)) {j a b c w₀ r₀ rTarget : ℝ}
    (hja : j < a) (hab : a < b) (hc : c < 0)
    (hw₀ : 0 < w₀) (hr₀ : 0 < r₀) (hrTarget : 0 < rTarget) :
    ∃ L : ℝ, 0 < L ∧
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    let D := Ω ∩ B
    let J' := Ioo j 0
    J' ⊆ J →
    ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
    ∀ (u f U : SpaceTime d → ℝ),
      IsWeakSolution s K J D u f → mixedLpNorm q r J D f < ∞ →
      (∀ᵐ z ∂volume.restrict (J ×ˢ D), 0 ≤ f z) →
      (∀ᵐ z ∂volume.restrict (J ×ˢ univ), 0 ≤ u z) →
      IsContinuousRepresentativeOn (J ×ˢ B) u U →
      eLpNorm (fun t => weightedTailNorm s (fun x => u (t, x))) p (volume.restrict J') < ∞ →
      ∀ (y₀ : Space d) (c₀ : ℝ), 0 < c₀ → ball y₀ r₀ ⊆ D →
        (∀ z ∈ Ioo (a - w₀) (a + w₀) ×ˢ ball y₀ r₀, c₀ ≤ U z) →
      ∀ t ∈ Icc b c, ∀ x : Space d, ball x rTarget ⊆ D → L * c₀ ≤ U (t, x) := by
  have hd : 0 < d := by exact_mod_cast ((show 0 < 2 * s by positivity).trans hds)
  let η := min (a - j) (-c)
  have hη : 0 < η := lt_min (sub_pos.mpr hja) (neg_pos.mpr hc)
  let Rcap := min (7 / 16 : ℝ) (min (r₀ / 32) (rTarget / 8))
  have hRcap : 0 < Rcap := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  obtain ⟨n, Rmin, hRmin, hMesh⟩ := hopf_odd_time_mesh_exists hs hab hη hRcap
  obtain ⟨C, hC, hForward⟩ :=
    nonnegative_solution_quantitative_lower_on_later_rectangle_of_separated_donor
      hs hs₁ hds hlower hupper hp hq hr hGap Ω
  let w := min w₀ (Rmin ^ (2 * s) / 8)
  let e := min (r₀ / 4) (Rmin / 8)
  have hw : 0 < w := lt_min hw₀ (div_pos (Real.rpow_pos_of_pos hRmin _) (by norm_num))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  let A := ((1 / 8 : ℝ) ^ (2 * s) * (volume : Measure (Space d)).real (ball 0 e) * (2 * w)) /
    (C * (3 : ℝ) ^ ((d : ℝ) + 2 * s))
  have hV : 0 < (volume : Measure (Space d)).real (ball 0 e) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 he).ne' measure_ball_ne_top
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A ^ (2 * n + 1), pow_pos hA _, ?_⟩
  intro J B D J' hJ' K hK u f U hu hF hf₀ hu₀ hU hTail y₀ c₀ hc₀ hSeedFit hSeed t ht x hx
  obtain ⟨R, hRminR, hRRcap, hRη, htEq⟩ := hMesh t ht
  have hR : 0 < R := hRmin.trans_le hRminR
  let Δ := R ^ (2 * s)
  have hΔ : 0 < Δ := Real.rpow_pos_of_pos hR _
  have hwΔ : w ≤ Δ / 8 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right (Real.rpow_le_rpow hRmin.le hRminR (by positivity)) (by norm_num))
  have heR : e ≤ R / 8 := (min_le_right _ _).trans
    (div_le_div_of_nonneg_right hRminR (by norm_num))
  have hR₁ : R ≤ 7 / 16 := hRRcap.trans (min_le_left _ _)
  have hRseed : R ≤ r₀ / 32 := hRRcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hRtarget : R ≤ rTarget / 8 := hRRcap.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨y, hy, hSep, hSy⟩ := hopf_separated_donor_center_exists hd y₀ x hr₀
  have hLargeY : ball y (32 * R / 7) ⊆ D :=
    (ball_subset_ball (by linarith only [hRseed, hr₀])).trans (hSy.trans hSeedFit)
  have hLargeX : ball x (32 * R / 7) ⊆ D :=
    (ball_subset_ball (by linarith only [hRtarget, hrTarget])).trans hx
  have hNearSeed : ball y e ⊆ ball y₀ r₀ :=
    (ball_subset_ball (by linarith only [min_le_left (r₀ / 4) (Rmin / 8), hr₀])).trans hSy
  have hSeedY : ∀ z ∈ Ioo (a - w) (a + w) ×ˢ ball y e, c₀ ≤ U z := by
    have hww₀ : w ≤ w₀ := min_le_left _ _
    exact fun z hz => hSeed z (Set.prod_mono
      (Ioo_subset_Ioo (sub_le_sub_left hww₀ _) (add_le_add le_rfl hww₀)) hNearSeed hz)
  have hTime (τ : ℝ) (hτa : a ≤ τ) (hτt : τ + Δ ≤ t) :
      Ioo (τ - Δ / 2) (τ + Δ + Δ / 2) ⊆ J' := by
    have hLeft : Δ ≤ a - j := hRη.trans (min_le_left _ _)
    have hRight : Δ ≤ -c := hRη.trans (min_le_right _ _)
    exact Ioo_subset_Ioo (by linarith only [hτa, hLeft, hΔ])
      (by linarith only [hτt, ht.2, hRight, hΔ])
  let P (τ : ℝ) (z : Space d) (m : ℝ) :=
    ∀ v ∈ Ioo (τ - w) (τ + w) ×ˢ ball z e, m ≤ U v
  have hStep (z y' : Space d) (hLargeZ : ball z (32 * R / 7) ⊆ D)
      (hLargeY' : ball y' (32 * R / 7) ⊆ D) (hDist : r₀ / 4 ≤ dist y' z)
      (τ : ℝ) (hτa : a ≤ τ) (hτt : τ + Δ ≤ t) (m : ℝ) (hm : 0 < m)
      (hOld : P τ y' m) : P (τ + Δ) z (A * m) := by
    have heLarge : e ≤ 32 * R / 7 := by linarith only [heR, hR]
    have hSmallY' : ball y' e ⊆ B := (ball_subset_ball heLarge).trans
      (hLargeY'.trans inter_subset_right)
    have hzB : z ∈ B := (hLargeZ (mem_ball_self (by positivity))).2
    have hyB : y' ∈ B := hSmallY' (mem_ball_self he)
    have hUpper : dist y' z + e ≤ 3 := by
      have hTri := dist_triangle y' (0 : Space d) z
      rw [dist_comm (0 : Space d) z] at hTri
      linarith only [hTri, mem_ball.mp hzB, mem_ball.mp hyB, heR, hR₁]
    have hSep' : ball y' e ⊆ (ball z (16 * R / 7))ᶜ := by
      intro v hv hvZ
      have hTri := dist_triangle y' v z
      rw [dist_comm y' v] at hTri
      exact (by linarith only [hTri, mem_ball.mp hv, mem_ball.mp hvZ, hDist, heR, hRseed, hr₀] :
        False)
    have hWindow : Ioo (τ - w) (τ + w) ⊆ Ioo (τ - Δ / 2) (τ + Δ + Δ / 2) :=
      Ioo_subset_Ioo (by linarith only [hwΔ, hΔ]) (by linarith only [hwΔ, hΔ])
    have hData := Set.prod_mono (hWindow.trans ((hTime τ hτa hτt).trans hJ')) hSmallY'
    have hAE : ∀ᵐ v ∂volume.restrict (Ioo (τ - w) (τ + w) ×ˢ ball y' e), m ≤ u v := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hData hU.2,
        ae_restrict_mem (measurableSet_Ioo.prod measurableSet_ball)] with v hv hV
      exact (hOld v hV).trans_eq hv.symm
    have hLater := hForward K hK u f U hu hF hf₀ hu₀ hU J' hJ' hTail
      τ (τ + Δ) z y' R hR hR₁ rfl (hTime τ hτa hτt) hLargeZ
      e w m 3 he hw hwΔ hm (by norm_num) hUpper hSep' hAE
    intro v hv
    have hSub : Ioo (τ + Δ - w) (τ + Δ + w) ×ˢ ball z e ⊆
        Ioo (τ + Δ - Δ / 8) (τ + Δ + Δ / 8) ×ˢ ball z (R / 8) :=
      Set.prod_mono (Ioo_subset_Ioo (sub_le_sub_left hwΔ _) (add_le_add le_rfl hwΔ))
        (ball_subset_ball heR)
    exact (hopf_relay_donor_budget_eq hR hw hm (by norm_num) hC τ y').ge.trans (hLater v (hSub hv))
  have hResult := hopf_alternating_rectangle_lower_bound U x y a Δ w e n hΔ hA hc₀ hSeedY
    (fun τ hτa hτt m hm => hStep x y hLargeX hLargeY hSep τ hτa (hτt.trans_eq htEq.symm) m hm)
    (fun τ hτa hτt m hm => hStep y x hLargeY hLargeX (by simpa only [dist_comm x y] using hSep)
      τ hτa (hτt.trans_eq htEq.symm) m hm)
  rw [← htEq] at hResult
  exact hResult (t, x) ⟨⟨sub_lt_self t hw, lt_add_of_pos_right t hw⟩, mem_ball_self he⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
