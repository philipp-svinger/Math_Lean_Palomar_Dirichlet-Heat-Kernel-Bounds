/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDistance
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedExteriorHarmonicCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryDistanceAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BoundaryDepthCorkscrewShells

/-! Positivity of the leading coefficient for the auxiliary stationary
Dirichlet problem. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- The intermediate near-order lower bound excludes an expansion with
zero leading coefficient. A corkscrew at every small scale gives the
points at which the improved upper order contradicts the lower bound. -/
theorem stationary_harmonic_not_vanishing_leading_order
    {d : ℕ} {s lower upper α p μ A b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (hsp : s < p) (hp₂ : p < 2 * s) (hμ : s < μ) (hA : 0 ≤ A) (hb : 0 < b)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (K : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hTrans : ∀ x y a, K (x + a) (y + a) = K x y)
    (u : Space d → ℝ) (hu : MemHs s u) (huC : Continuous u)
    (hBound : ∀ x, |u x| ≤ 1) (hZero : ∀ x ∈ ball (0 : Space d) 3 \ D, u x = 0)
    (hForm : ∀ w : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (w : Hs d s)) = 0)
    (hLower : ∀ x ∈ D, b * boundaryDistance D x ^ p ≤ u x)
    (z : Space d) (hz : z ∈ frontier D)
    (hHeight : ∀ x ∈ ball (0 : Space d) (1 / 2), |u (z + x)| ≤ A * ‖x‖ ^ μ) :
    False := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  have hCompl : Dᶜ.Nonempty := boundedDomain_compl_nonempty hd hDb
  have hFrontSub : frontier D ⊆ closedBall (0 : Space d) 2 :=
    frontier_subset_closure.trans ((closure_mono hSmall).trans closure_ball_subset_closedBall)
  have hCompact : IsCompact (frontier D) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_frontier hFrontSub
  let β := (p + 2 * s) / 2
  have hpβ : p < β := by dsimp only [β]; linarith only [hp₂]
  have hβ₂ : β < 2 * s := by dsimp only [β]; linarith only [hp₂]
  obtain ⟨C, _, hImprove⟩ := stationary_compact_patch_boundary_height_improves_above_s_exists
    hs hs₁ hds hlower hupper hα (hsp.trans hpβ) hβ₂ hμ hA D hD (frontier D) hCompact Subset.rfl
  let v (y : Space d) := u (z + y)
  let Ω : Set (Space d) := {y | z + y ∈ D}
  let I := Ioo (-1 : ℝ) 0
  have hWeak := stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper
    K hK D hD.1 hDb u hu hForm (-1) 0 (by norm_num)
  have hCap := IsWeakSolution.restrict_space s (fun _ => K) I D (D ∩ ball z 1)
    (fun q => u q.2) 0 hWeak (hD.1.inter isOpen_ball) inter_subset_left
  have hCentered := stationary_weak_translate_boundary_cap hd hs D z I K hTrans u 0 hCap
  have hLocalZero : (fun q : SpaceTime d => v q.2) =ᵐ[
      volume.restrict (I ×ˢ (ball 0 1 \ Ω))] 0 := by
    have hzNorm := mem_closedBall_zero_iff.mp (hFrontSub hz)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod
      (measurableSet_ball.diff (hD.1.preimage (continuous_const.add continuous_id)).measurableSet))]
      with q hq
    have hNear : z + q.2 ∈ ball (0 : Space d) 3 := by
      apply mem_ball_zero_iff.mpr
      have hqNorm : ‖q.2‖ < 1 := mem_ball_zero_iff.mp hq.2.1
      exact (norm_add_le _ _).trans_lt (by linarith only [hzNorm, hqNorm])
    exact hZero _ ⟨hNear, hq.2.2⟩
  have hNew := hImprove z hz K hK hTrans v 0 (huC.comp (continuous_const.add
    continuous_id)).continuousOn
    (fun y => hBound _) hCentered hLocalZero
    (Eventually.of_forall fun _ => abs_zero.trans_le zero_le_one) hHeight
  obtain ⟨κ, ρ, hκ, _, hρ, hCork⟩ := bounded_c1Alpha_uniform_interior_corkscrew hD hα hDb
  have hp : 0 < p := hs.trans hsp
  let a : ℝ := b * κ ^ p
  have ha : 0 < a := mul_pos hb (Real.rpow_pos_of_pos hκ _)
  let R := min ρ (1 / 2)
  have hR : 0 < R := lt_min hρ (by norm_num)
  have hDecay (r : ℝ) (hr : 0 < r) (hfit : r ≤ R) : a ≤ C * r ^ (β - p) := by
    obtain ⟨x, hBall⟩ := hCork z hz r hr (hfit.trans (min_le_left _ _))
    have hBallPos : 0 < κ * r := mul_pos hκ hr
    have hx := hBall (mem_ball_self hBallPos)
    have hDepth : κ * r ≤ boundaryDistance D x := by
      apply (le_infDist hCompl).mpr
      intro y hy
      by_contra! hClose
      exact hy (hBall (mem_ball.mpr (by rwa [dist_comm]))).1
    have hxNorm : ‖x - z‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hx.2
    have hxBall : x - z ∈ ball (0 : Space d) 1 := mem_ball_zero_iff.mpr
      (hxNorm.trans_le (hfit.trans ((min_le_right _ _).trans (by norm_num))))
    have h := hNew (x - z) hxBall
    change |u (z + (x - z))| ≤ C * ‖x - z‖ ^ β at h
    rw [add_sub_cancel] at h
    have hLow : a * r ^ p ≤ u x := by
      dsimp only [a]
      rw [mul_assoc, ← Real.mul_rpow hκ.le hr.le]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hBallPos.le hDepth hp.le)
        hb.le).trans (hLower x hx.1)
    have hUp : u x ≤ C * r ^ β :=
      (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hxNorm.le (hp.trans hpβ).le) (by positivity)))
    calc
      a ≤ C * r ^ β / r ^ p :=
        (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).2 (hLow.trans hUp)
      _ = C * r ^ (β - p) := by rw [Real.rpow_sub hr, ← mul_div_assoc]
  let r (n : ℕ) := R * (1 / ((n : ℝ) + 1))
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hrR (n : ℕ) : r n ≤ R := mul_le_of_le_one_right hR.le
    ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
  have hlim : Tendsto (fun n => C * r n ^ (β - p)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero (sub_pos.mpr hpβ)).const_mul C
  exact (not_lt_of_ge (ge_of_tendsto hlim
    (Eventually.of_forall fun n => hDecay (r n) (hr n) (hrR n)))) ha

/-- Compactness over the kernels and the centers gives a uniform positive
lower bound for the nonnegative leading coefficients. -/
theorem stationary_fixed_exterior_leading_coefficient_lower_exists
    {d : ℕ} {s lower upper α p μ C P H b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : α ∈ Ioo (0 : ℝ) 1)
    (hsp : s < p) (hp₂ : p < 2 * s) (hμ : s < μ)
    (hC : 0 ≤ C) (_hP : 0 ≤ P) (hH : 0 ≤ H) (hb : 0 < b)
    (D : Set (Space d)) (hD : IsC1AlphaDomain α D) (hSmall : D ⊆ ball 0 2)
    (g : Space d → ℝ) (hg : MemHs s g) (hgComp : HasCompactSupport g)
    (hgZero : ∀ x ∈ ball (0 : Space d) 3, g x = 0) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ u : Space d → ℝ, MemHs s u →
        (∀ x, 0 ≤ u x ∧ u x ≤ 1) →
        (∀ x y, |u x - u y| ≤ H * ‖x - y‖ ^ s) →
        (∀ x ∉ D, u x = g x) →
        (∀ w : HsZero d s D, energyForm (fun _ : ℝ => K) 0 u (Hs.toL2 s (w : Hs d s)) = 0) →
        (∀ x ∈ D, b * boundaryDistance D x ^ p ≤ u x) →
      ∀ z ∈ frontier D, ∀ (B : Space d → ℝ) (q : ℝ), 0 ≤ q →
        (∀ y, |B y| ≤ P * ‖y‖ ^ s) →
        (∀ y ∈ ball (0 : Space d) (1 / 2), |u (z + y) - q * B y| ≤ C * ‖y‖ ^ μ) →
        m ≤ q := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hSmall
  have hFrontSub : frontier D ⊆ closedBall (0 : Space d) 2 :=
    frontier_subset_closure.trans ((closure_mono hSmall).trans closure_ball_subset_closedBall)
  have hCompact : IsCompact (frontier D) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_frontier hFrontSub
  by_contra! hBad
  let e (n : ℕ) := (1 : ℝ) / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < e n := by dsimp only [e]; positivity
  have heLim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose K hK hTrans u hu huRange huHolder huExt huForm huLower z hz B q hq hB hError hqUp
    using fun n => hBad (e n) (he n)
  obtain ⟨i, Kinf, v, hi, hKinf, hTransInf, hv, hvHs, hvRange, hvExt, hvForm, hUniform⟩ :=
    exists_fixed_exterior_harmonic_kernel_profile_subsequence hd hs hs₁ hlower hupper hα hH
      D hD hDb g hg hgComp K hK hTrans u hu huRange huHolder huExt huForm
  obtain ⟨zinf, hzinf, j, hj, hzLim⟩ := hCompact.tendsto_subseq (fun n => hz (i n))
  have hPoint (x : Space d) : Tendsto (fun n => u (i (j n)) x) atTop (𝓝 (v x)) :=
    ((hUniform {x} isCompact_singleton).tendsto_at (mem_singleton x)).comp hj.tendsto_atTop
  have hLower (x : Space d) (hx : x ∈ D) : b * boundaryDistance D x ^ p ≤ v x :=
    ge_of_tendsto (hPoint x) (Eventually.of_forall fun n => huLower (i (j n)) x hx)
  have hHeight (y : Space d) (hy : y ∈ ball 0 (1 / 2)) : |v (zinf + y)| ≤ C * ‖y‖ ^ μ := by
    have hMove : Tendsto (fun n => z (i (j n)) + y) atTop (𝓝 (zinf + y)) :=
      hzLim.add_const y
    have hDist : Tendsto (fun n => ‖(z (i (j n)) + y) - (zinf + y)‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using (hMove.sub_const (zinf + y)).norm
    have hMoveBudget : Tendsto (fun n => H * ‖(z (i (j n)) + y) - (zinf + y)‖ ^ s)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using (hDist.rpow_const_nhds_zero hs).const_mul H
    have hDiff : Tendsto (fun n => u (i (j n)) (z (i (j n)) + y) - u (i (j n)) (zinf + y))
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        simpa only [Real.norm_eq_abs] using huHolder (i (j n))
          (z (i (j n)) + y) (zinf + y)) hMoveBudget
    have hAt : Tendsto (fun n => u (i (j n)) (z (i (j n)) + y)) atTop (𝓝 (v (zinf + y))) := by
      simpa only [sub_add_cancel, zero_add] using hDiff.add (hPoint (zinf + y))
    have hUpper (n : ℕ) : |u (i (j n)) (z (i (j n)) + y)| ≤
        C * ‖y‖ ^ μ + e (i (j n)) * (P * ‖y‖ ^ s) := by
      let m := i (j n)
      have hTri : |u m (z m + y)| ≤ |u m (z m + y) - q m * B m y| + |q m * B m y| := by
        simpa only [sub_add_cancel] using abs_add_le (u m (z m + y) - q m * B m y) (q m * B m y)
      rw [abs_mul, abs_of_nonneg (hq m)] at hTri
      exact hTri.trans (add_le_add (hError m y hy)
        (mul_le_mul (hqUp m).le (hB m y) (abs_nonneg _) (he m).le))
    have hLimit : Tendsto (fun n => C * ‖y‖ ^ μ + e (i (j n)) * (P * ‖y‖ ^ s))
        atTop (𝓝 (C * ‖y‖ ^ μ)) := by
      simpa only [zero_mul, add_zero, Function.comp_apply] using
        ((heLim.comp (hi.tendsto_atTop.comp hj.tendsto_atTop)).mul_const (P * ‖y‖ ^ s)).const_add
          (C * ‖y‖ ^ μ)
    exact le_of_tendsto_of_tendsto hAt.abs hLimit (Eventually.of_forall hUpper)
  have hvAbs (x : Space d) : |v x| ≤ 1 := by
    rw [abs_of_nonneg (hvRange x).1]
    exact (hvRange x).2
  exact stationary_harmonic_not_vanishing_leading_order hs hs₁ hds hlower hupper hα.1
    hsp hp₂ hμ hC hb D hD hSmall Kinf hKinf hTransInf v hvHs hv hvAbs
    (fun x hx => (hvExt x hx.2).trans (hgZero x hx.1)) hvForm hLower zinf hzinf hHeight

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
