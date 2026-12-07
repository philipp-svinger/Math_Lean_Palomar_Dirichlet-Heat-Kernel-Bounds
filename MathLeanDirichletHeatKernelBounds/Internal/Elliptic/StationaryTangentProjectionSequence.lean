/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentProjectionInvariants
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactTangentIntersectionCharts
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentResidualRescale
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryTangentResidualExterior
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryProjectedProfilesContradiction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCorrectedProfileCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ScaledTangentIntersectionChart
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.TangentIntersectionCompactCapture

/-! The actual stationary projection sequences in a fixed curved domain. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set DomainClosing
open scoped ENNReal InnerProductSpace Topology

private theorem corrected_stationary_growth_le {v w m G pow : ℝ}
    (hDiff : |v - w| ≤ m) (hm : m ≤ 1) (hV : |v| ≤ G * (1 + pow)) (hPow : 0 ≤ pow) :
    |w| ≤ (G + 1) * (1 + pow) := by
  have hTri : |w| ≤ |v - w| + |v| := by
    simpa only [sub_zero, abs_sub_comm w] using abs_sub_le w v 0
  exact hTri.trans (by nlinarith only [hDiff, hm, hV, hPow])

private theorem stationary_tangent_scaled_barrier_bounds
    {d : ℕ} {s c₀ P : ℝ} (hs : 0 < s) (hc₀ : 0 < c₀)
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (b : ℕ → Space d → ℝ) (η : ℕ → Space d)
    {ν : Space d} (hνUnit : ‖ν‖ = 1) (hνLim : Tendsto η atTop (𝓝 ν))
    (hBAbs : ∀ n x, |b n x| ≤ P * ‖x‖ ^ s)
    (hBH : ∀ n x y, |b n x - b n y| ≤ P * ‖x - y‖ ^ s)
    (hBLow : ∀ n x, 0 < inner ℝ x (η n) → c₀ * (inner ℝ x (η n)) ^ s ≤ b n x) :
    let p (n : ℕ) (x : Space d) := b n (r n • x) / r n ^ s
    (∀ n x, |p n x| ≤ P * ‖x‖ ^ s) ∧
      (∀ n x y, |p n x - p n y| ≤ P * ‖x - y‖ ^ s) ∧
      ∃ x : Space d, ∃ b' > 0, ∀ᶠ n in atTop, b' ≤ p n x := by
  intro p
  have hpAbs (n : ℕ) (x : Space d) : |p n x| ≤ P * ‖x‖ ^ s := by
    have hPow := Real.rpow_pos_of_pos (hr n) s
    rw [show p n x = _ from rfl, abs_div, abs_of_pos hPow]
    apply (div_le_iff₀ hPow).mpr
    have h := hBAbs n (r n • x)
    rw [norm_smul, Real.norm_of_nonneg (hr n).le,
      Real.mul_rpow (hr n).le (norm_nonneg _)] at h
    exact h.trans_eq (by ring)
  have hpHolder (n : ℕ) (x y : Space d) :
      |p n x - p n y| ≤ P * ‖x - y‖ ^ s := by
    have hPow := Real.rpow_pos_of_pos (hr n) s
    change |b n (r n • x) / r n ^ s - b n (r n • y) / r n ^ s| ≤ _
    rw [← sub_div, abs_div, abs_of_pos hPow]
    apply (div_le_iff₀ hPow).mpr
    have h := hBH n (r n • x) (r n • y)
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hr n).le,
      Real.mul_rpow (hr n).le (norm_nonneg _)] at h
    exact h.trans_eq (by ring)
  have hpPositive : ∃ x : Space d, ∃ b' > 0, ∀ᶠ n in atTop, b' ≤ p n x := by
    refine ⟨ν, c₀ * (1 / 2 : ℝ) ^ s, mul_pos hc₀ (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
    have hInner : Tendsto (fun n => inner ℝ ν (η n)) atTop (𝓝 (1 : ℝ)) := by
      have h := (continuous_const.inner continuous_id : Continuous fun x => inner ℝ ν x).tendsto ν
      rw [real_inner_self_eq_norm_sq, hνUnit, one_pow] at h
      exact h.comp hνLim
    filter_upwards [hInner.eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1)] with n hn
    have ht : 0 < inner ℝ ν (η n) := (by norm_num : (0 : ℝ) < 1 / 2).trans hn
    have ht' : 0 < inner ℝ (r n • ν) (η n) := by
      rw [real_inner_smul_left]
      exact mul_pos (hr n) ht
    change c₀ * (1 / 2 : ℝ) ^ s ≤ b n (r n • ν) / r n ^ s
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (hr n) _)).mpr
    have h := hBLow n _ ht'
    rw [real_inner_smul_left, Real.mul_rpow (hr n).le ht.le] at h
    calc
      _ ≤ c₀ * (1 / 2 : ℝ) ^ s * r n ^ s := le_rfl
      _ ≤ c₀ * (r n ^ s * (inner ℝ ν (η n)) ^ s) := by
        rw [mul_comm (r n ^ s), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by norm_num) hn.le hs.le) hc₀.le)
          (Real.rpow_nonneg (hr n).le _)
      _ ≤ _ := h
  exact ⟨hpAbs, hpHolder, hpPositive⟩

private theorem stationary_scaled_barrier_zero_outside
    {d : ℕ} {r s a b L : ℝ} {η : Space d} {v : Space d → ℝ}
    (hr : 0 ≤ r) (hv : ∀ x, inner ℝ x η ≤ 0 → v x = 0) :
    (fun z : SpaceTime d => v (r • z.2) / r ^ s) =ᵐ[
      volume.restrict (Ioo a b ×ˢ (ball (0 : Space d) L \ {x | 0 < inner ℝ x η}))] 0 := by
  have hOpen : IsOpen {x : Space d | 0 < inner ℝ x η} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  apply ae_restrict_of_forall_mem
    (measurableSet_Ioo.prod (measurableSet_ball.diff hOpen.measurableSet))
  intro z hz
  have hNeg : inner ℝ z.2 η ≤ 0 := le_of_not_gt hz.2.2
  have hScaled : inner ℝ (r • z.2) η ≤ 0 := by
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos hr hNeg
  change v (r • z.2) / r ^ s = 0
  rw [hv _ hScaled, zero_div]

/-- The strict projection sequence in the stationary expansion is
impossible. The tangent-strip correction is performed on growing real
caps and the normalized planar profile uses the literal dilation. -/
theorem stationary_tangent_projection_sequence_false
    {d : ℕ} {s lower upper α β ε R₀ C A P c₀ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ : 0 < β) (hβs : β ≤ s)
    (hε : 0 < ε) (hεs : ε < s) (hExp : s + ε < (1 + α) * β)
    (hR₀ : 0 < R₀) (hC : 0 < C) (hA : 0 ≤ A) (hP : 0 < P) (hc₀ : 0 < c₀)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω)
    (z : ℕ → Space d) (c : ∀ n, TangentIntersectionChart Ω (z n) α R₀ C)
    (K : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n))
    (hTrans : ∀ n x y a, K n (x + a) (y + a) = K n x y)
    (u b : ℕ → Space d → ℝ)
    (hu : ∀ n, Continuous (u n)) (hb : ∀ n, Continuous (b n))
    (hU : ∀ n x, |u n x| ≤ 1)
    (hHeight : ∀ n x, x ∈ ball (0 : Space d) R₀ →
      |u n x| ≤ A * boundaryDistance Ω (z n + x) ^ β)
    (hZero : ∀ n x, x ∈ ball (0 : Space d) R₀ → z n + x ∉ Ω → u n x = 0)
    (hBLow : ∀ n x, 0 < inner ℝ x (c n).normal → c₀ * (inner ℝ x (c n).normal) ^ s ≤ b n x)
    (hBUp : ∀ n x, 0 < inner ℝ x (c n).normal → |b n x| ≤ P * (inner ℝ x (c n).normal) ^ s)
    (hBZero : ∀ n x, inner ℝ x (c n).normal ≤ 0 → b n x = 0)
    (hBH : ∀ n x y, |b n x - b n y| ≤ P * ‖x - y‖ ^ s)
    (huEnergy : ∀ n L, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (u n))
    (hbEnergy : ∀ n L, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (b n))
    (huWeak : ∀ n a b', a < b' →
      IsWeakSolution s (fun _ => K n) (Ioo a b') ({x | z n + x ∈ Ω} ∩ ball 0 1)
        (fun p => u n p.2) 0)
    (hbWeak : ∀ n L, 0 < L → ∀ a b', a < b' →
      IsWeakSolution s (fun _ => K n) (Ioo a b') ({x | 0 < inner ℝ x (c n).normal} ∩ ball 0 L)
        (fun p => b n p.2) 0)
    (r T : ℕ → ℝ) (hr : ∀ n, 0 < r n) (hr₈ : ∀ n, r n ≤ 1 / 8)
    (hrLim : Tendsto r atTop (𝓝 0)) (hT : ∀ n, 1 ≤ T n) :
    let score (n : ℕ) (ρ : ℝ) := parabolicProjectionResidualScore s (s + ε) ρ
      (fun p : SpaceTime d => u n p.2) (b n)
    (∀ n ρ, r n < ρ → ρ < 1 → score n ρ ≤ T n) →
    (∀ n, T n / 2 ≤ score n (r n)) → False := by
  intro score hEnvelope hLower
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  obtain ⟨m₀, a₀, hm₀, ha₀, hMass⟩ := exists_tangent_barrier_projection_mass (d := d) hd hs hc₀
  have hBMass (n : ℕ) := hMass (c n).normal (c n).normal_unit (b n) (hBLow n)
  have hBAbs (n : ℕ) (x : Space d) : |b n x| ≤ P * ‖x‖ ^ s := by
    by_cases h : 0 < inner ℝ x (c n).normal
    · have hi := real_inner_le_norm x (c n).normal
      rw [(c n).normal_unit, mul_one] at hi
      exact (hBUp n x h).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow h.le hi hs.le) hP.le)
    · rw [hBZero n x (le_of_not_gt h), abs_zero]
      positivity
  obtain ⟨_, G, Q, _, hG, hQ, hProjection⟩ :=
    stationary_tangent_projection_invariants_exists hd hs hε hP hm₀ ha₀
  let q (n : ℕ) := parabolicProjectionCoefficient s (r n) (fun p : SpaceTime d => u n p.2) (b n)
  let a (n : ℕ) := r n ^ (s + ε) * T n
  let v (n : ℕ) (x : Space d) := (u n (r n • x) - q n * b n (r n • x)) / a n
  let p (n : ℕ) (x : Space d) := b n (r n • x) / r n ^ s
  have ha (n : ℕ) : 0 < a n :=
    mul_pos (Real.rpow_pos_of_pos (hr n) _) (zero_lt_one.trans_le (hT n))
  have hData (n : ℕ) := (hProjection (u n) (b n) (hu n) (hb n)
    (hU n) (hBAbs n) (hBMass n)).2 (r n) (hr n) (hr₈ n) (T n) (hT n)
      (hEnvelope n) (hLower n)
  let μ := (1 + α) * β - (s + ε)
  let θ := (1 + α) * s
  have hμ : 0 < μ := sub_pos.mpr hExp
  have hθ : 0 < θ := mul_pos (by positivity) hs
  obtain ⟨S, hS, hSLim, hPhysLim, hDecay⟩ :=
    exists_growing_stationary_tangent_strip_radii hμ hθ r hr hrLim
  let B := A * C ^ β + Q * P * C ^ s
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let m (n : ℕ) := B * ((r n) ^ μ * (S n) ^ θ)
  have hm (n : ℕ) : 0 ≤ m n := mul_nonneg hB
    (mul_nonneg (Real.rpow_nonneg (hr n).le _) (Real.rpow_nonneg (hS n).le _))
  have hmLim : Tendsto m atTop (𝓝 0) := by
    simpa only [mul_zero] using hDecay.const_mul B
  have hEventually : ∀ᶠ n in atTop, 1 ≤ S n ∧ r n * S n ≤ R₀ ∧ r n * S n ≤ 1 ∧ m n ≤ 1 := by
    filter_upwards [hSLim.eventually_ge_atTop 1, hPhysLim.eventually_lt_const hR₀,
      hPhysLim.eventually_lt_const one_pos, hmLim.eventually_lt_const one_pos] with n hn h₁ h₂ h₃
    exact ⟨hn, h₁.le, h₂.le, h₃.le⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hEventually
  have hNormalsIn (n : ℕ) : (c (n + N)).normal ∈ sphere (0 : Space d) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact (c (n + N)).normal_unit
  obtain ⟨ν, hν, τ, hτ, hνLim⟩ :=
    (isCompact_sphere (0 : Space d) (1 : ℝ)).tendsto_subseq hNormalsIn
  have hνUnit : ‖ν‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hν
  let j (n : ℕ) := τ n + N
  have hj : Tendsto j atTop atTop := (Filter.tendsto_add_atTop_nat N).comp hτ.tendsto_atTop
  have hFit (n : ℕ) : 1 ≤ S (j n) ∧ r (j n) * S (j n) ≤ R₀ ∧
      r (j n) * S (j n) ≤ 1 ∧ m (j n) ≤ 1 := hN _ (Nat.le_add_left N _)
  let H (n : ℕ) : Set (Space d) := {x | 0 < inner ℝ x (c (j n)).normal}
  let D (n : ℕ) : Set (Space d) := {x | z (j n) + r (j n) • x ∈ Ω} ∩ H n
  let Kr (n : ℕ) (x y : Space d) :=
    ENNReal.ofReal (r (j n) ^ ((d : ℝ) + 2 * s)) * K (j n) (r (j n) • x) (r (j n) • y)
  have hKernel (n : ℕ) := centered_scaled_density_elliptic
    (hr (j n)) (K (j n)) (hK (j n)) (hTrans (j n))
  have hH (n : ℕ) : IsOpen (H n) := isOpen_lt continuous_const (continuous_id.inner
    continuous_const)
  have hD (n : ℕ) : IsOpen (D n) :=
    (hΩ.preimage (continuous_const.add (continuous_id.const_smul (r (j n))))).inter (hH n)
  have hGraph (n : ℕ) (L : ℝ) (hL : 0 < L) (hLs : L ≤ S (j n)) :
      ∃ η : Space d, ‖η‖ = 1 ∧ ∃ g : Space d → ℝ,
        g 0 = 0 ∧ LipschitzOnWith (1 / 32) g (ball 0 1) ∧
        ∀ x ∈ ball (0 : Space d) 1, L • x ∈ D n ↔ g x < inner ℝ x η := by
    have hh := (mul_le_mul_of_nonneg_left hLs (hr (j n)).le).trans (hFit n).2.1
    have hFour : R₀ ≤ 4 * R₀ := by linarith only [hR₀]
    obtain ⟨g, hg₀, hgLip, hg⟩ := (c (j n)).rescaled_intersection_graph hR₀
      (hr (j n)) hL (hh.trans hFour)
    exact ⟨(c (j n)).chartNormal, (c (j n)).chartNormal_unit, g, hg₀, hgLip, hg⟩
  have hFront (n : ℕ) : (0 : Space d) ∈ frontier (D n) := by
    obtain ⟨η, hη, g, hg₀, hgLip, hg⟩ := hGraph n 1 one_pos (hFit n).1
    exact origin_mem_frontier_of_normalized_small_slope_graph (D n) (hD n) η hη g hg₀ hgLip
      (fun x hx => by simpa only [one_smul] using hg x hx)
  have hCapture := tangent_intersections_eventual_compact_capture hα hR₀ hC.le
    (z ∘ j) (fun n => c (j n)) (r ∘ j) (fun n => hr (j n)) (hrLim.comp hj)
    ν hνLim
  have hRescale (n : ℕ) :
      Continuous (v (j n)) ∧ Continuous (p (j n)) ∧
        (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space d) L) (ball 0 L) (v (j n))) ∧
        ∀ a' b' : ℝ, a' < b' →
          IsWeakSolution s (fun _ => Kr n) (Ioo a' b') (D n ∩ ball 0 (S (j n)))
            (fun y => v (j n) y.2) 0 ∧
          IsWeakSolution s (fun _ => Kr n) (Ioo a' b') (H n ∩ ball 0 (S (j n)))
            (fun y => p (j n) y.2) 0 := by
    let i := j n
    let E : Set (Space d) := {x | z i + x ∈ Ω}
    have hE : IsOpen E := hΩ.preimage (continuous_const.add continuous_id)
    have hUi (a' b' : ℝ) (hab : a' < b') :=
      IsWeakSolution.restrict_space s (fun _ => K i) (Ioo a' b')
        (E ∩ ball 0 1) (E ∩ ball 0 (r i * S i)) _ _ (huWeak i a' b' hab)
        (hE.inter isOpen_ball) (inter_subset_inter_right _ (ball_subset_ball (hFit n).2.2.1))
    exact stationary_tangent_residual_and_barrier_rescale (q := q i) hd hs (hr i) (hS i) (ha i)
      E hE (K i) (c i).normal (u i) (b i) (hu i) (hb i)
      (huEnergy i) (hbEnergy i) hUi (hbWeak i _ (mul_pos (hr i) (hS i)))
  have hSmall (n : ℕ) (x : Space d) (hx : x ∈ ball (0 : Space d) (S (j n)) \ D n) :
      |v (j n) x| ≤ m (j n) := by
    let i := j n
    have hr₁ : r i ≤ 1 := (hr₈ i).trans (by norm_num)
    have Ht (y : Space d) (hy : y ∈ ball 0 R₀) :
        |(fun x => u i (x - z i)) (z i + y)| ≤ A * boundaryDistance Ω (z i + y) ^ β := by
      simpa only [add_sub_cancel_left] using hHeight i y hy
    have Hz (y : Space d) (hy : y ∈ ball 0 R₀) (h : z i + y ∉ Ω) :
        (fun x => u i (x - z i)) (z i + y) = 0 := by
      simpa only [add_sub_cancel_left] using hZero i y hy h
    have he := stationary_tangent_projected_residual_exterior_le (ε := ε) hs hα hβ hβs
      hR₀ hC.le hA hP.le hQ.le (hr i) hr₁ (hFit n).1 (hFit n).2.1
      (hT i) (hData i).1 (c i) (fun x => u i (x - z i)) (b i)
      Ht Hz (hBZero i) (hBUp i) x hx.1 hx.2
    simpa only [v, a, m, B, μ, θ, add_sub_cancel_left] using he
  obtain ⟨κ, hκ, _, hCorrect⟩ := exists_stationary_corrected_profiles_with_local_holder
    (d := d) hs hs₁ hds hlower hupper (add_nonneg hs.le hε.le) (by linarith only [hεs])
  obtain ⟨w, hwDiff, hwZero, hwWeak, hwClose, hwHolder⟩ := hCorrect
    Kr (fun n => (hKernel n).1) (fun n => (hKernel n).2)
    D hD hFront (S ∘ j) (fun n => hS (j n)) (hSLim.comp hj) hGraph
    (v ∘ j) 0 (fun n => (hRescale n).1)
    (fun n => (hRescale n).2.2.1 _ (mul_pos (by norm_num) (mul_pos (by norm_num) (hS (j n)))))
    G hG.le (fun n => (hData (j n)).2.1) (m ∘ j) 0
    (fun n => ⟨hm (j n), (hFit n).2.2.2⟩) (fun _ => ⟨le_rfl, zero_le_one⟩)
    hSmall (fun _ => Eventually.of_forall fun _ => abs_zero.le)
    (fun n a' b' hab => ((hRescale n).2.2.2 a' b' hab).1)
  have hWG (n : ℕ) : ∀ᵐ x ∂volume, |w n x| ≤ (G + 1) * (1 + ‖x‖ ^ (s + ε)) := by
    filter_upwards [hwDiff n] with x hx
    exact corrected_stationary_growth_le hx (hFit n).2.2.2 ((hData (j n)).2.1 x)
      (Real.rpow_nonneg (norm_nonneg x) _)
  obtain ⟨hpAbs, hpHolder, hpPositive⟩ := stationary_tangent_scaled_barrier_bounds
    hs hc₀ (r ∘ j) (fun n => hr (j n)) (b ∘ j) (fun n => (c (j n)).normal)
    hνUnit hνLim (fun n => hBAbs (j n)) (fun n => hBH (j n)) (fun n => hBLow (j n))
  have hFitBall (L : ℝ) : ∀ᶠ n in atTop, L ≤ S (j n) := (hSLim.comp hj).eventually_ge_atTop L
  let I (L : ℝ) := Ioo (-(L ^ (2 * s))) (0 : ℝ)
  let B' (L : ℝ) := ball (0 : Space d) L
  apply stationary_corrected_projected_profiles_false hd hs hs₁ hds hlower hupper hε hεs hκ
    ν hνUnit D H hD hH hCapture.1 hCapture.2 Kr
    (fun n => (hKernel n).1) (fun n => (hKernel n).2) (v ∘ j) w (p ∘ j) 0
    (fun n => (hRescale n).1) (fun n => (hRescale n).2.1) (by positivity : 0 < G + 1)
    hP.le (by norm_num : (0 : ℝ) < 1 / 2)
    (fun n x => ((hData (j n)).2.1 x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (by positivity)))
    hWG hpAbs hpHolder hpPositive hwHolder (m ∘ j) 0 (fun n => hm (j n))
    (hmLim.comp hj) (fun _ => le_rfl) tendsto_const_nhds hwClose
  · intro L hL
    have hI : -(L ^ (2 * s)) < 0 :=
      neg_lt_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
    filter_upwards [hFitBall L] with n hn
    have hSub (U : Set (Space d)) : U ∩ B' L ⊆ U ∩ ball 0 (S (j n)) :=
      inter_subset_inter_right U (ball_subset_ball hn)
    exact ⟨IsWeakSolution.restrict_space s (fun _ => Kr n) (I L)
      (D n ∩ ball 0 (S (j n))) (D n ∩ B' L) _ _ (hwWeak n _ _ hI)
      ((hD n).inter isOpen_ball) (hSub _),
      IsWeakSolution.restrict_space s (fun _ => Kr n) (I L)
        (H n ∩ ball 0 (S (j n))) (H n ∩ B' L) _ _ (((hRescale n).2.2.2 _ _ hI).2)
        ((hH n).inter isOpen_ball) (hSub _)⟩
  · intro L _
    filter_upwards [hFitBall L] with n hn
    constructor
    · rw [spacetime_restrict_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae_restrict_of_subset
        (sdiff_subset_sdiff (ball_subset_ball hn) subset_rfl) (hwZero n))
    · exact stationary_scaled_barrier_zero_outside (hr (j n)).le (hBZero (j n))
  · exact fun _ _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => abs_zero.le
  · exact Eventually.of_forall fun n => (hData (j n)).2.2.1
  · exact Eventually.of_forall fun n => (hData (j n)).2.2.2

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
