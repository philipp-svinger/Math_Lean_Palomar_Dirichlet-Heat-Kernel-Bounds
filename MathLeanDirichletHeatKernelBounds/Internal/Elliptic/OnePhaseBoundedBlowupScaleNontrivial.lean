/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedFreeBoundaryNondegeneracy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.ParabolicChangeOfVariables
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Every positive scale of the locally uniform bounded blow-up limit has a
point with the uniform order-s nontriviality height. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Metric Set Variational Filter
open scoped ENNReal Topology

/-- The actual bounded-minimum nondegeneracy estimate passes to the chosen
whole-space locally uniform blow-up limit at every positive radius. The
constant is chosen before the kernel, domains, profiles, scales, and limit. -/
theorem onePhase_bounded_blowup_limit_scale_positive_point_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (M : ℝ) (hM : 0 < M) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
        ∀ (D : ℕ → Set (Space d)),
          (∀ n, IsOpen (D n)) → (∀ n, Bornology.IsBounded (D n)) →
          (∀ n, closedBall (0 : Space d) 1 ⊆ D n) →
          ∀ (u : ∀ n, InteractionLift d s (D n)),
            (∀ n, ∀ z : InteractionLift d s (D n),
              (z : Space d → ℝ) =ᵐ[volume.restrict (D n)ᶜ]
                (u n : Space d → ℝ) →
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K n) 0 (u n) (u n) q) +
                  M * (volume (D n ∩ {x | 0 < u n x})).toReal ≤
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => K n) 0 z z q) +
                  M * (volume (D n ∩ {x | 0 < z x})).toReal) →
            (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
            (∀ n, ContinuousOn (u n : Space d → ℝ) (D n)) →
            (∀ n, u n 0 = 0) →
            (∀ n, (0 : Space d) ∈ closure {x | 0 < u n x}) →
            ∀ (R : ℕ → ℝ), (∀ n, 0 < R n) →
              Tendsto R atTop (𝓝 0) → ∀ v : Space d → ℝ,
                TendstoLocallyUniformly
                  (fun n x => (R n ^ s)⁻¹ * u n (R n • x)) v atTop →
                ∀ r : ℝ, 0 < r →
                  ∃ x ∈ ball (0 : Space d) r, c * r ^ s ≤ v x := by
  obtain ⟨C, hC, hnondeg⟩ :=
    onePhase_bounded_freeBoundary_nondegeneracy_exists
      hd hs hs1 hlower hupper M hM
  refine ⟨C / 2, half_pos hC, ?_⟩
  intro K hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero hclosure R hR hRzero v hlocal r hr
  have huniform : TendstoUniformlyOn
      (fun n x => (R n ^ s)⁻¹ * u n (R n • x)) v atTop
      (closedBall (0 : Space d) r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall (0 : Space d) r)).mp hlocal.tendstoLocallyUniformlyOn
  have hεpos : 0 < C * r ^ s / 2 :=
    div_pos (mul_pos hC (Real.rpow_pos_of_pos hr s)) (by norm_num)
  have herr := Metric.tendstoUniformlyOn_iff.mp huniform (C * r ^ s / 2) hεpos
  have hRrzero : Tendsto (fun n : ℕ => R n * r) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      hRzero.mul (tendsto_const_nhds : Tendsto (fun _ : ℕ => r) atTop (𝓝 r))
  have hsmall : ∀ᶠ n : ℕ in atTop, R n * r < 1 :=
    (tendsto_order.1 hRrzero).2 1 zero_lt_one
  obtain ⟨n, hn⟩ := (herr.and hsmall).exists
  obtain ⟨q, hq, hheight⟩ := hnondeg (K n) (hK n) (htrans n) (D n)
    (hDopen n) (hDbounded n) (hDunit n) (u n) (hminimum n) (hrange n)
    (hcontinuous n) (hzero n) (hclosure n) (R n * r)
    (mul_pos (hR n) hr) hn.2.le
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  have hqimage : q ∈ spatialAffine (0 : Space d) (R n) (hR n) O ''
      ball (0 : Space d) r := by
    rw [spatialAffine_image_ball]
    simpa only [spatialAffine_apply, O, LinearIsometryEquiv.coe_refl,
      id_eq, smul_zero, zero_add] using hq
  obtain ⟨x, hx, hxq⟩ := hqimage
  have hxq' : R n • x = q := by
    simpa only [spatialAffine_apply, O, LinearIsometryEquiv.coe_refl,
      id_eq, zero_add] using hxq
  have hpow : 0 < R n ^ s := Real.rpow_pos_of_pos (hR n) s
  have hscale : (R n * r) ^ s = R n ^ s * r ^ s :=
    Real.mul_rpow (le_of_lt (hR n)) hr.le
  have hlarge : C * r ^ s ≤ (R n ^ s)⁻¹ * u n (R n • x) := by
    rw [hxq']
    calc
      C * r ^ s = (R n ^ s)⁻¹ * (C * (R n * r) ^ s) := by
        rw [hscale]
        field_simp [ne_of_gt hpow]
      _ ≤ (R n ^ s)⁻¹ * u n q :=
        mul_le_mul_of_nonneg_left hheight (inv_nonneg.mpr hpow.le)
  have hnear :
      |(R n ^ s)⁻¹ * u n (R n • x) - v x| < C * r ^ s / 2 := by
    simpa only [Real.dist_eq, abs_sub_comm] using
      hn.1 x (ball_subset_closedBall hx)
  have hhalf : (C / 2) * r ^ s = C * r ^ s / 2 := by ring
  refine ⟨x, hx, ?_⟩
  have hdiff := le_abs_self ((R n ^ s)⁻¹ * u n (R n • x) - v x)
  linarith only [hlarge, hnear, hdiff, hhalf]

end MathLeanDirichletHeatKernelBounds.Internal
