/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.LocallyUniformApproximateMaximum
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundedRegionalMaximumHeight

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A static regional equation is incompatible with an expanding-ball
approximate maximum when its actual moving-ball zero pairings converge. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- Moving-ball zero pairings pass to a static regional equation, which rules
out a positive global maximum at a zero of the limiting function. -/
theorem stationary_moving_ball_approximate_maximum_impossible
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper)
    (Kinf : Space d → Space d → ℝ≥0∞)
    (hKinf : IsEllipticKernel s lower upper (fun _ : ℝ => Kinf))
    (v : Space d → ℝ) (hv : Continuous v)
    (hv0 : v 0 = 0) (hvnonneg : ∀ x, 0 ≤ v x)
    (hregional : MemLocalEnergy s (Metric.ball (0 : Space d) 2)
      (Metric.ball (0 : Space d) 2) v)
    (f : ℕ → Space d → ℝ)
    (hlocal : TendstoLocallyUniformly f v atTop)
    (z : ℕ → Space d) (hz : ∀ n, ‖z n‖ = 1)
    (c : ℝ) (hc : 0 < c) (hcf : ∀ n, c ≤ f n (z n))
    (R ε : ℕ → ℝ)
    (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (happrox : ∀ n x, ‖x‖ < R n →
      f n x ≤ (1 + ε n) * f n (z n))
    (Kn : ℕ → Kernel d)
    (hpairingConvergence :
      ∀ (w : Space d → ℝ),
        MemHs s w →
        w =ᵐ[(volume : Measure (Space d)).restrict
          (Metric.ball (0 : Space d) 2)ᶜ] 0 →
        Tendsto (fun n => energyForm (Kn n) 0 (f n) w) atTop
          (𝓝 (energyForm (fun _ : ℝ => Kinf) 0 v w)))
    (hmovingZeroPairing :
      ∀ n (w : Space d → ℝ),
        MemHs s w →
        w =ᵐ[(volume : Measure (Space d)).restrict
          (Metric.ball (z n) 1)ᶜ] 0 →
        energyForm (Kn n) 0 (f n) w = 0) :
    False := by
  let S : Set (Space d) := Metric.sphere (0 : Space d) 1
  have hzS (n : ℕ) : z n ∈ S := by
    simpa only [S, mem_sphere, dist_zero_right] using hz n
  obtain ⟨σ, zInf, hσ, hzInf, hzLimit, _, hcLimit, hglobal⟩ :=
    exists_strictMono_subseq_tendsto_global_maximum_of_locally_uniform_approximate_maxima
      S (isCompact_sphere (0 : Space d) (1 : ℝ)) f v hv hlocal z hzS c hcf
      R ε hR hε happrox
  let ρ : ℝ := 1 / 4
  have hρ : 0 < ρ := by norm_num [ρ]
  have hzInfDist : dist zInf 0 = 1 := by
    simpa only [S, mem_sphere, dist_zero_right] using hzInf
  have hinner : Metric.ball zInf ρ ⊆ Metric.ball (0 : Space d) 2 := by
    intro x hx
    have htri := dist_triangle x zInf 0
    change dist x zInf < ρ at hx
    change dist x 0 < 2
    rw [hzInfDist, dist_zero_right] at htri
    norm_num [ρ] at hx ⊢
    linarith
  have hbuffer : Metric.ball zInf (2 * ρ) ⊆ Metric.ball (0 : Space d) 2 := by
    intro x hx
    have htri := dist_triangle x zInf 0
    change dist x zInf < 2 * ρ at hx
    change dist x 0 < 2
    rw [hzInfDist, dist_zero_right] at htri
    norm_num [ρ] at hx ⊢
    linarith
  have hregionalSmall : MemLocalEnergy s (Metric.ball zInf ρ)
      (Metric.ball zInf (2 * ρ)) v :=
    hregional.mono hinner hbuffer
  have hclose : ∀ᶠ n : ℕ in atTop, dist (z (σ n)) zInf < ρ :=
    Metric.tendsto_nhds.mp hzLimit ρ hρ
  have hmovingBall : ∀ᶠ n : ℕ in atTop,
      Metric.ball zInf ρ ⊆ Metric.ball (z (σ n)) 1 := by
    filter_upwards [hclose] with n hn
    intro x hx
    have htri := dist_triangle x zInf (z (σ n))
    have hreverse : dist zInf (z (σ n)) < ρ := by
      simpa only [dist_comm] using hn
    change dist x zInf < ρ at hx
    change dist x (z (σ n)) < 1
    norm_num [ρ] at hx hreverse ⊢
    linarith
  have hform : ∀ p : HsZero d s (Metric.ball zInf ρ),
      energyForm (fun _ : ℝ => Kinf) 0 v
        (Hs.toL2 s (p : Hs d s)) = 0 := by
    intro p
    let w : Space d → ℝ := Hs.toL2 s (p : Hs d s)
    have hwMem : MemHs s w := by
      simpa only [w] using Hs.memHs_rep s (p : Hs d s)
    have hwExterior : w =ᵐ[(volume : Measure (Space d)).restrict
        (Metric.ball zInf ρ)ᶜ] 0 := by
      simpa only [w] using HsZero.exterior_ae_zero s
        (Metric.ball zInf ρ) p
    have hwOrigin : w =ᵐ[(volume : Measure (Space d)).restrict
        (Metric.ball (0 : Space d) 2)ᶜ] 0 :=
      ae_restrict_of_ae_restrict_of_subset
        (compl_subset_compl.mpr hinner) hwExterior
    have hpairLimit := hpairingConvergence w hwMem hwOrigin
    have hpairLimitσ := hpairLimit.comp hσ.tendsto_atTop
    have hwMoving : ∀ᶠ n : ℕ in atTop,
        w =ᵐ[(volume : Measure (Space d)).restrict
          (Metric.ball (z (σ n)) 1)ᶜ] 0 := by
      filter_upwards [hmovingBall] with n hball
      exact ae_restrict_of_ae_restrict_of_subset
        (compl_subset_compl.mpr hball) hwExterior
    have hpairZero : ∀ᶠ n : ℕ in atTop,
        energyForm (Kn (σ n)) 0 (f (σ n)) w = 0 := by
      filter_upwards [hwMoving] with n hwN
      exact hmovingZeroPairing (σ n) w hwMem hwN
    have hpairZeroLimit : Tendsto
        (fun n => energyForm (Kn (σ n)) 0 (f (σ n)) w) atTop (𝓝 0) :=
      Tendsto.congr' (Filter.EventuallyEq.symm hpairZero) tendsto_const_nhds
    have hformw : energyForm (fun _ : ℝ => Kinf) 0 v w = 0 :=
      tendsto_nhds_unique hpairLimitσ hpairZeroLimit
    simpa only [w] using hformw
  have hH : 0 < v zInf := lt_of_lt_of_le hc hcLimit
  have hmaximum : ∀ x, v x = v zInf :=
    stationary_bounded_regional_maximum_at_height hd hs hs1 hlower hupper
      Kinf hKinf zInf ρ hρ (v zInf) hH v hv
      (fun x => ⟨hvnonneg x, hglobal x⟩) rfl hregionalSmall hform
  have hzeroMaximum := hmaximum (0 : Space d)
  rw [hv0] at hzeroMaximum
  linarith

end MathLeanDirichletHeatKernelBounds.Internal
