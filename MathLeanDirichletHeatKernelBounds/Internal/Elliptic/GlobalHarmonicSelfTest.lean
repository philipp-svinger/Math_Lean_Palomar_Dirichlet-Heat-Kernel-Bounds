/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyFormOperators

/-! Testing a homogeneous equation against expanding compact cutoffs of its global energy profile.
-/

public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Filter Set Metric
open scoped Topology

/-- For a global Sobolev profile with zero exterior data, testing on all bounded
pieces of the domain suffices to test the homogeneous equation against the profile itself. -/
theorem energyForm_self_eq_zero_of_bounded_tests {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (t : ℝ) (D : Set (Space d)) (hD : MeasurableSet D) (v : Space d → ℝ)
    (hv : MemHs s v) (hz : v =ᵐ[volume.restrict Dᶜ] 0)
    (hform : ∀ R : ℝ, 0 < R → ∀ p : HsZero d s (D ∩ ball 0 R),
      energyForm K t v (Hs.toL2 s (p : Hs d s)) = 0) : energyForm K t v v = 0 := by
  let r (n : ℕ) : ℝ := (n : ℝ) + 1
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  let w (n : ℕ) (x : Space d) := ballCutoff 0 (r n) (hr n) x * v x
  have hw (n : ℕ) : MemHs s (w n) := hv.mul_cutoff hd hs hs₁ 0 (r n) (hr n)
  let u := Hs.ofMemHs s v hv
  let uₙ (n : ℕ) := Hs.ofMemHs s (w n) (hw n)
  have htest (n : ℕ) : hsKernelBilin hd hK hlower hupper t u (uₙ n) = 0 := by
    have hwz : w n =ᵐ[volume.restrict (D ∩ ball 0 (r n))ᶜ] 0 := by
      apply (ae_restrict_iff' (hD.inter measurableSet_ball).compl).mpr
      filter_upwards [(ae_restrict_iff' hD.compl).mp hz] with x hx hxout
      by_cases hxD : x ∈ D
      · apply Function.notMem_support.mp
        intro hxw
        have hball := ballCutoff_mul_support 0 (r n) (hr n) v hxw
        exact hxout ⟨hxD, ball_subset_ball (by linarith only [hr n] : 3 * r n / 4 ≤ r n) hball⟩
      · change ballCutoff 0 (r n) (hr n) x * v x = 0
        rw [hx hxD, Pi.zero_apply, mul_zero]
    let p := HsZero.ofMemHs s (D ∩ ball 0 (r n)) (w n) (hw n) hwz
    rw [hsKernelBilin_apply]
    exact (energyForm_congr_ae K t (Hs.ofMemHs_ae s v hv) (Filter.EventuallyEq.rfl)).trans
      (hform (r n) (hr n) p)
  have hconv : Tendsto uₙ atTop (𝓝 u) := ballCutoff_mul_tendsto_Hs hd s hs hs₁ v hv
  have hlim := ((hsKernelBilin hd hK hlower hupper t u).continuous.tendsto u).comp hconv
  have hzlim : Tendsto (fun n => hsKernelBilin hd hK hlower hupper t u (uₙ n)) atTop (𝓝 0) := by
    simpa only [htest] using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  have hself := tendsto_nhds_unique hlim hzlim
  rwa [hsKernelBilin_apply, hsEnergyForm_ofMemHs] at hself

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
