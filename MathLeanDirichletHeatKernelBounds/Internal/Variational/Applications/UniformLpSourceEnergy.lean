/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.DimensionSafeLpSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.FiniteMixedSourceNorm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.UniformL2SourceEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform quantitative energy bounds for actual finite mixed-norm sources. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- A finite `Lᵖ_t L∞_x` source on a time interval of length at most one has
an actual zero-data public solution with a uniform full-energy estimate. The
constant is chosen before the exponent, domain, kernel, interval and source. -/
theorem uniform_mixed_source_weak_solution_energy_bound
    {d : ℕ} (hd : 0 < d) {s R lower : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hR : 0 < R) (hlower : 0 < lower) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), 2 ≤ p →
        ∀ (D : Set (Space d)), IsOpen D →
          D ⊆ Metric.ball (0 : Space d) R →
            ∀ (upper : ℝ) (K : Kernel d), lower ≤ upper →
              IsEllipticKernel s lower upper K →
                ∀ (a b : ℝ), a < b → b - a ≤ 1 →
                  ∀ (f : SpaceTime d → ℝ),
                    AEStronglyMeasurable f
                      (volume.restrict (Ioo a b ×ˢ D)) →
                    mixedLpNorm p ⊤ (Ioo a b) D f < ∞ →
                    ∃ (w : SpaceTime d → ℝ)
                      (h : ℝ → Lp ℝ 2 (volume.restrict D)),
                      IsWeakSolution s K (Ioo a b) D w f ∧
                      (∀ t x, x ∉ D → w (t, x) = 0) ∧
                      ContinuousOn h (Icc a b) ∧
                      h a = 0 ∧
                      (∀ t ∈ Icc a b,
                        ∃ hm : MemLp (fun x => w (t, x)) 2
                          (volume.restrict D),
                          hm.toLp (fun x => w (t, x)) = h t) ∧
                      (∀ A : Set (Space d), A ⊆ D →
                        Tendsto
                          (fun t => eLpNorm (fun x => w (t, x)) 2
                            (volume.restrict A))
                          (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
                      (∫⁻ t in Ioo a b,
                        fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
                      (∀ t ∈ Icc a b,
                        ‖h t‖ ^ 2 +
                          (∫⁻ τ in Ioo a b,
                            fractionalEnergy s univ univ
                              (fun x => w (τ, x))).toReal ≤
                          C * (mixedLpNorm p ⊤ (Ioo a b) D f).toReal ^ 2) ∧
                      (∀ v : SpaceTime d → ℝ,
                        IsWeakSolution s K (Ioo a b) D v f →
                        (∀ t x, x ∉ D → v (t, x) = 0) →
                        (∀ A : Set (Space d), IsCompact A → A ⊆ D →
                          Tendsto
                            (fun t => eLpNorm (fun x => v (t, x)) 2
                              (volume.restrict A))
                            (nhdsWithin a (Ioi a)) (𝓝 0)) →
                        v =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] w) := by
  obtain ⟨C₀, hC₀, hL2Bound⟩ :=
    uniform_l2_source_weak_solution_energy_bound hd hs hs1 hR hlower
  let Ball : Set (Space d) := Metric.ball (0 : Space d) R
  let B : ℝ := max 1 (volume Ball).toReal
  have hB : 0 < B := by
    dsimp [B]
    positivity
  refine ⟨C₀ * B, mul_pos hC₀ hB, ?_⟩
  intro p hp D hD hDB upper K hupper hK a b hab hba f hf hfin
  let I : Set ℝ := Ioo a b
  have hIvol : (volume : Measure ℝ) I ≤ 1 := by
    dsimp [I]
    rw [Real.volume_Ioo]
    calc
      ENNReal.ofReal (b - a) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal hba
      _ = 1 := ENNReal.ofReal_one
  have hIreal : (volume : Measure ℝ) I < ∞ :=
    lt_of_le_of_lt hIvol ENNReal.one_lt_top
  have hIrealBound : ((volume : Measure ℝ) I).toReal ≤ 1 := by
    dsimp [I]
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
    exact hba
  have hBallBounded : Bornology.IsBounded Ball := by
    dsimp [Ball]
    exact Metric.isBounded_ball
  have hDBounded : Bornology.IsBounded D := hBallBounded.subset hDB
  have hDfinite : volume D < ∞ := hDBounded.measure_lt_top
  have hBallFinite : volume Ball < ∞ := hBallBounded.measure_lt_top
  have hDrealBound : (volume D).toReal ≤ B := by
    dsimp [B]
    exact (ENNReal.toReal_mono (ne_of_lt hBallFinite)
      (measure_mono hDB)).trans (le_max_right 1 _)
  have hInv : invExponent p ≤ 1 / 2 := by
    have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
    have hInvENN : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp
    have hInvReal := ENNReal.toReal_mono
      (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞) hInvENN
    simpa [invExponent, ENNReal.toReal_inv] using hInvReal
  have hExponent : 0 ≤ 1 - 2 * invExponent p := by
    linarith
  have hTimeFactor :
      (volume I).toReal ^ (1 - 2 * invExponent p) ≤ 1 :=
    Real.rpow_le_one ENNReal.toReal_nonneg hIrealBound hExponent
  have hFactor : (volume I).toReal ^ (1 - 2 * invExponent p) *
      (volume D).toReal ≤ B := by
    calc
      _ ≤ 1 * (volume D).toReal :=
        mul_le_mul_of_nonneg_right hTimeFactor ENNReal.toReal_nonneg
      _ ≤ 1 * B := mul_le_mul_of_nonneg_left hDrealBound (by norm_num)
      _ = B := one_mul _
  have hsource :=
    eLpNorm_two_toReal_sq_le_finite_mixedLpNorm_top p hp I hIreal D
      hDfinite f hf hfin
  have hsourceBound :
      (eLpNorm f 2 (volume.restrict (I ×ˢ D))).toReal ^ 2 ≤
        B * (mixedLpNorm p ⊤ I D f).toReal ^ 2 := by
    calc
      _ ≤ (volume I).toReal ^ (1 - 2 * invExponent p) *
          (volume D).toReal * (mixedLpNorm p ⊤ I D f).toReal ^ 2 := hsource.2
      _ ≤ B * (mixedLpNorm p ⊤ I D f).toReal ^ 2 :=
        mul_le_mul_of_nonneg_right hFactor (sq_nonneg _)
  obtain ⟨w, h, hw, hwzero, hcont, hinit, hsections, henergyFinite,
      henergyBound⟩ :=
    hL2Bound (0 : Space d) D hD hDB upper K hupper hK a b hab f hsource.1
  have hzero : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
  have hzeroPath : hzero.toLp (0 : Space d → ℝ) = h a :=
    hzero.toLp_zero.trans hinit.symm
  have htrace : ∀ A : Set (Space d), A ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => w (t, x)) 2
        (volume.restrict A)) (nhdsWithin a (Ioi a)) (𝓝 0) := by
    intro A hAD
    simpa only [Pi.zero_apply, sub_zero] using
      energyRepresentative_shiftedInitialTrace D hab w h hcont hsections
        (0 : Space d → ℝ) hzero hzeroPath A hAD
  refine ⟨w, h, hw, hwzero, hcont, hinit, hsections, htrace,
    henergyFinite, ?_, ?_⟩
  · intro t ht
    calc
      ‖h t‖ ^ 2 +
          (∫⁻ τ in I,
            fractionalEnergy s univ univ (fun x => w (τ, x))).toReal ≤
        C₀ * (eLpNorm f 2 (volume.restrict (I ×ˢ D))).toReal ^ 2 :=
          henergyBound t ht
      _ ≤ C₀ * (B * (mixedLpNorm p ⊤ I D f).toReal ^ 2) :=
        mul_le_mul_of_nonneg_left hsourceBound hC₀.le
      _ = (C₀ * B) * (mixedLpNorm p ⊤ I D f).toReal ^ 2 := by ring
  · intro v hv hvzero hvtrace
    have hwzeroAE : w =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
      exact hwzero z.1 z.2 hz.2
    have hvzeroAE : v =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
      filter_upwards [ae_restrict_mem
        (measurableSet_Ioo.prod hD.measurableSet.compl)] with z hz
      exact hvzero z.1 z.2 hz.2
    apply finiteLpTimeSup_publicSolution_unique hd hs hs1 hab hK hlower hupper
      (fun _ : Space d => (0 : ℝ)) hzero hw hwzeroAE
      (fun A _ hAD => by simpa only [Pi.zero_apply, sub_zero] using htrace A hAD)
      hv hvzeroAE (fun A hA hAD => by simpa only [Pi.zero_apply, sub_zero] using hvtrace A hA hAD)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
