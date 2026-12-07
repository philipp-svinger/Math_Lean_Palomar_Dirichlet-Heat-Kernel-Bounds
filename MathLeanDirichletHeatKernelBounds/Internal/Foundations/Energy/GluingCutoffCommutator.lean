/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.KernelBasics
public import Mathlib.Topology.Defs.Filter

/-! The local cutoff-commutator energy used in the convex gluing step. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ}

/-- The mean-value cutoff commutator, with the one-half factor appearing in
the convex-gluing identity. -/
def ballCutoffMeanCommutator (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (e : Space d → ℝ) (z : Space d × Space d) : ℝ :=
  ((e z.1 + e z.2) / 2) *
    (ballCutoff x₀ R hR z.1 - ballCutoff x₀ R hR z.2)

/-- Its squared density against the faithful real representative of a kernel.
This is the literal squared commutator integrand, without an energy-form
normalization factor. -/
def ballCutoffMeanCommutatorDensity (K : Kernel d) (t : ℝ)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (e : Space d → ℝ)
    (z : Space d × Space d) : ℝ :=
  (ballCutoffMeanCommutator x₀ R hR e z) ^ 2 * (K t z.1 z.2).toReal

private theorem ballCutoffMeanCommutatorDensity_aemeasurable (x₀ : Space d)
    (R : ℝ) (hR : 0 < R) (B : Set (Space d)) (e : Space d → ℝ)
    (he : AEMeasurable e (volume.restrict B)) {K : Kernel d} {t : ℝ}
    (hK : Measurable (fun z : Space d × Space d => (K t z.1 z.2).toReal)) :
    AEMeasurable (ballCutoffMeanCommutatorDensity K t x₀ R hR e)
      ((volume : Measure (Space d × Space d)).restrict (B ×ˢ B)) := by
  rw [space_pair_restrict_eq_prod]
  have hχ : Measurable (ballCutoff x₀ R hR) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
  have hmean := (he.comp_fst.add he.comp_snd).div
    (measurable_const : Measurable (fun _ : Space d × Space d => (2 : ℝ))).aemeasurable
  have hdiff := (hχ.comp measurable_fst).sub (hχ.comp measurable_snd)
  exact ((hmean.mul hdiff.aemeasurable).pow_const 2).mul hK.aemeasurable

/-- The cutoff commutator is integrable on the local pair ball and its energy
is bounded by the local squared error. The constant is fixed before the kernel,
time, center, radius, and error are supplied. -/
theorem elliptic_ball_cutoff_mean_commutator_integral_bound
    (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
        (e : Space d → ℝ),
        MemLp e 2 (volume.restrict (Metric.ball x₀ (2 * R))) →
        IntegrableOn (ballCutoffMeanCommutatorDensity K t x₀ R hR e)
          (Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R)) volume ∧
        0 ≤ ∫ z : Space d × Space d in
          Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R),
            ballCutoffMeanCommutatorDensity K t x₀ R hR e z ∧
        (∫ z : Space d × Space d in
          Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R),
            ballCutoffMeanCommutatorDensity K t x₀ R hR e z) ≤
          C * R ^ (-2 * s) *
            (∫ x : Space d in Metric.ball x₀ (2 * R), (e x) ^ 2) := by
  obtain ⟨Ccut, hCcut⟩ := ballCutoff_increment_sq_div_le_majorant (d := d)
  let A : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)
  let C : ℝ := upper * ((Ccut : ℝ) ^ 2 + 1) * A
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos
      (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd))
      (add_pos (inv_pos.mpr (by linarith)) (inv_pos.mpr (by linarith)))
  have hupperPos : 0 < upper := lt_of_lt_of_le hlower hupper
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos hupperPos (by positivity)) hA
  refine ⟨C, hCpos, ?_⟩
  intro K hK t x₀ R hR e he
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let P : Set (Space d × Space d) := B ×ˢ B
  let u : Space d → ℝ := B.indicator e
  let errFst : Space d × Space d → ℝ := fun z =>
    (u z.1) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)
  let errSnd : Space d × Space d → ℝ := fun z =>
    (u z.2) ^ 2 * cutoffEnergyRadialMajorant s R (z.1 - z.2)
  let T : Space d × Space d → ℝ := fun z => errFst z + errSnd z
  let q : ℝ := upper / 2 * ((Ccut : ℝ) ^ 2 + 1)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hP : MeasurableSet P := hB.prod hB
  have huLp : MemLp u 2 volume :=
    (memLp_indicator_iff_restrict hB.nullMeasurableSet).2 he
  have hfst : Integrable errFst volume := by
    simpa only [errFst, u, B] using
      integrable_sq_mul_cutoffEnergyRadialMajorant_fst
        hd hs0 hs1 hR huLp
  have hsnd : Integrable errSnd volume := by
    simpa only [errSnd, u, B] using
      integrable_sq_mul_cutoffEnergyRadialMajorant
        hd hs0 hs1 hR huLp
  have hT : Integrable T volume := by
    dsimp [T]
    exact hfst.add hsnd
  have hqpos : 0 < q := by
    dsimp [q]
    exact mul_pos (div_pos hupperPos (by norm_num)) (by positivity)
  have hqTnonneg (z : Space d × Space d) : 0 ≤ q * T z :=
    mul_nonneg hqpos.le (by
      dsimp [T, errFst, errSnd]
      exact add_nonneg
        (mul_nonneg (sq_nonneg _) (cutoffEnergyRadialMajorant_nonneg s R _))
        (mul_nonneg (sq_nonneg _) (cutoffEnergyRadialMajorant_nonneg s R _)))
  have hdensityMeas : AEMeasurable
      (ballCutoffMeanCommutatorDensity K t x₀ R hR e)
      ((volume : Measure (Space d × Space d)).restrict P) :=
    ballCutoffMeanCommutatorDensity_aemeasurable x₀ R hR B e he.aestronglyMeasurable.aemeasurable
      (kernel_toReal_measurable_fixedTime hK t)
  have htargetNonneg (z : Space d × Space d) :
      0 ≤ ballCutoffMeanCommutatorDensity K t x₀ R hR e z :=
    mul_nonneg (sq_nonneg _) (kernel_toReal_nonneg t z.1 z.2)
  have hpoint (z : Space d × Space d) (hz : z ∈ P) :
      ballCutoffMeanCommutatorDensity K t x₀ R hR e z ≤ q * T z := by
    change z.1 ∈ B ∧ z.2 ∈ B at hz
    rcases hz with ⟨hz₁, hz₂⟩
    by_cases hxy : z.1 = z.2
    · simpa [ballCutoffMeanCommutatorDensity, ballCutoffMeanCommutator, hxy] using hqTnonneg z
    · let a : ℝ := e z.1
      let b : ℝ := e z.2
      let δ : ℝ := ballCutoff x₀ R hR z.1 - ballCutoff x₀ R hR z.2
      have hmeanSq : ((a + b) / 2) ^ 2 ≤ (a ^ 2 + b ^ 2) / 2 := by
        nlinarith [sq_nonneg (a - b)]
      have hkernel := (kernel_toReal_bounds hK hlower hupper t hxy).2
      have hcut : δ ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s) ≤
          ((Ccut : ℝ) ^ 2 + 1) *
            cutoffEnergyRadialMajorant s R (z.1 - z.2) := by
        dsimp [δ]
        exact hCcut s x₀ R hR z.1 z.2
      have hweight :
          δ ^ 2 * (K t z.1 z.2).toReal ≤
            upper * ((Ccut : ℝ) ^ 2 + 1) *
              cutoffEnergyRadialMajorant s R (z.1 - z.2) := by
        calc
          _ ≤ δ ^ 2 *
              (upper / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) :=
            mul_le_mul_of_nonneg_left hkernel (sq_nonneg δ)
          _ = upper *
              (δ ^ 2 / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
          _ ≤ upper * (((Ccut : ℝ) ^ 2 + 1) *
              cutoffEnergyRadialMajorant s R (z.1 - z.2)) :=
            mul_le_mul_of_nonneg_left hcut (le_of_lt hupperPos)
          _ = upper * ((Ccut : ℝ) ^ 2 + 1) *
              cutoffEnergyRadialMajorant s R (z.1 - z.2) := by ring
      have hcommBound :
          ballCutoffMeanCommutatorDensity K t x₀ R hR e z ≤ q * T z := by
        calc
          _ = ((a + b) / 2) ^ 2 *
              (δ ^ 2 * (K t z.1 z.2).toReal) := by
            simp only [ballCutoffMeanCommutatorDensity,
              ballCutoffMeanCommutator]
            dsimp [a, b, δ]
            ring
          _ ≤ ((a ^ 2 + b ^ 2) / 2) *
              (δ ^ 2 * (K t z.1 z.2).toReal) :=
            mul_le_mul_of_nonneg_right hmeanSq
              (mul_nonneg (sq_nonneg δ) (kernel_toReal_nonneg t z.1 z.2))
          _ ≤ ((a ^ 2 + b ^ 2) / 2) *
              (upper * ((Ccut : ℝ) ^ 2 + 1) *
                cutoffEnergyRadialMajorant s R (z.1 - z.2)) :=
            mul_le_mul_of_nonneg_left hweight (by positivity)
          _ = q * ((a ^ 2 + b ^ 2) *
              cutoffEnergyRadialMajorant s R (z.1 - z.2)) := by
            dsimp [q]
            ring
          _ = q * T z := by
            dsimp [T, errFst, errSnd, u, a, b]
            rw [Set.indicator_of_mem hz₁, Set.indicator_of_mem hz₂]
            ring
      exact hcommBound
  have hqT : Integrable (fun z : Space d × Space d => q * T z) volume :=
    hT.const_mul q
  have hdensityI : IntegrableOn
      (ballCutoffMeanCommutatorDensity K t x₀ R hR e) P volume := by
    change Integrable (ballCutoffMeanCommutatorDensity K t x₀ R hR e)
      ((volume : Measure (Space d × Space d)).restrict P)
    apply Integrable.mono' hqT.integrableOn hdensityMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hP] with z hz
    calc
      ‖ballCutoffMeanCommutatorDensity K t x₀ R hR e z‖ =
          ballCutoffMeanCommutatorDensity K t x₀ R hR e z := by
        rw [Real.norm_eq_abs, abs_of_nonneg (htargetNonneg z)]
      _ ≤ q * T z := hpoint z hz
  have hlocalIntegralBound :
      (∫ z : Space d × Space d in P,
        ballCutoffMeanCommutatorDensity K t x₀ R hR e z) ≤
      (∫ z : Space d × Space d in P, q * T z) := by
    apply integral_mono_ae hdensityI hqT.integrableOn
    filter_upwards [ae_restrict_mem hP] with z hz
    exact hpoint z hz
  have hlocalNonneg :
      0 ≤ ∫ z : Space d × Space d in P,
        ballCutoffMeanCommutatorDensity K t x₀ R hR e z := by
    exact integral_nonneg htargetNonneg
  have hsetIntegralBound :
      (∫ z : Space d × Space d in P, q * T z) ≤
        ∫ z : Space d × Space d, q * T z := by
    rw [← integral_indicator hP]
    apply integral_mono (hqT.integrableOn.integrable_indicator hP) hqT
    intro z
    by_cases hz : z ∈ P
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      exact hqTnonneg z
  have hTIntegral :
      (∫ z : Space d × Space d, T z) =
        2 * (∫ x : Space d in B, (e x) ^ 2) * (A * R ^ (-2 * s)) := by
    change (∫ z : Space d × Space d, errFst z + errSnd z) = _
    rw [integral_add hfst hsnd]
    dsimp [errFst, errSnd, u, B]
    rw [integral_local_cutoff_error_fst hd hs0 hs1 x₀ R hR he,
      integral_local_cutoff_error hd hs0 hs1 x₀ R hR he]
    dsimp [A]
    ring
  have hqTIntegral :
      (∫ z : Space d × Space d, q * T z) =
        C * R ^ (-2 * s) * (∫ x : Space d in B, (e x) ^ 2) := by
    rw [integral_const_mul, hTIntegral]
    dsimp [q, C, A]
    ring
  refine ⟨hdensityI, hlocalNonneg, ?_⟩
  calc
    _ ≤ ∫ z : Space d × Space d in P, q * T z := hlocalIntegralBound
    _ ≤ ∫ z : Space d × Space d, q * T z := hsetIntegralBound
    _ = C * R ^ (-2 * s) * (∫ x : Space d in B, (e x) ^ 2) := hqTIntegral

/-- Actual local L²-smallness forces these cutoff-commutator energies to tend
to zero, with integrability for each member of the sequence. -/
theorem elliptic_ball_cutoff_mean_commutator_integral_tendsto_zero
    (hd : 0 < d) {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ → Kernel d),
        (∀ n, IsEllipticKernel s lower upper (K n)) →
        ∀ (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
          (e : ℕ → Space d → ℝ),
          (∀ n, MemLp (e n) 2
            (volume.restrict (Metric.ball x₀ (2 * R)))) →
          Tendsto (fun n =>
            ∫ x : Space d in Metric.ball x₀ (2 * R), (e n x) ^ 2)
            atTop (𝓝 0) →
          (∀ n, IntegrableOn
            (ballCutoffMeanCommutatorDensity (K n) t x₀ R hR (e n))
            (Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R)) volume) ∧
          Tendsto (fun n =>
            ∫ z : Space d × Space d in
              Metric.ball x₀ (2 * R) ×ˢ Metric.ball x₀ (2 * R),
                ballCutoffMeanCommutatorDensity (K n) t x₀ R hR (e n) z)
            atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ :=
    elliptic_ball_cutoff_mean_commutator_integral_bound
      hd hs0 hs1 hlower hupper
  refine ⟨C, hC, ?_⟩
  intro K hK t x₀ R hR e he hsmall
  let B : Set (Space d) := Metric.ball x₀ (2 * R)
  let P : Set (Space d × Space d) := B ×ˢ B
  let F : ℕ → ℝ := fun n =>
    ∫ z : Space d × Space d in P,
      ballCutoffMeanCommutatorDensity (K n) t x₀ R hR (e n) z
  have hterm (n : ℕ) := hbound (K n) (hK n) t x₀ R hR (e n) (he n)
  have hEnvelope : Tendsto
      (fun n : ℕ => C * R ^ (-2 * s) *
        (∫ x : Space d in B, (e n x) ^ 2)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => C * R ^ (-2 * s)) atTop
        (𝓝 (C * R ^ (-2 * s))) := tendsto_const_nhds
    simpa only [mul_zero] using hconst.mul hsmall
  have hF : Tendsto F atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hEnvelope
    · intro n
      exact (hterm n).2.1
    · intro n
      exact (hterm n).2.2
  constructor
  · intro n
    exact (hterm n).1
  · exact hF

end MathLeanDirichletHeatKernelBounds.Internal
