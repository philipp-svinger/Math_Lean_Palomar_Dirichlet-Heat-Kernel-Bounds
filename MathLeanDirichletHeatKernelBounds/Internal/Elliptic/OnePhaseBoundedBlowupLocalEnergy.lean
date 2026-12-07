/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedBlowupCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedFreeBoundaryEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.BlowupBallEnergyScaling
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ContinuousLimitRegionalEnergy
import Mathlib.Tactic.NormNum

/-! Regional Sobolev membership for the continuous limit of one actual bounded
finite-interaction one-phase minimum blow-up family. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

/-- A single locally uniform and weighted-tail blow-up subsequence of actual
bounded finite-interaction minima has regional energy on every ball. -/
theorem onePhase_bounded_minimizer_blowup_localEnergy_subsequence_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
        ∀ (D : ℕ → Set (Space d)),
          (∀ n, IsOpen (D n)) →
          (∀ n, Bornology.IsBounded (D n)) →
          (∀ n, closedBall (0 : Space d) 1 ⊆ D n) →
          ∀ (u : ∀ n, InteractionLift d s (D n)),
            (∀ n, ∀ z : InteractionLift d s (D n),
              (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict (D n)ᶜ]
                (u n : Space d → ℝ) →
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 (u n) (u n) q) +
                  M * (volume (D n ∩ {x | 0 < u n x})).toReal ≤
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 z z q) +
                  M * (volume (D n ∩ {x | 0 < z x})).toReal) →
            (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
            (∀ n, ContinuousOn (u n : Space d → ℝ) (D n)) →
            (∀ n, u n 0 = 0) →
            ∀ (R : ℕ → ℝ), (∀ n, 0 < R n) →
              Tendsto R atTop (𝓝 0) →
              ∃ v : Space d → ℝ, Continuous v ∧
                weightedTailNorm s v < ⊤ ∧
                v 0 = 0 ∧
                (∀ x, 0 ≤ v x) ∧
                (∀ x, |v x| ≤ A * ‖x‖ ^ s) ∧
                ∃ σ : ℕ → ℕ, StrictMono σ ∧
                  TendstoLocallyUniformly
                    (fun n x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x)) v atTop ∧
                  (∀ Q : Set (Space d), IsCompact Q →
                    TendstoUniformlyOn
                      (fun n x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x))
                      v atTop Q) ∧
                  Tendsto (fun n => weightedTailNorm s
                    (fun x => (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x) - v x))
                    atTop (𝓝 0) ∧
                  (∀ L : ℝ, 0 < L →
                    ∀ᶠ n : ℕ in atTop,
                      fractionalEnergy s (ball (0 : Space d) L)
                          (ball (0 : Space d) L)
                          (fun x => (R (σ n)^s)⁻¹ *
                            u (σ n) (R (σ n) • x)) < ⊤ ∧
                        (fractionalEnergy s (ball (0 : Space d) L)
                          (ball (0 : Space d) L)
                          (fun x => (R (σ n)^s)⁻¹ *
                            u (σ n) (R (σ n) • x))).toReal ≤ A * L ^ d) ∧
                  (∀ L : ℝ, 0 < L →
                    MemLocalEnergy s (ball (0 : Space d) L)
                      (ball (0 : Space d) L) v ∧
                    (fractionalEnergy s (ball (0 : Space d) L)
                      (ball (0 : Space d) L) v).toReal ≤ A * L ^ d) := by
  classical
  obtain ⟨Ag, hAg, hcompactFactory⟩ :=
    onePhase_bounded_minimizer_blowup_subsequence_exists
      hd hs hs1 hlower hupper M hM
  obtain ⟨Ae, hAe, henergyFactory⟩ :=
    onePhase_bounded_minimizer_freeBoundary_energy_exists
      hd hs hs1 hlower hupper M hM
  let A : ℝ := Ag + Ae
  have hA : 0 < A := by
    dsimp [A]
    exact add_pos hAg hAe
  have hAgA : Ag ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_right hAe.le
  have hAeA : Ae ≤ A := by
    dsimp [A]
    exact le_add_of_nonneg_left hAg.le
  refine ⟨A, hA, ?_⟩
  intro K hK htranslation D hDOpen hDBounded hDunit u hminimum hrange hcontinuous hzero
    R hR hRzero
  obtain ⟨v, hvcontinuous, hvtail, hvzero, hvnonneg, hvgrowth,
      σ, hσ, hlocal, hcompact, hweighted⟩ :=
    hcompactFactory K hK htranslation D hDOpen hDBounded hDunit u hminimum
      hrange hcontinuous hzero R hR hRzero
  have hvgrowthA : ∀ x, |v x| ≤ A * ‖x‖ ^ s := by
    intro x
    calc
      |v x| ≤ Ag * ‖x‖ ^ s := hvgrowth x
      _ ≤ A * ‖x‖ ^ s :=
        mul_le_mul_of_nonneg_right hAgA (Real.rpow_nonneg (norm_nonneg x) s)
  let f : ℕ → Space d → ℝ := fun n x =>
    (R (σ n)^s)⁻¹ * u (σ n) (R (σ n) • x)
  have hglobalMeas (n : ℕ) :
      AEMeasurable (u n : Space d → ℝ) (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using (u n).localEnergy.1
  have hmeas (n : ℕ) : AEMeasurable (f n) (volume : Measure (Space d)) := by
    let S := spatialAffine (0 : Space d) (R (σ n)) (hR (σ n))
      (LinearIsometryEquiv.refl ℝ (Space d))
    have hq : QuasiMeasurePreserving S
        (volume : Measure (Space d)) volume := by
      refine ⟨S.continuous.measurable.aemeasurable, ?_⟩
      change Measure.map (spatialAffine (0 : Space d) (R (σ n)) (hR (σ n))
        (LinearIsometryEquiv.refl ℝ (Space d))) volume ≪ volume
      rw [spatialAffine_map_volume]
      exact Measure.smul_absolutelyContinuous
    simpa only [f, S, Function.comp_def, spatialAffine_apply, zero_add,
      LinearIsometryEquiv.coe_refl, id_eq, Pi.mul_def] using
      (aemeasurable_const.mul
        ((hglobalMeas (σ n)).comp_quasiMeasurePreserving hq))
  have hpoint (x : Space d) :
      Tendsto (fun n : ℕ => f n x) atTop (𝓝 (v x)) := by
    exact (hlocal.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n : ℕ => f n x) atTop (𝓝 (v x)) :=
    Filter.Eventually.of_forall hpoint
  have hbudgetAe (L : ℝ) (hL : 0 < L) :
      ∀ᶠ n : ℕ in atTop,
        fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
            (f n) < ⊤ ∧
          (fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
            (f n)).toReal ≤ Ae * L ^ d := by
    have hRσzero : Tendsto (fun n : ℕ => R (σ n)) atTop (𝓝 0) :=
      hRzero.comp hσ.tendsto_atTop
    have hscale : Tendsto (fun n : ℕ => R (σ n) * L) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRσzero.mul_const L
    have hsmall : ∀ᶠ n : ℕ in atTop, R (σ n) * L < 1 / 4 :=
      hscale.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    filter_upwards [hsmall] with n hn
    have hpos : 0 < R (σ n) * L := mul_pos (hR (σ n)) hL
    have hphysical :=
      henergyFactory (K (σ n)) (hK (σ n)) (htranslation (σ n))
        (D (σ n)) (hDOpen (σ n)) (hDBounded (σ n)) (hDunit (σ n))
        (u (σ n)) (hminimum (σ n)) (hrange (σ n)) (hcontinuous (σ n))
        (hzero (σ n)) (R (σ n) * L) hpos hn.le
    have hscaled :=
      fractionalEnergy_blowup_ball_le s (u (σ n)) (0 : Space d)
        (R (σ n)) L Ae (hR (σ n)) (hglobalMeas (σ n)).restrict
        hphysical.1 hphysical.2
    simpa only [f, zero_add] using hscaled
  have hbudgetA (L : ℝ) (hL : 0 < L) :
      ∀ᶠ n : ℕ in atTop,
        fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
            (f n) < ⊤ ∧
          (fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
            (f n)).toReal ≤ A * L ^ d := by
    filter_upwards [hbudgetAe L hL] with n hn
    refine ⟨hn.1, ?_⟩
    calc
      (fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
        (f n)).toReal ≤ Ae * L ^ d := hn.2
      _ ≤ A * L ^ d :=
        mul_le_mul_of_nonneg_right hAeA (pow_nonneg hL.le d)
  have hlimitEnergy (L : ℝ) (hL : 0 < L) :
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) v ∧
        (fractionalEnergy s (ball (0 : Space d) L)
          (ball (0 : Space d) L) v).toReal ≤ A * L ^ d := by
    have hBnonneg : 0 ≤ A * L ^ d :=
      mul_nonneg hA.le (pow_nonneg hL.le d)
    have hB : ENNReal.ofReal (A * L ^ d) < ⊤ :=
      ENNReal.ofReal_lt_top
    have henergyENN :
        ∀ᶠ n : ℕ in atTop,
          fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
              (f n) ≤ ENNReal.ofReal (A * L ^ d) := by
      filter_upwards [hbudgetA L hL] with n hn
      calc
        fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
            (f n) =
          ENNReal.ofReal
            ((fractionalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L)
              (f n)).toReal) :=
          (ENNReal.ofReal_toReal (ne_of_lt hn.1)).symm
        _ ≤ ENNReal.ofReal (A * L ^ d) :=
          ENNReal.ofReal_le_ofReal hn.2
    obtain ⟨hmem, hlimitENN⟩ :=
      memLocalEnergy_ball_of_continuous_limit_of_eventual_energy_bound
        s (0 : Space d) L f v hmeas hvcontinuous hconv
        (ENNReal.ofReal (A * L ^ d)) hB henergyENN
    have hlimitReal :
        (fractionalEnergy s (ball (0 : Space d) L)
          (ball (0 : Space d) L) v).toReal ≤ A * L ^ d := by
      calc
        (fractionalEnergy s (ball (0 : Space d) L)
          (ball (0 : Space d) L) v).toReal ≤
            (ENNReal.ofReal (A * L ^ d)).toReal :=
          ENNReal.toReal_mono hB.ne hlimitENN
        _ = A * L ^ d := ENNReal.toReal_ofReal hBnonneg
    exact ⟨hmem, hlimitReal⟩
  refine ⟨v, hvcontinuous, hvtail, hvzero, hvnonneg, hvgrowthA, σ, hσ,
    hlocal, hcompact, hweighted, ?_, hlimitEnergy⟩
  intro L hL
  simpa only [f] using hbudgetA L hL

end MathLeanDirichletHeatKernelBounds.Internal
