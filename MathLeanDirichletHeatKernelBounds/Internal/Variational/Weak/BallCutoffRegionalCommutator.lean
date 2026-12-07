/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffCommutator
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffFarSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.BallCutoffRegionalEnergy

/-! Regional commutator and separated source for a ball cutoff on a strictly inner domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- The auxiliary domain is separated from the exterior of the cutoff ball. -/
theorem ballCutoff_outerBall_separation (x₀ : Space d) {R : ℝ}
    (_hR : 0 < R) :
    ∀ x ∈ Metric.ball x₀ (7 * R / 8),
      ∀ y ∈ (Metric.ball x₀ R)ᶜ, R / 8 ≤ ‖x - y‖ := by
  intro x hx y hy
  have hx' : dist x x₀ < 7 * R / 8 := hx
  have hy' : R ≤ dist y x₀ := le_of_not_gt hy
  have ht := dist_triangle y x x₀
  rw [dist_comm y x, dist_eq_norm x y] at ht
  linarith only [hx', hy', ht]

/-- The two physical cutoff pairings are integrable from actual regional
energy on the exact outer ball and the original weighted tail. Their
commutator is the regional near difference plus the actual far-source
pairing, with the energy form's one-half normalization. -/
theorem ballCutoff_energy_commutator_exactRadius
    {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (E : Set (Space d)) (hE : MeasurableSet E)
    (hER : E ⊆ Metric.ball x₀ (7 * R / 8))
    (u : Space d → ℝ)
    (hu : MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R) u)
    (hext : AEMeasurable u
      (volume.restrict (Metric.ball x₀ R)ᶜ))
    (htail : weightedTailNorm s u < ∞) (v : HsZero d s E) :
    let η := ballCutoff x₀ R hR
    let N := Metric.ball x₀ R
    let v₀ := energyTestRep v
    Integrable (energyIntegrand K t (fun x => η x * u x) v₀) volume ∧
    Integrable (energyIntegrand K t u (fun x => η x * v₀ x)) volume ∧
    IntegrableOn
      (fun x => η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v₀ x)
      E volume ∧
    energyForm K t (fun x => η x * u x) v₀ -
        energyForm K t u (fun x => η x * v₀ x) =
      localInteractionPair K t N N (fun x => η x * u x) v₀ -
        localInteractionPair K t N N u (fun x => η x * v₀ x) +
          ∫ x in E,
            η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v₀ x := by
  let η := ballCutoff x₀ R hR
  let N := Metric.ball x₀ R
  let v₀ := energyTestRep v
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hEN : E ⊆ N := by
    intro x hx
    change dist x x₀ < R
    have hx' : dist x x₀ < 7 * R / 8 := hER hx
    linarith only [hx', hR]
  have hclosure : closure E ⊆ N := by
    intro x hx
    have hx' : dist x x₀ ≤ 7 * R / 8 :=
      Metric.closure_ball_subset_closedBall ((closure_mono hER) hx)
    change dist x x₀ < R
    linarith only [hx', hR]
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset hER
  have hlocal : MemLocalEnergy s E N u := by
    refine ⟨hu.1, hu.2.1.mono_measure (Measure.restrict_mono hEN le_rfl), ?_⟩
    exact (fractionalEnergy_mono s u hEN (Subset.refl N)).trans_lt hu.2.2
  have hv := energyTestRep_spec hE v
  have hcutHs : MemHs s (fun x => η x * u x) :=
    MemLocalEnergy.mul_cutoff_memHs_exactRadius hd hs0 hs1 x₀ R hR hu
  have htestHs : MemHs s (fun x => η x * v₀ x) :=
    hv.2.1.mul_cutoff hd hs0 hs1 x₀ R hR
  have htestZero : (fun x => η x * v₀ x) =ᵐ[volume.restrict Eᶜ] 0 := by
    apply ae_restrict_of_forall_mem hE.compl
    intro x hx
    exact (congrArg (fun a : ℝ => η x * a) (hv.2.2 x hx)).trans (mul_zero _)
  have hcut := energyIntegrand_integrable hd hK hlambda hLambda
    t (fun x => η x * u x) v₀ hcutHs hv.2.1
  have hraw := localEnergy_testPair_integrable hd hs0 hK hlambda hLambda
    t E N hbE hE hN hclosure (R / 8) (by positivity)
    (fun x hx y hy => ballCutoff_outerBall_separation x₀ hR x
      (hER hx) y hy)
    u (fun x => η x * v₀ x) hlocal hext htail htestHs htestZero
  have hηN : ∀ x ∉ N, η x = 0 := by
    intro x hx
    by_contra hηx
    have hxsmall : x ∈ Metric.ball x₀ (3 * R / 4) := by
      rw [← ballCutoff_support x₀ R hR]
      exact hηx
    have hxR : x ∈ Metric.ball x₀ R := by
      change dist x x₀ < R
      have hxsmall' : dist x x₀ < 3 * R / 4 := hxsmall
      exact hxsmall'.trans (by linarith only [hR])
    exact hx hxR
  have hid := energyForm_cutoff_commutator hK t E N hE hN hEN η u v₀
    hηN hv.2.2 hcut hraw
  exact ⟨hcut, hraw, hid.1, hid.2⟩

/-- Construct the actual far correction on the auxiliary domain
`E ⊆ B(x₀,7R/8)`. Its geometry-only constant is chosen before the interval,
original data, kernel, and upper coefficient; the result is not a final
uniform Caccioppoli tail estimate. -/
theorem ballCutoff_farSource_exactRadius
    {d : ℕ} (hd : 0 < d) (s : ℝ) (hs : 0 < s)
    (E : Set (Space d)) (hE : MeasurableSet E)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (hER : E ⊆ Metric.ball x₀ (7 * R / 8)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (I : Set ℝ) (u : SpaceTime d → ℝ) (K : Kernel d) (Λ : ℝ),
        Measurable (fun z : ℝ × Space d × Space d =>
          K z.1 z.2.1 z.2.2) →
        0 ≤ Λ →
        (∀ t x y, x ≠ y → K t x y ≤
          ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))) →
        AEStronglyMeasurable u
          (volume.restrict (I ×ˢ univ)) →
        (∫⁻ t in I, weightedTailNorm s (fun y => u (t, y))) < ∞ →
        ∃ k : ℝ → Lp ℝ 2 (volume.restrict E),
          Integrable k (volume.restrict I) ∧
          (∀ᵐ t ∂volume.restrict I,
            (k t : Space d → ℝ) =ᵐ[volume.restrict E]
              (fun x => separatedTailSource K (Metric.ball x₀ R)
                (ballCutoff x₀ R hR) u t x)) ∧
          (∀ᵐ t ∂volume.restrict I, ∀ v : HsZero d s E,
            IntegrableOn
                (fun x => separatedTailSource K (Metric.ball x₀ R)
                  (ballCutoff x₀ R hR) u t x * energyTestRep v x)
                E volume ∧
              ⟪k t, HsZero.toL2Domain s E v⟫_ℝ =
                ∫ x in E, separatedTailSource K (Metric.ball x₀ R)
                  (ballCutoff x₀ R hR) u t x * energyTestRep v x) ∧
          (∀ᵐ t ∂volume.restrict I,
            ‖k t‖ ≤ C * Λ * Real.sqrt (volume E).toReal *
              (weightedTailNorm s (fun y => u (t, y))).toReal) ∧
          (∫ t in I, ‖k t‖) ≤ C * Λ * Real.sqrt (volume E).toReal *
            (∫ t in I,
              (weightedTailNorm s (fun y => u (t, y))).toReal) := by
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset hER
  have hsep : ∀ x ∈ E, ∀ y ∈ (Metric.ball x₀ R)ᶜ,
      R / 8 ≤ ‖x - y‖ := by
    intro x hx y hy
    exact ballCutoff_outerBall_separation x₀ hR x (hER hx) y hy
  obtain ⟨C, hC, hsource⟩ := separatedTailSource_bochnerL1 hd s hs
    E (Metric.ball x₀ R) hbE hE Metric.isOpen_ball.measurableSet
    (R / 8) (by positivity) hsep
  refine ⟨C, hC, ?_⟩
  intro I u K Λ hK hΛ hKup hu htail
  have hη : Measurable (ballCutoff x₀ R hR) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
  have hηbound : ∀ x ∈ E, ‖ballCutoff x₀ R hR x‖ ≤ 1 := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (ballCutoff_mem_Icc x₀ R hR x).1]
    exact (ballCutoff_mem_Icc x₀ R hR x).2
  obtain ⟨k, hk, hrep, _, hnorm, hint⟩ :=
    hsource I u (ballCutoff x₀ R hR) K Λ hη hηbound hK hΛ hKup hu htail
  refine ⟨k, hk, hrep, ?_, hnorm, hint⟩
  filter_upwards [hrep] with t ht
  intro v
  exact domainL2_energyTest_pairing hE (k t) _ ht v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
