/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.CutoffCommutatorIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SpatialCutoffMultiplier

/-! The spatial commutator from actual regional energy and weighted tail data. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The inner ball is separated from the exterior of the double ball. -/
theorem ball_doubleBall_separation (x₀ : Space d) {R : ℝ} (_hR : 0 < R) :
    ∀ x ∈ Metric.ball x₀ R, ∀ y ∈ (Metric.ball x₀ (2 * R))ᶜ,
      R ≤ ‖x - y‖ := by
  intro x hx y hy
  have hx' : dist x x₀ < R := hx
  have hy' : 2 * R ≤ dist y x₀ := le_of_not_gt hy
  have ht := dist_triangle y x x₀
  rw [dist_comm y x, dist_eq_norm x y] at ht
  linarith only [hx', hy', ht]

/-- Both physical test pairings are absolutely integrable from regional
energy and the actual tail. This also supplies the exact near/far identity
and integrability of its signed far-source pairing. -/
theorem ballCutoff_energy_commutator {s lambda Lambda : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (t : ℝ) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (D : Set (Space d)) (hD : MeasurableSet D) (hDB : D ⊆ Metric.ball x₀ R)
    (u : Space d → ℝ)
    (hu : MemLocalEnergy s (Metric.ball x₀ (2 * R)) (Metric.ball x₀ (2 * R)) u)
    (hext : AEMeasurable u (volume.restrict (Metric.ball x₀ (2 * R))ᶜ))
    (htail : weightedTailNorm s u < ∞) (v : HsZero d s D) :
    let η := ballCutoff x₀ R hR
    let N := Metric.ball x₀ (2 * R)
    let v₀ := energyTestRep v
    Integrable (energyIntegrand K t (fun x => η x * u x) v₀) volume ∧
    Integrable (energyIntegrand K t u (fun x => η x * v₀ x)) volume ∧
    IntegrableOn (fun x => η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v₀ x) D volume ∧
    energyForm K t (fun x => η x * u x) v₀ -
        energyForm K t u (fun x => η x * v₀ x) =
      localInteractionPair K t N N (fun x => η x * u x) v₀ -
        localInteractionPair K t N N u (fun x => η x * v₀ x) +
          ∫ x in D, η x * (∫ y in Nᶜ, u y * (K t x y).toReal) * v₀ x := by
  let η := ballCutoff x₀ R hR
  let N := Metric.ball x₀ (2 * R)
  let v₀ := energyTestRep v
  have hN : MeasurableSet N := Metric.isOpen_ball.measurableSet
  have hBN : Metric.ball x₀ R ⊆ N := by
    intro x hx
    change dist x x₀ < 2 * R
    exact lt_trans hx (by linarith only [hR])
  have hDN : D ⊆ N := hDB.trans hBN
  have hclosure : closure D ⊆ N := by
    intro x hx
    have hx' : dist x x₀ ≤ R :=
      Metric.closure_ball_subset_closedBall ((closure_mono hDB) hx)
    change dist x x₀ < 2 * R
    exact hx'.trans_lt (by linarith only [hR])
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball.subset hDB
  have hlocal : MemLocalEnergy s D N u := by
    refine ⟨hu.1, hu.2.1.mono_measure (Measure.restrict_mono hDN le_rfl), ?_⟩
    exact (fractionalEnergy_mono s u hDN (Subset.refl N)).trans_lt hu.2.2
  have hv := energyTestRep_spec hD v
  have hcutHs : MemHs s (fun x => η x * u x) :=
    hu.mul_cutoff_memHs hd hs0 hs1 x₀ R hR
  have htestHs : MemHs s (fun x => η x * v₀ x) :=
    hv.2.1.mul_cutoff hd hs0 hs1 x₀ R hR
  have htestZero : (fun x => η x * v₀ x) =ᵐ[volume.restrict Dᶜ] 0 := by
    apply ae_restrict_of_forall_mem hD.compl
    intro x hx
    exact (congrArg (fun a : ℝ => η x * a) (hv.2.2 x hx)).trans (mul_zero _)
  have hcut := energyIntegrand_integrable hd hK hlambda hLambda
    t (fun x => η x * u x) v₀ hcutHs hv.2.1
  have hraw := localEnergy_testPair_integrable hd hs0 hK hlambda hLambda
    t D N hbD hD hN hclosure R hR
    (fun x hx y hy => ball_doubleBall_separation x₀ hR x (hDB hx) y hy)
    u (fun x => η x * v₀ x) hlocal hext htail htestHs htestZero
  have hηN : ∀ x ∉ N, η x = 0 := by
    intro x hx
    by_contra hηx
    have hxsmall : x ∈ Metric.ball x₀ (3 * R / 4) := by
      rw [← ballCutoff_support x₀ R hR]
      exact hηx
    have hxR : x ∈ Metric.ball x₀ R := by
      change dist x x₀ < R
      exact lt_trans hxsmall (by linarith only [hR])
    exact hx (hBN hxR)
  have hid := energyForm_cutoff_commutator hK t D N hD hN hDN η u v₀
    hηN hv.2.2 hcut hraw
  exact ⟨hcut, hraw, hid.1, hid.2⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
