/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseFreeBoundaryLocalBound
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The physical-radius form of the finite-interaction free-boundary bound,
obtained by transporting the actual minimum under the spatial affine map. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Metric
open scoped ENNReal

/-- A continuous nonnegative finite-interaction minimum vanishing at an
arbitrary center has the scale-invariant free-boundary bound on the
eighth-radius ball. The constant is fixed before the domain, kernel, minimum,
center, radius, and evaluation point are supplied. -/
theorem onePhase_freeBoundary_physical_bound_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (D : Set (Space d)) (_hDopen : IsOpen D)
        (_hDbounded : Bornology.IsBounded D)
        (K0 : Space d → Space d → ℝ≥0∞)
        (_hK : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K0))
        (_htrans : ∀ x y a : Space d, K0 (x+a) (y+a) = K0 x y)
        (u : Variational.InteractionLift d s D)
        (_hminimum : ∀ w : Variational.InteractionLift d s D,
          (w : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
          (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => K0) 0
              (u : Space d → ℝ) (u : Space d → ℝ) q) +
              M * (volume (D ∩
                {x | 0 < (u : Space d → ℝ) x})).toReal ≤
            (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K0) 0
                (w : Space d → ℝ) (w : Space d → ℝ) q) +
              M * (volume (D ∩
                {x | 0 < (w : Space d → ℝ) x})).toReal)
        (y : Space d) (R : ℝ) (_hR : 0 < R)
        (_hball : Metric.closedBall y R ⊆ D)
        (_hu_cont : ContinuousOn (u : Space d → ℝ)
          (Metric.closedBall y R))
        (_hu_nonneg : ∀ q : Space d, 0 ≤ (u : Space d → ℝ) q)
        (_hu_zero : (u : Space d → ℝ) y = 0)
        (p : Space d) (_hp : p ∈ Metric.ball y (R / 8 : ℝ)),
        (u : Space d → ℝ) p ≤ C * R ^ s := by
  classical
  obtain ⟨C, hC, hlocal⟩ :=
    onePhase_freeBoundary_local_bound_exists hd hs hs1 hlambda hLambda M hM
  refine ⟨C, hC, ?_⟩
  intro D hDopen hDbounded K0 hK htrans u hminimum y R hR hball
    hu_cont hu_nonneg hu_zero p hp
  let O : Space d ≃ₗᵢ[ℝ] Space d :=
    LinearIsometryEquiv.refl ℝ (Space d)
  let S : Space d ≃ₜ Space d := spatialAffine y R hR O
  let D' : Set (Space d) := S ⁻¹' D
  let a : ℝ := (R ^ s)⁻¹
  have hRpow : 0 < R ^ s := Real.rpow_pos_of_pos hR s
  have ha : 0 < a := by
    dsimp [a]
    exact inv_pos.mpr hRpow
  have hcancel : R ^ s * a = 1 := by
    dsimp [a]
    exact mul_inv_cancel₀ hRpow.ne'
  have hpow : R ^ (2 * s) = (R ^ s) ^ 2 := by
    calc
      R ^ (2 * s) = R ^ (s + s) := by congr 1; ring
      _ = R ^ s * R ^ s := Real.rpow_add hR s s
      _ = (R ^ s) ^ 2 := by rw [pow_two]
  have hcoef : M * a ^ 2 * R ^ (2 * s) = M := by
    rw [hpow]
    dsimp [a]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hRpow.ne', one_pow, mul_one]
  have hD'open : IsOpen D' := hDopen.preimage S.continuous
  have hSanti : AntilipschitzWith ⟨R⁻¹, inv_nonneg.mpr hR.le⟩ S :=
    AntilipschitzWith.of_le_mul_dist fun x z => by
      change dist x z ≤ R⁻¹ * dist (S x) (S z)
      rw [show dist (S x) (S z) = R * dist x z from spatialAffine_dist y R hR O x z,
        ← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul]
  have hD'bounded : Bornology.IsBounded D' := hSanti.isBounded_preimage hDbounded
  have hS0 : S 0 = y := by simp [S, O]
  have hSclosed : ∀ q ∈ Metric.closedBall (0 : Space d) 1,
      S q ∈ Metric.closedBall y R := by
    intro q hq
    have hqdist : dist q 0 ≤ 1 := Metric.mem_closedBall.mp hq
    have hdist : dist (S q) y = R * dist q 0 := by
      calc
        dist (S q) y = dist (S q) (S 0) := by rw [hS0]
        _ = R * dist q 0 := spatialAffine_dist y R hR O q 0
    apply Metric.mem_closedBall.mpr
    rw [hdist]
    calc
      R * dist q 0 ≤ R * 1 := mul_le_mul_of_nonneg_left hqdist hR.le
      _ = R := by ring
  have hunit : Metric.closedBall (0 : Space d) 1 ⊆ D' := by
    intro q hq
    change S q ∈ D
    exact hball (hSclosed q hq)
  have hminimumAtZero :
      ∀ w : Variational.InteractionLift d s D,
        (w : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
          (u : Space d → ℝ) →
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 R s hR 0)
            (u : Space d → ℝ) (u : Space d → ℝ) q) +
            M * (volume (D ∩
              {x | 0 < (u : Space d → ℝ) x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K0)
            (timeAffine 0 R s hR 0)
            (w : Space d → ℝ) (w : Space d → ℝ) q) +
            M * (volume (D ∩
              {x | 0 < (w : Space d → ℝ) x})).toReal := by
    intro w hext
    exact hminimum w hext
  have htransport :=
    exists_interactionLift_minimum_spatialAffine_on_subset
      hd hs (fun _ : ℝ => K0) hK hlambda hLambda
      D D hDopen hDbounded hDopen.measurableSet (Subset.rfl)
      M u 0 y R hR O 0 hminimumAtZero a ha
  obtain ⟨v, hvraw, hvminimum⟩ := htransport
  let K1 : Space d → Space d → ℝ≥0∞ := fun x z =>
    rescaleKernel (fun _ : ℝ => K0) s 0 y R hR O 0 x z
  have hK1eq :
      (fun _ : ℝ => K1) =
        rescaleKernel (fun _ : ℝ => K0) s 0 y R hR O := by
    funext t x z
    rfl
  have hK1 : IsEllipticKernel s lambda Lambda (fun _ : ℝ => K1) := by
    rw [hK1eq]
    exact MathLeanDirichletHeatKernelBounds.Internal.IsEllipticKernel.rescale
      hK 0 y R hR O
  have htrans1 : ∀ x z b : Space d, K1 (x + b) (z + b) = K1 x z := by
    intro x z b
    simp only [K1, rescaleKernel, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq]
    have hx : y + R • (x + b) = (y + R • x) + R • b := by
      simp only [smul_add, add_assoc]
    have hz : y + R • (z + b) = (y + R • z) + R • b := by
      simp only [smul_add, add_assoc]
    rw [hx, hz, htrans (y + R • x) (y + R • z) (R • b)]
  have hvformula : ∀ q : Space d,
      (v : Space d → ℝ) q = a * (u : Space d → ℝ) (S q) := by
    intro q
    simpa only [S] using hvraw q
  have hminimum' :
      ∀ w : Variational.InteractionLift d s D',
        (w : Space d → ℝ) =ᵐ[volume.restrict D'ᶜ]
          (v : Space d → ℝ) →
        (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K1) 0
            (v : Space d → ℝ) (v : Space d → ℝ) q) +
            M * (volume (D' ∩
              {x | 0 < (v : Space d → ℝ) x})).toReal ≤
        (∫ q in (D'ᶜ ×ˢ D'ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => K1) 0
            (w : Space d → ℝ) (w : Space d → ℝ) q) +
            M * (volume (D' ∩
              {x | 0 < (w : Space d → ℝ) x})).toReal := by
    intro w hext
    have hh := hvminimum w hext
    rw [← hK1eq, hcoef] at hh
    exact hh
  have hmaps : MapsTo S (Metric.closedBall (0 : Space d) 1)
      (Metric.closedBall y R) := by
    intro q hq
    exact hSclosed q hq
  let raw : Space d → ℝ := fun q =>
    a * (u : Space d → ℝ) (S q)
  have hrawcont : ContinuousOn raw (Metric.closedBall (0 : Space d) 1) := by
    dsimp only [raw]
    exact continuousOn_const.mul
      (hu_cont.comp S.continuous.continuousOn hmaps)
  have hvfun : (v : Space d → ℝ) = raw := funext hvformula
  have hvcont : ContinuousOn (v : Space d → ℝ)
      (Metric.closedBall (0 : Space d) 1) := by
    rw [hvfun]
    exact hrawcont
  have hvnonneg : ∀ q : Space d, 0 ≤ (v : Space d → ℝ) q := by
    intro q
    rw [hvformula q]
    exact mul_nonneg ha.le (hu_nonneg (S q))
  have hvzero : (v : Space d → ℝ) 0 = 0 := by
    rw [hvformula 0, hS0, hu_zero, mul_zero]
  let q : Space d := S.symm p
  have hSq : S q = p := by simp [q]
  have hdist : dist p y = R * dist q 0 := by
    calc
      dist p y = dist (S q) (S 0) := by rw [hSq, hS0]
      _ = R * dist q 0 := spatialAffine_dist y R hR O q 0
  have hqball : q ∈ Metric.ball (0 : Space d) (1 / 8 : ℝ) := by
    apply Metric.mem_ball.mpr
    have hpdist : dist p y < R / 8 := Metric.mem_ball.mp hp
    rw [dist_zero_right]
    have hmul : R * dist q 0 < R * (1 / 8 : ℝ) := by
      nlinarith only [hpdist, hdist]
    simpa only [dist_zero_right] using lt_of_mul_lt_mul_left hmul hR.le
  have hunitvalue :=
    hlocal D' hD'open hD'bounded hunit K1 hK1 htrans1
      v hminimum' hvcont hvnonneg hvzero q hqball
  have hvalue : a * (u : Space d → ℝ) p ≤ C := by
    calc
      a * (u : Space d → ℝ) p = (v : Space d → ℝ) q := by
        rw [hvformula q, hSq]
      _ ≤ C := hunitvalue
  calc
    (u : Space d → ℝ) p = 1 * (u : Space d → ℝ) p := by rw [one_mul]
    _ = (R ^ s * a) * (u : Space d → ℝ) p := by rw [← hcancel]
    _ = R ^ s * (a * (u : Space d → ℝ) p) := by rw [mul_assoc]
    _ ≤ R ^ s * C := mul_le_mul_of_nonneg_left hvalue hRpow.le
    _ = C * R ^ s := by ring

end MathLeanDirichletHeatKernelBounds.Internal
