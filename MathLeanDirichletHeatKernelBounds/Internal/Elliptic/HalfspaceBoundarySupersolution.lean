/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceBoundaryCutoffs
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NormalizedUniqueNaturalNormalBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothBumpNegativeForcing
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SmoothCompactWeakForcing
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.NaturalLocalEnergyLinearity
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.WholeSpaceWeightedTail

/-! A strict weak supersolution that covers the artificial boundary of
the flat half-ball and keeps the same-kernel power profile near the origin. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Metric Set MeasureTheory Variational
open scoped ContDiff ENNReal

/-- A global energy profile has both the local interaction energy and the
weighted tail needed in the natural weak class. -/
theorem natural_carrier_of_memHs {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    (u : Space d → ℝ) (hu : MemHs s u) :
    (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u) ∧
      weightedTailNorm s u < ⊤ := by
  refine ⟨?_, ?_⟩
  · intro R _
    exact ⟨hu.1.aemeasurable.restrict, hu.1.mono_measure Measure.restrict_le_self,
      (fractionalEnergy_mono s u (subset_univ _) (subset_univ _)).trans_lt hu.2⟩
  · obtain ⟨_, _, hTail⟩ := weightedTailNorm_le_of_memLp_two hd hs
    exact (hTail u hu.1).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.1.eLpNorm_lt_top)

private theorem source_pairing_le_of_le {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D) (hb : Bornology.IsBounded D) (p : HsZero d s D)
    (hp : 0 ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ))
    (f : Space d → ℝ) (a : ℝ)
    (hf : Integrable (fun x => f x * (Hs.toL2 s (p : Hs d s)) x) volume)
    (hbound : ∀ x ∈ D, f x ≤ a) :
    (∫ x, f x * (Hs.toL2 s (p : Hs d s)) x) ≤ a * ∫ x in D, (Hs.toL2 s (p : Hs d s)) x := by
  let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  have hv0 := (ae_restrict_iff' hD.compl).mp (HsZero.exterior_ae_zero s D p)
  have hzero : ∀ᵐ x ∂volume, x ∉ D → f x * v x = 0 := by
    filter_upwards [hv0] with x hx hxD
    have hvx : v x = 0 := hx hxD
    rw [hvx, mul_zero]
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero, ← integral_const_mul]
  let _ : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hv : IntegrableOn v D volume := ((Hs.memHs_rep s (p : Hs d s)).1.mono_measure
    Measure.restrict_le_self).integrable (by norm_num)
  exact integral_mono_ae hf.integrableOn (hv.const_mul a) (by
    filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae hp] with x hx hpx
    exact mul_le_mul_of_nonneg_right (hbound x hx) hpx)

private theorem smooth_bump_correction_pairing_lower {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) {D : Set (Space d)}
    (hDm : MeasurableSet D) (hDb : Bornology.IsBounded D)
    (ζ η Fζ Fη : Space d → ℝ) (hζ : MemHs s ζ) (hη : MemHs s η)
    (A δ ce Cζ : ℝ) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hZPoint : ∀ x ∈ D, -Fζ x ≤ Cζ) (hEtaPoint : ∀ x ∈ D, Fη x ≤ -ce)
    (p : HsZero d s D) (hp : 0 ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ))
    (hZInt : Integrable (fun x => Fζ x * (Hs.toL2 s (p : Hs d s)) x) volume)
    (hEtaInt : Integrable (fun x => Fη x * (Hs.toL2 s (p : Hs d s)) x) volume)
    (hZEq : energyForm K 0 ζ (Hs.toL2 s (p : Hs d s)) =
      ∫ x, Fζ x * (Hs.toL2 s (p : Hs d s)) x)
    (hEtaEq : energyForm K 0 η (Hs.toL2 s (p : Hs d s)) =
      ∫ x, Fη x * (Hs.toL2 s (p : Hs d s)) x) :
    (δ * ce - A * Cζ) * (∫ x in D, (Hs.toL2 s (p : Hs d s)) x) ≤
      energyForm K 0 (fun x => A * ζ x + (-δ) * η x) (Hs.toL2 s (p : Hs d s)) := by
  let v : Space d → ℝ := Hs.toL2 s (p : Hs d s)
  let P := ∫ x in D, v x
  let E := fun f : Space d → ℝ => energyForm K 0 f v
  have hZLower : (-Cζ) * P ≤ E ζ := by
    have hNegInt : Integrable (fun x => (-Fζ x) * v x) volume := by
      apply (hZInt.const_mul (-1)).congr
      filter_upwards [] with x
      simp only [neg_mul, one_mul, v]
    have h := source_pairing_le_of_le hDm hDb p hp (fun x => -Fζ x) Cζ hNegInt hZPoint
    simp only [neg_mul, integral_neg] at h
    change E ζ = ∫ x, Fζ x * v x at hZEq
    rw [hZEq, neg_mul]
    exact neg_le.mp h
  have hEtaUpper : E η ≤ (-ce) * P := by
    change E η = ∫ x, Fη x * v x at hEtaEq
    rw [hEtaEq]
    exact source_pairing_le_of_le hDm hDb p hp Fη (-ce) hEtaInt hEtaPoint
  have hv : MemHs s v := Hs.memHs_rep s (p : Hs d s)
  have hscaled : (fun x => A * ζ x + (-δ) * η x) = A • ζ + (-δ) • η := rfl
  change (δ * ce - A * Cζ) * P ≤ E (fun x => A * ζ x + (-δ) * η x)
  rw [hscaled]
  dsimp only [E]
  rw [energyForm_add_left hd hK hlower hupper 0 _ _ v (hζ.smul s A) (hη.smul s (-δ)) hv,
    energyForm_smul_left hd hK hlower hupper 0 A ζ v hζ hv,
    energyForm_smul_left hd hK hlower hupper 0 (-δ) η v hη hv]
  calc
    (δ * ce - A * Cζ) * P = A * ((-Cζ) * P) + (-δ) * ((-ce) * P) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hZLower hA)
      (mul_le_mul_of_nonpos_left hEtaUpper (neg_nonpos.mpr hδ))

private theorem halfspace_smooth_correction_exists {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let D := ball (0 : Space d) (1 / 4) ∩ {x | 0 < inner ℝ x ν}
      let e : Space d → ℝ := fun x => if (1 / 4 : ℝ) ≤ inner ℝ x ν then δ else 0
      ∃ q : Space d → ℝ, Continuous q ∧ MemHs s q ∧
        (∀ x, -e x ≤ q x) ∧
        (∀ x ∈ ball (0 : Space d) (3 / 4), x ∉ ball (0 : Space d) (1 / 4) → A - e x ≤ q x) ∧
        (∀ x ∈ ball (0 : Space d) (1 / 8), q x = 0) ∧
        ∀ p : HsZero d s D,
          (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
          B * (∫ x in D, (Hs.toL2 s (p : Hs d s)) x) ≤
            energyForm (fun _ : ℝ => K₀) 0 q (Hs.toL2 s (p : Hs d s)) := by
  refine Exists.elim (exists_smooth_halfspace_lateral_cutoff d) ?_
  intro ζ hζData
  rcases hζData with ⟨hζ, hζC, hζRange, hζZero, hζOne⟩
  refine Exists.elim (smooth_compact_weak_forcing_exists
    hd hs hs₁ (hlower.trans_le hupper) ζ hζ hζC) ?_
  intro Cζ hForce
  have hCζ := hForce.1
  have hZForce := hForce.2
  refine Exists.elim (smooth_nonnegative_bump_forcing_negative_exists
    hd hs hs₁ hlower hupper (1 / 16) (by norm_num) (by norm_num)) ?_
  intro ce hNegData
  have hce := hNegData.1
  have hNegative := hNegData.2
  let A := δ * ce / (2 * (1 + Cζ))
  let B := δ * ce / 2
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBudget : A * Cζ ≤ δ * ce / 2 := by
    dsimp only [A]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 2 * (1 + Cζ))).mpr
    nlinarith only [mul_nonneg hδ.le hce.le]
  refine ⟨A, B, hA, hB, ?_⟩
  intro K₀ hK htrans ν hν D e
  refine Exists.elim (exists_smooth_halfspace_positive_bump ν hν) ?_
  intro η hηData
  rcases hηData with ⟨hη, hηC, hηRange, hηPlateau, hηZero, hηSide⟩
  refine Exists.elim (smooth_compact_weak_forcing_exists
    hd hs hs₁ (hlower.trans_le hupper) η hη hηC) ?_
  intro _ hEtaData
  have hEtaForce := hEtaData.2
  let q : Space d → ℝ := fun x => A * ζ x + (-δ) * η x
  have hζHs := memHs_of_contDiff_compact hd hs hs₁ ζ hζ hζC
  have hηHs := memHs_of_contDiff_compact hd hs hs₁ η hη hηC
  have hq : ContDiff ℝ ∞ q := (contDiff_const.mul hζ).add (contDiff_const.mul hη)
  have hqH : MemHs s q := (hζHs.smul s A).add s (hηHs.smul s (-δ))
  have hNeg (x : Space d) : -e x ≤ (-δ) * η x := by
    by_cases hx : (1 / 4 : ℝ) ≤ inner ℝ x ν
    · simp only [e, ite_eq_left hx]
      simpa only [mul_one] using
        mul_le_mul_of_nonpos_left (hηRange x).2 (neg_nonpos.mpr hδ.le)
    · have hηx : η x = 0 := by by_contra h; exact hx (hηSide x h)
      simp only [e, ite_eq_right hx, neg_zero, hηx, mul_zero, le_refl]
  refine ⟨q, hq.continuous, hqH, ?_, ?_, ?_, ?_⟩
  · intro x
    have hZ := mul_nonneg hA.le (hζRange x).1
    exact (hNeg x).trans (le_add_of_nonneg_left hZ)
  · intro x hx hOuter
    change A - e x ≤ A * ζ x + (-δ) * η x
    rw [hζOne x (ball_subset_closedBall hx) hOuter, mul_one, sub_eq_add_neg]
    exact add_le_add_right (hNeg x) A
  · intro x hx
    simp only [q, hζZero x (ball_subset_closedBall hx),
      hηZero x (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4) hx),
      mul_zero, add_zero]
  · intro p hp
    have hDopen : IsOpen D := isOpen_ball.inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_left
    let P := ∫ x in D, (Hs.toL2 s (p : Hs d s)) x
    have hP : 0 ≤ P := integral_nonneg_of_ae (ae_restrict_of_ae hp)
    let Fζ (x : Space d) := (1 / 2 : ℝ) * ∫ h : Space d,
      (2 * ζ x - ζ (x + h) - ζ (x - h)) * (K₀ 0 h).toReal
    let Fη (x : Space d) := (1 / 2 : ℝ) * ∫ h : Space d,
      (2 * η x - η (x + h) - η (x - h)) * (K₀ 0 h).toReal
    have hZData := hZForce lower hlower hupper K₀ hK htrans
    have hEtaData := hEtaForce lower hlower hupper K₀ hK htrans
    have hZPair := hZData.2.2 D hDb hDopen.measurableSet p
    have hEtaPair := hEtaData.2.2 D hDb hDopen.measurableSet p
    have hZPoint (x : Space d) (_hx : x ∈ D) : -Fζ x ≤ Cζ := by
      refine (neg_le_abs (Fζ x)).trans ((hZData.2.1 x).trans ?_)
      apply div_le_self hCζ
      exact Real.one_le_rpow (by simp) (by positivity)
    have hEtaPoint (x : Space d) (hx : x ∈ D) : Fη x ≤ -ce := by
      apply hNegative ((1 / 2 : ℝ) • ν) (by simp [norm_smul, hν]) η hη hηC
        (fun y => (hηRange y).1) (fun y hy => (hηPlateau y hy).symm.le) K₀ hK x
      · have hx' : ‖x‖ < 1 / 4 := by simpa only [mem_ball, dist_zero_right] using hx.1
        linarith only [hx']
      · exact hηZero x hx.1
    have hQ := smooth_bump_correction_pairing_lower hd hlower hupper hK hDopen.measurableSet hDb
      ζ η Fζ Fη hζHs hηHs A δ ce Cζ hA.le hδ.le hZPoint hEtaPoint p hp
        hZPair.1 hEtaPair.1 hZPair.2 hEtaPair.2
    apply (mul_le_mul_of_nonneg_right _ hP).trans hQ
    dsimp only [B]
    linarith only [hBudget]

/-- In the flat half-ball, modify the actual same-kernel harmonic boundary
profile by two smooth bumps. The result dominates a positive constant on the
lateral shell, has strictly positive weak forcing on the comparison region,
and agrees with the harmonic profile on `B₁⁄₈`. -/
theorem halfspace_stationary_boundary_supersolution_exists {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space d, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let D := ball (0 : Space d) (1 / 4) ∩ {x | 0 < inner ℝ x ν}
      ∃ w : Space d → ℝ, Continuous w ∧ (∀ x, 0 ≤ w x) ∧
        (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) w) ∧
        weightedTailNorm s w < ⊤ ∧
        (∀ x ∈ ball (0 : Space d) (3 / 4), x ∉ ball (0 : Space d) (1 / 4) → A ≤ w x) ∧
        (∀ x ∈ ball (0 : Space d) (1 / 8), 0 < inner ℝ x ν → w x ≤ C * (inner ℝ x ν) ^ s) ∧
        ∀ p : HsZero d s D,
          (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
          B * (∫ x in D, (Hs.toL2 s (p : Hs d s)) x) ≤
            energyForm (fun _ : ℝ => K₀) 0 w (Hs.toL2 s (p : Hs d s)) := by
  refine Exists.elim
    (exists_normalized_unique_natural_normal_barrier_uniform_dimension hs hs₁ hlower hupper) ?_
  intro c hCData
  rcases hCData with ⟨C, hc, hC, hBarrier⟩
  let δ := c * (1 / 4 : ℝ) ^ s / 2
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine Exists.elim (halfspace_smooth_correction_exists hd hs hs₁ hlower hupper δ hδ) ?_
  intro A hAData
  rcases hAData with ⟨B, hA, hB, hCorrect⟩
  refine ⟨A, B, C, hA, hB, hC, ?_⟩
  intro K₀ hK htrans ν hν D
  refine Exists.elim (hCorrect K₀ hK htrans ν hν) ?_
  intro q hqData
  rcases hqData with ⟨hqCont, hqH, hqLow, hqShell, hqZero, hqForm⟩
  refine Exists.elim (hBarrier d hd K₀ hK htrans ν hν) ?_
  intro b hbData
  rcases hbData with ⟨hbCont, hb0, _, _, hbPow, _, hbTail, hbLocal, hbForm, _, _⟩
  let u : Space d → ℝ := fun x => b (PiLp.single 2 (0 : Fin 1) (inner ℝ x ν))
  let w : Space d → ℝ := fun x => 1 * u x + 1 * q x
  have hw (x : Space d) : w x = u x + q x := by simp only [w, one_mul]
  obtain ⟨hqLocal, hqTail⟩ := natural_carrier_of_memHs hd hs q hqH
  have hCarrier := natural_local_energy_linear_combination u q
    hbCont hqCont hbLocal hqLocal hbTail hqTail 1 1
  rcases hCarrier with ⟨hwCont, hwLocal, hwTail⟩
  let e : Space d → ℝ := fun x => if (1 / 4 : ℝ) ≤ inner ℝ x ν then δ else 0
  have hULow (x : Space d) : e x ≤ u x := by
    by_cases hx : (1 / 4 : ℝ) ≤ inner ℝ x ν
    · have hbase := (hbPow x (lt_of_lt_of_le (by norm_num) hx)).1
      have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hx hs.le
      have hLower : c * (1 / 4 : ℝ) ^ s ≤ u x :=
        (mul_le_mul_of_nonneg_left hp hc.le).trans hbase
      rw [show e x = δ by simp only [e, ite_eq_left hx]]
      exact (div_le_self (mul_nonneg hc.le (Real.rpow_nonneg (by norm_num) _))
        (by norm_num : (1 : ℝ) ≤ 2)).trans hLower
    · simpa only [e, ite_eq_right hx] using hb0 x
  refine ⟨w, hwCont, ?_, hwLocal, hwTail, ?_, ?_, ?_⟩
  · intro x
    rw [hw]
    have hh : -e x ≤ q x := hqLow x
    linarith only [hh, hULow x]
  · intro x hx hxOuter
    rw [hw]
    have hh : A - e x ≤ q x := hqShell x hx hxOuter
    linarith only [hh, hULow x]
  · intro x hx hxplus
    rw [hw, hqZero x hx, add_zero]
    exact (hbPow x hxplus).2
  · intro p hp
    have hDopen : IsOpen D := isOpen_ball.inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    have hDb : Bornology.IsBounded D := isBounded_ball.subset inter_subset_left
    let E := fun f : Space d → ℝ => energyForm (fun _ : ℝ => K₀) 0 f (Hs.toL2 s (p : Hs d s))
    have hWEq : E w = 1 * E u + 1 * E q := natural_energyForm_linear_combination
      hd hs hK hlower hupper 0 u q hbCont hqCont hbLocal hqLocal hbTail hqTail
      D hDb hDopen.measurableSet p 1 1
    have hBase : E u = 0 := hbForm (1 / 4) (by norm_num) p
    change B * (∫ x in D, (Hs.toL2 s (p : Hs d s)) x) ≤ E w
    rw [hWEq, hBase, one_mul, one_mul, zero_add]
    exact hqForm p hp

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
