/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicTests

/-! Smooth spatial multiplication on the actual fractional-energy graph. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Variational
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

variable {d : ℕ}

/-- Multiply a graph-space element by the concrete smooth ball cutoff. -/
def ballCutoffHs (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (v : Hs d s) : Hs d s :=
  Hs.ofMemHs s (fun x => ballCutoff x₀ R hR x * Hs.toL2 s v x)
    ((Hs.memHs_rep s v).mul_cutoff hd hs0 hs1 x₀ R hR)

/-- The multiplier represents the actual product almost everywhere. -/
theorem ballCutoffHs_ae (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (v : Hs d s) :
    (Hs.toL2 s (ballCutoffHs hd hs0 hs1 x₀ R hR v) : Space d → ℝ) =ᵐ[volume]
      (fun x => ballCutoff x₀ R hR x * Hs.toL2 s v x) :=
  Hs.ofMemHs_ae s _ _

/-- Spatial multiplication is linear on equivalence classes. -/
def ballCutoffHsLinear (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) : Hs d s →ₗ[ℝ] Hs d s where
  toFun := ballCutoffHs hd hs0 hs1 x₀ R hR
  map_add' v w := by
    apply Hs.toL2_injective s
    apply Lp.ext
    rw [Hs.toL2_add]
    filter_upwards [ballCutoffHs_ae hd hs0 hs1 x₀ R hR (v + w),
      ballCutoffHs_ae hd hs0 hs1 x₀ R hR v,
      ballCutoffHs_ae hd hs0 hs1 x₀ R hR w,
      Lp.coeFn_add (Hs.toL2 s v) (Hs.toL2 s w),
      Lp.coeFn_add (Hs.toL2 s (ballCutoffHs hd hs0 hs1 x₀ R hR v))
        (Hs.toL2 s (ballCutoffHs hd hs0 hs1 x₀ R hR w))] with x hsum hv hw hi ho
    change Hs.toL2 s (ballCutoffHs hd hs0 hs1 x₀ R hR (v + w)) x = _ at hsum ⊢
    rw [hsum, ho]
    simp only [Pi.add_apply]
    rw [hv, hw]
    change ballCutoff x₀ R hR x * (Hs.toL2 s v + Hs.toL2 s w) x = _
    rw [hi]
    exact mul_add _ _ _
  map_smul' c v := by
    apply Hs.toL2_injective s
    apply Lp.ext
    rw [Hs.toL2_smul]
    filter_upwards [ballCutoffHs_ae hd hs0 hs1 x₀ R hR (c • v),
      ballCutoffHs_ae hd hs0 hs1 x₀ R hR v,
      Lp.coeFn_smul c (Hs.toL2 s v),
      Lp.coeFn_smul c (Hs.toL2 s (ballCutoffHs hd hs0 hs1 x₀ R hR v))]
      with x hsm hv hi ho
    change Hs.toL2 s (ballCutoffHs hd hs0 hs1 x₀ R hR (c • v)) x =
      (c • Hs.toL2 s (ballCutoffHs hd hs0 hs1 x₀ R hR v)) x
    rw [hsm, ho]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hv]
    change ballCutoff x₀ R hR x * (c • Hs.toL2 s v) x = _
    rw [hi]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

private theorem cutoff_norm_algebra (L Lw E Ew c : ℝ)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (hc : 0 ≤ c)
    (hLw : Lw ≤ L) (hEw : Ew ≤ 2 * E + c * L) :
    Lw + Ew ≤ (2 + c) * (L + E) := by
  nlinarith only [hL, hE, hc, hLw, hEw, mul_nonneg hc hE]

/-- The cutoff operator is bounded uniformly in its input graph element. -/
theorem ballCutoffHs_norm_bound (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : Hs d s,
      ‖ballCutoffHs hd hs0 hs1 x₀ R hR v‖ ≤ M * ‖v‖ := by
  obtain ⟨C, hC, hbound⟩ := ballCutoff_energy_bound hd hs0 hs1
  let c : ℝ := C * R ^ (-2 * s)
  have hc : 0 ≤ c := mul_nonneg hC.le (Real.rpow_nonneg hR.le _)
  refine ⟨Real.sqrt (2 + c), Real.sqrt_nonneg _, ?_⟩
  intro v
  let w := ballCutoffHs hd hs0 hs1 x₀ R hR v
  have hw := ballCutoffHs_ae hd hs0 hs1 x₀ R hR v
  have hLp : ‖Hs.toL2 s w‖ ≤ ‖Hs.toL2 s v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hw] with x hx
    rw [hx, norm_mul]
    have hη := ballCutoff_mem_Icc x₀ R hR x
    have hηnorm : ‖ballCutoff x₀ R hR x‖ ≤ 1 := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hη.1] using hη.2
    exact mul_le_of_le_one_left (norm_nonneg _) hηnorm
  have hLpsq : ‖Hs.toL2 s w‖ ^ 2 ≤ ‖Hs.toL2 s v‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hLp
  have hmass : (∫ x : Space d, (Hs.toL2 s v x) ^ 2) = ‖Hs.toL2 s v‖ ^ 2 := by
    simpa only [L2.inner_def, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      using (real_inner_self_eq_norm_sq (Hs.toL2 s v))
  have hE := hbound x₀ R hR (Hs.toL2 s v) (Hs.memHs_rep s v)
  rw [hmass] at hE
  have hEw : (fractionalEnergy s univ univ (Hs.toL2 s w)).toReal ≤
      2 * (fractionalEnergy s univ univ (Hs.toL2 s v)).toReal +
        c * ‖Hs.toL2 s v‖ ^ 2 := by
    rw [fractionalEnergy_congr_ae s univ univ hw]
    exact hE
  have hsq : ‖w‖ ^ 2 ≤ (2 + c) * ‖v‖ ^ 2 := by
    rw [Hs.norm_sq_eq_energy s w, Hs.norm_sq_eq_energy s v]
    exact cutoff_norm_algebra _ _ _ _ c (sq_nonneg _) ENNReal.toReal_nonneg
      hc hLpsq hEw
  have hroot : (Real.sqrt (2 + c) * ‖v‖) ^ 2 = (2 + c) * ‖v‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith only [hc])]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  exact hsq.trans_eq hroot.symm

/-- The actual cutoff as a bounded operator on the fractional-energy graph. -/
def ballCutoffHsCLM (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) : Hs d s →L[ℝ] Hs d s :=
  (ballCutoffHsLinear hd hs0 hs1 x₀ R hR).mkContinuous
    (Classical.choose (ballCutoffHs_norm_bound hd hs0 hs1 x₀ R hR))
    (Classical.choose_spec (ballCutoffHs_norm_bound hd hs0 hs1 x₀ R hR)).2

@[simp] theorem ballCutoffHsCLM_apply (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (v : Hs d s) :
    ballCutoffHsCLM hd hs0 hs1 x₀ R hR v = ballCutoffHs hd hs0 hs1 x₀ R hR v := rfl

/-- Multiplication preserves zero exterior data on an arbitrary set. -/
theorem ballCutoffHs_mem_HsZero (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (D : Set (Space d)) (v : HsZero d s D) :
    ballCutoffHs hd hs0 hs1 x₀ R hR (v : Hs d s) ∈ HsZero d s D := by
  have hz : (fun x => ballCutoff x₀ R hR x * Hs.toL2 s (v : Hs d s) x)
      =ᵐ[volume.restrict Dᶜ] (0 : Space d → ℝ) := by
    filter_upwards [HsZero.exterior_ae_zero s D v] with x hx
    exact (congrArg (fun r : ℝ => ballCutoff x₀ R hR x * r) hx).trans (mul_zero _)
  exact (HsZero.ofMemHs s D _
    ((Hs.memHs_rep s (v : Hs d s)).mul_cutoff hd hs0 hs1 x₀ R hR) hz).property

/-- The bounded cutoff operator on the zero-exterior energy space. -/
def ballCutoffHsZeroCLM (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) (D : Set (Space d)) :
    HsZero d s D →L[ℝ] HsZero d s D :=
  ((ballCutoffHsCLM hd hs0 hs1 x₀ R hR).comp (HsZero d s D).subtypeL).codRestrict
    (HsZero d s D) (ballCutoffHs_mem_HsZero hd hs0 hs1 x₀ R hR D)

/-- Domain enlargement is a bounded map with the same inherited energy norm. -/
def hsZeroDomainInclusionCLM (s : ℝ) {D E : Set (Space d)} (hDE : D ⊆ E) :
    HsZero d s D →L[ℝ] HsZero d s E :=
  (HsZero d s D).subtypeL.codRestrict (HsZero d s E)
    (fun v => (HsZero.mono s hDE v).property)

/-- Spatially multiplied local energy vectors are bounded tests on the larger
equation region. The multiplier is fixed before the input vector. -/
def ballCutoffTestCLM (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) {D E : Set (Space d)} (hDE : D ⊆ E) :
    HsZero d s D →L[ℝ] HsZero d s E :=
  (hsZeroDomainInclusionCLM s hDE).comp (ballCutoffHsZeroCLM hd hs0 hs1 x₀ R hR D)

/-- The enlarged test vector represents the actual product of the cutoff with
the original pointwise zero-exterior test representative. -/
theorem ballCutoffTestCLM_rep (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {D E : Set (Space d)} (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hDE : D ⊆ E) (v : HsZero d s D) :
    energyTestRep (ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v) =ᵐ[volume]
      (fun x => ballCutoff x₀ R hR x * energyTestRep v x) := by
  have ho := (energyTestRep_spec hE (ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v)).1
  have hm := ballCutoffHs_ae hd hs0 hs1 x₀ R hR (v : Hs d s)
  have hi := (energyTestRep_spec hD v).1
  filter_upwards [ho, hm, hi] with x hox hmx hix
  exact hox.trans (hmx.trans (congrArg (fun r : ℝ => ballCutoff x₀ R hR x * r) hix.symm))

/-- The bounded spatial multiplier supplies an actual legal public tensor
test; its representative is identified by `ballCutoffTestCLM_rep`. -/
theorem ballCutoffTest_isWeakTestFunction (hd : 0 < d) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    {D E : Set (Space d)} (hE : MeasurableSet E) (hbE : Bornology.IsBounded E)
    (hDE : D ⊆ E) (I : Set ℝ) (v : HsZero d s D)
    (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    (hζc : HasCompactSupport ζ) (hζI : tsupport ζ ⊆ I) :
    IsWeakTestFunction s I E
      (fun z => ζ z.1 * energyTestRep (ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v) z.2)
      (fun z => deriv ζ z.1 * energyTestRep (ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v) z.2) :=
  energyTensor_isWeakTestFunction hE hbE I
    (ballCutoffTestCLM hd hs0 hs1 x₀ R hR hDE v) ζ hζ hζc hζI

end MathLeanDirichletHeatKernelBounds.Internal.Variational
