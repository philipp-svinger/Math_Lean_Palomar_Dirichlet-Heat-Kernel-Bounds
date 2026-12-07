/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundedLipschitzMultiplier
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms

/-! Continuous graph-space multiplication by a bounded Lipschitz scalar. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory
open scoped ENNReal NNReal

variable {d : ℕ}

theorem boundedLipschitzMulL2_memLp
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m)
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    MemLp (fun x => m x * v x) 2 (volume : Measure (Space d)) := by
  exact (Lp.memLp v).of_le_mul (c := M)
    (hLip.continuous.measurable.aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable v))
    (by
      filter_upwards [] with x
      change ‖m x * v x‖ ≤ M * ‖v x‖
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg (v x)))

def boundedLipschitzMulL2Fun
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m)
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    Lp ℝ 2 (volume : Measure (Space d)) :=
  (boundedLipschitzMulL2_memLp m M hM hLip v).toLp (fun x => m x * v x)

theorem boundedLipschitzMulL2Fun_ae
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m)
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    (boundedLipschitzMulL2Fun m M hM hLip v : Space d → ℝ) =ᵐ[volume]
      (fun x => m x * v x) :=
  (boundedLipschitzMulL2_memLp m M hM hLip v).coeFn_toLp

/-- Multiplication by a bounded Lipschitz scalar on whole-space `L²`.
The scalar may have either sign.
-/
def boundedLipschitzMulL2Linear
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) :
    Lp ℝ 2 (volume : Measure (Space d)) →ₗ[ℝ]
      Lp ℝ 2 (volume : Measure (Space d)) := by
  let mulLp := boundedLipschitzMulL2Fun m M hM hLip
  have hmulAE (v : Lp ℝ 2 (volume : Measure (Space d))) :
      (mulLp v : Space d → ℝ) =ᵐ[volume] (fun x => m x * v x) :=
    boundedLipschitzMulL2Fun_ae m M hM hLip v
  exact
    { toFun := mulLp
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [hmulAE (v + w), hmulAE v, hmulAE w,
          Lp.coeFn_add v w, Lp.coeFn_add (mulLp v) (mulLp w)]
          with x hvw hv hw hadd hsum
        simp only [Pi.add_apply] at hadd hsum
        rw [hvw, hadd, hsum, hv, hw]
        ring
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [hmulAE (c • v), hmulAE v,
          Lp.coeFn_smul c v, Lp.coeFn_smul c (mulLp v)]
          with x hcv hv hsmul hsum
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul hsum
        rw [RingHom.id_apply, hcv, hsmul, hsum, hv]
        ring }

theorem boundedLipschitzMulL2Linear_norm_bound
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m)
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    ‖boundedLipschitzMulL2Linear m M hM hLip v‖ ≤ M * ‖v‖ := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (m 0)) (hM 0)
  have hnorm :
      ‖boundedLipschitzMulL2Linear m M hM hLip v‖ ≤ ‖M • v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [boundedLipschitzMulL2Fun_ae m M hM hLip v,
      Lp.coeFn_smul M v] with x hmul hsmul
    change ‖boundedLipschitzMulL2Fun m M hM hLip v x‖ ≤ ‖(M • v) x‖
    rw [hmul, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg (v x))
  exact hnorm.trans_eq (by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM0])

/-- The continuous `L²` multiplication operator with the pointwise bound `M`. -/
def boundedLipschitzMulL2CLM
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) :
    Lp ℝ 2 (volume : Measure (Space d)) →L[ℝ]
      Lp ℝ 2 (volume : Measure (Space d)) :=
  (boundedLipschitzMulL2Linear m M hM hLip).mkContinuous M
    (boundedLipschitzMulL2Linear_norm_bound m M hM hLip)

@[simp] theorem boundedLipschitzMulL2CLM_apply
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m)
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    boundedLipschitzMulL2CLM m M hM hLip v =
      boundedLipschitzMulL2Linear m M hM hLip v := rfl

theorem boundedLipschitzMulL2CLM_ae
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m)
    (v : Lp ℝ 2 (volume : Measure (Space d))) :
    (boundedLipschitzMulL2CLM m M hM hLip v : Space d → ℝ) =ᵐ[volume]
      (fun x => m x * v x) :=
  by
    change (boundedLipschitzMulL2Fun m M hM hLip v : Space d → ℝ) =ᵐ[volume]
      (fun x => m x * v x)
    exact boundedLipschitzMulL2Fun_ae m M hM hLip v

/-- The radial mass in the unit-radius near/far estimate. -/
def boundedLipschitzMulRadialMass (d : ℕ) (s : ℝ) : ℝ :=
  (d : ℝ) * (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1) *
    ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)

/-- A graph norm bound obtained from the checked concrete multiplier estimate. -/
def boundedLipschitzMulHsNormConstant (d : ℕ) (s M : ℝ) (L : ℝ≥0) : ℝ :=
  Real.sqrt (3 * M ^ 2 + 2 * ((L : ℝ) ^ 2 + 4 * M ^ 2) *
    boundedLipschitzMulRadialMass d s)

theorem boundedLipschitzMulHs_mem
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (u : Hs d s) :
    MemHs s (fun x => m x * Hs.toL2 s u x) :=
  (MemHs.mul_boundedLipschitz hd hs0 hs1 hM hLip
    (Hs.memHs_rep s u)).1

/-- The concrete bounded Lipschitz product as an element of the fractional graph. -/
def boundedLipschitzMulHs
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (u : Hs d s) : Hs d s :=
  Hs.ofMemHs s (fun x => m x * Hs.toL2 s u x)
    (boundedLipschitzMulHs_mem hd hs0 hs1 m M hM hLip u)

/-- The graph multiplier is represented by pointwise multiplication almost everywhere. -/
theorem boundedLipschitzMulHs_ae
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (u : Hs d s) :
    (Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u) :
      Space d → ℝ) =ᵐ[volume] (fun x => m x * Hs.toL2 s u x) :=
  Hs.ofMemHs_ae s _ _

/-- Multiplication is linear on the fractional graph, defined on equivalence classes. -/
def boundedLipschitzMulHsLinear
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) :
    Hs d s →ₗ[ℝ] Hs d s where
  toFun := boundedLipschitzMulHs hd hs0 hs1 m M hM hLip
  map_add' := by
    intro u v
    apply Hs.toL2_injective s
    apply Lp.ext
    rw [Hs.toL2_add]
    filter_upwards [
      boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip (u + v),
      boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip u,
      boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip v,
      Lp.coeFn_add (Hs.toL2 s u) (Hs.toL2 s v),
      Lp.coeFn_add
        (Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u))
        (Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip v))]
      with x hsum hu hv hin hout
    change Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip (u + v)) x = _
      at hsum ⊢
    rw [hsum, hout]
    simp only [Pi.add_apply]
    rw [hu, hv]
    change m x * (Hs.toL2 s u + Hs.toL2 s v) x = _
    rw [hin]
    exact mul_add _ _ _
  map_smul' := by
    intro c u
    apply Hs.toL2_injective s
    apply Lp.ext
    rw [Hs.toL2_smul]
    filter_upwards [
      boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip (c • u),
      boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip u,
      Lp.coeFn_smul c (Hs.toL2 s u),
      Lp.coeFn_smul c
        (Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u))]
      with x hsm hu hin hout
    change Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip (c • u)) x =
      (c • Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u)) x
      at ⊢
    rw [hsm, hout]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hu]
    change m x * (c • Hs.toL2 s u) x = _
    rw [hin]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem boundedLipschitzMulHsL2_norm_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (u : Hs d s) :
    ‖Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u)‖ ≤
      M * ‖Hs.toL2 s u‖ := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (m 0)) (hM 0)
  have hnorm :
      ‖Hs.toL2 s (boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u)‖ ≤
        ‖M • Hs.toL2 s u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip u,
      Lp.coeFn_smul M (Hs.toL2 s u)] with x hmul hsmul
    rw [hmul, hsmul]
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right (hM x)
      (abs_nonneg (Hs.toL2 s u x))
  exact hnorm.trans_eq (by
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hM0])

/-- The graph multiplier has a quantitative operator norm bound. -/
theorem boundedLipschitzMulHs_norm_bound
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (u : Hs d s) :
    ‖boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u‖ ≤
      boundedLipschitzMulHsNormConstant d s M L * ‖u‖ := by
  let A : ℝ := boundedLipschitzMulRadialMass d s
  let Q : ℝ := (L : ℝ) ^ 2 + 4 * M ^ 2
  let C : ℝ := 3 * M ^ 2 + 2 * Q * A
  let w : Hs d s := boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u
  let f : Space d → ℝ := Hs.toL2 s u
  let g : Space d → ℝ := Hs.toL2 s w
  have hM0 : 0 ≤ M := le_trans (abs_nonneg (m 0)) (hM 0)
  have hvol : 0 < (volume : Measure (Space d)).real
      (Metric.ball (0 : Space d) 1) := unit_ball_volume_real_pos hd
  have hden₁ : 0 < 2 - 2 * s := by linarith
  have hden₂ : 0 < 2 * s := by nlinarith
  have hA : 0 ≤ A := by
    dsimp [A, boundedLipschitzMulRadialMass]
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg d) hvol.le)
      (add_nonneg (inv_nonneg.mpr hden₁.le) (inv_nonneg.mpr hden₂.le))
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hQA : 0 ≤ Q * A := mul_nonneg hQ hA
  have hC : 0 ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg M, hQA]
  have hprod := MemHs.mul_boundedLipschitz hd hs0 hs1 hM hLip
    (Hs.memHs_rep s u)
  have hrep : g =ᵐ[volume] (fun x => m x * f x) := by
    dsimp [g, f, w]
    exact boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip u
  dsimp [f] at hrep
  have hmass :
      (∫ x : Space d, (Hs.toL2 s u x) ^ 2) = ‖Hs.toL2 s u‖ ^ 2 := by
    simpa only [L2.inner_def, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs] using
      (real_inner_self_eq_norm_sq (Hs.toL2 s u))
  have henergy :
      (fractionalEnergy s Set.univ Set.univ g).toReal ≤
        2 * M ^ 2 *
          (fractionalEnergy s Set.univ Set.univ (Hs.toL2 s u : Space d → ℝ)).toReal +
          2 * Q * A * ‖Hs.toL2 s u‖ ^ 2 := by
    calc
      (fractionalEnergy s Set.univ Set.univ g).toReal =
          (fractionalEnergy s Set.univ Set.univ
            (fun x => m x * (Hs.toL2 s u : Space d → ℝ) x)).toReal :=
        congrArg ENNReal.toReal
          (fractionalEnergy_congr_ae s Set.univ Set.univ hrep)
      _ ≤ 2 * M ^ 2 *
            (fractionalEnergy s Set.univ Set.univ
              (Hs.toL2 s u : Space d → ℝ)).toReal +
            2 * Q * A * (∫ x : Space d, (Hs.toL2 s u x) ^ 2) := by
        simpa only [Q, A, boundedLipschitzMulRadialMass] using hprod.2
      _ = _ := by rw [← hmass]
  have hL2bound :
      ‖Hs.toL2 s w‖ ≤ M * ‖Hs.toL2 s u‖ := by
    dsimp [w]
    exact boundedLipschitzMulHsL2_norm_bound hd hs0 hs1 m M hM hLip u
  have hL2sq :
      ‖Hs.toL2 s w‖ ^ 2 ≤ M ^ 2 * ‖Hs.toL2 s u‖ ^ 2 := by
    have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).2 hL2bound
    simpa only [mul_pow] using h
  have hMassCoeff : M ^ 2 + 2 * Q * A ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg M]
  have hEnergyCoeff : 2 * M ^ 2 ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg M, hQA]
  have hGraphSq : ‖w‖ ^ 2 ≤ C * ‖u‖ ^ 2 := by
    rw [Hs.norm_sq_eq_energy s w]
    calc
      ‖Hs.toL2 s w‖ ^ 2 +
          (fractionalEnergy s Set.univ Set.univ
            (Hs.toL2 s w : Space d → ℝ)).toReal ≤
        M ^ 2 * ‖Hs.toL2 s u‖ ^ 2 +
          (2 * M ^ 2 *
            (fractionalEnergy s Set.univ Set.univ
              (Hs.toL2 s u : Space d → ℝ)).toReal +
            2 * Q * A * ‖Hs.toL2 s u‖ ^ 2) :=
        add_le_add hL2sq henergy
      _ = (M ^ 2 + 2 * Q * A) * ‖Hs.toL2 s u‖ ^ 2 +
          (2 * M ^ 2) *
            (fractionalEnergy s Set.univ Set.univ
              (Hs.toL2 s u : Space d → ℝ)).toReal := by ring
      _ ≤ C * ‖Hs.toL2 s u‖ ^ 2 + C *
          (fractionalEnergy s Set.univ Set.univ
            (Hs.toL2 s u : Space d → ℝ)).toReal :=
        add_le_add
          (mul_le_mul_of_nonneg_right hMassCoeff (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hEnergyCoeff ENNReal.toReal_nonneg)
      _ = C * (‖Hs.toL2 s u‖ ^ 2 +
          (fractionalEnergy s Set.univ Set.univ
            (Hs.toL2 s u : Space d → ℝ)).toReal) := by ring
      _ = C * ‖u‖ ^ 2 := by
        rw [← Hs.norm_sq_eq_energy s u]
  have hroot :
      (Real.sqrt C * ‖u‖) ^ 2 = C * ‖u‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC]
  have hconstant :
      boundedLipschitzMulHsNormConstant d s M L = Real.sqrt C := by
    simp [boundedLipschitzMulHsNormConstant, C, Q, A,
      boundedLipschitzMulRadialMass]
  rw [hconstant]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  exact hGraphSq.trans_eq hroot.symm

/-- Multiplication by a bounded Lipschitz scalar is a continuous operator on `Hˢ`.
Its norm bound depends only on the dimension, exponent, uniform bound, and
Lipschitz constant of the scalar; no sign condition is imposed.
-/
def boundedLipschitzMulHsCLM
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) :
    Hs d s →L[ℝ] Hs d s :=
  (boundedLipschitzMulHsLinear hd hs0 hs1 m M hM hLip).mkContinuous
    (boundedLipschitzMulHsNormConstant d s M L)
    (by
      intro u
      change ‖boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u‖ ≤ _
      exact boundedLipschitzMulHs_norm_bound hd hs0 hs1 m M hM hLip u)

@[simp] theorem boundedLipschitzMulHsCLM_apply
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (u : Hs d s) :
    boundedLipschitzMulHsCLM hd hs0 hs1 m M hM hLip u =
      boundedLipschitzMulHs hd hs0 hs1 m M hM hLip u := by
  simp [boundedLipschitzMulHsCLM, boundedLipschitzMulHsLinear]

theorem boundedLipschitzMulHsCLM_ae
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) (u : Hs d s) :
    (Hs.toL2 s (boundedLipschitzMulHsCLM hd hs0 hs1 m M hM hLip u) :
      Space d → ℝ) =ᵐ[volume] (fun x => m x * Hs.toL2 s u x) :=
  by
    simpa only [boundedLipschitzMulHsCLM_apply] using
      (boundedLipschitzMulHs_ae hd hs0 hs1 m M hM hLip u)

/-- The graph multiplier commutes with the canonical `Hˢ → L²` inclusion. -/
theorem boundedLipschitzMulHs_toL2_commute
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) :
    (Hs.toL2CLM s).comp (boundedLipschitzMulHsCLM hd hs0 hs1 m M hM hLip) =
      (boundedLipschitzMulL2CLM m M hM hLip).comp (Hs.toL2CLM s) := by
  ext u
  change (Hs.toL2 s (boundedLipschitzMulHsCLM hd hs0 hs1 m M hM hLip u) :
      Space d → ℝ) =ᵐ[volume]
    (boundedLipschitzMulL2CLM m M hM hLip (Hs.toL2 s u) : Space d → ℝ)
  exact (boundedLipschitzMulHsCLM_ae hd hs0 hs1 m M hM hLip u).trans
    (boundedLipschitzMulL2CLM_ae m M hM hLip (Hs.toL2 s u)).symm

/-- The same commutation identity stated for the inclusion in the canonical
whole-space energy triple.
-/
theorem boundedLipschitzMulHs_wholeSpaceInclusion_commute
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (m : Space d → ℝ) (M : ℝ) (hM : ∀ x, |m x| ≤ M)
    {L : ℝ≥0} (hLip : LipschitzWith L m) :
    (Variational.wholeSpaceEnergyTriple hd s hs0 hs1).inclusion.comp
        (boundedLipschitzMulHsCLM hd hs0 hs1 m M hM hLip) =
      (boundedLipschitzMulL2CLM m M hM hLip).comp
        (Variational.wholeSpaceEnergyTriple hd s hs0 hs1).inclusion := by
  change (Hs.toL2CLM s).comp
      (boundedLipschitzMulHsCLM hd hs0 hs1 m M hM hLip) =
    (boundedLipschitzMulL2CLM m M hM hLip).comp (Hs.toL2CLM s)
  exact boundedLipschitzMulHs_toL2_commute hd hs0 hs1 m M hM hLip

end MathLeanDirichletHeatKernelBounds.Internal
