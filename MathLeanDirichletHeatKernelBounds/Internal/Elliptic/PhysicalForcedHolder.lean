/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedFlatHalfspaceHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.NaturalStationaryDilation
import Mathlib.Tactic.FieldSimp
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedHalflineHolder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local physical-scale input

This module records the local arbitrary-radius half-space estimate in physical
coordinates, with its actual forced equation on the physical cap.
-/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace

private theorem undo_dilation_holder_pair {d : ℕ} (u : Space d → ℝ) {R : ℝ} (hR : 0 < R)
    (θ s A : ℝ)
    (h : ∀ x ∈ ball (0 : Space d) θ, ∀ y ∈ ball (0 : Space d) θ,
      |u (R • x) - u (R • y)| ≤ A * ‖x - y‖ ^ s)
    (x : Space d) (hx : x ∈ ball (0 : Space d) (R * θ))
    (y : Space d) (hy : y ∈ ball (0 : Space d) (R * θ)) :
    |u x - u y| ≤ A * (R ^ (-s) * ‖x - y‖ ^ s) := by
  have hin (z : Space d) (hz : z ∈ ball (0 : Space d) (R * θ)) :
      R⁻¹ • z ∈ ball (0 : Space d) θ := by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    change dist z 0 < R * θ at hz
    rw [dist_zero_right] at hz
    exact (mul_lt_mul_of_pos_left hz (inv_pos.mpr hR)).trans_eq (inv_mul_cancel_left₀ hR.ne' θ)
  have hpair := h _ (hin x hx) _ (hin y hy)
  rw [smul_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, one_smul,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    Real.mul_rpow (inv_nonneg.mpr hR.le) (norm_nonneg _),
    Real.inv_rpow hR.le, ← Real.rpow_neg hR.le] at hpair
  exact hpair

/-- Transfer a unit estimate for a fixed half-space to every physical scale
by transporting its original kernel, profile, right-hand side, and graph tests. -/
private theorem rescale_halfspace_holder {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (ν : Space d) (θ C : ℝ)
    (hHolder : ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      let H := {x : Space d | 0 < inner ℝ x ν}
      let U := H ∩ ball (0 : Space d) 1
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space d) 1 \ H, u x = 0) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict U) →
        (∀ p : HsZero d s U, energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
          ∫ z in U, f z * (Hs.toL2 s (p : Hs d s)) z) →
      ∀ x ∈ ball (0 : Space d) θ, ∀ y ∈ ball (0 : Space d) θ,
        |u x - u y| ≤ C * ((weightedTailNorm s u).toReal +
          (eLpNorm f ⊤ (volume.restrict U)).toReal) * ‖x - y‖ ^ s) :
    ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (R : ℝ), 0 < R →
      let H := {x : Space d | 0 < inner ℝ x ν}
      let U_R := ball (0 : Space d) R ∩ H
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ r : ℝ, 0 < r →
          MemLocalEnergy s (ball (0 : Space d) r) (ball 0 r) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space d) R \ H, u x = 0) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict U_R) →
        (∀ p : HsZero d s U_R,
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
            ∫ z in U_R, f z * (Hs.toL2 s (p : Hs d s)) z) →
      ∀ x ∈ ball (0 : Space d) (R * θ),
        ∀ y ∈ ball (0 : Space d) (R * θ),
          |u x - u y| ≤
            C * R ^ (-s) *
              ((weightedTailNorm s (fun z => u (R • z))).toReal +
                R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U_R)).toReal) *
              ‖x - y‖ ^ s := by
  intro K₀ hK htrans R hR H U_R u hu huLocal huTail huZero f hf hForm x hx y hy
  let O := LinearIsometryEquiv.refl ℝ (Space d)
  let S := spatialAffine (0 : Space d) R hR O
  let K_R : Space d → Space d → ℝ≥0∞ := fun z w =>
    ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S z) (S w)
  let u_R : Space d → ℝ := fun z => u (S z)
  let f_R : Space d → ℝ := fun z => R ^ (2 * s) * f (S z)
  let U := H ∩ ball (0 : Space d) 1
  have hS (z : Space d) : S z = R • z := by
    change (0 : Space d) + R • z = R • z
    exact zero_add _
  have hH : IsOpen H := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hUopen : IsOpen U_R := isOpen_ball.inter hH
  have hUmeas : MeasurableSet U_R := hUopen.measurableSet
  have hUbdd : Bornology.IsBounded U_R :=
    isBounded_ball.subset inter_subset_left
  let : IsFiniteMeasure (volume.restrict U_R) :=
    isFiniteMeasure_restrict.mpr hUbdd.measure_lt_top.ne
  have hf₂ : MemLp f 2 (volume.restrict U_R) := hf.mono_exponent le_top
  have hpreU : S ⁻¹' U_R = U := by
    have h := forced_halfspace_cap_preimage ν R hR
    change S ⁻¹' U_R = ball (0 : Space d) 1 ∩ H at h
    calc
      S ⁻¹' U_R = ball (0 : Space d) 1 ∩ H := h
      _ = U := by
        dsimp only [U]
        exact inter_comm _ _
  have hData := natural_stationary_dilation_data hd hs hlower hupper
    K₀ hK u hu huLocal huTail R hR
  rcases hData with ⟨hK_R, hu_R_cont, hu_R_local, hu_R_tail, _⟩
  have htrans_R := natural_stationary_dilation_kernel_translation_invariant
    s K₀ htrans R hR
  have hu_R_fun : u_R = fun z => u (R • z) := by
    funext z
    exact congrArg u (hS z)
  have hScaledTail : weightedTailNorm s u_R =
      weightedTailNorm s (fun z => u (R • z)) :=
    congrArg (weightedTailNorm s) hu_R_fun
  have hScaledSource := natural_stationary_dilation_source_memLp_top
    s R hR U_R hUmeas f hf
  have hScaledSourceUnit :
      MemLp f_R ⊤ (volume.restrict U) ∧
        (eLpNorm f_R ⊤ (volume.restrict U)).toReal =
          R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U_R)).toReal := by
    change MemLp f_R ⊤ (volume.restrict (S ⁻¹' U_R)) ∧
      (eLpNorm f_R ⊤ (volume.restrict (S ⁻¹' U_R))).toReal = _ at hScaledSource
    rwa [hpreU] at hScaledSource
  have hFormScaled := natural_stationary_dilation_forced_equation
    hd hs hlower hupper K₀ hK u hu huLocal huTail R hR U_R hUbdd hUmeas
    f hf₂ hForm
  have hFormUnit' : ∀ p : HsZero d s U,
      energyForm (fun _ : ℝ => K_R) 0 u_R (Hs.toL2 s (p : Hs d s)) =
        ∫ z in U, f_R z * (Hs.toL2 s (p : Hs d s)) z := by
    have hPull (p : HsZero d s (S ⁻¹' U_R)) :
        energyForm (fun _ : ℝ => K_R) 0 u_R (Hs.toL2 s (p : Hs d s)) =
          ∫ z in S ⁻¹' U_R, f_R z * (Hs.toL2 s (p : Hs d s)) z := (hFormScaled p).2
    rwa [hpreU] at hPull
  have hu_R_zero : ∀ z ∈ ball (0 : Space d) 1 \ H, u_R z = 0 := by
    intro z hz
    have hzNorm : ‖z‖ < 1 := by
      simpa only [mem_ball, dist_zero_right] using hz.1
    have hRball : R • z ∈ ball (0 : Space d) R := by
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
      exact (mul_lt_mul_of_pos_left hzNorm hR).trans_eq (mul_one R)
    have hRnotH : R • z ∉ H := by
      change ¬ 0 < inner ℝ (R • z) ν
      rw [real_inner_smul_left, mul_pos_iff_of_pos_left hR]
      exact hz.2
    change u (S z) = 0
    rw [hS]
    exact huZero _ ⟨hRball, hRnotH⟩
  have hUnit := hHolder K_R hK_R htrans_R u_R hu_R_cont hu_R_local
    hu_R_tail hu_R_zero f_R hScaledSourceUnit.1 hFormUnit'
  rw [hScaledTail, hScaledSourceUnit.2, hu_R_fun] at hUnit
  have hPair := undo_dilation_holder_pair u hR θ s _ hUnit x hx y hy
  calc
    |u x - u y| ≤
        C * ((weightedTailNorm s (fun z => u (R • z))).toReal +
          R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U_R)).toReal) *
          (R ^ (-s) * ‖x - y‖ ^ s) := hPair
    _ = C * R ^ (-s) *
        ((weightedTailNorm s (fun z => u (R • z))).toReal +
          R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U_R)).toReal) *
          ‖x - y‖ ^ s := by ring


/-- The unit-cap forced Hölder estimate at an arbitrary physical radius.
The coefficient is fixed before the kernel, radius, profile, source, and
normal are supplied. -/
theorem flat_halfspace_forced_physical_holder_exists
    {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space d → Space d → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (R : ℝ), 0 < R →
      ∀ (ν : Space d), ‖ν‖ = 1 →
      let H := {x : Space d | 0 < inner ℝ x ν}
      let U_R := ball (0 : Space d) R ∩ H
      ∀ (u : Space d → ℝ), Continuous u →
        (∀ r : ℝ, 0 < r →
          MemLocalEnergy s (ball (0 : Space d) r) (ball 0 r) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space d) R \ H, u x = 0) →
      ∀ (f : Space d → ℝ), MemLp f ⊤ (volume.restrict U_R) →
        (∀ p : HsZero d s U_R,
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
            ∫ z in U_R, f z * (Hs.toL2 s (p : Hs d s)) z) →
      ∀ x ∈ ball (0 : Space d) (3 * R / 40),
        ∀ y ∈ ball (0 : Space d) (3 * R / 40),
          |u x - u y| ≤
            C * R ^ (-s) *
              ((weightedTailNorm s (fun z => u (R • z))).toReal +
                R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U_R)).toReal) *
              ‖x - y‖ ^ s := by
  obtain ⟨C, hC, hUnit⟩ := flat_halfspace_forced_holder_exists hd hs hs₁ hlower hupper
  refine ⟨C, hC, ?_⟩
  intro K hK ht R hR ν hν
  have h := rescale_halfspace_holder hd hs hlower hupper ν (3/40) C
    (fun K hK ht => hUnit K hK ht ν hν) K hK ht R hR
  rwa [show R * (3 / 40) = 3 * R / 40 by ring] at h

/-- On the positive half-line the unit estimate provides a physical
three-fifths ball, with the exact norm of the pulled-back profile. -/
theorem forced_halfline_physical_holder_exists {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
      IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
      (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (R : ℝ), 0 < R →
      let H := {x : Space 1 | 0 < x 0}
      let U_R := ball (0 : Space 1) R ∩ H
      ∀ (u : Space 1 → ℝ), Continuous u →
        (∀ r : ℝ, 0 < r →
          MemLocalEnergy s (ball (0 : Space 1) r) (ball 0 r) u) →
        weightedTailNorm s u < ⊤ →
        (∀ x ∈ ball (0 : Space 1) R \ H, u x = 0) →
      ∀ (f : Space 1 → ℝ), MemLp f ⊤ (volume.restrict U_R) →
        (∀ p : HsZero 1 s U_R,
          energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
            ∫ z in U_R, f z * (Hs.toL2 s (p : Hs 1 s)) z) →
      ∀ x ∈ ball (0 : Space 1) (R * (3 / 5)),
        ∀ y ∈ ball (0 : Space 1) (R * (3 / 5)),
          |u x - u y| ≤
            C * R ^ (-s) *
              ((weightedTailNorm s (fun z => u (R • z))).toReal +
                R ^ (2 * s) * (eLpNorm f ⊤ (volume.restrict U_R)).toReal) *
              ‖x - y‖ ^ s := by
  obtain ⟨C, hC, hUnit⟩ := forced_halfline_unit_holder_exists hs hs₁ hlower hupper
  let ν : Space 1 := PiLp.single 2 (0 : Fin 1) 1
  have hH : {x : Space 1 | 0 < inner ℝ x ν} = {x | 0 < x 0} := by
    ext x
    change 0 < inner ℝ x ν ↔ 0 < x 0
    simp [ν, PiLp.inner_apply, PiLp.single_apply]
  refine ⟨C, hC, ?_⟩
  have h := rescale_halfspace_holder (d := 1) Nat.zero_lt_one hs hlower hupper ν (3 / 5) C
  rw [hH] at h
  exact h hUnit

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
