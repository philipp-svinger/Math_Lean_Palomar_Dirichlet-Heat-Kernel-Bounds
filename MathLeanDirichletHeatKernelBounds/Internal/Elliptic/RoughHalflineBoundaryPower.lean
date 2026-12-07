/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughBufferedCutoff
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughBufferedMaximumPrinciple
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughBufferedComparison
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HalfspaceBoundarySupersolution
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.RoughStationaryL1Height
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Essential order-`s` growth at the flat stationary half-line boundary for
rough finite-energy profiles. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Set Metric Variational
open scoped ENNReal InnerProductSpace

private theorem halfline_signed_barrier_exterior_order
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {H U B : Set X} (hD : MeasurableSet (H ∩ B)) {v b : X → ℝ} {σ α A M : ℝ}
    (hσ : |σ| = 1) (hα : 0 ≤ α) (hBudget : M ≤ α * A)
    (hv : ∀ᵐ x ∂μ, |v x| ≤ M) (hvH : ∀ᵐ x ∂μ, x ∉ H → v x = 0)
    (hvU : ∀ x, x ∉ U → v x = 0) (hb : ∀ x, 0 ≤ b x)
    (hShell : ∀ x ∈ U, x ∉ B → A ≤ b x) :
    ∀ᵐ x ∂μ.restrict (H ∩ B)ᶜ, σ * v x ≤ α * b x := by
  apply (ae_restrict_iff' hD.compl).2
  filter_upwards [hv, hvH] with x hbound hzero hxD
  by_cases hxU : x ∈ U
  · by_cases hxH : x ∈ H
    · have hSign : σ * v x ≤ |v x| := by
        simpa only [abs_mul, hσ, one_mul] using le_abs_self (σ * v x)
      exact (hSign.trans (hbound.trans hBudget)).trans
        (mul_le_mul_of_nonneg_left (hShell x hxU (fun hxB => hxD ⟨hxH, hxB⟩)) hα)
    · rw [hzero hxH, mul_zero]
      exact mul_nonneg hα (hb x)
  · rw [hvU x hxU, mul_zero]
    exact mul_nonneg hα (hb x)

private theorem halfline_signed_form_le
    {d : ℕ} {D : Set (Space d)} (hD : Bornology.IsBounded D)
    {v f F : Space d → ℝ} {σ α eV eB L N B : ℝ}
    (hσ : |σ| = 1) (hα : 0 ≤ α) (hBudget : L + N ≤ α * B)
    (hv : MemLp v 2 volume) (hv0 : (0 : Space d → ℝ) ≤ᵐ[volume] v)
    (hf : MemLp f 2 (volume.restrict D)) (hF : MemLp F 2 (volume.restrict D))
    (hfBound : ∀ᵐ x ∂volume.restrict D, |f x| ≤ L)
    (hFBound : ∀ᵐ x ∂volume.restrict D, |F x| ≤ N)
    (hEq : eV = (∫ x in D, f x * v x) + (∫ x in D, F x * v x))
    (hForce : B * (∫ x in D, v x) ≤ eB) : σ * eV ≤ α * eB := by
  let P := ∫ x in D, v x
  have hP : 0 ≤ P := integral_nonneg_of_ae (ae_restrict_of_ae hv0)
  have hAbsP : (∫ x in D, |v x|) = P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hv0] with x hx
    exact abs_of_nonneg hx
  have hSourceBound := abs_signed_source_pairing_le_of_ae_bound hD hf hv hfBound
  have hFarBound := abs_signed_source_pairing_le_of_ae_bound hD hF hv hFBound
  rw [hAbsP] at hSourceBound hFarBound
  calc
    _ ≤ |eV| := by simpa only [abs_mul, hσ, one_mul] using le_abs_self (σ * eV)
    _ ≤ |∫ x in D, f x * v x| + |∫ x in D, F x * v x| := by rw [hEq]; exact abs_add_le _ _
    _ ≤ L * P + N * P := add_le_add hSourceBound hFarBound
    _ = (L + N) * P := by ring
    _ ≤ (α * B) * P := mul_le_mul_of_nonneg_right hBudget hP
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hForce hα

/-- A rough signed weak solution on the positive half-line has the actual
essential order-`s` boundary height. The profile is only assumed measurable
with regional energy on the ball of radius `4/3`.

The structural constant is chosen before the kernel, profile, height, and
forcing are supplied. -/
theorem raw_forced_halfline_boundary_power_ae_exists
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u : Space 1 → ℝ), AEMeasurable u (volume : Measure (Space 1)) →
        MemLocalEnergy s (ball (0 : Space 1) (4 / 3)) (ball (0 : Space 1) (4 / 3)) u →
        weightedTailNorm s u < ⊤ →
        u =ᵐ[(volume : Measure (Space 1)).restrict
          {x : Space 1 | x 0 ≤ 0}] 0 →
        ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ x ∂(volume : Measure (Space 1)).restrict
            ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) (3 / 4)),
              |u x| ≤ M) →
          ∀ (f : Space 1 → ℝ),
            MemLp f ⊤ (volume.restrict
              ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
            (∀ p : HsZero 1 s
                ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
              energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
                ∫ x in ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
                  f x * (Hs.toL2 s (p : Hs 1 s)) x) →
            ∀ᵐ x ∂(volume : Measure (Space 1)).restrict
              ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) (1 / 8)),
              |u x| ≤ C * ((M + (weightedTailNorm s u).toReal) +
                (eLpNorm f ⊤ (volume.restrict
                  ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1))).toReal) *
                (x 0) ^ s := by
  obtain ⟨Ccut, hCcut, hCutoff⟩ :=
    raw_halfline_buffered_cutoff_weak_form_exists hs hs₁ hlower hupper
  obtain ⟨A, B, Cbar, hA, hB, hCbar, hBarrier⟩ :=
    halfspace_stationary_boundary_supersolution_exists
      (d := 1) Nat.zero_lt_one hs hs₁ hlower hupper
  let Q : ℝ := A⁻¹ + (Ccut + 1) / B
  have hQ : 0 < Q := by
    dsimp only [Q]
    positivity
  have hQA : 1 ≤ Q * A := by
    dsimp only [Q]
    rw [add_mul, inv_mul_cancel₀ hA.ne']
    have hnonneg : 0 ≤ ((Ccut + 1) / B) * A :=
      mul_nonneg (div_nonneg (by positivity) hB.le) hA.le
    linarith only [hnonneg]
  have hQB : Ccut + 1 ≤ Q * B := by
    dsimp only [Q]
    rw [add_mul, div_mul_cancel₀ _ hB.ne']
    have hnonneg : 0 ≤ A⁻¹ * B := mul_nonneg (inv_nonneg.mpr hA.le) hB.le
    linarith only [hnonneg]
  let C : ℝ := Q * Cbar
  have hC : 0 < C := by dsimp only [C]; exact mul_pos hQ hCbar
  refine ⟨C, hC, ?_⟩
  intro K₀ hK htrans u hu huLocal huTail huZero M hM hHeight f hf hForm
  let H : Set (Space 1) := {x : Space 1 | 0 < x 0}
  let N : Set (Space 1) := {x : Space 1 | x 0 ≤ 0}
  let E : Set (Space 1) := H ∩ ball (0 : Space 1) 1
  let D : Set (Space 1) := H ∩ ball (0 : Space 1) (1 / 4)
  let U : Set (Space 1) := ball (0 : Space 1) (1 / 2)
  let Dsmall : Set (Space 1) := H ∩ ball (0 : Space 1) (1 / 8)
  let η : Space 1 → ℝ := ballCutoff (0 : Space 1) 1 (by norm_num)
  let v : Space 1 → ℝ := fun x => η x * u x
  let T : ℝ := (weightedTailNorm s u).toReal
  let Fnorm : ℝ :=
    (eLpNorm f ⊤ (volume.restrict E)).toReal
  let L : ℝ := (M + T) + Fnorm
  let α : ℝ := Q * L
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hFnorm : 0 ≤ Fnorm := ENNReal.toReal_nonneg
  have hL : 0 ≤ L := by dsimp only [L]; linarith
  have hα : 0 ≤ α := mul_nonneg hQ.le hL
  have hMleL : M ≤ L := by dsimp only [L]; linarith
  have hTleL : T ≤ L := by dsimp only [L]; linarith
  have hFnormleL : Fnorm ≤ L := by dsimp only [L]; linarith
  have hOuterBudget : M ≤ α * A := by
    calc
      M ≤ L := hMleL
      _ ≤ (Q * A) * L := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hQA hL
      _ = α * A := by dsimp only [α]; ring
  let SourceBudget : ℝ := Fnorm + Ccut * T
  have hSourceBudget : SourceBudget ≤ α * B := by
    calc
      SourceBudget ≤ (Ccut + 1) * L := by
        dsimp only [SourceBudget]
        calc
          Fnorm + Ccut * T ≤ L + Ccut * L :=
            add_le_add hFnormleL (mul_le_mul_of_nonneg_left hTleL hCcut.le)
          _ = (Ccut + 1) * L := by ring
      _ ≤ (Q * B) * L := mul_le_mul_of_nonneg_right hQB hL
      _ = α * B := by dsimp only [α]; ring
  let ν : Space 1 := PiLp.single 2 (0 : Fin 1) (1 : ℝ)
  have hν : ‖ν‖ = 1 := by simp [ν, PiLp.norm_single]
  have hcoord (x : Space 1) : inner ℝ x ν = x 0 := by
    simp [ν, PiLp.inner_apply, PiLp.single_apply]
  have hInnerH : {x : Space 1 | 0 < inner ℝ x ν} = H := by
    ext x
    simp only [Set.mem_ofPred_eq, H]
    rw [hcoord]
  have hHopen : IsOpen H := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hNmeas : MeasurableSet N := measurableSet_le
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable measurable_const
  have hDopen : IsOpen D := hHopen.inter isOpen_ball
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hDsmallMeas : MeasurableSet Dsmall := (hHopen.inter isOpen_ball).measurableSet
  have hDbounded : Bornology.IsBounded D := isBounded_ball.subset inter_subset_right
  have hUopen : IsOpen U := isOpen_ball
  have hDsubE : D ⊆ E := by
    intro x hx
    exact ⟨hx.1, ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) hx.2⟩
  have hDsubOne : D ⊆ ball (0 : Space 1) 1 := by
    intro x hx
    exact ball_subset_ball (by norm_num : (1 / 4 : ℝ) ≤ 1) hx.2
  have hUsubOne : U ⊆ ball (0 : Space 1) 1 :=
    ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hDU : closure D ⊆ U := by
    calc
      closure D ⊆ closure (ball (0 : Space 1) (1 / 4)) :=
        closure_mono inter_subset_right
      _ ⊆ closedBall (0 : Space 1) (1 / 4) := closure_ball_subset_closedBall
      _ ⊆ ball (0 : Space 1) (1 / 2) := closedBall_subset_ball (by norm_num)
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDbounded.measure_lt_top.ne
  have huZeroGlobal : ∀ᵐ x ∂(volume : Measure (Space 1)), x ∈ N → u x = 0 :=
    (ae_restrict_iff' hNmeas).mp huZero
  have hCut := hCutoff K₀ hK u hu huLocal huTail huZero M hM hHeight f hf hForm
  dsimp only [η, v, D, U] at hCut
  rcases hCut with
    ⟨F, hvHs, hvNear, hvBound, hfOnD,
      _hFarIntegrable, hFarBound, _hFmeas, hFLp, hWeak, _hComm⟩
  have hvZeroOutsideH : ∀ᵐ x ∂(volume : Measure (Space 1)), x ∉ H → v x = 0 := by
    filter_upwards [huZeroGlobal] with x hxZero
    intro hxH
    have hxN : x ∈ N := by
      change x 0 ≤ 0
      exact le_of_not_gt (show ¬ 0 < x 0 from hxH)
    change η x * u x = 0
    rw [hxZero hxN, mul_zero]
  have hηZero (x : Space 1) (hx : x ∉ ball (0 : Space 1) (3 / 4)) : η x = 0 := by
    by_contra hηx
    have hSupport : x ∈ Function.support η := Function.mem_support.mpr hηx
    have hηSupport : Function.support η = ball (0 : Space 1) (3 / 4) := by
      rw [show η = ballCutoff (0 : Space 1) 1 (by norm_num) from rfl, ballCutoff_support]
      norm_num
    exact hx (hηSupport ▸ hSupport)
  have hvZeroFar (x : Space 1) (hx : x ∉ ball (0 : Space 1) (3 / 4)) : v x = 0 := by
    change η x * u x = 0
    rw [hηZero x hx, zero_mul]
  have hBarrierData := hBarrier K₀ hK htrans ν hν
  rcases hBarrierData with
    ⟨b, hbCont, hbNonneg, hbLocalAll, hbTail, hbShell, hbPower, hbForce⟩
  have hDomain : ball (0 : Space 1) (1 / 4) ∩ {x | 0 < inner ℝ x ν} = D := by
    rw [hInnerH, inter_comm]
  rw [hDomain] at hbForce
  have hbMeas : AEMeasurable b (volume : Measure (Space 1)) :=
    hbCont.measurable.aemeasurable
  have hbLocal : MemLocalEnergy s D U b :=
    MemLocalEnergy.mono (hbLocalAll 1 (by norm_num)) hDsubOne hUsubOne
  obtain ⟨hvLocalAll, hvTail⟩ := natural_carrier_of_memHs Nat.zero_lt_one hs v hvHs
  have hvLocal : MemLocalEnergy s D U v :=
    MemLocalEnergy.mono (hvLocalAll 1 (by norm_num)) hDsubOne hUsubOne
  have hfnormBoundParent : ∀ᵐ x ∂(volume.restrict E), |f x| ≤ Fnorm := by
    filter_upwards [ae_le_lpNorm_exponent_top hf] with x hx
    simpa only [Fnorm, Real.norm_eq_abs, toReal_eLpNorm] using hx
  have hfnormBoundD : ∀ᵐ x ∂(volume.restrict D), |f x| ≤ Fnorm :=
    ae_restrict_of_ae_restrict_of_subset hDsubE hfnormBoundParent
  have hfTwo : MemLp f 2 (volume.restrict D) :=
    hfOnD.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
  have hOrder (σ : ℝ) (hσ : |σ| = 1) :
      ∀ᵐ x ∂(volume : Measure (Space 1)), σ * v x ≤ α * b x := by
    have hExterior := halfline_signed_barrier_exterior_order hDmeas hσ hα hOuterBudget
      hvBound hvZeroOutsideH hvZeroFar hbNonneg hbShell
    have hFormOrder (p : HsZero 1 s D)
        (hp : (0 : Space 1 → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ)) :=
      halfline_signed_form_le hDbounded hσ hα hSourceBudget
        (Hs.memHs_rep s (p : Hs 1 s)).1 hp hfTwo hFLp hfnormBoundD
        (ae_restrict_of_forall_mem hDmeas hFarBound) (hWeak p) (hbForce p hp)
    exact buffered_elliptic_comparison_ae
      (d := 1) Nat.zero_lt_one hs hlower hupper
      (fun _ : ℝ => K₀) hK 0 hDopen hDbounded hUopen hDU
      v b hvHs.1.aemeasurable hbMeas hvLocal hbLocal hvTail hbTail
      σ α hExterior hFormOrder
  filter_upwards [ae_restrict_of_ae (hOrder 1 (by norm_num)),
    ae_restrict_of_ae (hOrder (-1) (by norm_num)), ae_restrict_mem hDsmallMeas]
    with x hpos hneg hx
  have hvEq : v x = u x := hvNear x
    (ball_subset_ball (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2) hx.2)
  have hAbs : |v x| ≤ α * b x := abs_le.mpr
    ⟨neg_le.mp (by simpa only [neg_one_mul] using hneg), by simpa only [one_mul] using hpos⟩
  have hPower := hbPower x hx.2 (by rw [hcoord]; exact hx.1)
  rw [hcoord] at hPower
  calc
    |u x| = |v x| := by rw [hvEq]
    _ ≤ α * b x := hAbs
    _ ≤ α * (Cbar * (x 0) ^ s) :=
      mul_le_mul_of_nonneg_left hPower hα
    _ = C * L * (x 0) ^ s := by dsimp only [C, α]; ring


/-- At a flat boundary, the weighted mass and the bounded source alone control
the order-`s` growth of a regional weak solution. -/
theorem raw_halfline_weighted_boundary_power_ae_exists
    {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a : Space 1, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u : Space 1 → ℝ), AEMeasurable u (volume : Measure (Space 1)) →
        MemLocalEnergy s (ball (0 : Space 1) (4 / 3)) (ball (0 : Space 1) (4 / 3)) u →
        weightedTailNorm s u < ⊤ →
        u =ᵐ[(volume : Measure (Space 1)).restrict
          {x : Space 1 | x 0 ≤ 0}] 0 →
        ∀ (f : Space 1 → ℝ),
          MemLp f ⊤ (volume.restrict
            ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1)) →
          (∀ p : HsZero 1 s
              ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
            energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs 1 s)) =
              ∫ x in ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1),
                f x * (Hs.toL2 s (p : Hs 1 s)) x) →
          ∀ᵐ x ∂(volume : Measure (Space 1)).restrict
            ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) (1 / 8)),
            |u x| ≤ C * ((weightedTailNorm s u).toReal +
              (eLpNorm f ⊤ (volume.restrict
                ({x : Space 1 | 0 < x 0} ∩ ball (0 : Space 1) 1))).toReal) *
              (x 0) ^ s := by
  obtain ⟨Ch, hCh, height⟩ :=
    stationary_forced_dirichlet_ae_weighted_height_exists Nat.zero_lt_one hs hs₁ hlower hupper
  obtain ⟨Cp, hCp, power⟩ := raw_forced_halfline_boundary_power_ae_exists hs hs₁ hlower hupper
  refine ⟨Cp * (Ch + 1), mul_pos hCp (by linarith), ?_⟩
  intro K₀ hK ht u hu henergy htail hzero f hf hform
  let H := {x : Space 1 | 0 < x 0}
  let T := (weightedTailNorm s u).toReal
  let F := (eLpNorm f ⊤ (volume.restrict (H ∩ ball (0 : Space 1) 1))).toReal
  let M := Ch * (T + F)
  have hH : IsOpen H := isOpen_lt continuous_const
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)
  have hsub : ball (0 : Space 1) 1 \ H ⊆ {x : Space 1 | x 0 ≤ 0} :=
    fun x hx => le_of_not_gt (show ¬ 0 < x 0 from hx.2)
  have hbounded := height H hH K₀ hK u hu henergy htail f hf hform
    (ae_restrict_of_ae_restrict_of_subset hsub hzero)
  have hsupport : H ∩ ball (0 : Space 1) (3 / 4) ⊆ closedBall 0 (3 / 4) :=
    inter_subset_right.trans ball_subset_closedBall
  have hM : 0 ≤ M := mul_nonneg hCh.le (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have h := power K₀ hK ht u hu henergy htail hzero M hM
    (ae_restrict_of_ae_restrict_of_subset hsupport hbounded) f hf hform
  filter_upwards [h] with x hx
  change |u x| ≤ Cp * (M + T + F) * (x 0) ^ s at hx
  change |u x| ≤ Cp * (Ch + 1) * (T + F) * (x 0) ^ s
  exact hx.trans_eq (by dsimp only [M]; ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
end
