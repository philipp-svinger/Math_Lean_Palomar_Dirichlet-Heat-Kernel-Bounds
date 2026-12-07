/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocalSmoothKernelIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ZeroExteriorSpace
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact

/-! Bridge actual local-ball energy-form harmonicity to the raw smooth-test
pairing on the positive halfline.  The test is put in one positive ball for
the `HsZero` premise, while a buffered coordinate interval supplies the
separation required by the exact local smooth-kernel identity. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff

namespace MathLeanDirichletHeatKernelBounds.Internal

private theorem space1_dist_eq_abs (x y : Space 1) :
    dist x y = |x (0 : Fin 1) - y (0 : Fin 1)| := by
  rw [PiLp.dist_eq_of_L2]
  simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

private theorem space1_coord_abs_le_norm (x y : Space 1) :
    |x (0 : Fin 1) - y (0 : Fin 1)| ≤ ‖x - y‖ := by
  simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
    (PiLp.norm_apply_le (x - y) (0 : Fin 1))

/-- A function harmonic against every zero-exterior test on positive balls
has zero raw symmetric-kernel pairing against every smooth compactly supported
test on the positive halfline.  The factor `2` is the exact convention of
`energyForm`: the public form is one half of this raw integral. -/
theorem halfline_local_ball_harmonic_smooth_pairing_eq_zero
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (K0 : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (htrans : ∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y)
    (b : Space 1 → ℝ)
    (htail : weightedTailNorm s b < ⊤)
    (hlocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (Metric.ball (0 : Space 1) L)
        (Metric.ball (0 : Space 1) L) b)
    (hballharm : ∀ z : Space 1, ∀ r : ℝ, 0 < r →
      Metric.ball z r ⊆ {x : Space 1 | 0 < x (0 : Fin 1)} →
      ∀ p : HsZero 1 s (Metric.ball z r),
        energyForm (fun _ : ℝ => K0) 0 b
          (Hs.toL2 s (p : Hs 1 s)) = 0)
    (φ : Space 1 → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ)
    (hcompact : HasCompactSupport φ)
    (hsupport : tsupport φ ⊆ {x : Space 1 | 0 < x (0 : Fin 1)}) :
    ∫ x : Space 1, b x * (∫ h : Space 1,
      (2 * φ x - φ (x + h) - φ (x - h)) * (K0 0 h).toReal) = 0 := by
  by_cases hempty : tsupport φ = ∅
  · have hzero : ∀ x, φ x = 0 := by
      intro x
      by_contra hx
      have hxsupport : x ∈ Function.support φ := by
        simpa [Function.mem_support] using hx
      have hxtsupport : x ∈ tsupport φ := subset_tsupport φ hxsupport
      simp [hempty] at hxtsupport
    simp [hzero]
  · let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
    let ξ : Space 1 → ℝ := fun x => x (0 : Fin 1)
    have he (x : Space 1) : e x = ξ x := rfl
    have hξ : Continuous ξ := by
      exact PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) (0 : Fin 1)
    have hScompact : IsCompact (tsupport φ) := hcompact
    have hSnonempty : (tsupport φ).Nonempty := ne_empty_iff_nonempty.mp hempty
    have hSpositive : ∀ x ∈ tsupport φ, 0 < ξ x := by
      intro x hx
      simpa [ξ] using hsupport hx
    obtain ⟨xmin, hxmin, hmin⟩ :=
      hScompact.exists_isMinOn hSnonempty hξ.continuousOn
    obtain ⟨xmax, hxmax, hmax⟩ :=
      hScompact.exists_isMaxOn hSnonempty hξ.continuousOn
    let m : ℝ := ξ xmin
    let M : ℝ := ξ xmax
    have hmpos : 0 < m := by
      dsimp [m]
      exact hSpositive xmin hxmin
    have hmM : m ≤ M := by
      dsimp [m, M]
      exact hmin hxmax
    have hminbound : ∀ x ∈ tsupport φ, m ≤ ξ x := by
      intro x hx
      dsimp [m]
      exact hmin hx
    have hmaxbound : ∀ x ∈ tsupport φ, ξ x ≤ M := by
      intro x hx
      dsimp [M]
      exact hmax hx
    let z : Space 1 := e.symm ((m + M) / 2)
    let r : ℝ := (M - m) / 2 + m / 4
    have hzcoord : ξ z = (m + M) / 2 := by
      change e (e.symm ((m + M) / 2)) = (m + M) / 2
      exact e.apply_symm_apply _
    have hr : 0 < r := by
      dsimp [r]
      linarith [hmpos, hmM]
    have hballpositive : Metric.ball z r ⊆
        {x : Space 1 | 0 < x (0 : Fin 1)} := by
      intro x hx
      have hdist : |ξ x - ξ z| < r := by
        simpa [Metric.mem_ball, space1_dist_eq_abs, ξ] using hx
      have hlo := (abs_lt.mp hdist).1
      rw [hzcoord] at hlo
      dsimp [r] at hlo
      change 0 < ξ x
      linarith [hmpos]
    have hsupportball : Function.support φ ⊆ Metric.ball z r := by
      intro x hx
      have hxS : x ∈ tsupport φ := subset_tsupport φ hx
      have hcoord : |ξ x - ξ z| ≤ (M - m) / 2 := by
        rw [abs_le]
        constructor <;> rw [hzcoord] <;>
          linarith [hminbound x hxS, hmaxbound x hxS]
      have hdist : |ξ x - ξ z| < r := by
        dsimp [r]
        linarith [hcoord, hmpos]
      simpa [Metric.mem_ball, space1_dist_eq_abs, ξ] using hdist
    let D : Set (Space 1) := ξ ⁻¹' Ioo (m / 2) (M + 1)
    let U : Set (Space 1) := ξ ⁻¹' Ioo (m / 4) (M + 2)
    let C : Set (Space 1) := ξ ⁻¹' Icc (m / 2) (M + 1)
    have hDopen : IsOpen D := by
      simpa [D] using isOpen_Ioo.preimage hξ
    have hUopen : IsOpen U := by
      simpa [U] using isOpen_Ioo.preimage hξ
    have hDmeas : MeasurableSet D := hDopen.measurableSet
    have hUmeas : MeasurableSet U := hUopen.measurableSet
    have hDimage : D = e.symm '' Ioo (m / 2) (M + 1) := by
      ext x
      constructor
      · intro hx
        refine ⟨e x, ?_, e.symm_apply_apply x⟩
        simpa [D, ξ, he] using hx
      · rintro ⟨y, hy, rfl⟩
        have hcoord : ξ (e.symm y) = y := by
          change e (e.symm y) = y
          exact e.apply_symm_apply y
        simpa [D, hcoord] using hy
    have hDbounded : Bornology.IsBounded D := by
      rw [hDimage]
      exact e.symm.toContinuousLinearMap.lipschitzWith.isBounded_image
        (isBounded_Ioo (m / 2) (M + 1))
    have hDsubC : D ⊆ C := by
      intro x hx
      have hx' : m / 2 < ξ x ∧ ξ x < M + 1 := by simpa [D] using hx
      simpa [C, mem_Icc] using And.intro (le_of_lt hx'.1) (le_of_lt hx'.2)
    have hCclosed : IsClosed C := by
      simpa [C] using isClosed_Icc.preimage hξ
    have hclosureD : closure D ⊆ C := closure_minimal hDsubC hCclosed
    have hDU : closure D ⊆ U := by
      intro x hx
      have hx' : m / 2 ≤ ξ x ∧ ξ x ≤ M + 1 := by
        simpa [C, mem_Icc] using hclosureD hx
      change m / 4 < ξ x ∧ ξ x < M + 2
      constructor <;> linarith [hmpos, hx'.1, hx'.2]
    obtain ⟨δ, hδ, hsep⟩ := Variational.publicBuffer_separation hDbounded hUopen hDU
    let L : ℝ := M + 3
    have hL : 0 < L := by dsimp [L]; linarith [hmpos, hmM]
    have hDsubsetball : D ⊆ Metric.ball (0 : Space 1) L := by
      intro x hx
      have hx' : m / 2 < ξ x ∧ ξ x < M + 1 := by simpa [D] using hx
      have hxpos : 0 < ξ x := lt_trans (by linarith [hmpos]) hx'.1
      have hxL : ξ x < L := by dsimp [L]; linarith [hx'.2]
      apply Metric.mem_ball.mpr
      rw [space1_dist_eq_abs]
      simpa [ξ, abs_of_pos hxpos] using hxL
    have hUsubsetball : U ⊆ Metric.ball (0 : Space 1) L := by
      intro x hx
      have hx' : m / 4 < ξ x ∧ ξ x < M + 2 := by simpa [U] using hx
      have hxpos : 0 < ξ x := lt_trans (by linarith [hmpos]) hx'.1
      have hxL : ξ x < L := by dsimp [L]; linarith [hx'.2]
      apply Metric.mem_ball.mpr
      rw [space1_dist_eq_abs]
      simpa [ξ, abs_of_pos hxpos] using hxL
    have hlocalDU : MemLocalEnergy s D U b :=
      (hlocal L hL).mono hDsubsetball hUsubsetball
    have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      · intro n
        linarith
      · exact tendsto_natCast_atTop_atTop
    have hcover : AECover (volume : Measure (Space 1)) atTop
        (fun n : ℕ => Metric.ball (0 : Space 1) ((n : ℝ) + 1)) :=
      aecover_ball hR
    have hballs : ∀ n : ℕ, AEMeasurable b
        ((volume : Measure (Space 1)).restrict
          (Metric.ball (0 : Space 1) ((n : ℝ) + 1))) := by
      intro n
      exact (hlocal ((n : ℝ) + 1) (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)).1
    have hbmeas : AEMeasurable b (volume : Measure (Space 1)) :=
      hcover.aemeasurable hballs
    have hext : AEMeasurable b
        ((volume : Measure (Space 1)).restrict Uᶜ) := hbmeas.restrict
    have hsupportD : Function.support φ ⊆ D := by
      intro x hx
      have hxS : x ∈ tsupport φ := subset_tsupport φ hx
      change m / 2 < ξ x ∧ ξ x < M + 1
      constructor
      · linarith [hminbound x hxS, hmpos]
      · linarith [hmaxbound x hxS]
    let p : HsZero 1 s (Metric.ball z r) :=
      HsZero.ofSmoothCompact (by norm_num) s hs0 hs1 (Metric.ball z r)
        isOpen_ball.measurableSet φ hφ hcompact hsupportball
    have hrep : (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume] φ := by
      exact HsZero.ofSmoothCompact_ae (by norm_num) s hs0 hs1
        (Metric.ball z r) isOpen_ball.measurableSet φ hφ hcompact hsupportball
    have hform : energyForm (fun _ : ℝ => K0) 0 b φ = 0 := by
      have htest := hballharm z r hr hballpositive p
      have hcongr := energyForm_congr_ae (fun _ : ℝ => K0) 0
        (Filter.EventuallyEq.rfl (f := b)) hrep
      exact hcongr.symm.trans htest
    have hid := local_energy_smooth_kernel_identity (d := 1) (by norm_num)
      hs0 hs1 hlower hlowerupper D U hDbounded hDmeas hUmeas hDU δ hδ hsep
      K0 hK htrans b φ hlocalDU hext htail hφ hcompact hsupportD
    simpa [hform] using hid.2.symm

end MathLeanDirichletHeatKernelBounds.Internal
