/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactLocalEnergyComposition
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.CompactSupportLocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The elliptic maximum principle on the buffered local-energy and linear-tail
carrier. Only the positive-part test is placed in global Hs. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter Metric
open Variational
open scoped ENNReal

private theorem naturalMaximum_positivePart_pair (a b : ℝ) :
    (positivePart a - positivePart b) ^ 2 ≤
      (a - b) * (positivePart a - positivePart b) := by
  dsimp only [positivePart]
  rcases le_total 0 a with ha | ha
  · rcases le_total 0 b with hb | hb
    · simp only [max_eq_left ha, max_eq_left hb]
      exact (pow_two (a - b)).le
    · simp only [max_eq_left ha, max_eq_right hb, sub_zero]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha hb]
  · rcases le_total 0 b with hb | hb
    · simp only [max_eq_right ha, max_eq_left hb, zero_sub]
      nlinarith only [mul_nonpos_of_nonpos_of_nonneg ha hb]
    · simp only [max_eq_right ha, max_eq_right hb, sub_self, mul_zero]
      norm_num

/-- Exterior nonpositivity and the actual variational subsolution inequality
imply pointwise nonpositivity. The original continuous function needs only
centered regional energy and a finite linear weighted tail. -/
theorem natural_elliptic_subsolution_nonpos_of_exterior_nonpos
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (u : Space d → ℝ) (hucont : Continuous u)
    (huLocal : ∀ L : ℝ, 0 < L →
      MemLocalEnergy s (ball (0 : Space d) L) (ball (0 : Space d) L) u)
    (hutail : weightedTailNorm s u < ⊤)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hexterior : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, u x ≤ 0)
    (hsub : ∀ p : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume]
        (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
      energyForm (fun _ : ℝ => K0) 0 u (Hs.toL2 s (p : Hs d s)) ≤ 0) :
    ∀ x : Space d, u x ≤ 0 := by
  obtain ⟨L, hL, hDL⟩ := hbD.subset_ball_lt (0 : ℝ) (0 : Space d)
  have h2L : 0 < 2 * L := mul_pos (by norm_num) hL
  let χ : Space d → ℝ := ballCutoff 0 (2 * L) h2L
  let w : Space d → ℝ := fun x => χ x * positivePart (u x)
  have hχone (x : Space d) (hx : x ∈ D) : χ x = 1 := by
    apply ballCutoff_one
    have hxL : dist x (0 : Space d) < L := mem_ball.mp (hDL hx)
    apply mem_closedBall.mpr
    have hhalf : 2 * L / 2 = L := by ring
    rw [hhalf]
    exact hxL.le
  have hwzero : w =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] 0 := by
    filter_upwards [hexterior] with x hx
    change χ x * max (u x) 0 = 0
    rw [max_eq_right hx, mul_zero]
  have hwpositive : w =ᵐ[volume] (fun x => positivePart (u x)) := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      change χ x * positivePart (u x) = positivePart (u x)
      rw [hχone x hx, one_mul]
    · filter_upwards [hexterior] with x hx
      change χ x * max (u x) 0 = max (u x) 0
      rw [max_eq_right hx, mul_zero]
  have hwnonneg (x : Space d) : 0 ≤ w x :=
    mul_nonneg (ballCutoff_mem_Icc 0 (2 * L) h2L x).1
      (le_max_right (u x) 0)
  obtain ⟨p, hp⟩ := exists_compact_local_energy_lipschitz_comp_mul_hsZero
    hd hs0 hs1 u hucont huLocal positivePart_lipschitz
    (by simp only [positivePart, max_self]) χ
    (ballCutoff_contDiff 0 (2 * L) h2L)
    (ballCutoff_hasCompactSupport 0 (2 * L) h2L) D hwzero
  have hpw : (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume] w := hp
  have hwHs : MemHs s w :=
    (Hs.memHs_iff_exists_graph s w).2 ⟨(p : Hs d s), hpw⟩
  have hwcompact : HasCompactSupport w :=
    (ballCutoff_hasCompactSupport 0 (2 * L) h2L).mul_right
  have hpnonneg : (0 : Space d → ℝ) ≤ᵐ[volume]
      (Hs.toL2 s (p : Hs d s) : Space d → ℝ) := by
    filter_upwards [hpw] with x hx
    change 0 ≤ Hs.toL2 s (p : Hs d s) x
    rw [hx]
    exact hwnonneg x
  have husub : energyForm (fun _ : ℝ => K0) 0 u w ≤ 0 := by
    have he := energyForm_congr_ae (fun _ : ℝ => K0) 0
      (EventuallyEq.rfl : u =ᵐ[volume] u) hpw
    exact he.symm.le.trans (hsub p hpnonneg)
  have huwpair := compact_support_local_energy_pairing_integrable
    hd hs0 hK hlower hupper 0 u w hucont huLocal hutail hwHs hwcompact
  have hwwpair := energyIntegrand_integrable hd hK hlower hupper 0 w w hwHs hwHs
  have hpairpos : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      energyIntegrand (fun _ : ℝ => K0) 0 w w z ≤
        energyIntegrand (fun _ : ℝ => K0) 0 u w z := by
    have hpair := ae_pair_of_ae hwpositive hwpositive
    rw [← space_pair_volume_eq_prod] at hpair
    filter_upwards [hpair] with z hz
    dsimp only [energyIntegrand]
    rw [hz.1, hz.2]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [pow_two] using naturalMaximum_positivePart_pair (u z.1) (u z.2))
      ENNReal.toReal_nonneg
  have hwwnonpos : energyForm (fun _ : ℝ => K0) 0 w w ≤ 0 := by
    have hi := integral_mono_ae hwwpair huwpair hpairpos
    have heww := energyForm_eq_productIntegral hd hK hlower hupper 0 w w hwHs hwHs
    have heuw : energyForm (fun _ : ℝ => K0) 0 u w =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand (fun _ : ℝ => K0) 0 u w z := by
      unfold energyForm
      rw [integral_space_pair_eq_iterated _ huwpair]
      rfl
    exact (heww.le.trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans
      (heuw.symm.le))).trans husub
  obtain ⟨c, hc, hcoercive⟩ := kernel_uniform_coercivity hd hs0 D hD hbD
    hK hlower hupper
  have hkernel : kernelBilin hd hK hlower hupper D 0 p p ≤ 0 := by
    rw [kernelBilin_apply]
    exact (energyForm_congr_ae (fun _ : ℝ => K0) 0 hpw hpw).le.trans hwwnonpos
  have hpnorm : ‖p‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hne)
    have hprod : 0 < c * ‖p‖ ^ 2 := mul_pos hc (sq_pos_of_pos hpos)
    exact (not_lt_of_ge ((hcoercive 0 p).trans hkernel)) hprod
  have hpzero : p = 0 := norm_eq_zero.mp hpnorm
  have hrepzero : (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (0 : Space d → ℝ) := by
    rw [hpzero]
    change ((0 : Lp ℝ 2 (volume : Measure (Space d))) : Space d → ℝ) =ᵐ[volume] 0
    exact Lp.coeFn_zero ℝ 2 volume
  have hpositivezero : (fun x => positivePart (u x)) =ᵐ[volume]
      (0 : Space d → ℝ) := hwpositive.symm.trans (hpw.symm.trans hrepzero)
  have hcontinuous : Continuous (fun x => positivePart (u x)) :=
    positivePart_lipschitz.continuous.comp hucont
  have heq : (fun x => positivePart (u x)) = (0 : Space d → ℝ) :=
    Measure.eq_of_ae_eq hpositivezero hcontinuous continuous_const
  intro x
  have hx : max (u x) 0 = 0 := congrFun heq x
  exact (le_max_left (u x) 0).trans hx.le

end MathLeanDirichletHeatKernelBounds.Internal
