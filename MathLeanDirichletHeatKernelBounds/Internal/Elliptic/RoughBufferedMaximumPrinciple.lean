/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.KernelForms
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy

/-! A maximum principle with one local Sobolev buffer for a rough subsolution. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter Metric
open Variational
open scoped ENNReal

/-- If `u` is nonpositive off a bounded open set, its positive part belongs
to the global graph test space whenever its energy is finite on a buffer. -/
theorem exists_positivePart_buffered_hsZero_test {d : ℕ} (hd : 0 < d)
    {s : ℝ} (hs : 0 < s) {D U : Set (Space d)} (hD : IsOpen D)
    (hbD : Bornology.IsBounded D) (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : Space d → ℝ) (huLocal : MemLocalEnergy s D U u)
    (hexterior : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ 0) :
    ∃ p : HsZero d s D, (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => positivePart (u x)) := by
  classical
  let w := D.indicator (positivePart ∘ u)
  have hwzero (x : Space d) (hx : x ∉ D) : w x = 0 := indicator_of_notMem hx _
  have hwpos : w =ᵐ[volume] positivePart ∘ u := by
    apply ae_of_ae_restrict_of_ae_restrict_compl D
    · filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
      exact indicator_of_mem hx _
    · filter_upwards [ae_restrict_mem hD.measurableSet.compl, hexterior] with x hx hux
      rw [hwzero x hx]
      exact (max_eq_right hux).symm
  have hL := positivePart_lipschitz.comp_memLp (show positivePart 0 = 0 from max_self 0)
    huLocal.2.1
  have hwL : MemLp w 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).mpr hL
  have hwLD := hwL.mono_measure (Measure.restrict_le_self (μ := volume) (s := D))
  have hE : fractionalEnergy s D U w < ∞ := by
    rw [fractionalEnergy_congr_ae s D U hwpos]
    exact (fractionalEnergy_positivePart_le s D U u).trans_lt huLocal.2.2
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hbD hU hDU
  obtain ⟨C, _, hBound⟩ := zeroExterior_energy_buffer_bound hd hs hD.measurableSet
    hU.measurableSet (subset_closure.trans hDU) hδ hsep
  have hMass : (∫⁻ x in D, ENNReal.ofReal ((w x) ^ 2)) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hwLD.integrable_sq
      (Eventually.of_forall fun x => sq_nonneg (w x))]
    exact ENNReal.ofReal_lt_top
  have hwHs : MemHs s w := ⟨hwL, (hBound w hwLD hwzero).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hE, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMass⟩)⟩
  let p := HsZero.ofMemHs_support s D hD.measurableSet w hwHs
    (fun x hx => by by_contra h; exact hx (hwzero x h))
  exact ⟨p, (Hs.ofMemHs_ae s w hwHs).trans hwpos⟩

/-- Test a rough subsolution with its positive part. The original profile
has regional energy on `D × U` and a finite linear tail. -/
theorem buffered_elliptic_subsolution_ae_nonpos {d : ℕ} (hd : 0 < d)
    {s lower upper : ℝ} (hs0 : 0 < s) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) (t : ℝ)
    {D U : Set (Space d)} (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U)
    (u : Space d → ℝ) (huLocal : MemLocalEnergy s D U u)
    (hext : AEMeasurable u (volume.restrict Uᶜ)) (hutail : weightedTailNorm s u < ⊤)
    (hexterior : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ 0)
    (hsub : ∀ p : HsZero d s D,
      (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) →
      energyForm K t u (Hs.toL2 s (p : Hs d s)) ≤ 0) :
    ∀ᵐ x ∂volume, u x ≤ 0 := by
  let w : Space d → ℝ := fun x => positivePart (u x)
  obtain ⟨p, hpw⟩ := exists_positivePart_buffered_hsZero_test hd hs0 hD hbD hU hDU u huLocal
    hexterior
  change (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume] w at hpw
  have hwHs : MemHs s w := (Hs.memHs_iff_exists_graph s w).mpr ⟨(p : Hs d s), hpw⟩
  have hwzero : ∀ᵐ x ∂volume.restrict Dᶜ, w x = 0 := hexterior.mono (fun x hx => max_eq_right hx)
  have hpnonneg : (0 : Space d → ℝ) ≤ᵐ[volume] (Hs.toL2 s (p : Hs d s) : Space d → ℝ) := by
    filter_upwards [hpw] with x hx
    rw [hx]
    exact le_max_right _ _
  have husub : energyForm K t u w ≤ 0 :=
    (energyForm_congr_ae K t (EventuallyEq.rfl : u =ᵐ[volume] u) hpw).symm.le.trans
      (hsub p hpnonneg)
  obtain ⟨δ, hδ, hsep⟩ := publicBuffer_separation hbD hU hDU
  have huwpair := localEnergy_testPair_integrable hd hs0 hK hlower hupper t D U hbD
    hD.measurableSet hU.measurableSet hDU δ hδ hsep u w huLocal hext hutail hwHs hwzero
  have hwwpair := energyIntegrand_integrable hd hK hlower hupper t w w hwHs hwHs
  have hpairpos : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      energyIntegrand K t w w z ≤
        energyIntegrand K t u w z := by
    filter_upwards with z
    dsimp only [energyIntegrand, w]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [pow_two] using positivePart_increment (u z.1) (u z.2))
      ENNReal.toReal_nonneg
  have hwwnonpos : energyForm K t w w ≤ 0 := by
    have hi := integral_mono_ae hwwpair huwpair hpairpos
    have heww := energyForm_eq_productIntegral hd hK hlower hupper t w w hwHs hwHs
    have heuw : energyForm K t u w =
        (1 / 2 : ℝ) * ∫ z : Space d × Space d,
          energyIntegrand K t u w z := by
      unfold energyForm
      rw [integral_space_pair_eq_iterated _ huwpair]
      rfl
    exact (heww.le.trans ((mul_le_mul_of_nonneg_left hi (by norm_num)).trans
      (heuw.symm.le))).trans husub
  obtain ⟨c, hc, hcoercive⟩ := kernel_uniform_coercivity hd hs0 D hD hbD
    hK hlower hupper
  have hkernel : kernelBilin hd hK hlower hupper D t p p ≤ 0 := by
    rw [kernelBilin_apply]
    exact (energyForm_congr_ae K t hpw hpw).le.trans hwwnonpos
  have hpnorm : ‖p‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖p‖ := lt_of_le_of_ne (norm_nonneg p) (Ne.symm hne)
    have hprod : 0 < c * ‖p‖ ^ 2 := mul_pos hc (sq_pos_of_pos hpos)
    exact (not_lt_of_ge ((hcoercive t p).trans hkernel)) hprod
  have hpzero : p = 0 := norm_eq_zero.mp hpnorm
  have hrepzero : (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (0 : Space d → ℝ) := by
    rw [hpzero]
    change ((0 : Lp ℝ 2 (volume : Measure (Space d))) : Space d → ℝ) =ᵐ[volume] 0
    exact Lp.coeFn_zero ℝ 2 volume
  filter_upwards [hpw.symm.trans hrepzero] with x hx
  exact (le_max_left (u x) 0).trans hx.le

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
end
