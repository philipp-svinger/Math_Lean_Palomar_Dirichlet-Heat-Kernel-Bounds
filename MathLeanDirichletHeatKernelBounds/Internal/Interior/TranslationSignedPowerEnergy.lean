/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerBalance
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SignedPowerCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual regional signed-power coercivity for spatial finite differences.

Byun2023-main.tex:1312--1345, the regional part of Step 2. This leaf
retains the original signed kernel pairing and the literal commutator.
The weak equation, difference tail and nonlinear pairing integrability are
produced internally. The conclusion is a regional K-weighted energy, not
an assertion of the global/time-cutoff estimate or the Besov iteration.
-/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

/-- The actual PDE produces an integrable regional signed-power energy.
The coefficient is fixed by `p`; no pairing, energy, trace or difference-tail
response is a hypothesis. The cutoff is exactly the cutoff in the common
trace balance. Both the signed pairing and commutator below are integrable,
so the regional inequality is an ordinary integral inequality with no
implicit convention for a divergent signed integral. -/
theorem publicWeak_translation_signed_power_regional_energy
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ) (hp : 2 ≤ p)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0)
    (htrans : ∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (h : Space d) (hh : ‖h‖ ≤ (1 : ℝ) / 8) :
    let I : Set ℝ := Ioo (-1 : ℝ) 0
    let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
    let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
    let N : Set (Space d) := ball 0 (1 / 2)
    let Q : Set (Space d × Space d) := N ×ˢ N
    let V : ℝ → ℝ := fun a => |a| ^ ((p - 1) / 2) * a
    let G : ℝ → ℝ := fun a => |a| ^ (p - 1) * a
    tailTimeNorm ∞ I s (2 / 7) 0 w < ∞ ∧
    Integrable (fun t => energyForm K t (fun x => w (t, x))
      (fun x => eta x ^ 2 * G (w (t, x)))) (volume.restrict I) ∧
    ∀ᵐ t ∂volume.restrict I,
      let E : Space d × Space d → ℝ := fun z =>
        (eta z.1 * V (w (t, z.1)) - eta z.2 * V (w (t, z.2))) ^ 2 *
          (K t z.1 z.2).toReal
      let R : Space d × Space d → ℝ := fun z =>
        (eta z.1 - eta z.2) ^ 2 *
          (|w (t, z.1)| ^ (p + 1) + |w (t, z.2)| ^ (p + 1)) *
          (K t z.1 z.2).toReal
      let P := energyIntegrand K t (fun x => w (t, x))
        (fun x => eta x ^ 2 * G (w (t, x)))
      Integrable E (volume.restrict Q) ∧
      Integrable R (volume.restrict Q) ∧
      Integrable P (volume.restrict Q) ∧
      (∀ z, 0 ≤ E z) ∧ (∀ z, 0 ≤ R z) ∧
      (1 / (4 * (p + 1))) * (∫ z in Q, E z) ≤
        (∫ z in Q, P z) + 16 * (∫ z in Q, R z) := by
  intro I w eta N Q V G
  obtain ⟨hw, hwtail, hwbound⟩ := publicWeak_translation_difference_tail
    hd hs0 hs1 hu htrans htail hlocal h hh
  obtain ⟨H, hHcont, hHrep, hHbound, hHinner, htests⟩ :=
    publicWeak_translation_signed_power_balance hd hs0 hs1 hlambda hLambda
      hK hu htrans htail hlocal h hh
  obtain ⟨Φ, g, L, B, hformula, hprimitive, hL, hB, hderiv, hLip,
    hgbound, hzero, hrange, htesteq, htime, hspatial, hrest⟩ := htests p hp
  refine ⟨hwtail, htime, ?_⟩
  have hwm := hw.2.2.2.1.aemeasurable
  let W : SpaceTime d → ℝ := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := univ) hwm.ae_eq_mk)
  have heta : Measurable eta := (ballCutoff_contDiff (0 : Space d) (1 / 4)
    (by norm_num)).continuous.measurable
  have hetaHs : MemHs s eta := ballCutoff_memHs hd s hs0 hs1 0 (1 / 4) (by norm_num)
  have hVcont : Continuous V :=
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ (p - 1) / 2))).mul
      continuous_id
  have hPcont : Continuous (fun a : ℝ => |a| ^ (p + 1)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ p + 1))
  filter_upwards [hsections, hspatial, hwbound] with t ht hpair hb
  let μ : Measure (Space d) := volume.restrict N
  let ν : Measure (Space d × Space d) := volume.restrict Q
  have hν : ν = μ.prod μ := by
    dsimp [ν, μ, Q]
    rw [space_pair_volume_eq_prod, Measure.prod_restrict]
  have hwu : AEMeasurable (fun x => w (t, x)) volume :=
    ((hW.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
  have hwμ : AEMeasurable (fun x => w (t, x)) μ :=
    hwu.mono_measure Measure.restrict_le_self
  have hvm : AEMeasurable (fun x => eta x * V (w (t, x))) μ :=
    heta.aemeasurable.mul (hVcont.measurable.comp_aemeasurable hwμ)
  have hpm : AEMeasurable (fun x => |w (t, x)| ^ (p + 1)) μ :=
    hPcont.measurable.comp_aemeasurable hwμ
  have hkm : AEMeasurable (fun z : Space d × Space d => (K t z.1 z.2).toReal) ν :=
    (kernel_toReal_measurable_fixedTime hK t).aemeasurable.mono_measure
      Measure.restrict_le_self
  let E : Space d × Space d → ℝ := fun z =>
    (eta z.1 * V (w (t, z.1)) - eta z.2 * V (w (t, z.2))) ^ 2 *
      (K t z.1 z.2).toReal
  let R : Space d × Space d → ℝ := fun z =>
    (eta z.1 - eta z.2) ^ 2 *
      (|w (t, z.1)| ^ (p + 1) + |w (t, z.2)| ^ (p + 1)) *
      (K t z.1 z.2).toReal
  let P := energyIntegrand K t (fun x => w (t, x))
    (fun x => eta x ^ 2 * G (w (t, x)))
  let A : Space d × Space d → ℝ := fun z =>
    (eta z.1 - eta z.2) ^ 2 * (K t z.1 z.2).toReal
  have hEm : AEStronglyMeasurable E ν := by
    have hkm' := hkm
    rw [hν] at hkm' ⊢
    exact (((hvm.comp_fst.sub hvm.comp_snd).pow_const 2).mul hkm').aestronglyMeasurable
  have hRm : AEStronglyMeasurable R ν := by
    have hkm' := hkm
    rw [hν] at hkm' ⊢
    have hem : AEMeasurable eta μ := heta.aemeasurable
    exact ((((hem.comp_fst.sub hem.comp_snd).pow_const 2).mul
      (hpm.comp_fst.add hpm.comp_snd)).mul hkm').aestronglyMeasurable
  have hA : Integrable A ν := by
    have ha := energyIntegrand_integrable hd hK hlambda hLambda t eta eta hetaHs hetaHs
    have ha' : Integrable A volume := by
      convert ha using 1
      funext z
      dsimp [A, energyIntegrand]
      ring
    exact ha'.restrict
  have hP : Integrable P ν := hpair.restrict
  have hE0 (z) : 0 ≤ E z := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  have hR0 (z) : 0 ≤ R z := mul_nonneg
    (mul_nonneg (sq_nonneg _) (add_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _))) ENNReal.toReal_nonneg
  have hbμ : ∀ᵐ x ∂μ, |w (t, x)| ≤ 2 :=
    ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
  have hbb : ∀ᵐ z ∂ν, |w (t, z.1)| ≤ 2 ∧ |w (t, z.2)| ≤ 2 := by
    rw [hν]
    filter_upwards
      [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).ae hbμ,
        (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).ae hbμ] with z hx hy
    exact ⟨hx, hy⟩
  have hR : Integrable R ν := by
    apply (hA.const_mul (2 * (2 : ℝ) ^ (p + 1))).mono' hRm
    filter_upwards [hbb] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hR0 z)]
    have hmass : |w (t, z.1)| ^ (p + 1) + |w (t, z.2)| ^ (p + 1) ≤
        2 * (2 : ℝ) ^ (p + 1) := by
      have hx := Real.rpow_le_rpow (abs_nonneg _) hz.1 (by linarith : 0 ≤ p + 1)
      have hy := Real.rpow_le_rpow (abs_nonneg _) hz.2 (by linarith : 0 ≤ p + 1)
      linarith only [hx, hy]
    have hz0 : 0 ≤ A z := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
    have hh' := mul_le_mul_of_nonneg_right hmass hz0
    dsimp [R, A] at *
    nlinarith only [hh']
  have hc : 0 < 1 / (4 * (p + 1)) := by positivity
  have hpoint (z) : (1 / (4 * (p + 1))) * E z ≤ P z + 16 * R z := by
    have hscalar := signed_power_cutoff_coercivity p (w (t, z.1)) (w (t, z.2))
      (eta z.1) (eta z.2) (by linarith)
      (ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num) z.1).1
      (ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num) z.2).1
    have hh' := mul_le_mul_of_nonneg_right hscalar
      (ENNReal.toReal_nonneg : 0 ≤ (K t z.1 z.2).toReal)
    simpa only [E, P, R, V, G, energyIntegrand, add_mul, mul_assoc] using hh'
  have hmajor : Integrable (fun z => P z + 16 * R z) ν := hP.add (hR.const_mul 16)
  have hE : Integrable E ν := by
    apply (hmajor.const_mul (1 / (1 / (4 * (p + 1))))).mono' hEm
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hE0 z)]
      change E z ≤ (1 / (1 / (4 * (p + 1)))) * (P z + 16 * R z)
      rw [one_div, inv_mul_eq_div]
      apply (le_div_iff₀ hc).2
      simpa only [mul_comm] using hpoint z
  refine ⟨hE, hR, hP, hE0, hR0, ?_⟩
  have hi := integral_mono (hE.const_mul (1 / (4 * (p + 1)))) hmajor hpoint
  simpa only [integral_const_mul, integral_add hP (hR.const_mul 16)] using hi

end MathLeanDirichletHeatKernelBounds.Internal.Interior

end
