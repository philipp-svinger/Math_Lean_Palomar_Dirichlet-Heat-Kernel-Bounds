/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! A uniform estimate for local energy pairings across the actual elliptic
kernel class, using only local energy and weighted tails of the first input. -/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- The geometric coefficients are chosen before the actual kernel, time,
local-energy input and supported Hˢ test. Absolute integrability is supplied
alongside the norm bound, without global L² of the first input. The form here
is the Interface half-normalized energy form. -/
theorem localEnergy_testPair_uniform_hs_bound {d : ℕ} {s «λ» Λ : ℝ}
    (hd : 0 < d) (hs : 0 < s)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < C₃ ∧
      ∀ (K : Kernel d), IsEllipticKernel s «λ» Λ K →
      ∀ (t : ℝ) (u w : Space d → ℝ)
      (hu : MemLocalEnergy s D U u)
      (_hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ∞)
      (hw : MemHs s w)
      (_hwzero : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0),
      Integrable (energyIntegrand K t u w)
        (volume : Measure (Space d × Space d)) ∧
      |energyForm K t u w| ≤
        ((Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) +
          Λ * C₁ * δ ^ (-2 * s) * ‖hu.2.1.toLp u‖ +
          Λ * C₂ * (weightedTailNorm s u).toReal * C₃) *
          ‖Hs.ofMemHs s w hw‖ := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hbound⟩ :=
    localEnergy_testPair_bound hd hs hlambda hLambda D U
      hD hDmeas hU hDU δ hδ hsep
  obtain ⟨C₃, hC₃, hL1⟩ := localEnergy_test_l1_l2_bound D hD
  refine ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, ?_⟩
  intro K hK t u w hu hext hutail hw hwzero
  refine ⟨localEnergy_testPair_integrable hd hs hK hlambda hLambda t D U
    hD hDmeas hU hDU δ hδ hsep u w hu hext hutail hw hwzero, ?_⟩
  let hwD : MemLp w 2 ((volume : Measure (Space d)).restrict D) :=
    hw.1.mono_measure Measure.restrict_le_self
  have hnorm := localEnergy_test_hs_norm_controls s D w hw
  have hwDnorm : ‖hwD.toLp w‖ ≤ ‖Hs.ofMemHs s w hw‖ := by
    rw [Lp.norm_toLp]
    exact hnorm.1
  have hprod := localEnergy_local_product_l2_bound D u w hu.2.1 hwD
  have hprodH : (∫ x in D, |u x * w x|) ≤
      ‖hu.2.1.toLp u‖ * ‖Hs.ofMemHs s w hw‖ :=
    hprod.trans (mul_le_mul_of_nonneg_left hwDnorm (norm_nonneg _))
  have hL1H : (∫ x in D, |w x|) ≤
      C₃ * ‖Hs.ofMemHs s w hw‖ :=
    (hL1 w hwD).trans (mul_le_mul_of_nonneg_left hwDnorm hC₃.le)
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hδpow : 0 ≤ δ ^ (-2 * s) := Real.rpow_nonneg hδ.le _
  have htail : 0 ≤ (weightedTailNorm s u).toReal := ENNReal.toReal_nonneg
  have hinput : 0 ≤ (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg ENNReal.toReal_nonneg _
  calc
    |energyForm K t u w| ≤
        (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s Set.univ Set.univ w).toReal ^ (1 / 2 : ℝ) +
        Λ * (C₁ * δ ^ (-2 * s) * (∫ x in D, |u x * w x|) +
          C₂ * (weightedTailNorm s u).toReal * (∫ x in D, |w x|)) :=
      hbound K hK t u w hu hext hutail hw hwzero
    _ ≤ (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) *
          ‖Hs.ofMemHs s w hw‖ +
        Λ * (C₁ * δ ^ (-2 * s) *
          (‖hu.2.1.toLp u‖ * ‖Hs.ofMemHs s w hw‖) +
          C₂ * (weightedTailNorm s u).toReal *
            (C₃ * ‖Hs.ofMemHs s w hw‖)) := by
      gcongr
      · exact hnorm.2
    _ = _ := by ring

end MathLeanDirichletHeatKernelBounds.Internal
