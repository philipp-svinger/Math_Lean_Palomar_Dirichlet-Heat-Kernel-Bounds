/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! In the global `Hˢ` one-phase problem, fixed exterior data cancel the exterior/exterior energy.
See Ros-Oton–Weidner, lines 475–503. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

/-- For two actual global finite-energy functions with the same exterior
values, their active-interaction energy difference equals the difference of
full energies. The factor two accounts for the public form's normalization. -/
theorem onePhase_activeEnergy_sub_eq_global
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D) (u v : Hs d s)
    (hext : (Hs.toL2 s u : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
      (Hs.toL2 s v : Space d → ℝ)) :
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t
      (Hs.toL2 s u) (Hs.toL2 s u) z) -
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t
      (Hs.toL2 s v) (Hs.toL2 s v) z) =
      2 * hsEnergyForm K t u u - 2 * hsEnergyForm K t v v := by
  have hu := energyIntegrand_integrable hd hK hlower hupper t
    (Hs.toL2 s u) (Hs.toL2 s u) (Hs.memHs_rep s u) (Hs.memHs_rep s u)
  have hv := energyIntegrand_integrable hd hK hlower hupper t
    (Hs.toL2 s v) (Hs.toL2 s v) (Hs.memHs_rep s v) (Hs.memHs_rep s v)
  have hout : (∫ z in Dᶜ ×ˢ Dᶜ, energyIntegrand K t
      (Hs.toL2 s u) (Hs.toL2 s u) z) =
      ∫ z in Dᶜ ×ˢ Dᶜ, energyIntegrand K t
        (Hs.toL2 s v) (Hs.toL2 s v) z := by
    apply integral_congr_ae
    filter_upwards [ae_pair_of_ae_restrict hext hext] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hAu := integral_add_compl (hD.compl.prod hD.compl) hu
  have hAv := integral_add_compl (hD.compl.prod hD.compl) hv
  have hEu := energyForm_eq_productIntegral hd hK hlower hupper t
    (Hs.toL2 s u) (Hs.toL2 s u) (Hs.memHs_rep s u) (Hs.memHs_rep s u)
  have hEv := energyForm_eq_productIntegral hd hK hlower hupper t
    (Hs.toL2 s v) (Hs.toL2 s v) (Hs.memHs_rep s v) (Hs.memHs_rep s v)
  change hsEnergyForm K t u u = _ at hEu
  change hsEnergyForm K t v v = _ at hEv
  linarith only [hout, hAu, hAv, hEu, hEv]

/-- Comparison of the literal active one-phase functional agrees with
comparison using full kernel energy on a fixed global-Hs exterior class.
No minimizer, barrier, or enlarged local-energy characterization is assumed. -/
theorem onePhase_globalEnergy_comparison_iff_activeEnergy
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : MeasurableSet D) (_hDfin : volume D < ∞) (M : ℝ) (u v : Hs d s)
    (hext : (Hs.toL2 s u : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
      (Hs.toL2 s v : Space d → ℝ)) :
    (2 * hsEnergyForm K t u u +
      M * (volume (D ∩ {x | 0 < (Hs.toL2 s u : Space d → ℝ) x})).toReal ≤
      2 * hsEnergyForm K t v v +
        M * (volume (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x})).toReal) ↔
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t (Hs.toL2 s u) (Hs.toL2 s u) z) +
        M * (volume (D ∩ {x | 0 < (Hs.toL2 s u : Space d → ℝ) x})).toReal ≤
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t (Hs.toL2 s v) (Hs.toL2 s v) z) +
        M * (volume (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x})).toReal := by
  have h := onePhase_activeEnergy_sub_eq_global hd hK hlower hupper t D hD u v hext
  constructor <;> intro hc <;> linarith only [h, hc]

end MathLeanDirichletHeatKernelBounds.Internal
