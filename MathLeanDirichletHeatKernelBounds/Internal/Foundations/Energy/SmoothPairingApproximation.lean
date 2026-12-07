/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Approximation by smooth functions in fractional energy pairings. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.SmoothPairingApproximation

open MeasureTheory Set
open scoped ENNReal ContDiff

/-- Public boundary regularity gives smooth supported tests approximating a
rough test in full Hˢ and in its pairing with a genuinely local energy input.
The same approximant controls the pairing at every time. -/
theorem public_domain_smooth_pairing_approximation
    {d : ℕ} {α s «λ» Λ : ℝ} {Ω : Set (Space d)} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hΩ : IsC1AlphaDomain α Ω) (hα : α ∈ Ioo 0 1)
    (hb : Bornology.IsBounded Ω)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (U : Set (Space d)) (hU : MeasurableSet U) (hΩU : closure Ω ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ Ω, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u v : Space d → ℝ) (hu : MemLocalEnergy s Ω U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (htail : weightedTailNorm s u < ⊤) (hv : MemHs s v)
    (hz : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Ωᶜ, v x = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ w : Space d → ℝ, ∃ hw : MemHs s w,
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < ε ∧
      ∀ t : ℝ, |energyForm K t u w - energyForm K t u v| < ε := by
  obtain ⟨C, hC, hbound⟩ := localEnergy_testPair_lipschitz hd hs hK hlambda hΛ
    Ω U hb hΩ.1.measurableSet hU hΩU δ hδ hsep u hu hext htail
  have hC1 : 0 < C + 1 := by linarith
  obtain ⟨w, hw, hsm, hcomp, hsupport, herr⟩ :=
    smoothCompact_dense_HsZero hd hs hs1 hΩ hα (HsZero.ofMemHs s Ω v hv hz)
      (ε / (C + 1)) (div_pos hε hC1)
  change ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < ε / (C + 1) at herr
  have hzW : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Ωᶜ, w x = 0 := by
    apply (ae_restrict_iff' hΩ.1.measurableSet.compl).2
    exact Filter.Eventually.of_forall fun x hx => by
      by_contra hn
      exact hx (hsupport (subset_tsupport w hn))
  refine ⟨w, hw, hsm, hcomp, hsupport,
    herr.trans_le (div_le_self hε.le (by linarith)), ?_⟩
  intro t
  calc
    |energyForm K t u w - energyForm K t u v| ≤
        C * ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ := hbound t w v hw hv hzW hz
    _ ≤ (C + 1) * ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ := by
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left herr hC1
    _ = ε := mul_div_cancel₀ ε hC1.ne'

end MathLeanDirichletHeatKernelBounds.Internal.SmoothPairingApproximation
