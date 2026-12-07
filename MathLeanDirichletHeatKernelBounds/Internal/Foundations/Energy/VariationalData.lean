/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyFormOperators
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing

/-! Variational data and supported Hilbert-space tests on bounded open domains. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.VariationalData

open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 800000 in
-- The variational data use coercive energy forms and concrete space inclusions.
/-- The actual bounded open domain supplies the complete Hilbert variational
space, its dense continuous injection, and the measurable coercive kernel form. -/
theorem bounded_open_variational_data {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ) :
    (∃ _ : InnerProductSpace ℝ (HsZero d s D), CompleteSpace (HsZero d s D)) ∧
    DenseRange (HsZero.toL2DomainCLM (d := d) s D) ∧
    Continuous (HsZero.toL2DomainCLM (d := d) s D) ∧
    Function.Injective (HsZero.toL2DomainCLM (d := d) s D) ∧
    (∀ v : HsZero d s D, ‖HsZero.toL2DomainCLM s D v‖ ≤ ‖v‖) ∧
    (∀ t, @IsCoercive (HsZero d s D) inferInstance inferInstance
      (kernelBilin hd hK hlambda hΛ D t)) ∧
    (∀ v w : HsZero d s D,
      Measurable (fun t => kernelBilin hd hK hlambda hΛ D t v w)) ∧
    (∀ t (v w : HsZero d s D),
      kernelBilin hd hK hlambda hΛ D t v w = energyForm K t
        (Hs.toL2 s (v : Hs d s)) (Hs.toL2 s (w : Hs d s)) ∧
      |kernelBilin hd hK hlambda hΛ D t v w| ≤ (Λ / 2) * ‖v‖ * ‖w‖) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ t (v : HsZero d s D),
      c * ‖v‖ ^ 2 ≤ kernelBilin hd hK hlambda hΛ D t v v) := by
  have hball : ∃ R : ℝ, 0 < R ∧ D ⊆ Metric.ball (0 : Space d) R :=
    hb.subset_ball_lt (0 : ℝ) (0 : Space d)
  let R : ℝ := hball.choose
  have hR : 0 < R := hball.choose_spec.1
  have hDB : D ⊆ Metric.ball (0 : Space d) R := hball.choose_spec.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨inferInstance, inferInstance⟩
  · exact HsZero_toL2_denseRange hd s hs hs1 D hD
  · exact (HsZero.toL2DomainCLM s D).continuous
  · intro v w heq
    apply HsZero.toL2Domain_injective s D
    simpa only [HsZero.toL2DomainCLM_apply] using heq
  · intro v
    rw [HsZero.toL2DomainCLM_apply]
    exact HsZero.norm_toL2Domain_le s D v
  · intro t
    exact kernelBilin_isCoercive hd hs hK hlambda hΛ D hD.measurableSet 0 hR hDB t
  · exact measurable_kernelBilin_time hd hK hlambda hΛ D
  · intro t v w
    refine ⟨kernelBilin_apply hd hK hlambda hΛ D t v w, ?_⟩
    rw [kernelBilin_apply]
    exact hsEnergyForm_norm_bound hd hK hlambda hΛ t (v : Hs d s) (w : Hs d s)
  · let P : ℝ := ((4 : ℝ) ^ ((d : ℝ) + 2 * s) /
      (((3 : ℝ) ^ d - (2 : ℝ) ^ d) *
        (volume : Measure (Space d)).real (Metric.ball (0 : Space d) 1))) * R ^ (2 * s)
    let c : ℝ := «λ» / (2 * (1 + max 0 P))
    have hden : 0 < 1 + max 0 P := by positivity
    have hc : 0 < c := div_pos hlambda (mul_pos (by norm_num) hden)
    have hscale : c * (1 + max 0 P) = «λ» / 2 := by
      dsimp [c]
      field_simp
    refine ⟨c, hc, ?_⟩
    intro t v
    have hn := hsZero_norm_sq_le_energy hd hs D hD.measurableSet 0 hR hDB v
    have hP : (1 + P) * (fractionalEnergy s univ univ
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal ≤
        (1 + max 0 P) * (fractionalEnergy s univ univ
          (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (le_max_right 0 P))
        ENNReal.toReal_nonneg
    calc
      c * ‖v‖ ^ 2 ≤ c * ((1 + max 0 P) * (fractionalEnergy s univ univ
          (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal) :=
        mul_le_mul_of_nonneg_left (hn.trans hP) hc.le
      _ = («λ» / 2) * (fractionalEnergy s univ univ
          (Hs.toL2 s (v : Hs d s) : Space d → ℝ)).toReal := by
        rw [← mul_assoc, hscale]
      _ ≤ kernelBilin hd hK hlambda hΛ D t v v := by
        rw [kernelBilin_apply]
        exact hsEnergyForm_lower_bound hd hK hlambda hΛ t (v : Hs d s)

set_option maxHeartbeats 800000 in
-- The variational data use coercive energy forms and concrete space inclusions.
/-- A local weak spatial input pairs with every element of that same supported
Hilbert space, with the public half-normalization and absolute integrability. -/
theorem local_input_supported_hilbert_test {d : ℕ} {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (D U : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (u : Space d → ℝ) (hu : MemLocalEnergy s D U u)
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (htail : weightedTailNorm s u < ∞) (t : ℝ) (v : HsZero d s D) :
    Integrable (energyIntegrand K t u (Hs.toL2 s (v : Hs d s))) volume ∧
    energyForm K t u (Hs.toL2 s (v : Hs d s)) = (1 / 2 : ℝ) *
      ∫ z : Space d × Space d, energyIntegrand K t u (Hs.toL2 s (v : Hs d s)) z := by
  have hv := Hs.memHs_rep s (v : Hs d s)
  have hz := HsZero.exterior_ae_zero s D v
  exact ⟨localEnergy_testPair_integrable hd hs hK hlambda hΛ t D U hb hD.measurableSet
    hU hDU δ hδ hsep u _ hu hext htail hv hz,
    localEnergy_energyForm_eq_productIntegral hd hs hK hlambda hΛ t D U hb hD.measurableSet
      hU hDU δ hδ hsep u _ hu hext htail hv hz⟩

end MathLeanDirichletHeatKernelBounds.Internal.VariationalData
