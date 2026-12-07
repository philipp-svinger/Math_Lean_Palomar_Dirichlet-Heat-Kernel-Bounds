/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.UniformLocalEnergyPairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ZeroExteriorDensity

/-! Uniform continuity in supported tests and the resulting smooth-test density
extension for varying actual kernels and local-energy inputs. All pairings use
the Interface half-normalized energy form. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- A common local-energy, local-L² and weighted-tail budget gives a Lipschitz
constant chosen before the actual kernel, time, first input and test pair.
No global L² hypothesis on the first input is needed. -/
theorem localEnergy_testPair_uniform_lipschitz {d : ℕ} {s «λ» Λ : ℝ}
    (hd : 0 < d) (hs : 0 < s)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (D U : Set (Space d))
    (hD : Bornology.IsBounded D) (hDmeas : MeasurableSet D)
    (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : Kernel d), IsEllipticKernel s «λ» Λ K →
      ∀ (t : ℝ) (u : Space d → ℝ) (hu : MemLocalEnergy s D U u)
      (_hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
      (_hutail : weightedTailNorm s u < ⊤)
      (_henergy : (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) ≤ M)
      (_hlocal : ‖hu.2.1.toLp u‖ ≤ M)
      (_htail : (weightedTailNorm s u).toReal ≤ M)
      (w₁ w₂ : Space d → ℝ) (hw₁ : MemHs s w₁) (hw₂ : MemHs s w₂)
      (_hz₁ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₁ x = 0)
      (_hz₂ : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w₂ x = 0),
      |energyForm K t u w₁ - energyForm K t u w₂| ≤
        C * ‖Hs.ofMemHs s w₁ hw₁ - Hs.ofMemHs s w₂ hw₂‖ := by
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hbound⟩ :=
    localEnergy_testPair_uniform_hs_bound hd hs hlambda hLambda D U
      hD hDmeas hU hDU δ hδ hsep
  let C : ℝ := ((Λ / 2) + Λ * C₁ * δ ^ (-2 * s) + Λ * C₂ * C₃) * M
  have hΛ : 0 ≤ Λ := le_trans hlambda.le hLambda
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro K hK t u hu hext hutail henergy hlocal htail w₁ w₂ hw₁ hw₂ hz₁ hz₂
  let w : Space d → ℝ := w₁ + (-1 : ℝ) • w₂
  have hw : MemHs s w := hw₁.add s (hw₂.smul s (-1))
  have hz : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 := by
    filter_upwards [hz₁, hz₂] with x h₁ h₂
    simp only [w, Pi.add_apply, Pi.smul_apply, h₁, h₂, smul_eq_mul,
      mul_zero, add_zero]
  have hgraph : Hs.ofMemHs s w hw =
      Hs.ofMemHs s w₁ hw₁ - Hs.ofMemHs s w₂ hw₂ := by
    change Hs.ofMemHs s (w₁ + (-1 : ℝ) • w₂)
      (hw₁.add s (hw₂.smul s (-1))) = _
    rw [Hs.ofMemHs_add s w₁ ((-1 : ℝ) • w₂) hw₁ (hw₂.smul s (-1)),
      Hs.ofMemHs_smul s (-1) w₂ hw₂]
    simp only [neg_one_smul, sub_eq_add_neg]
  have hcoeff :
      (Λ / 2) * (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) +
        Λ * C₁ * δ ^ (-2 * s) * ‖hu.2.1.toLp u‖ +
        Λ * C₂ * (weightedTailNorm s u).toReal * C₃ ≤ C := by
    calc
      _ ≤ (Λ / 2) * M + Λ * C₁ * δ ^ (-2 * s) * M + Λ * C₂ * M * C₃ :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left henergy (by positivity))
            (mul_le_mul_of_nonneg_left hlocal (by positivity)))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left htail (by positivity)) hC₃.le)
      _ = C := by dsimp [C]; ring
  rw [← localEnergy_testPair_difference hd hs hK hlambda hLambda t D U
    hD hDmeas hU hDU δ hδ hsep u w₁ w₂ hu hext hutail hw₁ hw₂ hz₁ hz₂,
    show w₁ + (-1 : ℝ) • w₂ = w from rfl]
  obtain ⟨_, h⟩ := hbound K hK t u w hu hext hutail hw hz
  rw [hgraph] at h
  exact h.trans (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))

/-- Density extension only: convergence on every smooth compactly supported
test implies convergence on every supported Hˢ test, for varying actual
kernels, times and local-energy inputs with a common honest budget.
The limit input's budget is supplied separately. -/
theorem localEnergy_tendsto_of_smooth_tests {d : ℕ} {α s «λ» Λ : ℝ}
    {D : Set (Space d)}
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (hD : IsC1AlphaDomain α D) (hα : α ∈ Ioo 0 1)
    (hb : Bornology.IsBounded D)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (U : Set (Space d)) (hU : MeasurableSet U) (hDU : closure D ⊆ U)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Uᶜ, δ ≤ ‖x - y‖)
    (M : ℝ) (hM : 0 ≤ M)
    (K : ℕ → Kernel d) (Kinf : Kernel d)
    (hK : ∀ n, IsEllipticKernel s «λ» Λ (K n))
    (hKinf : IsEllipticKernel s «λ» Λ Kinf)
    (tn : ℕ → ℝ) (t : ℝ) (un : ℕ → Space d → ℝ) (u : Space d → ℝ)
    (hun : ∀ n, MemLocalEnergy s D U (un n)) (hu : MemLocalEnergy s D U u)
    (hextn : ∀ n, AEMeasurable (un n) ((volume : Measure (Space d)).restrict Uᶜ))
    (hext : AEMeasurable u ((volume : Measure (Space d)).restrict Uᶜ))
    (htailn : ∀ n, weightedTailNorm s (un n) < ⊤)
    (htail : weightedTailNorm s u < ⊤)
    (henergyn : ∀ n, (fractionalEnergy s D U (un n)).toReal ^ (1 / 2 : ℝ) ≤ M)
    (henergy : (fractionalEnergy s D U u).toReal ^ (1 / 2 : ℝ) ≤ M)
    (hlocaln : ∀ n, ‖(hun n).2.1.toLp (un n)‖ ≤ M)
    (hlocal : ‖hu.2.1.toLp u‖ ≤ M)
    (hbudgetn : ∀ n, (weightedTailNorm s (un n)).toReal ≤ M)
    (hbudget : (weightedTailNorm s u).toReal ≤ M)
    (hconv : ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ D →
      Tendsto (fun n => energyForm (K n) (tn n) (un n) φ) atTop
        (𝓝 (energyForm Kinf t u φ))) :
    ∀ (v : Space d → ℝ) (_hv : MemHs s v)
      (_hz : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, v x = 0),
      Tendsto (fun n => energyForm (K n) (tn n) (un n) v) atTop
        (𝓝 (energyForm Kinf t u v)) := by
  obtain ⟨C, hC, hbound⟩ := localEnergy_testPair_uniform_lipschitz hd hs
    hlambda hLambda D U hb hD.1.measurableSet hU hDU δ hδ hsep M hM
  intro v hv hz
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hden : 0 < 4 * C + 1 := by positivity
  obtain ⟨w, hw, hsm, hcomp, hsupport, herr⟩ :=
    smoothCompact_dense_HsZero hd hs hs1 hD hα (HsZero.ofMemHs s D v hv hz)
      (ε / (4 * C + 1)) (div_pos hε hden)
  change ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < ε / (4 * C + 1) at herr
  have hzW : ∀ᵐ x ∂(volume : Measure (Space d)).restrict Dᶜ, w x = 0 := by
    apply (ae_restrict_iff' hD.1.measurableSet.compl).2
    exact Filter.Eventually.of_forall fun x hx => by
      by_contra hn
      exact hx (hsupport (subset_tsupport w hn))
  have hsmall : C * ‖Hs.ofMemHs s w hw - Hs.ofMemHs s v hv‖ < ε / 4 := by
    have hscaled := mul_lt_mul_of_pos_left herr hden
    rw [mul_div_cancel₀ ε hden.ne'] at hscaled
    have hn := norm_nonneg (Hs.ofMemHs s w hw - Hs.ofMemHs s v hv)
    nlinarith only [hscaled, hn]
  have hleft (n : ℕ) :
      |energyForm (K n) (tn n) (un n) v - energyForm (K n) (tn n) (un n) w| < ε / 4 := by
    rw [abs_sub_comm]
    exact (hbound (K n) (hK n) (tn n) (un n) (hun n) (hextn n) (htailn n)
      (henergyn n) (hlocaln n) (hbudgetn n) w v hw hv hzW hz).trans_lt hsmall
  have hright : |energyForm Kinf t u w - energyForm Kinf t u v| < ε / 4 :=
    (hbound Kinf hKinf t u hu hext htail henergy hlocal hbudget w v hw hv hzW hz).trans_lt
      hsmall
  have hmid := (Metric.tendsto_nhds.mp (hconv w hsm hcomp hsupport))
    (ε / 2) (by positivity)
  filter_upwards [hmid] with n hn
  rw [Real.dist_eq] at hn ⊢
  have htriangle :
      |energyForm (K n) (tn n) (un n) v - energyForm Kinf t u v| ≤
        |energyForm (K n) (tn n) (un n) v - energyForm (K n) (tn n) (un n) w| +
        |energyForm (K n) (tn n) (un n) w - energyForm Kinf t u w| +
        |energyForm Kinf t u w - energyForm Kinf t u v| := by
    calc
      _ = |(energyForm (K n) (tn n) (un n) v - energyForm (K n) (tn n) (un n) w) +
          (energyForm (K n) (tn n) (un n) w - energyForm Kinf t u w) +
          (energyForm Kinf t u w - energyForm Kinf t u v)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith only [htriangle, hleft n, hn, hright]

end MathLeanDirichletHeatKernelBounds.Internal
