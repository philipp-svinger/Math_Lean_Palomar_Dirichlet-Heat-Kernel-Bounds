/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyForm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The half-normalized bilinear energy bound for a signed kernel difference. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set

/-- Pointwise kernel closeness in the elliptic weight gives the same
Cauchy–Schwarz bound on the actual interaction region of a supported test. -/
theorem energyForm_kernel_difference_abs_le_on_interaction {d : ℕ} (hd : 0 < d)
    {s lower upper γ : ℝ} {K₁ K₂ : Kernel d}
    (hK₁ : IsEllipticKernel s lower upper K₁) (hK₂ : IsEllipticKernel s lower upper K₂)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hγ : 0 ≤ γ) (t : ℝ)
    (hclose : ∀ x y : Space d, x ≠ y →
      |(K₁ t x y).toReal - (K₂ t x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
    (D : Set (Space d)) (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w)
    (hwzero : w =ᵐ[volume.restrict Dᶜ] 0) :
    |energyForm K₁ t v w - energyForm K₂ t v w| ≤ (γ / 2) *
      (fractionalEnergy s D univ v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s univ univ w).toReal ^ (1 / 2 : ℝ) := by
  let μ : Measure (Space d × Space d) := volume.restrict (energyInteraction D univ)
  let f := energyIntegrand K₁ t v w
  let g := energyIntegrand K₂ t v w
  let V := gagliardoDifference s v
  let W := gagliardoDifference s w
  have hf : Integrable f μ :=
    (energyIntegrand_integrable hd hK₁ hlower hupper t v w hv hw).integrableOn
  have hg : Integrable g μ :=
    (energyIntegrand_integrable hd hK₂ hlower hupper t v w hv hw).integrableOn
  have hV : MemLp V 2 μ := (((memHs_iff_memLp_gagliardo s v).1 hv).2).mono_measure
    Measure.restrict_le_self
  have hW : MemLp W 2 μ := (((memHs_iff_memLp_gagliardo s w).1 hw).2).mono_measure
    Measure.restrict_le_self
  have hmaj : Integrable (fun z => γ * |V z * W z|) μ := (hV.integrable_mul hW).abs.const_mul γ
  have hpoint (z : Space d × Space d) : |f z - g z| ≤ γ * |V z * W z| := by
    rcases z with ⟨x, y⟩
    by_cases hxy : x = y
    · subst y
      simp [f, g, V, W, energyIntegrand, gagliardoDifference]
    · have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      let a : ℝ := ‖x - y‖ ^ ((d : ℝ) / 2 + s)
      have ha : 0 < a := Real.rpow_pos_of_pos hn _
      have hpow : ‖x - y‖ ^ ((d : ℝ) + 2 * s) = a ^ 2 := by
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]
        congr 1
        ring
      have hweight : |(K₁ t x y).toReal - (K₂ t x y).toReal| * a ^ 2 ≤ γ := by
        apply (le_div_iff₀ (sq_pos_of_pos ha)).mp
        simpa only [hpow] using hclose x y hxy
      have hid : (v x - v y) * (w x - w y) = V (x, y) * W (x, y) * a ^ 2 := by
        change (v x - v y) * (w x - w y) = ((v x - v y) / a) * ((w x - w y) / a) * a ^ 2
        field_simp
      change |(v x - v y) * (w x - w y) * (K₁ t x y).toReal -
        (v x - v y) * (w x - w y) * (K₂ t x y).toReal| ≤ _
      rw [← mul_sub, hid, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a)]
      calc
        _ = |V (x, y) * W (x, y)| * (|(K₁ t x y).toReal - (K₂ t x y).toReal| * a ^ 2) := by ring
        _ ≤ |V (x, y) * W (x, y)| * γ :=
          mul_le_mul_of_nonneg_left hweight (abs_nonneg _)
        _ = _ := mul_comm _ _
  have hV' : MemLp V (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hV
  have hW' : MemLp W (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hW
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (p := (2 : ℝ)) (q := (2 : ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hV' hW'
  have hprod : (∫ z, |V z * W z| ∂μ) ≤
      (fractionalEnergy s D univ v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s univ univ w).toReal ^ (1 / 2 : ℝ) := by
    simp only [Real.norm_eq_abs] at hCS
    simp_rw [Real.rpow_two, sq_abs] at hCS
    rw [integral_gagliardo_localInteraction_sq s D univ v hV,
      integral_gagliardo_localInteraction_sq s D univ w hW] at hCS
    have hwEnergy := ENNReal.toReal_mono hw.2.ne
      (fractionalEnergy_mono s w (subset_univ D) (Subset.rfl (s := (univ : Set (Space d)))))
    calc
      _ ≤ (fractionalEnergy s D univ v).toReal ^ (1 / 2 : ℝ) *
          (fractionalEnergy s D univ w).toReal ^ (1 / 2 : ℝ) := by
        simpa only [abs_mul] using hCS
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ENNReal.toReal_nonneg hwEnergy (by norm_num))
        (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  have hpair (K : Kernel d) :
      (∫ z, energyIntegrand K t v w z) = ∫ z, energyIntegrand K t v w z ∂μ := by
    simpa only [univ_prod_univ, Measure.restrict_univ] using
      localEnergy_near_ambient_eq_interaction K t D univ v w hwzero
  rw [energyForm_eq_productIntegral hd hK₁ hlower hupper t v w hv hw,
    energyForm_eq_productIntegral hd hK₂ hlower hupper t v w hv hw,
    hpair K₁, hpair K₂, ← mul_sub, ← integral_sub hf hg, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hmon := integral_mono_ae (hf.sub hg).abs hmaj (Filter.Eventually.of_forall hpoint)
  rw [integral_const_mul] at hmon
  calc
    _ ≤ (1 / 2 : ℝ) * ∫ z, |f z - g z| ∂μ :=
      mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (γ * ∫ z, |V z * W z| ∂μ) :=
      mul_le_mul_of_nonneg_left hmon (by norm_num)
    _ = (γ / 2) * ∫ z, |V z * W z| ∂μ := by ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hprod (div_nonneg hγ (by norm_num))

/-- Global Cauchy–Schwarz bound for the signed difference of two public forms. -/
theorem energyForm_kernel_difference_abs_le {d : ℕ} (hd : 0 < d)
    {s lower upper γ : ℝ} {K₁ K₂ : Kernel d}
    (hK₁ : IsEllipticKernel s lower upper K₁) (hK₂ : IsEllipticKernel s lower upper K₂)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hγ : 0 ≤ γ) (t : ℝ)
    (hclose : ∀ x y : Space d, x ≠ y →
      |(K₁ t x y).toReal - (K₂ t x y).toReal| ≤ γ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
    (v w : Space d → ℝ) (hv : MemHs s v) (hw : MemHs s w) :
    |energyForm K₁ t v w - energyForm K₂ t v w| ≤ (γ / 2) *
      (fractionalEnergy s univ univ v).toReal ^ (1 / 2 : ℝ) *
      (fractionalEnergy s univ univ w).toReal ^ (1 / 2 : ℝ) := by
  apply energyForm_kernel_difference_abs_le_on_interaction hd hK₁ hK₂ hlower hupper
    hγ t hclose univ v w hv hw
  simp [Filter.EventuallyEq]

end MathLeanDirichletHeatKernelBounds.Internal
