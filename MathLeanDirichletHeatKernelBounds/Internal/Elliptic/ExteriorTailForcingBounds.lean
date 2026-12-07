/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.SeparatedTailSource

/-! The exterior forcing is produced from the kernel and the exterior data. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open scoped ENNReal

variable {d : ℕ}

/-- The actual exterior forcing is integrable and bounded by the weighted tail.
The constant is fixed by geometry and the upper ellipticity coefficient before
the kernel, time, and exterior datum are chosen. -/
theorem separated_exterior_tail_forcing_bounds
    (hd : 0 < d) (s lower upper : ℝ) (hs : 0 < s)
    (hlower : 0 < lower) (hlower_upper : lower ≤ upper)
    (D T : Set (Space d)) (hD : Bornology.IsBounded D)
    (hDmeas : MeasurableSet D) (hTmeas : MeasurableSet T)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ Tᶜ, δ ≤ ‖x - y‖) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
      ∀ (t : ℝ) (u : Space d → ℝ),
        AEMeasurable u ((volume : Measure (Space d)).restrict Tᶜ) →
        weightedTailNorm s u < ∞ →
        let F : Space d → ℝ :=
          fun x => 2 * ∫ y in Tᶜ, u y * (K t x y).toReal;
        (∀ x ∈ D, IntegrableOn
          (fun y : Space d => u y * (K t x y).toReal) Tᶜ volume) ∧
        (∀ x ∈ D, |F x| ≤ C * (weightedTailNorm s u).toReal) ∧
        AEMeasurable F ((volume : Measure (Space d)).restrict D) ∧
        MemLp F 2 ((volume : Measure (Space d)).restrict D) ∧
        ((∀ᵐ y ∂((volume : Measure (Space d)).restrict Tᶜ), 0 ≤ u y) →
          ∀ x ∈ D, 0 ≤ F x) := by
  obtain ⟨C₀, hC₀, hTailBound⟩ :=
    separated_exterior_tail_integral_le hd s hs D T hD hTmeas δ hδ hsep
  have hupper0 : 0 ≤ upper := le_trans hlower.le hlower_upper
  have hupperPos : 0 < upper := lt_of_lt_of_le hlower hlower_upper
  let C : ℝ := 2 * upper * C₀
  have hC : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (by norm_num) hupperPos) hC₀
  refine ⟨C, hC, ?_⟩
  intro K hK t u hu htail
  let F : Space d → ℝ := fun x => 2 * ∫ y in Tᶜ, u y * (K t x y).toReal
  change (∀ x ∈ D, IntegrableOn
      (fun y : Space d => u y * (K t x y).toReal) Tᶜ volume) ∧
    (∀ x ∈ D, |F x| ≤ C * (weightedTailNorm s u).toReal) ∧
    AEMeasurable F ((volume : Measure (Space d)).restrict D) ∧
    MemLp F 2 ((volume : Measure (Space d)).restrict D) ∧
    ((∀ᵐ y ∂((volume : Measure (Space d)).restrict Tᶜ), 0 ≤ u y) →
      ∀ x ∈ D, 0 ≤ F x)
  have hKup : ∀ (τ : ℝ) (x y : Space d), x ≠ y →
      K τ x y ≤ ENNReal.ofReal
        (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by
    intro τ x y hxy
    exact (hK.2.2 τ x y hxy).2
  have hKernelInt : ∀ x ∈ D, IntegrableOn
      (fun y : Space d => u y * (K t x y).toReal) Tᶜ volume := by
    intro x hx
    let uST : SpaceTime d → ℝ := fun z => u z.2
    have huST : AEMeasurable (fun y => uST (t, y))
        ((volume : Measure (Space d)).restrict Tᶜ) := by
      simpa only [uST] using hu
    have htailST : weightedTailNorm s (fun y => uST (t, y)) < ∞ := by
      simpa only [uST] using htail
    simpa only [uST] using
      Variational.separatedTailKernel_integrableAt
        hd s hs D T hD hTmeas δ hδ hsep K hK.1 upper hupper0 hKup
        uST t huST htailST x hx
  let w : Space d → ℝ := hu.mk u
  have hw : Measurable w := hu.measurable_mk
  have hKreal : Measurable
      (fun z : Space d × Space d => (K t z.1 z.2).toReal) := by
    exact ENNReal.measurable_toReal.comp
      (hK.1.comp (measurable_const.prodMk
        (measurable_fst.prodMk measurable_snd)))
  have hPairMeas : Measurable
      (fun z : Space d × Space d => w z.2 * (K t z.1 z.2).toReal) :=
    (hw.comp measurable_snd).mul hKreal
  have hIntegralMeas : Measurable (fun x : Space d =>
      ∫ y in Tᶜ, w y * (K t x y).toReal) := by
    exact (hPairMeas.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Space d)).restrict Tᶜ)).measurable
  have hIntegralEq (x : Space d) :
      (∫ y in Tᶜ, u y * (K t x y).toReal) =
        ∫ y in Tᶜ, w y * (K t x y).toReal := by
    apply integral_congr_ae
    filter_upwards [hu.ae_eq_mk] with y hy
    rw [hy]
  have hF_eq : F = fun x => 2 * ∫ y in Tᶜ, w y * (K t x y).toReal := by
    funext x
    simp only [F, hIntegralEq x]
  have hFmeas : Measurable F := by
    rw [hF_eq]
    exact measurable_const.mul hIntegralMeas
  have hFbound : ∀ x ∈ D,
      |F x| ≤ C * (weightedTailNorm s u).toReal := by
    intro x hx
    let f : Space d → ℝ := fun y => u y * (K t x y).toReal
    let g : Space d → ℝ := fun y => |u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)
    have hbase := separated_exterior_tail_integrable hd s hs D T hD hTmeas
      δ hδ hsep u hu htail x hx
    have hkernel : IntegrableOn f Tᶜ volume := by
      simpa only [f] using hKernelInt x hx
    have hpoint : ∀ᵐ y ∂((volume : Measure (Space d)).restrict Tᶜ),
        ‖f y‖ ≤ upper * g y := by
      filter_upwards [ae_restrict_mem hTmeas.compl] with y hy
      have hxy : x ≠ y := by
        intro heq
        have hdistance := hsep x hx y hy
        simp [heq] at hdistance
        linarith
      have hKbound := hKup t x y hxy
      have hden : 0 < ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _
      have hquot : 0 ≤ upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s) :=
        div_nonneg hupper0 hden.le
      have hKfinite : K t x y ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hKbound
      have hreal :=
        (ENNReal.toReal_le_toReal hKfinite ENNReal.ofReal_ne_top).2 hKbound
      rw [ENNReal.toReal_ofReal hquot] at hreal
      have hK0 : 0 ≤ (K t x y).toReal := ENNReal.toReal_nonneg
      change ‖u y * (K t x y).toReal‖ ≤
        upper * (|u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
      calc
        ‖u y * (K t x y).toReal‖ =
            |u y| * (K t x y).toReal := by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK0]
        _ ≤ |u y| *
            (upper / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) :=
          mul_le_mul_of_nonneg_left hreal (abs_nonneg _)
        _ = upper * (|u y| / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) := by ring
    have hnormIntegral :=
      norm_integral_le_integral_norm (μ := volume.restrict Tᶜ) f
    have hmonotone :=
      integral_mono_ae hkernel.norm (hbase.const_mul upper) hpoint
    have htailIntegral := hTailBound u hu htail x hx
    calc
      |F x| = 2 * |∫ y in Tᶜ, f y| := by
        simp only [F, f, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * (upper * (∫ y in Tᶜ, g y)) := by
        have hI : |∫ y in Tᶜ, f y| ≤ upper * (∫ y in Tᶜ, g y) := by
          calc
            |∫ y in Tᶜ, f y| = ‖∫ y in Tᶜ, f y‖ := by
              rw [Real.norm_eq_abs]
            _ ≤ ∫ y in Tᶜ, ‖f y‖ := hnormIntegral
            _ ≤ upper * (∫ y in Tᶜ, g y) := by
              simpa only [integral_const_mul] using hmonotone
        exact mul_le_mul_of_nonneg_left hI (by norm_num)
      _ ≤ 2 * (upper * (C₀ * (weightedTailNorm s u).toReal)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htailIntegral hupper0) (by norm_num)
      _ = C * (weightedTailNorm s u).toReal := by
        dsimp [C]
        ring
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict D) :=
    (isFiniteMeasure_restrict).2 hD.measure_lt_top.ne
  have hFboundAE : ∀ᵐ x ∂((volume : Measure (Space d)).restrict D),
      ‖F x‖ ≤ C * (weightedTailNorm s u).toReal := by
    filter_upwards [ae_restrict_mem hDmeas] with x hx
    simpa only [Real.norm_eq_abs] using hFbound x hx
  have hFstrong : AEStronglyMeasurable F
      ((volume : Measure (Space d)).restrict D) :=
    hFmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hFmem : MemLp F 2 ((volume : Measure (Space d)).restrict D) :=
    MemLp.of_bound hFstrong
      (C * (weightedTailNorm s u).toReal) hFboundAE
  refine ⟨hKernelInt, hFbound, hFmeas.aemeasurable.restrict, hFmem, ?_⟩
  intro huNonneg x hx
  have hIntegrandNonneg :
      0 ≤ᵐ[((volume : Measure (Space d)).restrict Tᶜ)]
        (fun y => u y * (K t x y).toReal) := by
    filter_upwards [huNonneg] with y hy
    exact mul_nonneg hy ENNReal.toReal_nonneg
  have hIntegralNonneg : 0 ≤ ∫ y in Tᶜ, u y * (K t x y).toReal :=
    integral_nonneg_of_ae hIntegrandNonneg
  dsimp [F]
  exact mul_nonneg (by norm_num) hIntegralNonneg

end MathLeanDirichletHeatKernelBounds.Internal
