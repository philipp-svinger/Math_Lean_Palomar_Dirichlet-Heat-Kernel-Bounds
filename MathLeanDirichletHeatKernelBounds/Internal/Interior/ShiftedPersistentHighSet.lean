/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PersistentHighSetPositivity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.AffineTailAE
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Translation of the unit persistent-high-set estimate to an arbitrary
terminal time, retaining only the original weak-solution and tail data. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem timeAffine_unit_preimage_Ioo (b s lo : ℝ) :
    timeAffine b 1 s (by norm_num : 0 < (1 : ℝ)) ⁻¹' Ioo (b + lo) b =
      Ioo lo 0 := by
  rw [timeAffine_preimage_Ioo]
  simp [timeAffine_symm_apply, Real.one_rpow]

/-- The persistent-high-set positivity estimate translated to any terminal
time `b`. The constants depend only on the equation data and precede all
time, exponent, height, kernel, and solution data. -/
theorem publicWeak_timeTranslated_unit_persistent_highSet_positivity_exists
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ kappa beta : ℝ, 0 < kappa ∧ kappa ≤ 1 / 2 ∧ 2 < beta ∧
      ∀ p : ℝ≥0∞, 2 ≤ p →
      ∀ a b alpha H : ℝ, 0 < b - a → b - a ≤ 1 →
        0 < alpha → alpha ≤ 1 → 0 < H →
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ u : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo a b) (Metric.ball (0 : Space d) 2)
          u (fun _ => 0) →
        tailTimeNorm p (Ioo a b) s 1 (0 : Space d) u < ∞ →
        (∀ᵐ z ∂volume.restrict
          (Ioo a b ×ˢ Metric.ball (0 : Space d) 2), 0 ≤ u z) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          alpha * (volume : Measure (Space d)).real
              (Metric.ball (0 : Space d) 1) ≤
            (volume : Measure (Space d)).real
              (Metric.ball (0 : Space d) 1 ∩ {x | H ≤ u (t, x)})) →
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          tail s 1 (0 : Space d) (fun z => negativePart (u z)) t ≤
            ENNReal.ofReal ((kappa * alpha * (b - a) ^ beta) * H)) →
        ∀ᵐ z ∂volume.restrict
          (Ioo (b - (b - a) * (1 / 2 : ℝ) ^ (2 * s)) b ×ˢ
            Metric.ball (0 : Space d) (1 / 2)),
          ((kappa * alpha * (b - a) ^ beta) * H) / 2 ≤ u z := by
  obtain ⟨kappa, beta, hkappa, hkappa1, hbeta, hUnit⟩ :=
    publicWeak_unit_persistent_highSet_positivity_exists
      hd hs0 hs1 lambda Lambda hlambda hLambda
  refine ⟨kappa, beta, hkappa, hkappa1, hbeta, ?_⟩
  intro p hp a b alpha H hab hwidth halpha halpha1 hH K hK u hu htail hNonneg
    hHigh hTailMinus
  let width : ℝ := b - a
  let I : Set ℝ := Ioo a b
  let J : Set ℝ := Ioo (-width) 0
  let B2 : Set (Space d) := Metric.ball (0 : Space d) 2
  let B1 : Set (Space d) := Metric.ball (0 : Space d) 1
  let Bhalf : Set (Space d) := Metric.ball (0 : Space d) (1 / 2)
  have hwidthPos : 0 < width := by dsimp [width]; exact hab
  have hwidthLe : width ≤ 1 := by dsimp [width]; exact hwidth
  have hOnePos : 0 < (1 : ℝ) := by norm_num
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let P : SpaceTime d ≃ₜ SpaceTime d :=
    spacetimeAffine b (0 : Space d) 1 s hOnePos O
  let Kunit : Kernel d :=
    rescaleKernel K s b (0 : Space d) 1 hOnePos O
  let uUnit : SpaceTime d → ℝ := fun z => u (P z)
  have hIpre :
      timeAffine b 1 s hOnePos ⁻¹' I = J := by
    dsimp [I, J, width]
    simpa only [show b + (-(b - a)) = a by ring] using
      (timeAffine_unit_preimage_Ioo b s (-(b - a)))
  have hBpre :
      spatialAffine (0 : Space d) 1 hOnePos O ⁻¹' B2 = B2 := by
    have h := spatialAffine_preimage_ball
      (0 : Space d) 1 hOnePos O (0 : Space d) 2
    simpa [B2, O, spatialAffine_apply] using h
  have hpreProd (A : Set ℝ) (D : Set (Space d)) :
      P ⁻¹' (A ×ˢ D) =
        (timeAffine b 1 s hOnePos ⁻¹' A) ×ˢ
          (spatialAffine (0 : Space d) 1 hOnePos O ⁻¹' D) := by
    ext z
    rcases z with ⟨t, x⟩
    rfl
  have hpreDomain : P ⁻¹' (I ×ˢ B2) = J ×ˢ B2 := by
    rw [hpreProd, hIpre, hBpre]
  have hKunit : IsEllipticKernel s lambda Lambda Kunit := by
    exact IsEllipticKernel.rescale hK b (0 : Space d) 1 hOnePos O
  have hweakRaw := IsWeakSolution.rescale hd s hs0 K I B2 u (fun _ => 0)
    hu b (0 : Space d) 1 1 hOnePos (by norm_num) O
  have hweakUnit : IsWeakSolution s Kunit J B2 uUnit (fun _ => 0) := by
    change IsWeakSolution s Kunit (timeAffine b 1 s hOnePos ⁻¹' I)
      (spatialAffine (0 : Space d) 1 hOnePos O ⁻¹' B2)
      (fun z => (1 : ℝ)⁻¹ * u (P z))
      (fun _ => ((1 : ℝ) ^ (2 * s) / 1) * (0 : ℝ)) at hweakRaw
    rw [hIpre, hBpre] at hweakRaw
    simpa only [uUnit, inv_one, one_mul, Real.one_rpow, div_one, mul_zero] using hweakRaw
  have hPpoint (t : ℝ) (x : Space d) :
      P (t, x) = (timeAffine b 1 s hOnePos t, x) := by
    simp [P, O, spacetimeAffine, spatialAffine_apply]
  have hHighPull := timeAffine_ae_pull b 1 s hOnePos I hHigh
  have hHighUnit : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
      alpha * (volume : Measure (Space d)).real B1 ≤
        (volume : Measure (Space d)).real
          (B1 ∩ {x | H ≤ uUnit (t, x)}) := by
    have hHighPull' : ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
        alpha * (volume : Measure (Space d)).real B1 ≤
          (volume : Measure (Space d)).real
            (B1 ∩ {x | H ≤ u (timeAffine b 1 s hOnePos t, x)}) := by
      simpa only [I, B1, hIpre] using hHighPull
    have hset (t : ℝ) :
        B1 ∩ {x | H ≤ u (timeAffine b 1 s hOnePos t, x)} =
          B1 ∩ {x | H ≤ uUnit (t, x)} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B1, uUnit]
      rw [hPpoint t x]
    filter_upwards [hHighPull'] with t ht
    rw [← hset t]
    exact ht
  let μcyl : Measure (SpaceTime d) :=
    (volume : Measure (SpaceTime d)).restrict (I ×ˢ Set.univ)
  let huAE : AEMeasurable u μcyl := hu.2.2.2.1.aemeasurable
  let v : SpaceTime d → ℝ := huAE.mk u
  have hv : Measurable v := huAE.measurable_mk
  have huv : u =ᵐ[μcyl] v := huAE.ae_eq_mk
  have hvNeg : Measurable (fun z => negativePart (v z)) := by
    change Measurable (fun z => max (-v z) 0)
    exact (measurable_neg.comp hv).max measurable_const
  have huvNeg :
      (fun z => negativePart (u z)) =ᵐ[μcyl]
        (fun z => negativePart (v z)) := by
    filter_upwards [huv] with z hz
    simp [negativePart, hz]
  have hAffineU := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 p I measurableSet_Ioo u v huv hv
    b (0 : Space d) 1 hOnePos O (0 : Space d) 1 (by norm_num)
  have hNormUnit : tailTimeNorm p J s 1 (0 : Space d) uUnit =
      tailTimeNorm p I s 1 (0 : Space d) u := by
    simpa [J, uUnit, P, O, hIpre, Real.one_rpow] using hAffineU.2
  have htailUnit : tailTimeNorm p J s 1 (0 : Space d) uUnit < ∞ := by
    rw [hNormUnit]
    exact htail
  have hAffineNeg := tailTimeNorm_spacetimeAffine_of_ae_eq_measurable
    hd hs0 p I measurableSet_Ioo
    (fun z => negativePart (u z)) (fun z => negativePart (v z))
    huvNeg hvNeg b (0 : Space d) 1 hOnePos O (0 : Space d) 1 (by norm_num)
  have hNegTailEq :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
        tail s 1 (0 : Space d) (fun z => negativePart (uUnit z)) t =
          tail s 1 (0 : Space d) (fun z => negativePart (u z))
            (timeAffine b 1 s hOnePos t) := by
    simpa [J, uUnit, P, O, hIpre, Real.one_rpow] using hAffineNeg.1
  have hTailMinusPull := timeAffine_ae_pull b 1 s hOnePos I hTailMinus
  have hTailMinusAtUnit :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
        tail s 1 (0 : Space d) (fun z => negativePart (u z))
            (timeAffine b 1 s hOnePos t) ≤
          ENNReal.ofReal ((kappa * alpha * width ^ beta) * H) := by
    simpa only [I, hIpre] using hTailMinusPull
  have hTailMinusUnit :
      ∀ᵐ t ∂(volume : Measure ℝ).restrict J,
        tail s 1 (0 : Space d) (fun z => negativePart (uUnit z)) t ≤
          ENNReal.ofReal ((kappa * alpha * width ^ beta) * H) := by
    filter_upwards [hNegTailEq, hTailMinusAtUnit] with t heq hbound
    rw [heq]
    exact hbound
  have hNonnegPull := spacetimeAffine_ae_pull b (0 : Space d) 1 s
    hOnePos O (I ×ˢ B2) hNonneg
  have hNonnegUnit : ∀ᵐ z ∂volume.restrict (J ×ˢ B2), 0 ≤ uUnit z := by
    simpa only [hpreDomain, uUnit, P] using hNonnegPull
  have hUnit := hUnit p hp width alpha H hwidthPos hwidthLe halpha halpha1 hH
    Kunit hKunit uUnit hweakUnit htailUnit hNonnegUnit hTailMinusUnit hHighUnit
  let q : ℝ := (1 / 2 : ℝ) ^ (2 * s)
  let Jout : Set ℝ := Ioo (-width * q) 0
  let Qout : Set (SpaceTime d) :=
    Ioo (b - width * q) b ×ˢ Bhalf
  have hTimeOut :
      timeAffine b 1 s hOnePos ⁻¹' Ioo (b - width * q) b = Jout := by
    simpa only [Jout, width, q, sub_eq_add_neg, neg_mul] using
      (timeAffine_unit_preimage_Ioo b s (-width * q))
  have hBhalf :
      spatialAffine (0 : Space d) 1 hOnePos O ⁻¹' Bhalf = Bhalf := by
    have h := spatialAffine_preimage_ball
      (0 : Space d) 1 hOnePos O (0 : Space d) (1 / 2 : ℝ)
    simpa [Bhalf, O, spatialAffine_apply] using h
  have hpreQout : P ⁻¹' Qout = Jout ×ˢ Bhalf := by
    dsimp only [Qout]
    rw [hpreProd, hTimeOut, hBhalf]
  have hUnitOnPreimage :
      ∀ᵐ z ∂volume.restrict (P ⁻¹' Qout),
        ((kappa * alpha * width ^ beta) * H) / 2 ≤ uUnit z := by
    simpa only [hpreQout] using hUnit
  have hPushed := spacetimeAffine_ae_push b (0 : Space d) 1 s
    hOnePos O Qout hUnitOnPreimage
  have hFinal :
      ∀ᵐ z ∂volume.restrict Qout,
        ((kappa * alpha * width ^ beta) * H) / 2 ≤ u z := by
    filter_upwards [hPushed] with z hz
    change ((kappa * alpha * width ^ beta) * H) / 2 ≤ u (P (P.symm z)) at hz
    rw [P.apply_symm_apply] at hz
    exact hz
  simpa [Qout, Bhalf, width, q] using hFinal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
