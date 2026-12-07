/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffEnergyIdentity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import MathLeanDirichletHeatKernelBounds.Internal.Interior.GivenCutoffLevelEnergy

/-! Exact-radius spatial energy lower bound for a nonnegative level truncation. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

variable {d : ℕ}

private theorem level_cutoff_form_monotonicity (κ a b α β : ℝ) :
    (a - b) * (α ^ 2 * levelPositivePart κ a -
      β ^ 2 * levelPositivePart κ b) ≥
    (levelPositivePart κ a - levelPositivePart κ b) *
      (α ^ 2 * levelPositivePart κ a -
        β ^ 2 * levelPositivePart κ b) := by
  by_cases ha : κ ≤ a
  · have hla : levelPositivePart κ a = a - κ := by
      unfold levelPositivePart
      exact max_eq_left (sub_nonneg.mpr ha)
    by_cases hb : κ ≤ b
    · have hlb : levelPositivePart κ b = b - κ := by
        unfold levelPositivePart
        exact max_eq_left (sub_nonneg.mpr hb)
      rw [hla, hlb]
      exact le_of_eq (by ring)
    · have hb' : b ≤ κ := le_of_not_ge hb
      have hlb : levelPositivePart κ b = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr hb')
      rw [hla, hlb]
      have hgap : 0 ≤ κ - b := sub_nonneg.mpr hb'
      have htest : 0 ≤ α ^ 2 * (a - κ) :=
        mul_nonneg (sq_nonneg α) (sub_nonneg.mpr ha)
      nlinarith [mul_nonneg hgap htest]
  · have ha' : a ≤ κ := le_of_not_ge ha
    have hla : levelPositivePart κ a = 0 := by
      unfold levelPositivePart
      exact max_eq_right (sub_nonpos.mpr ha')
    by_cases hb : κ ≤ b
    · have hlb : levelPositivePart κ b = b - κ := by
        unfold levelPositivePart
        exact max_eq_left (sub_nonneg.mpr hb)
      rw [hla, hlb]
      have hgap : a - κ ≤ 0 := sub_nonpos.mpr ha'
      have htest : - (β ^ 2 * (b - κ)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hb))
      have hprod : 0 ≤ (a - κ) * (-(β ^ 2 * (b - κ))) :=
        mul_nonneg_of_nonpos_of_nonpos hgap htest
      nlinarith
    · have hb' : b ≤ κ := le_of_not_ge hb
      have hlb : levelPositivePart κ b = 0 := by
        unfold levelPositivePart
        exact max_eq_right (sub_nonpos.mpr hb')
      rw [hla, hlb]
      exact le_of_eq (by ring)

/-- The original regional function supplies all level data needed by the
reviewed exact-radius cutoff estimate. -/
theorem ballCutoff_level_energy_lower_bound_exactRadius (hd : 0 < d)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x₀ : Space d) (R : ℝ) (hR : 0 < R)
        {lambda Lambda : ℝ} {K : Kernel d}
        (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
        (_hK : IsEllipticKernel s lambda Lambda K)
        (t : ℝ) (u : SpaceTime d → ℝ) (κ : ℝ) (_hκ : 0 ≤ κ),
        MemLocalEnergy s (Metric.ball x₀ R) (Metric.ball x₀ R)
          (fun x => u (t, x)) →
        AEMeasurable (fun y : Space d => u (t, y))
          (volume.restrict (Metric.ball x₀ R)ᶜ) →
        weightedTailNorm s (fun y : Space d => u (t, y)) < ∞ →
        tail s (R / 2) x₀ u t < ∞ →
        let ξ : Space d → ℝ := ballCutoff x₀ R hR
        let v : Space d → ℝ := fun x => levelPositivePart κ (u (t, x))
        Integrable (energyIntegrand K t (fun x => u (t, x))
          (fun x => ξ x ^ 2 * v x)) volume ∧
        Integrable (energyIntegrand K t (fun x => ξ x * v x)
          (fun x => ξ x * v x)) volume ∧
        energyForm K t (fun x => u (t, x))
            (fun x => ξ x ^ 2 * v x) ≥
          energyForm K t (fun x => ξ x * v x)
              (fun x => ξ x * v x) -
            C * Lambda * R ^ (-2 * s) *
              ((∫ x in Metric.ball x₀ R, (v x) ^ 2) +
                R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2) := by
  obtain ⟨C, hC, hbase⟩ :=
    ballCutoff_energy_lower_bound_exactRadius hd hs0 hs1
  refine ⟨C, hC, ?_⟩
  intro x₀ R hR lambda Lambda K hlambda hLambda hK t u κ hκ hu hext
    hweighted htail
  let B : Set (Space d) := Metric.ball x₀ R
  let E : Set (Space d) := Metric.ball x₀ (7 * R / 8)
  let ξ : Space d → ℝ := ballCutoff x₀ R hR
  let uₜ : Space d → ℝ := fun x => u (t, x)
  let uκ : SpaceTime d → ℝ := fun z => levelPositivePart κ (u z)
  let vₜ : Space d → ℝ := fun x => uκ (t, x)
  obtain ⟨huκ, hlevelExt, hweightedκ, htailκ, htailLe⟩ :=
    MathLeanDirichletHeatKernelBounds.Internal.Interior.levelPositivePart_localEnergy_and_tails
      x₀ u t κ hκ hu hext hweighted htail
  have hlevelIdentity := ballCutoff_signed_energy_identity_exactRadius
    hd hs0 hs1 hK hlambda hLambda t x₀ R hR uκ huκ hlevelExt
      hweightedκ htailκ
  have hlevelCutPair : Integrable
      (energyIntegrand K t (fun x => ξ x * vₜ x)
        (fun x => ξ x * vₜ x)) volume := by
    simpa only [ξ, vₜ] using hlevelIdentity.1
  have hlevelRawPair : Integrable
      (energyIntegrand K t vₜ (fun x => ξ x ^ 2 * vₜ x)) volume := by
    simpa only [ξ, vₜ, uκ] using hlevelIdentity.2.1
  have hcutHs : MemHs s (fun x => ξ x * vₜ x) := by
    simpa only [ξ, vₜ, B] using
      (MemLocalEnergy.mul_cutoff_memHs_exactRadius hd hs0 hs1 x₀ R hR huκ)
  have hcutSupport : Function.support (fun x => ξ x * vₜ x) ⊆ E := by
    intro x hx
    have hxsmall : x ∈ Metric.ball x₀ (3 * R / 4) := by
      simpa only [ξ] using ballCutoff_mul_support x₀ R hR vₜ hx
    change dist x x₀ < 7 * R / 8
    have hxsmall' : dist x x₀ < 3 * R / 4 := hxsmall
    linarith only [hxsmall', hR]
  have hE : MeasurableSet E := Metric.isOpen_ball.measurableSet
  let w : HsZero d s E := HsZero.ofMemHs_support s E hE
    (fun x => ξ x * vₜ x) hcutHs hcutSupport
  have hrep : energyTestRep w =ᵐ[volume] (fun x => ξ x * vₜ x) := by
    exact (energyTestRep_spec hE w).1.trans
      (Hs.ofMemHs_ae s (fun x => ξ x * vₜ x) hcutHs)
  have hcutRep : (fun x => ξ x * energyTestRep w x) =ᵐ[volume]
      (fun x => ξ x ^ 2 * vₜ x) := by
    filter_upwards [hrep] with x hx
    have hx' : energyTestRep w x = ξ x * vₜ x := by simpa using hx
    rw [hx']
    ring
  have hcomm := ballCutoff_energy_commutator_exactRadius
    hd hs0 hs1 hK hlambda hLambda t x₀ R hR E hE Subset.rfl
      uₜ hu hext hweighted w
  have hcommRaw : Integrable
      (energyIntegrand K t uₜ (fun x => ξ x * energyTestRep w x)) volume := by
    simpa only [ξ] using hcomm.2.1
  have hpair := ae_pair_of_ae hcutRep hcutRep
  rw [← space_pair_volume_eq_prod] at hpair
  have hrawCongr : energyIntegrand K t uₜ
      (fun x => ξ x * energyTestRep w x) =ᵐ[volume]
      energyIntegrand K t uₜ (fun x => ξ x ^ 2 * vₜ x) := by
    filter_upwards [hpair] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hrawPair : Integrable
      (energyIntegrand K t uₜ (fun x => ξ x ^ 2 * vₜ x)) volume :=
    hcommRaw.congr hrawCongr
  have hpoint : ∀ z : Space d × Space d,
      energyIntegrand K t vₜ (fun x => ξ x ^ 2 * vₜ x) z ≤
        energyIntegrand K t uₜ (fun x => ξ x ^ 2 * vₜ x) z := by
    intro z
    have hscalar := level_cutoff_form_monotonicity κ
      (uₜ z.1) (uₜ z.2) (ξ z.1) (ξ z.2)
    have hkernel : 0 ≤ (K t z.1 z.2).toReal := ENNReal.toReal_nonneg
    change (vₜ z.1 - vₜ z.2) *
          (ξ z.1 ^ 2 * vₜ z.1 - ξ z.2 ^ 2 * vₜ z.2) *
          (K t z.1 z.2).toReal ≤
        (uₜ z.1 - uₜ z.2) *
          (ξ z.1 ^ 2 * vₜ z.1 - ξ z.2 ^ 2 * vₜ z.2) *
          (K t z.1 z.2).toReal
    exact mul_le_mul_of_nonneg_right hscalar hkernel
  have hintegral := integral_mono hlevelRawPair hrawPair hpoint
  have hlevelForm : energyForm K t vₜ (fun x => ξ x ^ 2 * vₜ x) =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand K t vₜ (fun x => ξ x ^ 2 * vₜ x) z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hlevelRawPair]
    rfl
  have horiginalForm : energyForm K t uₜ (fun x => ξ x ^ 2 * vₜ x) =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d,
        energyIntegrand K t uₜ (fun x => ξ x ^ 2 * vₜ x) z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hrawPair]
    rfl
  have hformCompare : energyForm K t vₜ (fun x => ξ x ^ 2 * vₜ x) ≤
      energyForm K t uₜ (fun x => ξ x ^ 2 * vₜ x) := by
    rw [hlevelForm, horiginalForm]
    exact mul_le_mul_of_nonneg_left hintegral (by norm_num)
  have hlevelBound : energyForm K t vₜ (fun x => ξ x ^ 2 * vₜ x) ≥
      energyForm K t (fun x => ξ x * vₜ x) (fun x => ξ x * vₜ x) -
        C * Lambda * R ^ (-2 * s) *
          ((∫ x in B, (vₜ x) ^ 2) +
            R ^ (d : ℝ) * (tail s (R / 2) x₀ uκ t).toReal ^ 2) := by
    simpa only [uₜ, vₜ, ξ, B, uκ] using
      hbase x₀ R hR hlambda hLambda hK t uκ huκ hlevelExt
        hweightedκ htailκ
  have htailReal : (tail s (R / 2) x₀ uκ t).toReal ≤
      (tail s (R / 2) x₀ u t).toReal :=
    ENNReal.toReal_mono htail.ne htailLe
  have htailLevelNonneg : 0 ≤ (tail s (R / 2) x₀ uκ t).toReal :=
    ENNReal.toReal_nonneg
  have htailOriginalNonneg : 0 ≤ (tail s (R / 2) x₀ u t).toReal :=
    ENNReal.toReal_nonneg
  have htailSquare :
      (tail s (R / 2) x₀ uκ t).toReal ^ 2 ≤
        (tail s (R / 2) x₀ u t).toReal ^ 2 := by
    have hdiff : 0 ≤ (tail s (R / 2) x₀ u t).toReal -
        (tail s (R / 2) x₀ uκ t).toReal := sub_nonneg.mpr htailReal
    have hsum : 0 ≤ (tail s (R / 2) x₀ u t).toReal +
        (tail s (R / 2) x₀ uκ t).toReal :=
      add_nonneg htailOriginalNonneg htailLevelNonneg
    have hprod : 0 ≤ ((tail s (R / 2) x₀ u t).toReal -
        (tail s (R / 2) x₀ uκ t).toReal) *
        ((tail s (R / 2) x₀ u t).toReal +
          (tail s (R / 2) x₀ uκ t).toReal) := mul_nonneg hdiff hsum
    nlinarith [hprod]
  have htailMass :
      R ^ (d : ℝ) * (tail s (R / 2) x₀ uκ t).toReal ^ 2 ≤
        R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2 :=
    mul_le_mul_of_nonneg_left htailSquare (Real.rpow_nonneg hR.le _)
  have herrorInner :
      (∫ x in B, (vₜ x) ^ 2) +
          R ^ (d : ℝ) * (tail s (R / 2) x₀ uκ t).toReal ^ 2 ≤
        (∫ x in B, (vₜ x) ^ 2) +
          R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2 :=
    add_le_add le_rfl htailMass
  have hscale : 0 ≤ C * Lambda * R ^ (-2 * s) :=
    mul_nonneg (mul_nonneg hC.le (le_trans hlambda.le hLambda))
      (Real.rpow_nonneg hR.le _)
  have herror :
      C * Lambda * R ^ (-2 * s) *
          ((∫ x in B, (vₜ x) ^ 2) +
            R ^ (d : ℝ) * (tail s (R / 2) x₀ uκ t).toReal ^ 2) ≤
        C * Lambda * R ^ (-2 * s) *
          ((∫ x in B, (vₜ x) ^ 2) +
            R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2) :=
    mul_le_mul_of_nonneg_left herrorInner hscale
  have hfinal : energyForm K t uₜ (fun x => ξ x ^ 2 * vₜ x) ≥
      energyForm K t (fun x => ξ x * vₜ x) (fun x => ξ x * vₜ x) -
        C * Lambda * R ^ (-2 * s) *
          ((∫ x in B, (vₜ x) ^ 2) +
            R ^ (d : ℝ) * (tail s (R / 2) x₀ u t).toReal ^ 2) := by
    linarith only [hformCompare, hlevelBound, herror]
  refine ⟨hrawPair, ?_, ?_⟩
  · simpa only [ξ, vₜ] using hlevelCutPair
  · simpa only [uₜ, vₜ, ξ, B, uκ] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
