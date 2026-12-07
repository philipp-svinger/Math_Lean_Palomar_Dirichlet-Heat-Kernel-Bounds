/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.ActiveForcingAbsorption
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.ParabolicSobolev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual energy-class absorption of the mixed forcing
term with its finite-volume active-set gain. No PDE response is assumed. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

private theorem energyForcing_mixed_domination {d : ℕ}
    (Q P : ℝ≥0∞) (I : Set ℝ) (D : Set (Space d))
    (v w : SpaceTime d → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ D)))
    (hw : Measurable w)
    (hvw : ∀ᵐ z ∂volume.restrict (I ×ˢ D), ‖v z‖ ≤ ‖w z‖) :
    mixedLpNorm Q P I D v ≤ mixedLpNorm Q P I univ w := by
  let vm : SpaceTime d → ℝ := hv.mk v
  have hvm : Measurable vm := hv.measurable_mk
  have hnorm : mixedLpNorm Q P I D v = mixedLpNorm Q P I D vm :=
    mixedLpNorm_congr_ae Q P I D hv.ae_eq_mk
  have hdom : ∀ᵐ z ∂volume.restrict (I ×ˢ D), ‖vm z‖ ≤ ‖w z‖ := by
    filter_upwards [hvw, hv.ae_eq_mk] with z hz hzm
    exact (congrArg norm hzm).symm.le.trans hz
  have hlocal : mixedLpNorm Q P I D vm ≤ mixedLpNorm Q P I D w := by
    unfold mixedLpNorm
    apply eLpNorm_mono_eNorm_ae
      (measurable_spatial_eLpNorm P D vm hvm).aestronglyMeasurable
    filter_upwards [ae_slices_of_ae_spacetime_restrict hdom] with t ht
    simpa only [eNorm_eq_self] using
      (eLpNorm_mono_ae
        ((hvm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ht :
        eLpNorm (fun x => vm (t, x)) P (volume.restrict D) ≤
          eLpNorm (fun x => w (t, x)) P (volume.restrict D))
  exact hnorm.le.trans (hlocal.trans
    (mixedLpNorm_mono_space Q P I (subset_univ D) w hw))

private theorem energyForcing_real_absorb
    (K epsilon n a e : ℝ) (hK : 0 < K) (hepsilon : 0 < epsilon)
    (hn : 0 ≤ n) (he : 0 ≤ e)
    (hbound : n ≤ K * (a + Real.sqrt e)) :
    (epsilon / (2 * K ^ 2)) * n ^ 2 ≤ epsilon * (a ^ 2 + e) := by
  have hsq : n ^ 2 ≤ (K * (a + Real.sqrt e)) ^ 2 :=
    pow_le_pow_left₀ hn hbound 2
  have hsqrt := Real.sq_sqrt he
  have hsplit : (a + Real.sqrt e) ^ 2 ≤ 2 * (a ^ 2 + e) := by
    nlinarith only [sq_nonneg (a - Real.sqrt e), hsqrt]
  have hmul := mul_le_mul_of_nonneg_left hsplit (sq_nonneg K)
  have hnorm : n ^ 2 ≤ 2 * K ^ 2 * (a ^ 2 + e) := by
    nlinarith only [hsq, hmul]
  calc
    (epsilon / (2 * K ^ 2)) * n ^ 2 ≤
        (epsilon / (2 * K ^ 2)) * (2 * K ^ 2 * (a ^ 2 + e)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = epsilon * (a ^ 2 + e) := by
      field_simp [ne_of_gt hK]

private theorem energyForcing_energy_absorb
    (K epsilon : ℝ) (hK : 0 < K) (hepsilon : 0 < epsilon)
    (N A E : ℝ≥0∞) (hN : N < ∞) (hA : A < ∞) (hE : E < ∞)
    (hbound : N ≤ ENNReal.ofReal K * (A + E ^ (1 / 2 : ℝ))) :
    ENNReal.ofReal (epsilon / (2 * K ^ 2)) * N ^ 2 ≤
      ENNReal.ofReal epsilon * (A ^ 2 + E) := by
  have hroot : E ^ (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) hE.ne
  have hright : ENNReal.ofReal K * (A + E ^ (1 / 2 : ℝ)) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hA, hroot⟩)
  have hr := ENNReal.toReal_mono hright.ne hbound
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le,
    ENNReal.toReal_add hA.ne hroot.ne, ← ENNReal.toReal_rpow,
    ← Real.sqrt_eq_rpow] at hr
  have hreal := energyForcing_real_absorb K epsilon N.toReal A.toReal E.toReal
    hK hepsilon ENNReal.toReal_nonneg ENNReal.toReal_nonneg hr
  have hepsilon0 : 0 ≤ epsilon / (2 * K ^ 2) := by positivity
  have hENN := ENNReal.ofReal_le_ofReal hreal
  simpa only [ENNReal.ofReal_mul hepsilon0, ENNReal.ofReal_mul hepsilon.le,
    ENNReal.ofReal_add (sq_nonneg A.toReal) ENNReal.toReal_nonneg,
    ENNReal.ofReal_pow ENNReal.toReal_nonneg 2,
    ENNReal.ofReal_toReal hN.ne, ENNReal.ofReal_toReal hA.ne,
    ENNReal.ofReal_toReal hE.ne] using hENN

private theorem energyForcing_coefficient (K epsilon : ℝ)
    (hK : 0 < K) (hepsilon : 0 < epsilon) :
    1 / (4 * (epsilon / (2 * K ^ 2))) ≤ K ^ 2 / epsilon := by
  calc
    1 / (4 * (epsilon / (2 * K ^ 2))) = (K ^ 2 / epsilon) / 2 := by
      field_simp [ne_of_gt hK, ne_of_gt hepsilon]
      ring
    _ ≤ K ^ 2 / epsilon :=
      div_le_self (div_nonneg (sq_nonneg K) hepsilon.le) (by norm_num)

/-- Critical parabolic energy controls the actual forcing integral with the
original mixed source and the finite-volume active-set gain. The coefficient
is chosen uniformly before all exponents, cylinders and functions. -/
theorem mixed_holder_active_set_energy_absorb {d : ℕ} (s : ℝ)
    (hs : 0 < s ∧ s < 1) (hds : 2 * s < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (q r q' r' Q P : ℝ≥0∞)
        [ENNReal.HolderConjugate q q'] [ENNReal.HolderConjugate r r']
        (κ : ℝ) (_hκ : 0 < κ)
        [ENNReal.HolderTriple Q (Q / ENNReal.ofReal (1 + 2 * κ)) q']
        [ENNReal.HolderTriple P (P / ENNReal.ofReal (1 + 2 * κ)) r']
        (_hQ0 : Q ≠ 0) (_hQtop : Q ≠ ∞)
        (_hP0 : P ≠ 0) (_hPtop : P ≠ ∞)
        (_hQ : 2 ≤ Q) (_hP : 2 ≤ P)
        (_hcritical : (d : ℝ) * invExponent P + 2 * s * invExponent Q = (d : ℝ) / 2)
        (I : Set ℝ) (D : Set (Space d))
        (_hI : volume I < ∞) (_hD : volume D < ∞)
        (S : Set (SpaceTime d)) (_hS : MeasurableSet S)
        (f v w : SpaceTime d → ℝ)
        (_hf : AEStronglyMeasurable f (volume.restrict (I ×ˢ D)))
        (_hv : AEStronglyMeasurable v (volume.restrict (I ×ˢ D)))
        (_hw : AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)))
        (_hvw : ∀ᵐ z ∂volume.restrict (I ×ˢ D), ‖v z‖ ≤ ‖w z‖)
        (_hfN : mixedLpNorm q r I D f < ∞)
        (_hwA : mixedLpNorm ∞ 2 I univ w < ∞)
        (_hwE : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) < ∞),
        mixedLpNorm Q P I D v < ∞ ∧
        ∀ epsilon : ℝ, 0 < epsilon →
          (∫⁻ z in I ×ˢ D, ‖f z * S.indicator v z‖ₑ) ≤
            ENNReal.ofReal epsilon *
              ((mixedLpNorm ∞ 2 I univ w) ^ 2 +
                ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))) +
            ENNReal.ofReal (C / epsilon) * (mixedLpNorm q r I D f) ^ 2 *
              (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ) *
                (mixedLpNorm Q P I D
                  (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) := by
  obtain ⟨K, hK, hSobolev⟩ := parabolic_mixed_energy_add s hs hds
  refine ⟨K ^ 2, sq_pos_of_pos hK, ?_⟩
  intro q r q' r' Q P instq instr κ hκ instQ instP
    hQ0 hQtop hP0 hPtop hQ hP hcritical I D hI hD S hS f v w
    hf hv hw hvw hfN hwA hwE
  let wm : SpaceTime d → ℝ := hw.mk w
  have hwm : Measurable wm := hw.measurable_mk
  have hAnorm : mixedLpNorm ∞ 2 I univ w = mixedLpNorm ∞ 2 I univ wm :=
    mixedLpNorm_congr_ae ∞ 2 I univ hw.ae_eq_mk
  have hsections : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => wm (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict hw.ae_eq_mk
  have hEnergyEq :
      (∫⁻ t in I, fractionalEnergy s univ univ (fun x => wm (t, x))) =
        ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x)) := by
    apply lintegral_congr_ae
    filter_upwards [hsections] with t ht
    exact fractionalEnergy_congr_ae s univ univ ht.symm
  have hwAm : mixedLpNorm ∞ 2 I univ wm < ∞ := hAnorm ▸ hwA
  have hwEm : (∫⁻ t in I, fractionalEnergy s univ univ (fun x => wm (t, x))) < ∞ :=
    hEnergyEq.symm ▸ hwE
  have critical := hSobolev Q P hQ hP hcritical I wm hwm hwAm hwEm
  have hwD : w =ᵐ[volume.restrict (I ×ˢ D)] wm :=
    ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono (Subset.refl I) (subset_univ D)) hw.ae_eq_mk
  have hvwm : ∀ᵐ z ∂volume.restrict (I ×ˢ D), ‖v z‖ ≤ ‖wm z‖ := by
    filter_upwards [hvw, hwD] with z hz hzm
    exact hz.trans_eq (congrArg norm hzm)
  have hdom := energyForcing_mixed_domination Q P I D v wm hv hwm hvwm
  have hvN : mixedLpNorm Q P I D v < ∞ := hdom.trans_lt critical.1
  refine ⟨hvN, ?_⟩
  intro epsilon hepsilon
  let N := mixedLpNorm Q P I D v
  let A := mixedLpNorm ∞ 2 I univ w
  let E := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => w (t, x))
  have henergyBound : N ≤ ENNReal.ofReal K * (A + E ^ (1 / 2 : ℝ)) := by
    have hb := hdom.trans critical.2
    rw [← hAnorm, hEnergyEq] at hb
    exact hb
  have hepsilon0 : 0 < epsilon / (2 * K ^ 2) := by positivity
  have hYoung := mixed_holder_active_set_absorb q r q' r' Q P κ hκ
    hQ0 hQtop hP0 hPtop I D hI hD S hS f v hf hv hfN hvN
    (epsilon / (2 * K ^ 2)) hepsilon0
  have hfirst := energyForcing_energy_absorb K epsilon hK hepsilon N A E
    hvN hwA hwE henergyBound
  have hcoeff := ENNReal.ofReal_le_ofReal (energyForcing_coefficient K epsilon hK hepsilon)
  have hsecond :
      ENNReal.ofReal (1 / (4 * (epsilon / (2 * K ^ 2)))) *
          (mixedLpNorm q r I D f) ^ 2 *
            (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ) *
              (mixedLpNorm Q P I D (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) ≤
      ENNReal.ofReal (K ^ 2 / epsilon) * (mixedLpNorm q r I D f) ^ 2 *
        (volume D ^ (1 / P.toReal) * volume I ^ (1 / Q.toReal)) ^ (2 * κ) *
          (mixedLpNorm Q P I D (S.indicator (fun _ => (1 : ℝ)))) ^ (2 * (1 + κ)) :=
    mul_le_mul' (mul_le_mul' (mul_le_mul' hcoeff le_rfl) le_rfl) le_rfl
  exact hYoung.trans (add_le_add hfirst hsecond)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
