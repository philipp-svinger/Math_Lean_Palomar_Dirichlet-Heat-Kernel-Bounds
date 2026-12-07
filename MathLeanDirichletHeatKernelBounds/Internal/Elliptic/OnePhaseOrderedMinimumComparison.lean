/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.OrderedExterior
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Comparison of actual one-phase minima with strictly ordered exterior data.
All four lattice energies are integrated only on the active interaction set.
The strict exterior hypothesis is retained, since equal exterior data need not
give uniqueness for the nonconvex phase functional. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open Variational
open scoped ENNReal

private theorem orderedMinimum_min_formula (a b : ℝ) :
    a - positivePart (a - b) = min a b := by
  by_cases hab : a ≤ b
  · rw [positivePart, max_eq_right (sub_nonpos.mpr hab), min_eq_left hab, sub_zero]
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    rw [positivePart, max_eq_left (sub_nonneg.mpr hba), min_eq_right hba]
    ring

private theorem orderedMinimum_max_formula (a b : ℝ) :
    b + positivePart (a - b) = max a b := by
  by_cases hab : a ≤ b
  · rw [positivePart, max_eq_right (sub_nonpos.mpr hab), max_eq_right hab, add_zero]
  · have hba : b ≤ a := (lt_of_not_ge hab).le
    rw [positivePart, max_eq_left (sub_nonneg.mpr hba), max_eq_left hba]
    ring

private theorem orderedMinimum_scalar_defect (a b c d k : ℝ) :
    (a - c) ^ 2 * k + (b - d) ^ 2 * k -
        (min a b - min c d) ^ 2 * k - (max a b - max c d) ^ 2 * k =
      2 * (positivePart (a - b) * positivePart (d - c) +
        positivePart (b - a) * positivePart (c - d)) * k := by
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · simp only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd,
      positivePart, max_eq_right (sub_nonpos.mpr hab),
      max_eq_left (sub_nonneg.mpr hab), max_eq_right (sub_nonpos.mpr hcd),
      max_eq_left (sub_nonneg.mpr hcd)]
    ring
  · simp only [min_eq_left hab, max_eq_right hab, min_eq_right hdc, max_eq_left hdc,
      positivePart, max_eq_right (sub_nonpos.mpr hab),
      max_eq_left (sub_nonneg.mpr hab), max_eq_right (sub_nonpos.mpr hdc),
      max_eq_left (sub_nonneg.mpr hdc)]
    ring
  · simp only [min_eq_right hba, max_eq_left hba, min_eq_left hcd, max_eq_right hcd,
      positivePart, max_eq_right (sub_nonpos.mpr hba),
      max_eq_left (sub_nonneg.mpr hba), max_eq_right (sub_nonpos.mpr hcd),
      max_eq_left (sub_nonneg.mpr hcd)]
    ring
  · simp only [min_eq_right hba, max_eq_left hba, min_eq_right hdc, max_eq_left hdc,
      positivePart, max_eq_right (sub_nonpos.mpr hba),
      max_eq_left (sub_nonneg.mpr hba), max_eq_right (sub_nonpos.mpr hdc),
      max_eq_left (sub_nonneg.mpr hdc)]
    ring

private theorem orderedMinimum_phase_sum {d : ℕ}
    (D : Set (Space d)) (hD : MeasurableSet D) (hDfinite : volume D < ⊤)
    (u v lo hi : Space d → ℝ)
    (hv : AEMeasurable v (volume : Measure (Space d)))
    (hlo : lo =ᵐ[volume] (fun x => min (u x) (v x)))
    (hhi : hi =ᵐ[volume] (fun x => max (u x) (v x))) :
    (volume (D ∩ {x | 0 < lo x})).toReal +
        (volume (D ∩ {x | 0 < hi x})).toReal =
      (volume (D ∩ {x | 0 < u x})).toReal +
        (volume (D ∩ {x | 0 < v x})).toReal := by
  have hlomeasure : volume (D ∩ {x | 0 < lo x}) =
      volume (D ∩ {x | 0 < min (u x) (v x)}) := by
    apply measure_congr
    filter_upwards [hlo] with x hx
    simp only [mem_inter_iff, mem_ofPred_eq, hx]
  have hhimeasure : volume (D ∩ {x | 0 < hi x}) =
      volume (D ∩ {x | 0 < max (u x) (v x)}) := by
    apply measure_congr
    filter_upwards [hhi] with x hx
    simp only [mem_inter_iff, mem_ofPred_eq, hx]
  have hminset : (D ∩ {x | 0 < min (u x) (v x)}) =
      (D ∩ {x | 0 < u x}) ∩ (D ∩ {x | 0 < v x}) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, lt_min_iff]
    tauto
  have hmaxset : (D ∩ {x | 0 < max (u x) (v x)}) =
      (D ∩ {x | 0 < u x}) ∪ (D ∩ {x | 0 < v x}) := by
    ext x
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, lt_max_iff]
    tauto
  have hnv : NullMeasurableSet (D ∩ {x | 0 < v x}) (volume : Measure (Space d)) :=
    hD.nullMeasurableSet.inter (nullMeasurableSet_lt aemeasurable_const hv)
  have hextended : volume (D ∩ {x | 0 < hi x}) + volume (D ∩ {x | 0 < lo x}) =
      volume (D ∩ {x | 0 < u x}) + volume (D ∩ {x | 0 < v x}) := by
    rw [hhimeasure, hlomeasure, hmaxset, hminset]
    exact measure_union_add_inter₀ _ hnv
  have hfinite (f : Space d → ℝ) : volume (D ∩ {x | 0 < f x}) ≠ ⊤ :=
    ne_top_of_le_ne_top hDfinite.ne (measure_mono inter_subset_left)
  have hreal := congrArg ENNReal.toReal hextended
  rw [ENNReal.toReal_add (hfinite hi) (hfinite lo),
    ENNReal.toReal_add (hfinite u) (hfinite v)] at hreal
  linarith only [hreal]

/-- Actual one-phase minima with ordered exterior traces are ordered globally
provided the exterior order is strict on a set of positive measure. The
functional is the literal unhalved active energy plus M times positive-phase
volume. No global Hs/L2 condition is imposed on either profile. -/
theorem onePhase_interactionLift_minimizers_ordered_of_strict_exterior
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (_hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (M : ℝ) (_hM : 0 ≤ M) (u v : InteractionLift d s D)
    (huMinimum : ∀ z : InteractionLift d s D,
      (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ a in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t z z a) +
          M * (volume (D ∩ {x | 0 < z x})).toReal)
    (hvMinimum : ∀ z : InteractionLift d s D,
      (z : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (v : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal ≤
        (∫ a in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t z z a) +
          M * (volume (D ∩ {x | 0 < z x})).toReal)
    (hext : ∀ᵐ x ∂volume.restrict Dᶜ, u x ≤ v x)
    (hstrict : 0 < (volume : Measure (Space d)) (Dᶜ ∩ {x | u x < v x})) :
    ∀ᵐ x ∂(volume : Measure (Space d)), u x ≤ v x := by
  classical
  let A : Set (Space d × Space d) := (Dᶜ ×ˢ Dᶜ)ᶜ
  let μ : Measure (Space d × Space d) := volume.restrict A
  let p : Space d → ℝ := fun x => positivePart (u x - v x)
  let q : Space d → ℝ := fun x => positivePart (v x - u x)
  obtain ⟨P, hP⟩ := orderedExterior_positivePart_memHsZero s D hD.measurableSet
    (u : Space d → ℝ) (v : Space d → ℝ) u.localEnergy v.localEnergy hext
  have hnegL2 : Hs.toL2 s ((-P : HsZero d s D) : Hs d s) =
      -(Hs.toL2 s (P : Hs d s)) := by
    change Hs.toL2CLM s (-(P : Hs d s)) = -(Hs.toL2CLM s (P : Hs d s))
    exact map_neg (Hs.toL2CLM s) (P : Hs d s)
  have hnegP : (Hs.toL2 s ((-P : HsZero d s D) : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => -positivePart (u x - v x)) := by
    rw [hnegL2]
    filter_upwards [Lp.coeFn_neg (Hs.toL2 s (P : Hs d s)), hP] with x hn hx
    simpa only [Pi.neg_apply, hx] using hn
  obtain ⟨hloExt, hloLocal, hloTail⟩ :=
    interactionLift_add_HsZero_admissible hd hs0 D hD hb u (-P)
  obtain ⟨hhiExt, hhiLocal, hhiTail⟩ :=
    interactionLift_add_HsZero_admissible hd hs0 D hD hb v P
  let lo : InteractionLift d s D :=
    ⟨(fun x => u x + Hs.toL2 s ((-P : HsZero d s D) : Hs d s) x), hloLocal, hloTail⟩
  let hi : InteractionLift d s D :=
    ⟨(fun x => v x + Hs.toL2 s (P : Hs d s) x), hhiLocal, hhiTail⟩
  have hloRep : (lo : Space d → ℝ) =ᵐ[volume] (fun x => min (u x) (v x)) := by
    filter_upwards [hnegP] with x hx
    change u x + Hs.toL2 s ((-P : HsZero d s D) : Hs d s) x = _
    rw [hx]
    simpa only [sub_eq_add_neg] using orderedMinimum_min_formula (u x) (v x)
  have hhiRep : (hi : Space d → ℝ) =ᵐ[volume] (fun x => max (u x) (v x)) := by
    filter_upwards [hP] with x hx
    change v x + Hs.toL2 s (P : Hs d s) x = _
    rw [hx]
    exact orderedMinimum_max_formula (u x) (v x)
  have huI : Integrable (energyIntegrand K t u u) μ :=
    interactionLift_activeEnergy_integrable hd hK hlower hupper t D hD.measurableSet u
  have hvI : Integrable (energyIntegrand K t v v) μ :=
    interactionLift_activeEnergy_integrable hd hK hlower hupper t D hD.measurableSet v
  have hloI : Integrable (energyIntegrand K t lo lo) μ :=
    interactionLift_activeEnergy_integrable hd hK hlower hupper t D hD.measurableSet lo
  have hhiI : Integrable (energyIntegrand K t hi hi) μ :=
    interactionLift_activeEnergy_integrable hd hK hlower hupper t D hD.measurableSet hi
  let F : Space d × Space d → ℝ := fun z =>
    energyIntegrand K t u u z + energyIntegrand K t v v z -
      energyIntegrand K t lo lo z - energyIntegrand K t hi hi z
  have hFI : Integrable F μ := ((huI.add hvI).sub hloI).sub hhiI
  have hloPair := ae_pair_of_ae hloRep hloRep
  have hhiPair := ae_pair_of_ae hhiRep hhiRep
  rw [← space_pair_volume_eq_prod] at hloPair hhiPair
  have hdefect : F =ᵐ[μ] (fun z =>
      2 * (p z.1 * q z.2 + q z.1 * p z.2) * (K t z.1 z.2).toReal) := by
    filter_upwards [ae_restrict_of_ae hloPair, ae_restrict_of_ae hhiPair] with z hl hh
    change (u z.1 - u z.2) * (u z.1 - u z.2) * (K t z.1 z.2).toReal +
      (v z.1 - v z.2) * (v z.1 - v z.2) * (K t z.1 z.2).toReal -
      (lo z.1 - lo z.2) * (lo z.1 - lo z.2) * (K t z.1 z.2).toReal -
      (hi z.1 - hi z.2) * (hi z.1 - hi z.2) * (K t z.1 z.2).toReal =
      2 * (positivePart (u z.1 - v z.1) * positivePart (v z.2 - u z.2) +
        positivePart (v z.1 - u z.1) * positivePart (u z.2 - v z.2)) *
        (K t z.1 z.2).toReal
    rw [hl.1, hl.2, hh.1, hh.2]
    convert orderedMinimum_scalar_defect (u z.1) (v z.1) (u z.2) (v z.2)
      (K t z.1 z.2).toReal using 1; ring
  have hpnon (x : Space d) : 0 ≤ p x := le_max_right _ _
  have hqnon (x : Space d) : 0 ≤ q x := le_max_right _ _
  have hnonneg : 0 ≤ᵐ[μ] F := by
    filter_upwards [hdefect] with z hz
    rw [hz]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (mul_nonneg (hpnon _) (hqnon _))
        (mul_nonneg (hqnon _) (hpnon _)))) ENNReal.toReal_nonneg
  have hvm : AEMeasurable (v : Space d → ℝ) (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using v.localEnergy.1
  have hphase := orderedMinimum_phase_sum D hD.measurableSet hb.measure_lt_top
    (u : Space d → ℝ) (v : Space d → ℝ) (lo : Space d → ℝ) (hi : Space d → ℝ)
    hvm hloRep hhiRep
  have hphaseM := congrArg (fun a : ℝ => M * a) hphase
  simp only [mul_add] at hphaseM
  have huCompare := huMinimum lo hloExt
  have hvCompare := hvMinimum hi hhiExt
  have hIntegral : (∫ z, F z ∂μ) =
      (∫ z, energyIntegrand K t u u z ∂μ) + (∫ z, energyIntegrand K t v v z ∂μ) -
        (∫ z, energyIntegrand K t lo lo z ∂μ) - (∫ z, energyIntegrand K t hi hi z ∂μ) := by
    have hsub1 := integral_sub ((huI.add hvI).sub hloI) hhiI
    have hsub2 := integral_sub (huI.add hvI) hloI
    have hadd := integral_add huI hvI
    exact hsub1.trans ((congrArg
      (fun z : ℝ => z - ∫ a, energyIntegrand K t hi hi a ∂μ) hsub2).trans
      (congrArg (fun z : ℝ => z - (∫ a, energyIntegrand K t lo lo a ∂μ) -
        (∫ a, energyIntegrand K t hi hi a ∂μ)) hadd))
  have hIntegralLe : (∫ z, F z ∂μ) ≤ 0 := by
    rw [hIntegral]
    change (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) -
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t lo lo z) -
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t hi hi z) ≤ 0
    linarith only [huCompare, hvCompare, hphaseM]
  have hIntegralZero : (∫ z, F z ∂μ) = 0 :=
    le_antisymm hIntegralLe (integral_nonneg_of_ae hnonneg)
  have hzero : F =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hFI).1 hIntegralZero
  have hcrossZero : ∀ᵐ z ∂μ,
      2 * (p z.1 * q z.2 + q z.1 * p z.2) * (K t z.1 z.2).toReal = 0 := by
    filter_upwards [hzero, hdefect] with z hz hdft
    exact hdft.symm.trans hz
  have hAmeas : MeasurableSet A := (hD.measurableSet.compl.prod hD.measurableSet.compl).compl
  have hcrossAll : ∀ᵐ z ∂(volume : Measure (Space d × Space d)), z ∈ A →
      2 * (p z.1 * q z.2 + q z.1 * p z.2) * (K t z.1 z.2).toReal = 0 :=
    (ae_restrict_iff' hAmeas).1 hcrossZero
  rw [space_pair_volume_eq_prod] at hcrossAll
  have hrows := Measure.ae_ae_of_ae_prod hcrossAll
  have hinside : ∀ᵐ x ∂volume.restrict D, u x ≤ v x := by
    filter_upwards [ae_restrict_of_ae hrows, ae_restrict_mem hD.measurableSet] with x hx hxD
    by_contra hbad
    have hdiff : 0 < u x - v x := sub_pos.mpr (lt_of_not_ge hbad)
    have hpx : 0 < p x := by
      dsimp only [p, positivePart]
      rw [max_eq_left hdiff.le]
      exact hdiff
    have hnoStrict : ∀ᵐ y ∂(volume : Measure (Space d)),
        y ∉ Dᶜ ∩ {a | u a < v a} := by
      filter_upwards [hx] with y hy hyE
      have hyD : y ∈ Dᶜ := hyE.1
      have hxy : x ≠ y := by
        intro hxy
        exact hyD (hxy ▸ hxD)
      have hkernel : 0 < (K t x y).toReal :=
        lt_of_lt_of_le (div_pos hlower (Real.rpow_pos_of_pos
          (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) _))
          (kernel_toReal_bounds hK hlower hupper t hxy).1
      have hqy : 0 < q y := by
        dsimp only [q, positivePart]
        rw [max_eq_left (sub_pos.mpr hyE.2).le]
        exact sub_pos.mpr hyE.2
      have hsum : 0 < p x * q y + q x * p y :=
        add_pos_of_pos_of_nonneg (mul_pos hpx hqy) (mul_nonneg (hqnon _) (hpnon _))
      have hpositive : 0 < 2 * (p x * q y + q x * p y) * (K t x y).toReal :=
        mul_pos (mul_pos (by norm_num) hsum) hkernel
      have hxyA : (x, y) ∈ A := by
        change ¬ (x ∈ Dᶜ ∧ y ∈ Dᶜ)
        intro h
        exact h.1 hxD
      have hvanish := hy hxyA
      exact (ne_of_gt hpositive) hvanish
    have hEzero : (volume : Measure (Space d)) (Dᶜ ∩ {a | u a < v a}) = 0 := by
      rw [ae_iff] at hnoStrict
      simpa only [not_not, Set.ofPred_mem_eq] using hnoStrict
    exact (ne_of_gt hstrict) hEzero
  exact ae_of_ae_restrict_of_ae_restrict_compl D hinside hext

end MathLeanDirichletHeatKernelBounds.Internal
