/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicRegionalData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalEnergyTailSections
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the spatial energy and mixed mass bound against a time weight. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Topology ENNReal NNReal Interval InnerProductSpace

private theorem mixedBalance_weighted_integrable {a b c e : ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    (χ v : ℝ → ℝ) (hχ : Continuous χ)
    (hv : Integrable v (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun t => χ t * v t) volume c e := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).2
  have hsub : Ioo c e ⊆ Ioo a b := fun t ht =>
    ⟨lt_of_le_of_lt hc.1 ht.1, lt_of_lt_of_le ht.2 he.2⟩
  have hvOn : IntegrableOn v (Ioo a b) volume := hv
  exact IntegrableOn.continuousOn_mul_of_subset hχ.continuousOn (hvOn.mono_set hsub)
    isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self

private theorem mixedBalance_integrate {c e : ℝ} (hce : c ≤ e)
    (alpha A B boundary derivative source : ℝ) (E G F M T : ℝ → ℝ)
    (hE : IntervalIntegrable E volume c e) (hG : IntervalIntegrable G volume c e)
    (hF : IntervalIntegrable F volume c e) (hM : IntervalIntegrable M volume c e)
    (hT : IntervalIntegrable T volume c e)
    (hpoint : ∀ᵐ t ∂volume.restrict (Ioo c e),
      alpha * E t + G t ≤ F t + A * M t + B * T t)
    (hbalance : boundary + (∫ t in c..e, F t) = derivative + source) :
    boundary + alpha * (∫ t in c..e, E t) + (∫ t in c..e, G t) ≤
      derivative + A * (∫ t in c..e, M t) + B * (∫ t in c..e, T t) + source := by
  have hEI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hE
  have hGI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hG
  have hFI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hF
  have hMI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hM
  have hTI := (intervalIntegrable_iff_integrableOn_Ioo_of_le hce).1 hT
  have hi := integral_mono_ae ((hEI.const_mul alpha).add hGI)
    ((hFI.add (hMI.const_mul A)).add (hTI.const_mul B)) hpoint
  have hleft := integral_add (hEI.const_mul alpha) hGI
  have houter := integral_add (hFI.add (hMI.const_mul A)) (hTI.const_mul B)
  have hinner := integral_add hFI (hMI.const_mul A)
  simp only [Pi.add_apply] at hleft houter hinner
  have hi' : alpha * (∫ t in c..e, E t) + (∫ t in c..e, G t) ≤
      (∫ t in c..e, F t) + A * (∫ t in c..e, M t) + B * (∫ t in c..e, T t) := by
    simp only [Pi.add_apply] at hi
    rw [hleft, houter, hinner, integral_const_mul, integral_const_mul,
      integral_const_mul] at hi
    simpa only [intervalIntegral.integral_of_le hce, integral_Ioc_eq_integral_Ioo] using hi
  linarith only [hi', hbalance]

theorem mixedBalance_weighted {a b c e alpha A B boundary derivative source : ℝ}
    (hc : c ∈ Icc a b) (he : e ∈ Icc a b) (hce : c ≤ e)
    {χ E G F M T : ℝ → ℝ} (hχ : Continuous χ) (hχ₀ : ∀ t ∈ Icc c e, 0 ≤ χ t)
    (hE : Integrable E (volume.restrict (Ioo a b)))
    (hG : Integrable G (volume.restrict (Ioo a b)))
    (hM : Integrable M (volume.restrict (Ioo a b)))
    (hT : Integrable T (volume.restrict (Ioo a b)))
    (hF : IntervalIntegrable (fun t => χ t * F t) volume c e)
    (hpoint : ∀ᵐ t ∂volume.restrict (Ioo a b), alpha * E t + G t ≤ F t + A * M t + B * T t)
    (hbalance : boundary + (∫ t in c..e, χ t * F t) = derivative + source) :
    IntervalIntegrable (fun t => χ t * E t) volume c e ∧
    IntervalIntegrable (fun t => χ t * G t) volume c e ∧
    IntervalIntegrable (fun t => χ t * M t) volume c e ∧
    IntervalIntegrable (fun t => χ t * T t) volume c e ∧
    boundary + alpha * (∫ t in c..e, χ t * E t) + (∫ t in c..e, χ t * G t) ≤
      derivative + A * (∫ t in c..e, χ t * M t) + B * (∫ t in c..e, χ t * T t) + source := by
  have hweighted v := mixedBalance_weighted_integrable hc he hce χ v hχ
  refine ⟨hweighted E hE, hweighted G hG, hweighted M hM, hweighted T hT, ?_⟩
  refine mixedBalance_integrate hce alpha A B boundary derivative source _ _ _ _ _
    (hweighted E hE) (hweighted G hG) hF (hweighted M hM) (hweighted T hT) ?_ hbalance
  have hsub : Ioo c e ⊆ Ioo a b := Ioo_subset_Ioo hc.1 he.2
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hpoint,
    ae_restrict_mem measurableSet_Ioo] with t ht htm
  calc
    _ = χ t * (alpha * E t + G t) := by ring
    _ ≤ χ t * (F t + A * M t + B * T t) := mul_le_mul_of_nonneg_left ht
      (hχ₀ t ⟨htm.1.le, htm.2.le⟩)
    _ = _ := by ring

theorem mixedBalance_regional_sections {d : ℕ} (hd : 0 < d) {s a b : ℝ} (hs : 0 < s)
    {K : Kernel d} {D N : Set (Space d)} {u f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f) (hN : MeasurableSet N)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (N \ D))] 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemLocalEnergy s N N (fun x => u (t, x)) ∧
      AEStronglyMeasurable (fun x => u (t, x)) volume ∧
      weightedTailNorm s (fun x => u (t, x)) < ∞ := by
  have hr := publicWeak_localZero_regionalData hd hs a b K D N u f hu hN hzero
  have ht := localEnergy_tail_ae s (Ioo a b) N N u hu.2.2.2.1 hr.1 hr.2.1
    hu.2.2.2.2.2.2.2.2.1
  filter_upwards [hr.2.2, ht] with t he hdata
  exact ⟨he, hdata.1, hdata.2.2.2⟩

theorem mixedBalance_ball_sections {d : ℕ} (hd : 0 < d) {s a b R σ : ℝ} (hs : 0 < s)
    {K : Kernel d} {x₀ : Space d} {Ω : Set (Space d)} {u f : SpaceTime d → ℝ} (hσ : σ ≤ R)
    (hu : IsWeakSolution s K (Ioo a b) (Ω ∩ Metric.ball x₀ R) u f)
    (hzero : u =ᵐ[volume.restrict (Ioo a b ×ˢ (Metric.ball x₀ R \ Ω))] 0) :
    let B := Metric.ball x₀ σ
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemLocalEnergy s B B (fun x => u (t, x)) ∧
      AEStronglyMeasurable (fun x => u (t, x)) volume ∧
      weightedTailNorm s (fun x => u (t, x)) < ∞ := by
  intro B
  apply mixedBalance_regional_sections hd hs hu Metric.isOpen_ball.measurableSet
  refine ae_restrict_of_ae_restrict_of_subset (prod_mono_right ?_) hzero
  intro x hx
  have hxR := Metric.ball_subset_ball hσ hx.1
  exact ⟨hxR, fun hxΩ => hx.2 ⟨hxΩ, hxR⟩⟩

theorem mixedBalance_level_mass_integrable {d : ℕ} {I : Set ℝ} {D : Set (Space d)}
    {u : SpaceTime d → ℝ} (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)))
    (k coeff : ℝ) (hcoeff : 0 ≤ coeff) {E F M T : ℝ → ℝ} {alpha A B : ℝ}
    (hE : ∀ t, 0 ≤ alpha * E t) (hF : Integrable F (volume.restrict I))
    (hM : Integrable M (volume.restrict I)) (hT : Integrable T (volume.restrict I))
    (hpoint : ∀ᵐ t ∂volume.restrict I, alpha * E t +
        coeff * (∫ x in D, levelPositivePart k (u (t, x))) *
          (∫ x in D, negativePart (u (t, x) - k)) ≤ F t + A * M t + B * T t) :
    let G : ℝ → ℝ := fun t => coeff * (∫ x in D, levelPositivePart k (u (t, x))) *
      (∫ x in D, negativePart (u (t, x) - k))
    (∀ t, 0 ≤ G t) ∧ Integrable G (volume.restrict I) := by
  intro G
  have hNonneg (t : ℝ) : 0 ≤ G t :=
    mul_nonneg (mul_nonneg hcoeff (integral_nonneg (fun _ => le_max_right _ _)))
      (integral_nonneg (fun _ => le_max_right _ _))
  have huD : AEStronglyMeasurable u ((volume.restrict I).prod (volume.restrict D)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hu.mono_measure (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
  have hv := (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable huD
  have hn := negativePart_lipschitz.continuous.comp_aestronglyMeasurable
    (huD.sub aestronglyMeasurable_const : AEStronglyMeasurable (fun z => u z - k) _)
  refine ⟨hNonneg, ?_⟩
  have hMeas : AEStronglyMeasurable G (volume.restrict I) :=
    (hv.integral_prod_right'.const_mul coeff).mul hn.integral_prod_right'
  apply ((hF.abs.add (hM.const_mul A).abs).add (hT.const_mul B).abs).mono' hMeas
  filter_upwards [hpoint] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (hNonneg t)]
  change G t ≤ |F t| + |A * M t| + |B * T t|
  linarith only [ht, hE t, le_abs_self (F t), le_abs_self (A * M t), le_abs_self (B * T t)]

theorem mixedBalance_truncated_tail_data {d : ℕ} {s ρ C k : ℝ} {x₀ : Space d}
    {I : Set ℝ} {N : Set (Space d)} {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ))) (hC : 0 ≤ C)
    (hShiftTail2 : MemLp (fun t => (tail s ρ x₀ (fun z => u z - k) t).toReal)
      2 (volume.restrict I))
    (hShiftFin : ∀ᵐ t ∂volume.restrict I, tail s ρ x₀ (fun z => u z - k) t < ∞)
    (hfarCoarse : Integrable (fun t => (∫ x in N, |levelPositivePart k (u (t, x))|) *
      (C * (tail s ρ x₀ (fun z => u z - k) t).toReal)) (volume.restrict I)) :
    let v : SpaceTime d → ℝ := fun z => levelPositivePart k (u z)
    MemLp (fun t => (tail s ρ x₀ v t).toReal) 2 (volume.restrict I) ∧
    (∀ᵐ t ∂volume.restrict I, tail s ρ x₀ v t < ∞) ∧
    Integrable (fun t => (∫ x in N, |v (t, x)|) *
      (C * (tail s ρ x₀ v t).toReal)) (volume.restrict I) := by
  intro v
  let far : ℝ → ℝ := fun t => (∫ x in N, |v (t, x)|) * (C * (tail s ρ x₀ v t).toReal)
  have hvMeas : AEStronglyMeasurable v (volume.restrict (I ×ˢ univ)) :=
    (levelPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hu
  have hDom (z : SpaceTime d) : |v z| ≤ |u z - k| := by
    change |max (u z - k) 0| ≤ |u z - k|
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hTailLe (t : ℝ) : tail s ρ x₀ v t ≤
      tail s ρ x₀ (fun z => u z - k) t := by
    unfold tail
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply lintegral_mono
    intro y
    have hden : 0 ≤ ‖y - x₀‖ ^ ((d : ℝ) + 2 * s) := Real.rpow_nonneg (norm_nonneg _) _
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hDom (t, y)) hden)
  have hTailFin : ∀ᵐ t ∂volume.restrict I, tail s ρ x₀ v t < ∞ :=
    hShiftFin.mono (fun t ht => (hTailLe t).trans_lt ht)
  have hTailMeas : AEStronglyMeasurable (fun t => (tail s ρ x₀ v t).toReal)
      (volume.restrict I) := by
    let V := hvMeas.mk v
    have hV : Measurable V := hvMeas.measurable_mk
    have hsl := ae_slices_of_ae_spacetime_restrict hvMeas.ae_eq_mk
    apply ((measurable_tail_time s ρ x₀
      hV).ennreal_toReal.aestronglyMeasurable.restrict).congr
    filter_upwards [hsl] with t ht
    have heq : (fun x => v (t, x)) =ᵐ[volume] (fun x => V (t, x)) := by
      simpa only [Measure.restrict_univ, EventuallyEq] using ht
    exact congrArg ENNReal.toReal (tail_congr_ae s ρ x₀ t heq).symm
  have hTailP2 : MemLp (fun t => (tail s ρ x₀ v t).toReal) 2 (volume.restrict I) := by
    apply hShiftTail2.mono' hTailMeas
    filter_upwards [hShiftFin] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono ht.ne (hTailLe t)
  have hvN : AEStronglyMeasurable v ((volume.restrict I).prod (volume.restrict N)) := by
    rw [← spacetime_restrict_eq_prod]
    exact hvMeas.mono_measure (Measure.restrict_mono
      (Set.prod_mono (Subset.refl I) (subset_univ N)) le_rfl)
  have hL1Meas : AEStronglyMeasurable (fun t => ∫ x in N, |v (t, x)|)
      (volume.restrict I) := by
    simpa only [Real.norm_eq_abs] using hvN.norm.integral_prod_right'
  have hFarMeas : AEStronglyMeasurable far (volume.restrict I) :=
    hL1Meas.mul (hTailMeas.const_mul (C))
  have hFar0 (t : ℝ) : 0 ≤ far t :=
    mul_nonneg (integral_nonneg (fun x => abs_nonneg (v (t, x))))
      (mul_nonneg hC ENNReal.toReal_nonneg)
  have hfar : Integrable far (volume.restrict I) := by
    apply hfarCoarse.mono' hFarMeas
    filter_upwards [hShiftFin] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (hFar0 t)]
    have htailReal := ENNReal.toReal_mono ht.ne (hTailLe t)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htailReal hC)
      (integral_nonneg (fun x => abs_nonneg (v (t, x))))
  exact ⟨hTailP2, hTailFin, hfar⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
