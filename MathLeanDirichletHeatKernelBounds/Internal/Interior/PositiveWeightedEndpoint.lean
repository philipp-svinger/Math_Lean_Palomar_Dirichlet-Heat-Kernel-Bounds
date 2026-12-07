/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.TraceWeightedEnergy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Generic conversion of a weighted endpoint inequality into a compact trace
supremum bound and an integrated nonnegative energy bound. This module makes
no PDE assertion and performs no forcing or tail estimate. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped Interval

private theorem positiveEndpoint_partial_integral_le
    {a b : ℝ} (hab : a ≤ b) (e : ℝ) (he : e ∈ Icc a b)
    (g G : ℝ → ℝ)
    (hg : IntervalIntegrable g volume a b)
    (hG : IntervalIntegrable G volume a b)
    (hG0 : ∀ t ∈ Icc a b, 0 ≤ G t)
    (hgG : ∀ t ∈ Icc a b, g t ≤ G t) :
    (∫ t in a..e, g t) ≤ ∫ t in a..b, G t := by
  have hsub : Ioo a e ⊆ Ioo a b := fun t ht => ⟨ht.1, ht.2.trans_le he.2⟩
  have hge : IntervalIntegrable g volume a e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le he.1).2
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hg).mono_set hsub)
  have hGe : IntervalIntegrable G volume a e :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le he.1).2
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hG).mono_set hsub)
  have hlocal : (∫ t in a..e, g t) ≤ ∫ t in a..e, G t :=
    intervalIntegral.integral_mono_on he.1 hge hGe
      (fun t ht => hgG t ⟨ht.1, ht.2.trans he.2⟩)
  have hGae : 0 ≤ᵐ[volume.restrict (Ioc a b)] G :=
    ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => hG0 t (Ioc_subset_Icc_self ht))
  exact hlocal.trans
    (intervalIntegral.integral_mono_interval le_rfl he.1 he.2 hGae hG)

/-- The explicit absolute-derivative/source RHS bounds both the attained
weighted trace supremum and the integrated nonnegative energy. The balance
is required only for intervals starting at the zero-weight initial endpoint.
No desired supremum or integrated-energy estimate is assumed. -/
theorem positiveWeightedEndpoint_sup_energy_le
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (a b : ℝ) (hab : a ≤ b)
    (h : ℝ → H) (hh : ContinuousOn h (Icc a b))
    (zeta : ℝ → ℝ) (hzeta : ContDiff ℝ 1 zeta)
    (_hzetaRange : ∀ t, zeta t ∈ Icc (0 : ℝ) 1) (hzeta_a : zeta a = 0)
    (alpha A B : ℝ) (halpha : 0 < alpha) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (E M T F : ℝ → ℝ)
    (hE : IntegrableOn E (Ioo a b) volume)
    (hM : IntegrableOn M (Ioo a b) volume)
    (hT : IntegrableOn T (Ioo a b) volume)
    (hF : IntegrableOn F (Ioo a b) volume)
    (hE0 : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hM0 : ∀ t ∈ Icc a b, 0 ≤ M t)
    (hT0 : ∀ t ∈ Icc a b, 0 ≤ T t)
    (hbalance : ∀ e ∈ Icc a b,
      zeta e ^ 2 * ‖h e‖ ^ 2 / 2 - zeta a ^ 2 * ‖h a‖ ^ 2 / 2 +
          alpha * (∫ t in a..e, zeta t ^ 2 * E t) ≤
        (∫ t in a..e, deriv (fun t => zeta t ^ 2) t * (‖h t‖ ^ 2 / 2)) +
          A * (∫ t in a..e, zeta t ^ 2 * M t) +
          B * (∫ t in a..e, zeta t ^ 2 * T t) +
          ∫ t in a..e, zeta t ^ 2 * F t) :
    let D := (∫ t in a..b,
        |deriv (fun t => zeta t ^ 2) t| * (‖h t‖ ^ 2 / 2)) +
      A * (∫ t in a..b, zeta t ^ 2 * M t) +
      B * (∫ t in a..b, zeta t ^ 2 * T t) +
      ∫ t in a..b, |zeta t ^ 2 * F t|
    0 ≤ D ∧ traceWeightedSup a b zeta h ≤ D ∧
      alpha * (∫ t in a..b, zeta t ^ 2 * E t) ≤ D ∧
      IntervalIntegrable (fun t => zeta t ^ 2 * E t) volume a b := by
  let chi : ℝ → ℝ := fun t => zeta t ^ 2
  let potential : ℝ → ℝ := fun t => ‖h t‖ ^ 2 / 2
  intro D
  have hchi : ContDiff ℝ 1 chi := hzeta.pow 2
  have hpotential : ContinuousOn potential (Icc a b) :=
    (hh.norm.pow 2).div_const 2
  have hpotential0 : ∀ t, 0 ≤ potential t :=
    fun t => div_nonneg (sq_nonneg _) (by norm_num)
  have hchi0 : ∀ t, 0 ≤ chi t := fun t => sq_nonneg _
  have hcontinuousIntegral : ∀ g : ℝ → ℝ, ContinuousOn g (Icc a b) →
      IntervalIntegrable g volume a b := by
    intro g hg
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
      ((hg.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self)
  have hweightedIntegral : ∀ g : ℝ → ℝ, IntegrableOn g (Ioo a b) volume →
      IntervalIntegrable (fun t => chi t * g t) volume a b := by
    intro g hg
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2
    exact IntegrableOn.continuousOn_mul_of_subset hchi.continuous.continuousOn hg
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hEI := hweightedIntegral E hE
  have hMI := hweightedIntegral M hM
  have hTI := hweightedIntegral T hT
  have hFI := hweightedIntegral F hF
  have hFAI : IntervalIntegrable (fun t => |chi t * F t|) volume a b := hFI.abs
  have hderivI : IntervalIntegrable
      (fun t => deriv chi t * potential t) volume a b :=
    hcontinuousIntegral _ (hchi.continuous_deriv_one.continuousOn.mul hpotential)
  have hderivAI : IntervalIntegrable
      (fun t => |deriv chi t| * potential t) volume a b :=
    hcontinuousIntegral _ (hchi.continuous_deriv_one.abs.continuousOn.mul hpotential)
  have hD0 : 0 ≤ D := by
    have hd0 : 0 ≤ ∫ t in a..b, |deriv chi t| * potential t :=
      intervalIntegral.integral_nonneg hab
        (fun t _ => mul_nonneg (abs_nonneg _) (hpotential0 t))
    have hm0 : 0 ≤ ∫ t in a..b, chi t * M t :=
      intervalIntegral.integral_nonneg hab (fun t ht => mul_nonneg (hchi0 t) (hM0 t ht))
    have ht0 : 0 ≤ ∫ t in a..b, chi t * T t :=
      intervalIntegral.integral_nonneg hab (fun t ht => mul_nonneg (hchi0 t) (hT0 t ht))
    have hf0 : 0 ≤ ∫ t in a..b, |chi t * F t| :=
      intervalIntegral.integral_nonneg hab (fun t _ => abs_nonneg _)
    exact add_nonneg (add_nonneg (add_nonneg hd0 (mul_nonneg hA hm0))
      (mul_nonneg hB ht0)) hf0
  have hlocal : ∀ e ∈ Icc a b,
      chi e * potential e + alpha * (∫ t in a..e, chi t * E t) ≤ D := by
    intro e he
    have hd := positiveEndpoint_partial_integral_le hab e he
      (fun t => deriv chi t * potential t) (fun t => |deriv chi t| * potential t)
      hderivI hderivAI
      (fun t _ => mul_nonneg (abs_nonneg _) (hpotential0 t))
      (fun t _ => mul_le_mul_of_nonneg_right (le_abs_self _) (hpotential0 t))
    have hm := positiveEndpoint_partial_integral_le hab e he
      (fun t => chi t * M t) (fun t => chi t * M t) hMI hMI
      (fun t ht => mul_nonneg (hchi0 t) (hM0 t ht)) (fun _ _ => le_rfl)
    have ht := positiveEndpoint_partial_integral_le hab e he
      (fun t => chi t * T t) (fun t => chi t * T t) hTI hTI
      (fun t ht => mul_nonneg (hchi0 t) (hT0 t ht)) (fun _ _ => le_rfl)
    have hf := positiveEndpoint_partial_integral_le hab e he
      (fun t => chi t * F t) (fun t => |chi t * F t|) hFI hFAI
      (fun t _ => abs_nonneg _) (fun t _ => le_abs_self _)
    have hrhs : (∫ t in a..e, deriv chi t * potential t) +
        A * (∫ t in a..e, chi t * M t) + B * (∫ t in a..e, chi t * T t) +
          (∫ t in a..e, chi t * F t) ≤ D :=
      add_le_add (add_le_add (add_le_add hd (mul_le_mul_of_nonneg_left hm hA))
        (mul_le_mul_of_nonneg_left ht hB)) hf
    have hb : chi e * potential e + alpha * (∫ t in a..e, chi t * E t) ≤
        (∫ t in a..e, deriv chi t * potential t) +
          A * (∫ t in a..e, chi t * M t) + B * (∫ t in a..e, chi t * T t) +
            ∫ t in a..e, chi t * F t := by
      simpa only [chi, potential, mul_div_assoc, hzeta_a, zero_pow (by decide : 2 ≠ 0),
        zero_mul, zero_div, sub_zero] using hbalance e he
    exact hb.trans hrhs
  have hpoint : ∀ e ∈ Icc a b, chi e * potential e ≤ D := by
    intro e he
    have henergy0 : 0 ≤ ∫ t in a..e, chi t * E t :=
      intervalIntegral.integral_nonneg he.1
        (fun t ht => mul_nonneg (hchi0 t) (hE0 t ⟨ht.1, ht.2.trans he.2⟩))
    exact (le_add_of_nonneg_right (mul_nonneg halpha.le henergy0)).trans (hlocal e he)
  have hsup := traceWeightedSup_spec hab zeta hzeta.continuous h hh
  obtain ⟨e, he, hmax⟩ := hsup.2.2
  have hsupBound : traceWeightedSup a b zeta h ≤ D := by
    calc
      traceWeightedSup a b zeta h = zeta e ^ 2 * ‖h e‖ ^ 2 / 2 := hmax
      _ = chi e * potential e := by simp only [chi, potential, mul_div_assoc]
      _ ≤ D := hpoint e he
  have hfull := hlocal b (right_mem_Icc.mpr hab)
  have hendpoint0 : 0 ≤ chi b * potential b := mul_nonneg (hchi0 b) (hpotential0 b)
  refine ⟨hD0, hsupBound, ?_, hEI⟩
  linarith only [hfull, hendpoint0]

end MathLeanDirichletHeatKernelBounds.Internal.Interior
