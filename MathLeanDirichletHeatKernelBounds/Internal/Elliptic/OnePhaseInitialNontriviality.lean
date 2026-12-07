/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInitialMinimizer
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseIntervalGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ConcreteLogarithmicEnergy
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Initial-interval nontriviality by a supported cutoff comparison.

Ros-Oton--Weidner, RosOton2024-main.tex1908--1975, Step 1. The intended
alternative to the boundary-regularity argument is a small supported cutoff
comparison. The final theorem constructs the cutoff and uses the actual
minimum internally, for every order strictly between zero and one.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set
open Variational
open scoped ENNReal

/-- Under the contradiction hypothesis, the actual lift agrees almost
everywhere on the entire carrier with the right Heaviside step. Values at the
endpoint are fixed only through the exterior almost-everywhere assertion. -/
theorem onePhase_initial_interval_ae_step_of_ae_zero
    {s : ℝ}
    (u : InteractionLift 1 s
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0})
    (hExterior : ∀ᵐ x ∂volume.restrict
        {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ,
      u x = if 0 ≤ x 0 then 1 else 0)
    (hZero : ∀ᵐ x ∂volume.restrict
        {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}, u x = 0) :
    (u : Space 1 → ℝ) =ᵐ[volume]
      (fun x => if 0 ≤ x 0 then 1 else 0) := by
  apply ae_of_ae_restrict_of_ae_restrict_compl
    {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  · filter_upwards [hZero,
      ae_restrict_mem onePhase_initialInterval_geometry.1.measurableSet]
      with x hx hxD
    rw [hx, ite_eq_right (not_le.mpr hxD.2)]
  · exact hExterior

/-- Convert the actual prescribed profile into the literal exterior datum
needed by the preceding reduction. This does not choose a minimizer. -/
theorem onePhase_initial_interval_exterior_step
    {s : ℝ}
    (g u : InteractionLift 1 s
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0})
    (hgLeft : ∀ x, x 0 ≤ -1 → g x = 0)
    (hgRight : ∀ x, 0 ≤ x 0 → g x = 1)
    (huExterior : (u : Space 1 → ℝ) =ᵐ[volume.restrict
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ]
      (g : Space 1 → ℝ)) :
    ∀ᵐ x ∂volume.restrict
        {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ,
      u x = if 0 ≤ x 0 then 1 else 0 := by
  filter_upwards [huExterior,
    ae_restrict_mem onePhase_initialInterval_geometry.1.measurableSet.compl]
    with x hx hxD
  rw [hx]
  by_cases hxRight : 0 ≤ x 0
  · rw [ite_eq_left hxRight, hgRight x hxRight]
  · rw [ite_eq_right hxRight]
    apply hgLeft x
    have hxNot : ¬ ((-1 : ℝ) < x 0 ∧ x 0 < 0) := hxD
    exact le_of_not_gt (fun hxLeft => hxNot ⟨hxLeft, lt_of_not_ge hxRight⟩)

private theorem initial_step_difference_product_nonpos
    (η : Space 1 → ℝ) (hη : ∀ x, 0 ≤ η x)
    (hηRight : ∀ x, 0 ≤ x 0 → η x = 0) (x y : Space 1) :
    ((if 0 ≤ x 0 then (1 : ℝ) else 0) -
      (if 0 ≤ y 0 then (1 : ℝ) else 0)) * (η x - η y) ≤ 0 := by
  by_cases hx : 0 ≤ x 0 <;> by_cases hy : 0 ≤ y 0
  · simp only [ite_eq_left hx, ite_eq_left hy, sub_self, zero_mul, le_refl]
  · rw [ite_eq_left hx, ite_eq_right hy, hηRight x hx]
    nlinarith only [hη y]
  · rw [ite_eq_right hx, ite_eq_left hy, hηRight y hy]
    nlinarith only [hη x]
  · simp only [ite_eq_right hx, ite_eq_right hy, sub_self, zero_mul, le_refl]

/-- The sign on all pairs is proved before restricting to a cross rectangle.
It is valid for the actual almost-everywhere energy representative. -/
theorem onePhase_step_cutoff_integrand_nonpos
    (K : Kernel 1) (t : ℝ) (u η : Space 1 → ℝ)
    (hu : u =ᵐ[volume] (fun x => if 0 ≤ x 0 then 1 else 0))
    (hη : ∀ x, 0 ≤ η x)
    (hηRight : ∀ x, 0 ≤ x 0 → η x = 0) :
    ∀ᵐ z ∂(volume : Measure (Space 1 × Space 1)),
      energyIntegrand K t u η z ≤ 0 := by
  have hp := ae_pair_of_ae hu hu
  rw [← space_pair_volume_eq_prod] at hp
  filter_upwards [hp] with z hz
  simp only [energyIntegrand, hz.1, hz.2]
  exact mul_nonpos_of_nonpos_of_nonneg
    (initial_step_difference_product_nonpos η hη hηRight z.1 z.2)
    ENNReal.toReal_nonneg

/-- A single plateau/right-side pair gives a quantitative negative integrand.
This is a pointwise analytic estimate; no negative cross integral is assumed.
The radius and distance hypotheses will come from the concrete cutoff geometry.
-/
theorem onePhase_step_cutoff_cross_pair_bound
    {s lower upper ε : ℝ} {K : Kernel 1}
    (hs : 0 < s) (_hε : 0 < ε)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (t : ℝ) (u η : Space 1 → ℝ) (x y : Space 1)
    (hux : u x = 0) (huy : u y = 1)
    (hηx : η x = 1) (hηy : η y = 0)
    (hx : x 0 < 0) (hy : 0 ≤ y 0) (hdist : ‖x - y‖ ≤ 2 * ε) :
    energyIntegrand K t u η (x, y) ≤
      -(lower / (2 * ε) ^ ((1 : ℝ) + 2 * s)) := by
  have hxy : x ≠ y := by
    intro heq
    subst y
    exact (not_lt_of_ge hy) hx
  have hnorm : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hexp : 0 ≤ (1 : ℝ) + 2 * s := by linarith only [hs]
  have hpow : ‖x - y‖ ^ ((1 : ℝ) + 2 * s) ≤
      (2 * ε) ^ ((1 : ℝ) + 2 * s) :=
    Real.rpow_le_rpow (norm_nonneg _) hdist hexp
  have hsmall : 0 < ‖x - y‖ ^ ((1 : ℝ) + 2 * s) :=
    Real.rpow_pos_of_pos hnorm _
  have hk : lower / (2 * ε) ^ ((1 : ℝ) + 2 * s) ≤
      (K t x y).toReal := by
    calc
      _ ≤ lower / ‖x - y‖ ^ ((1 : ℝ) + 2 * s) :=
        div_le_div_of_nonneg_left hlower.le hsmall hpow
      _ ≤ realKernel K t x y := by
        simpa only [Nat.cast_one] using
          (realKernel_bounds hK hlower hupper t hxy).1
      _ = (K t x y).toReal := realKernel_eq_offDiagonal t hxy
  simp only [energyIntegrand, hux, huy, hηx, hηy]
  nlinarith only [hk]

/-- Actual minimum comparison against an arbitrary zero-exterior correction.
Both admissibility and the exact quadratic energy difference are produced here.
This theorem deliberately makes no assertion that a good cutoff has already
been constructed. The phase term is the actual phase of the constructed lift.
-/
theorem onePhase_initial_interval_minimum_variation
    {s lower upper : ℝ} {K : Kernel 1}
    (hs : 0 < s) (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t M : ℝ)
    (u : InteractionLift 1 s
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0})
    (hMinimum : ∀ v : InteractionLift 1 s
        {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0},
      (v : Space 1 → ℝ) =ᵐ[volume.restrict
          {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ]
          (u : Space 1 → ℝ) →
      (∫ z in ({x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ ×ˢ
          {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ)ᶜ,
          energyIntegrand K t u u z) +
          M * (volume ({x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} ∩
            {x | 0 < u x})).toReal ≤
        (∫ z in ({x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ ×ˢ
          {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}ᶜ)ᶜ,
          energyIntegrand K t v v z) +
          M * (volume ({x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} ∩
            {x | 0 < v x})).toReal)
    (p : HsZero 1 s {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0}) :
    0 ≤ 2 * hsEnergyForm K t (p : Hs 1 s) (p : Hs 1 s) +
      4 * energyForm K t u (Hs.toL2 s (p : Hs 1 s)) +
      M * ((volume ({x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} ∩
        {x | 0 < u x + Hs.toL2 s (p : Hs 1 s) x})).toReal -
        (volume ({x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} ∩
          {x | 0 < u x})).toReal) := by
  let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  have hD : MeasurableSet D := onePhase_initialInterval_geometry.1.measurableSet
  have hbD : Bornology.IsBounded D := onePhase_initialInterval_geometry.2.1
  let v : InteractionLift 1 s D := interactionLift_add u
    (hsZero_interactionLift (by norm_num) hs D hD hbD p)
  have hv (x : Space 1) : v x = u x + Hs.toL2 s (p : Hs 1 s) x := rfl
  have hvExt : (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ]
      (u : Space 1 → ℝ) := by
    filter_upwards [HsZero.exterior_ae_zero s D p] with x hx
    rw [hv x, hx]
    change u x + (0 : ℝ) = u x
    exact add_zero _
  have hCompare := hMinimum v hvExt
  have hAffine := interactionLift_activeEnergy_affine
    (by norm_num : 0 < 1) hK hlower hupper t D hD u p
  change (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
      M * (volume (D ∩ {x | 0 < u x})).toReal ≤
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
      energyIntegrand K t
        (fun x => u x + Hs.toL2 s (p : Hs 1 s) x)
        (fun x => u x + Hs.toL2 s (p : Hs 1 s) x) z) +
      M * (volume (D ∩ {x | 0 < u x + Hs.toL2 s (p : Hs 1 s) x})).toReal
    at hCompare
  rw [hAffine] at hCompare
  change 0 ≤ 2 * hsEnergyForm K t (p : Hs 1 s) (p : Hs 1 s) +
    4 * energyForm K t u (Hs.toL2 s (p : Hs 1 s)) +
    M * ((volume (D ∩ {x | 0 < u x + Hs.toL2 s (p : Hs 1 s) x})).toReal -
      (volume (D ∩ {x | 0 < u x})).toReal)
  linarith only [hCompare]

/-- The concrete cutoff at scale `ε` is supported strictly between `-ε` and
`-ε/2`. The actual carrier is `Space 1`, rather than an implicit real carrier.
-/
theorem onePhase_initial_cutoff_support
    {ε : ℝ} (hε : 0 < ε) :
    Function.support (ballCutoff
      ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4))
      (ε / 4) (by positivity)) ⊆
      {x : Space 1 | -ε < x 0 ∧ x 0 < -ε / 2} := by
  let e : Space 1 ≃L[ℝ] ℝ :=
    PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let c : Space 1 := e.symm (-3 * ε / 4)
  have hc : c 0 = -3 * ε / 4 := by
    change e (e.symm (-3 * ε / 4)) = _
    exact e.apply_symm_apply _
  intro x hx
  rw [ballCutoff_support] at hx
  have hdist : dist x c < 3 * (ε / 4) / 4 := hx
  have hcoord : |x (0 : Fin 1) - c 0| ≤ dist x c := by
    simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
      (PiLp.norm_apply_le (x - c) (0 : Fin 1))
  have habs : |x 0 - -3 * ε / 4| < 3 * (ε / 4) / 4 := by
    rw [hc] at hcoord
    exact hcoord.trans_lt hdist
  obtain ⟨hleft, hright⟩ := abs_lt.mp habs
  constructor <;> linarith only [hleft, hright, hε]

/-- Consequently this very cutoff, with no assumed admissible test witness,
is supported in the literal initial domain for every `0 < ε ≤ 1`. -/
theorem onePhase_initial_cutoff_support_initial_interval
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Function.support (ballCutoff
      ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4))
      (ε / 4) (by positivity)) ⊆
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0} := by
  intro x hx
  obtain ⟨hxleft, hxright⟩ := onePhase_initial_cutoff_support hε hx
  exact ⟨by linarith only [hxleft, hε1], by linarith only [hxright, hε]⟩

private theorem initial_interval_phase_cost_of_zero
    {D B : Set (Space 1)} (hD : MeasurableSet D) (hB : volume B < ∞)
    {u w : Space 1 → ℝ}
    (hu : ∀ᵐ x ∂volume.restrict D, u x = 0)
    (hw : ∀ᵐ x ∂volume, w x ≠ 0 → x ∈ B) :
    volume (D ∩ {x | 0 < u x}) = 0 ∧
      (volume (D ∩ {x | 0 < u x + w x})).toReal ≤
        (volume B).toReal := by
  have huAll : ∀ᵐ x ∂volume, x ∈ D → u x = 0 :=
    (ae_restrict_iff' hD).1 hu
  have hnull : volume (D ∩ {x | 0 < u x}) ≤ volume (∅ : Set (Space 1)) := by
    apply measure_mono_ae
    filter_upwards [huAll] with x hx
    rintro ⟨hxD, hxpos⟩
    have hxzero := hx hxD
    change 0 < u x at hxpos
    rw [hxzero] at hxpos
    exact (lt_irrefl (0 : ℝ) hxpos).elim
  have hphase : volume (D ∩ {x | 0 < u x + w x}) ≤ volume B := by
    apply measure_mono_ae
    filter_upwards [huAll, hw] with x hx hwx
    rintro ⟨hxD, hxpos⟩
    apply hwx
    intro hwzero
    change 0 < u x + w x at hxpos
    rw [hx hxD, hwzero, add_zero] at hxpos
    exact (lt_irrefl (0 : ℝ)) hxpos
  refine ⟨?_, ENNReal.toReal_mono hB.ne hphase⟩
  simpa only [measure_empty, nonpos_iff_eq_zero] using hnull

/-- Integrated cross-rectangle domination, using the sign already proved on
all pairs. Both integrals are genuine Bochner integrals of an integrable
pairing. Finiteness of the rectangle is explicit before taking `toReal`.
-/
theorem onePhase_negative_pairing_rectangle
    {f : Space 1 × Space 1 → ℝ} {A : Set (Space 1 × Space 1)} {q : ℝ}
    (hf : Integrable f (volume : Measure (Space 1 × Space 1)))
    (hA : MeasurableSet A) (hAfin : volume A < ∞)
    (hfnonpos : ∀ᵐ z ∂volume, f z ≤ 0)
    (hAcross : ∀ᵐ z ∂volume.restrict A, f z ≤ -q) :
    (∫ z, f z) ≤ -q * (volume A).toReal := by
  have hmajorant : Integrable (A.indicator (fun _ => -q))
      (volume : Measure (Space 1 × Space 1)) := by
    rw [integrable_indicator_iff hA]
    exact integrableOn_const hAfin.ne
  have hbound : ∀ᵐ z ∂volume, f z ≤ A.indicator (fun _ => -q) z := by
    have hAcrossAll : ∀ᵐ z ∂volume, z ∈ A → f z ≤ -q :=
      (ae_restrict_iff' hA).1 hAcross
    filter_upwards [hfnonpos, hAcrossAll] with z hz hzcross
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]
      exact hzcross hzA
    · rw [indicator_of_notMem hzA]
      exact hz
  calc
    _ ≤ ∫ z, A.indicator (fun _ => -q) z :=
      integral_mono_ae hf hmajorant hbound
    _ = -q * (volume A).toReal := by
      rw [integral_indicator hA, setIntegral_const]
      simp only [smul_eq_mul, mul_comm, Measure.real_def]

private theorem initial_one_dim_norm (x : Space 1) : ‖x‖ = |x 0| := by
  have hx : x = PiLp.single 2 (0 : Fin 1) (x 0) := by
    ext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    simp
  calc
    ‖x‖ = ‖PiLp.single 2 (0 : Fin 1) (x 0)‖ := congrArg norm hx
    _ = |x 0| := by rw [PiLp.norm_single, Real.norm_eq_abs]

/-- Quantitative pairing with the actual small cutoff. The full integrability
comes from the interaction lift and the constructed supported Hs function;
the cross-rectangle estimate is then applied to that integrable pairing.

The coefficient is independent of the kernel, minimum, penalty and radius.
-/
theorem onePhase_initial_cutoff_pairing_bound
    {s lower upper ε : ℝ} {K : Kernel 1}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (u : InteractionLift 1 s
      {x : Space 1 | (-1 : ℝ) < x 0 ∧ x 0 < 0})
    (hu : (u : Space 1 → ℝ) =ᵐ[volume]
      (fun x => if 0 ≤ x 0 then 1 else 0)) :
    energyForm K t u
      (ballCutoff
        ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4))
        (ε / 4) (by positivity)) ≤
      -(lower * ((volume : Measure (Space 1)).real (Metric.ball 0 1)) ^ 2 /
        (64 * (2 : ℝ) ^ ((1 : ℝ) + 2 * s))) * ε ^ ((1 : ℝ) - 2 * s) := by
  let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let e : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let c : Space 1 := e.symm (-3 * ε / 4)
  let d : Space 1 := e.symm (ε / 2)
  let η : Space 1 → ℝ := ballCutoff c (ε / 4) (by positivity)
  let A : Set (Space 1 × Space 1) :=
    Metric.ball c (ε / 8) ×ˢ Metric.ball d (ε / 4)
  let V : ℝ := (volume : Measure (Space 1)).real (Metric.ball 0 1)
  have hc : c 0 = -3 * ε / 4 := by
    change e (e.symm (-3 * ε / 4)) = _
    exact e.apply_symm_apply _
  have hd : d 0 = ε / 2 := by
    change e (e.symm (ε / 2)) = _
    exact e.apply_symm_apply _
  have hηmem : MemHs s η := ballCutoff_memHs (by norm_num) s hs0 hs1 c _ _
  have hηsupp : Function.support η ⊆ D :=
    onePhase_initial_cutoff_support_initial_interval hε hε1
  have hηzero : η =ᵐ[volume.restrict Dᶜ] 0 := by
    apply ae_restrict_of_forall_mem
      onePhase_initialInterval_geometry.1.measurableSet.compl
    intro x hx
    exact Function.notMem_support.mp (fun hxη => hx (hηsupp hxη))
  have hf : Integrable (energyIntegrand K t u η)
      (volume : Measure (Space 1 × Space 1)) := by
    simpa only [univ_prod_univ, Measure.restrict_univ] using
      localEnergy_near_ambient_integrable (by norm_num) hK hlower hupper t D univ
        u η u.localEnergy hηmem hηzero
  have hηnonneg (x : Space 1) : 0 ≤ η x :=
    (ballCutoff_mem_Icc c (ε / 4) (by positivity) x).1
  have hηRight (x : Space 1) (hx : 0 ≤ x 0) : η x = 0 := by
    apply Function.notMem_support.mp
    intro hxη
    have hxneg := (onePhase_initial_cutoff_support hε hxη).2
    linarith only [hx, hxneg, hε]
  have hfnonpos := onePhase_step_cutoff_integrand_nonpos K t u η hu hηnonneg hηRight
  have hAmeas : MeasurableSet A := measurableSet_ball.prod measurableSet_ball
  have hAvol : volume A =
      volume (Metric.ball c (ε / 8)) * volume (Metric.ball d (ε / 4)) := by
    rw [space_pair_volume_eq_prod]
    exact Measure.prod_prod _ _
  have hAfin : volume A < ∞ := by
    rw [hAvol]
    exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
  have hAreal : (volume A).toReal = ε ^ 2 / 32 * V ^ 2 := by
    rw [hAvol, ENNReal.toReal_mul]
    have hleft := ball_volume_real_eq_radius_pow
      (by norm_num : 0 < 1) c (R := ε / 8) (by positivity)
    have hright := ball_volume_real_eq_radius_pow
      (by norm_num : 0 < 1) d (R := ε / 4) (by positivity)
    change (volume : Measure (Space 1)).real (Metric.ball c (ε / 8)) *
      (volume : Measure (Space 1)).real (Metric.ball d (ε / 4)) = _
    rw [hleft, hright]
    dsimp only [V]
    norm_num only [pow_one]
    ring
  have hcd : dist c d = 5 * ε / 4 := by
    rw [dist_eq_norm, initial_one_dim_norm, PiLp.sub_apply, hc, hd]
    rw [abs_of_nonpos (by linarith only [hε] : -3 * ε / 4 - ε / 2 ≤ 0)]
    ring
  have hCross : ∀ᵐ z ∂volume.restrict A,
      energyIntegrand K t u η z ≤ -(lower / (2 * ε) ^ ((1 : ℝ) + 2 * s)) := by
    have hp := ae_pair_of_ae hu hu
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem hAmeas] with z hz hzA
    have hxball : dist z.1 c < ε / 8 := hzA.1
    have hyball : dist z.2 d < ε / 4 := hzA.2
    have hxcoord : |z.1 0 - c 0| < ε / 8 := by
      simpa only [dist_eq_norm, initial_one_dim_norm, PiLp.sub_apply] using hxball
    have hycoord : |z.2 0 - d 0| < ε / 4 := by
      simpa only [dist_eq_norm, initial_one_dim_norm, PiLp.sub_apply] using hyball
    rw [hc] at hxcoord
    rw [hd] at hycoord
    have hxneg : z.1 0 < 0 := by
      have hxright := (abs_lt.mp hxcoord).2
      linarith only [hxright, hε]
    have hypos : 0 ≤ z.2 0 := by
      have hyleft := (abs_lt.mp hycoord).1
      linarith only [hyleft, hε]
    have hηone : η z.1 = 1 := by
      apply ballCutoff_one
      change dist z.1 c ≤ (ε / 4) / 2
      linarith only [hxball]
    have hdist : ‖z.1 - z.2‖ ≤ 2 * ε := by
      have htri1 := dist_triangle z.1 c z.2
      have htri2 := dist_triangle c d z.2
      rw [dist_comm d z.2] at htri2
      rw [hcd] at htri2
      rw [← dist_eq_norm]
      linarith only [htri1, htri2, hxball, hyball, hε]
    have hux : u z.1 = 0 := by rw [hz.1, ite_eq_right (not_le.mpr hxneg)]
    have huy : u z.2 = 1 := by rw [hz.2, ite_eq_left hypos]
    exact onePhase_step_cutoff_cross_pair_bound hs0 hε hK hlower hupper t u η
      z.1 z.2 hux huy hηone (hηRight z.2 hypos) hxneg hypos hdist
  have hIntegral := onePhase_negative_pairing_rectangle hf hAmeas hAfin hfnonpos hCross
  have hForm : energyForm K t u η =
      (1 / 2 : ℝ) * ∫ z : Space 1 × Space 1, energyIntegrand K t u η z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ hf]
    rfl
  have hpower : ε ^ 2 / (2 * ε) ^ ((1 : ℝ) + 2 * s) =
      ε ^ ((1 : ℝ) - 2 * s) / (2 : ℝ) ^ ((1 : ℝ) + 2 * s) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hε.le]
    calc
      ε ^ 2 / ((2 : ℝ) ^ ((1 : ℝ) + 2 * s) * ε ^ ((1 : ℝ) + 2 * s)) =
          (ε ^ (2 : ℝ) / ε ^ ((1 : ℝ) + 2 * s)) /
            (2 : ℝ) ^ ((1 : ℝ) + 2 * s) := by
        rw [Real.rpow_two]
        ring
      _ = _ := by
        rw [← Real.rpow_sub hε]
        congr 2
        ring
  have hresult : energyForm K t u η ≤
      -(lower * V ^ 2 / (64 * (2 : ℝ) ^ ((1 : ℝ) + 2 * s))) *
        ε ^ ((1 : ℝ) - 2 * s) := by
    calc
      _ ≤ (1 / 2 : ℝ) *
          (-(lower / (2 * ε) ^ ((1 : ℝ) + 2 * s)) * (volume A).toReal) := by
        rw [hForm]
        exact mul_le_mul_of_nonneg_left hIntegral (by norm_num)
      _ = -(lower * V ^ 2 / 64) *
          (ε ^ 2 / (2 * ε) ^ ((1 : ℝ) + 2 * s)) := by
        rw [hAreal]
        ring
      _ = _ := by rw [hpower]; ring
  exact hresult

private theorem initial_energyForm_smul_right
    (K : Kernel 1) (t a : ℝ) (u η : Space 1 → ℝ) :
    energyForm K t u (a • η) = a * energyForm K t u η := by
  have hpoint (x y : Space 1) :
      (u x - u y) * (a * η x - a * η y) * (K t x y).toReal =
        a * ((u x - u y) * (η x - η y) * (K t x y).toReal) := by ring
  simp only [energyForm, Pi.smul_apply, smul_eq_mul]
  simp_rw [hpoint, integral_const_mul]
  ring

/-- The actual minimum supplies the scalar inequality for a constructed
cutoff perturbation, including its small phase cost. No test, admissibility,
energy expansion or phase budget is an additional hypothesis.
-/
theorem onePhase_initial_interval_cutoff_variation
    {s lower upper : ℝ} {K : Kernel 1}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∀ (u : InteractionLift 1 s D),
      (∀ v : InteractionLift 1 s D,
        (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
            M * (volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
            M * (volume (D ∩ {x | 0 < v x})).toReal) →
      (∀ᵐ x ∂volume.restrict D, u x = 0) →
      ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → ∀ a : ℝ,
        let η : Space 1 → ℝ := ballCutoff
          ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4))
          (ε / 4) (by positivity)
        0 ≤ 2 * a ^ 2 * energyForm K t η η +
          4 * a * energyForm K t u η +
          M * (ε / 4 * (volume : Measure (Space 1)).real (Metric.ball 0 1)) := by
  dsimp only
  intro u hMinimum huZero ε hε hε1 a
  let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
  let c : Space 1 :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4)
  let η : Space 1 → ℝ := ballCutoff c (ε / 4) (by positivity)
  have hD : MeasurableSet D := onePhase_initialInterval_geometry.1.measurableSet
  have hηmem : MemHs s η := ballCutoff_memHs (by norm_num) s hs0 hs1 c _ _
  have hηsupp : Function.support η ⊆ D :=
    onePhase_initial_cutoff_support_initial_interval hε hε1
  have hamem : MemHs s (a • η) := hηmem.smul s a
  have hasupp : Function.support (a • η) ⊆ D := by
    intro x hx
    apply hηsupp
    change η x ≠ 0
    intro hxzero
    apply hx
    change a * η x = 0
    rw [hxzero, mul_zero]
  let p : HsZero 1 s D := HsZero.ofMemHs_support s D hD (a • η) hamem hasupp
  have hp : (Hs.toL2 s (p : Hs 1 s) : Space 1 → ℝ) =ᵐ[volume] (a • η) :=
    Hs.ofMemHs_ae s (a • η) hamem
  have hwSupport : ∀ᵐ x ∂volume,
      Hs.toL2 s (p : Hs 1 s) x ≠ 0 → x ∈ Metric.ball c (ε / 4) := by
    filter_upwards [hp] with x hx
    intro hnz
    have hxη : x ∈ Function.support η := by
      change η x ≠ 0
      intro hzero
      apply hnz
      rw [hx]
      change a * η x = 0
      rw [hzero, mul_zero]
    rw [ballCutoff_support] at hxη
    exact Metric.ball_subset_ball (by linarith only [hε]) hxη
  obtain ⟨hphaseZero, hphaseCost⟩ := initial_interval_phase_cost_of_zero
    hD (B := Metric.ball c (ε / 4)) measure_ball_lt_top huZero hwSupport
  have hBallReal : (volume (Metric.ball c (ε / 4))).toReal =
      ε / 4 * (volume : Measure (Space 1)).real (Metric.ball 0 1) := by
    simpa only [pow_one, Measure.real_def] using
      ball_volume_real_eq_radius_pow (by norm_num : 0 < 1) c
        (R := ε / 4) (by positivity)
  rw [hBallReal] at hphaseCost
  have hCompare := onePhase_initial_interval_minimum_variation
    hs0 hK hlower hupper t M u hMinimum p
  have hself : hsEnergyForm K t (p : Hs 1 s) (p : Hs 1 s) =
      a ^ 2 * energyForm K t η η := by
    change energyForm K t (Hs.toL2 s (p : Hs 1 s))
      (Hs.toL2 s (p : Hs 1 s)) = _
    rw [energyForm_congr_ae K t hp hp,
      energyForm_smul_left (by norm_num) hK hlower hupper t a η (a • η)
        hηmem hamem,
      energyForm_smul_right (by norm_num) hK hlower hupper t a η η hηmem hηmem]
    ring
  have hcross : energyForm K t u (Hs.toL2 s (p : Hs 1 s)) =
      a * energyForm K t u η := by
    rw [energyForm_congr_ae K t Filter.EventuallyEq.rfl hp,
      initial_energyForm_smul_right]
  rw [hself, hcross, hphaseZero, ENNReal.toReal_zero, sub_zero] at hCompare
  have hcost := mul_le_mul_of_nonneg_left hphaseCost hM
  change 0 ≤ 2 * a ^ 2 * energyForm K t η η +
    4 * a * energyForm K t u η +
    M * (ε / 4 * (volume : Measure (Space 1)).real (Metric.ball 0 1))
  nlinarith only [hCompare, hcost]

private theorem initial_exists_small_power
    {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ^ (2 * s) < δ := by
  have hexp : 0 < 2 * s := mul_pos (by norm_num) hs
  have hlim : Filter.Tendsto (fun ε : ℝ => ε ^ (2 * s))
      (nhdsWithin 0 (Ioi 0)) (nhds (0 : ℝ)) := by
    have hc : ContinuousAt (fun ε : ℝ => ε ^ (2 * s)) 0 :=
      (Real.continuous_rpow_const hexp.le).continuousAt
    have hmono : nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)) ≤ nhds 0 :=
      nhdsWithin_le_nhds
    have ht := hc.tendsto.mono_left hmono
    simpa only [Real.zero_rpow hexp.ne'] using ht
  have hsmall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε ^ (2 * s) < δ :=
    hlim (Iio_mem_nhds hδ)
  have hunit : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0), ε < 1 :=
    (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hall : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      0 < ε ∧ ε ≤ 1 ∧ ε ^ (2 * s) < δ := by
    filter_upwards [self_mem_nhdsWithin, hunit, hsmall] with ε hε hε1 hp
    exact ⟨hε, hε1.le, hp⟩
  exact hall.exists

/-- A supported cutoff shows that every initial-interval minimizer has a positive phase of
positive measure inside the interval, for `0 < s < 1` and every finite nonnegative penalty. -/
theorem onePhase_initial_interval_minimizer_not_ae_zero
    {s lower upper : ℝ} {K : Kernel 1}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hK : IsEllipticKernel s lower upper K)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (t M : ℝ) (hM : 0 ≤ M) :
    let D : Set (Space 1) := {x | (-1 : ℝ) < x 0 ∧ x 0 < 0}
    ∀ (u : InteractionLift 1 s D),
      (∀ᵐ x ∂volume, 0 ≤ u x) →
      (∀ᵐ x ∂volume, u x ≤ 1) →
      (∀ᵐ x ∂volume.restrict Dᶜ,
        u x = if 0 ≤ x 0 then 1 else 0) →
      (∀ v : InteractionLift 1 s D,
        (v : Space 1 → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space 1 → ℝ) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
            M * (volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
            M * (volume (D ∩ {x | 0 < v x})).toReal) →
      ¬ (∀ᵐ x ∂volume.restrict D, u x = 0) := by
  dsimp only
  intro u _huNonneg _huLeOne hExterior hMinimum hZero
  have huStep := onePhase_initial_interval_ae_step_of_ae_zero u hExterior hZero
  have hUnitVolumeFinite :
      (volume : Measure (Space 1)) (Metric.ball 0 1) < ∞ := measure_ball_lt_top
  have hUnitEnergyFinite : fractionalEnergy s univ univ
      (ballCutoff (0 : Space 1) 1 zero_lt_one) < ∞ :=
    (ballCutoff_memHs (by norm_num : 0 < 1) s hs0 hs1
      (0 : Space 1) 1 zero_lt_one).2
  let V : ℝ := (volume : Measure (Space 1)).real (Metric.ball 0 1)
  let F : ℝ := (fractionalEnergy s univ univ
    (ballCutoff (0 : Space 1) 1 zero_lt_one)).toReal
  let C : ℝ := 1 + (upper / 2) * (1 / 4 : ℝ) ^ ((1 : ℝ) - 2 * s) * F
  let c : ℝ := lower * V ^ 2 / (64 * (2 : ℝ) ^ ((1 : ℝ) + 2 * s))
  let a : ℝ := c / (2 * C)
  let P : ℝ := M * V / 4
  have hV : 0 < V := unit_ball_volume_real_pos (by norm_num : 0 < 1)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hupper0 : 0 ≤ upper := hlower.le.trans hupper
  have hCterm : 0 ≤ (upper / 2) * (1 / 4 : ℝ) ^ ((1 : ℝ) - 2 * s) * F :=
    mul_nonneg (mul_nonneg (div_nonneg hupper0 (by norm_num))
      (Real.rpow_nonneg (by norm_num) _)) hF
  have hC : 0 < C := by dsimp only [C]; linarith only [hCterm]
  have hc : 0 < c := by
    dsimp only [c]
    exact div_pos (mul_pos hlower (sq_pos_of_pos hV))
      (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _))
  have ha : 0 < a := div_pos hc (mul_pos (by norm_num) hC)
  have hP : 0 ≤ P := div_nonneg (mul_nonneg hM hV.le) (by norm_num)
  have haC : 2 * a * C = c := by
    dsimp only [a]
    field_simp [hC.ne']
  have haC' : 2 * a ^ 2 * C = a * c := by
    calc
      _ = a * (2 * a * C) := by ring
      _ = _ := by rw [haC]
  have hδ : 0 < a * c / (P + 1) :=
    div_pos (mul_pos ha hc) (by linarith only [hP])
  obtain ⟨ε, hε, hε1, hεsmall⟩ := initial_exists_small_power hs0 hδ
  let x₀ : Space 1 :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).symm (-3 * ε / 4)
  let η : Space 1 → ℝ := ballCutoff x₀ (ε / 4) (by positivity)
  have hεq : 0 < ε ^ ((1 : ℝ) - 2 * s) := Real.rpow_pos_of_pos hε _
  have hεp : 0 ≤ ε ^ (2 * s) := (Real.rpow_pos_of_pos hε _).le
  have hηEnergy : energyForm K t η η ≤ C * ε ^ ((1 : ℝ) - 2 * s) := by
    have hbound := Interior.ballCutoff_energyForm_le
      (by norm_num : 0 < 1) hs0 hs1 hK hlower hupper t x₀ (ε / 4) (by positivity)
    simp only [Nat.cast_one] at hbound
    have hscale : (ε / 4) ^ ((1 : ℝ) - 2 * s) =
        (1 / 4 : ℝ) ^ ((1 : ℝ) - 2 * s) * ε ^ ((1 : ℝ) - 2 * s) := by
      rw [show ε / 4 = (1 / 4 : ℝ) * ε by ring,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hε.le]
    rw [hscale] at hbound
    change energyForm K t η η ≤
      (upper / 2) * ((1 / 4 : ℝ) ^ ((1 : ℝ) - 2 * s) *
        ε ^ ((1 : ℝ) - 2 * s) * F) at hbound
    dsimp only [C]
    nlinarith only [hbound, hεq]
  have hPair : energyForm K t u η ≤ -c * ε ^ ((1 : ℝ) - 2 * s) :=
    onePhase_initial_cutoff_pairing_bound hs0 hs1 hK hlower hupper t hε hε1 u huStep
  have hVariation := onePhase_initial_interval_cutoff_variation
    hs0 hs1 hK hlower hupper t M hM u hMinimum hZero ε hε hε1 a
  change 0 ≤ 2 * a ^ 2 * energyForm K t η η +
    4 * a * energyForm K t u η + M * (ε / 4 * V) at hVariation
  have hEnergyCost := mul_le_mul_of_nonneg_left hηEnergy
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg a))
  have hPairCost := mul_le_mul_of_nonneg_left hPair
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha.le)
  have hsmall : P * ε ^ (2 * s) < a * c := by
    have hmul := mul_lt_mul_of_pos_right hεsmall
      (by linarith only [hP] : 0 < P + 1)
    have hcancel : (a * c / (P + 1)) * (P + 1) = a * c :=
      div_mul_cancel₀ _ (ne_of_gt (by linarith only [hP] : 0 < P + 1))
    rw [hcancel] at hmul
    nlinarith only [hmul, hεp]
  have hpowers : ε ^ ((1 : ℝ) - 2 * s) * ε ^ (2 * s) = ε := by
    rw [← Real.rpow_add hε,
      show (1 : ℝ) - 2 * s + 2 * s = 1 by ring, Real.rpow_one]
  have hpenalty : P * ε < a * c * ε ^ ((1 : ℝ) - 2 * s) := by
    have hm := mul_lt_mul_of_pos_right hsmall hεq
    calc
      _ = (P * ε ^ (2 * s)) * ε ^ ((1 : ℝ) - 2 * s) := by
        rw [mul_assoc, mul_comm (ε ^ (2 * s)), hpowers]
      _ < _ := hm
  have hphaseCost : M * (ε / 4 * V) = P * ε := by dsimp only [P]; ring
  rw [hphaseCost] at hVariation
  have hEnergyCost' : 2 * a ^ 2 * energyForm K t η η ≤
      (a * c) * ε ^ ((1 : ℝ) - 2 * s) := by
    calc
      _ ≤ 2 * a ^ 2 * (C * ε ^ ((1 : ℝ) - 2 * s)) := hEnergyCost
      _ = _ := by rw [← mul_assoc, haC']
  have hac : 0 < a * c * ε ^ ((1 : ℝ) - 2 * s) :=
    mul_pos (mul_pos ha hc) hεq
  nlinarith only [hVariation, hEnergyCost', hPairCost, hpenalty, hac]

end MathLeanDirichletHeatKernelBounds.Internal
