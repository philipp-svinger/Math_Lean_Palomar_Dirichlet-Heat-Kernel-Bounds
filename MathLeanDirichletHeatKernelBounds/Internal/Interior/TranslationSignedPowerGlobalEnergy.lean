/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationSignedPowerEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A regional signed-power energy bound gives a global `Hˢ` estimate after spatial cutoff,
together with joint L² integrability. See Byun2023, lines 1312–1345, and Nowak2021, lines 602–640. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology

/-- Convert the already integrable regional kernel energy before globalizing.
Only the cutoff product needs global L2 membership. In particular there is no
global L2 or global Hs requirement on `v`. -/
private theorem signed_power_cutoff_globalize
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) {K : Kernel d}
    (hK : IsEllipticKernel s lambda Lambda K) (t : ℝ)
    (v : Space d → ℝ)
    (hv : MemLp (fun x => ballCutoff 0 (1 / 4) (by norm_num) x * v x) 2 volume)
    (hE : Integrable (fun z : Space d × Space d =>
      (ballCutoff 0 (1 / 4) (by norm_num) z.1 * v z.1 -
        ballCutoff 0 (1 / 4) (by norm_num) z.2 * v z.2) ^ 2 *
          (K t z.1 z.2).toReal)
        (volume.restrict (ball (0 : Space d) (1 / 2) ×ˢ ball 0 (1 / 2)))) :
    let f : Space d → ℝ := fun x => ballCutoff 0 (1 / 4) (by norm_num) x * v x
    let Q : Set (Space d × Space d) := ball 0 (1 / 2) ×ˢ ball 0 (1 / 2)
    let J : Space d × Space d → ℝ := fun z =>
      (f z.1 ^ 2 + f z.2 ^ 2) * cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)
    MemHs s f ∧ Integrable J volume ∧
      (fractionalEnergy s univ univ f).toReal ≤
        lambda⁻¹ * (∫ z in Q, (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal) +
          ∫ z, J z := by
  intro f Q J
  let E : Space d × Space d → ℝ := fun z =>
    (f z.1 - f z.2) ^ 2 * (K t z.1 z.2).toReal
  let F : Space d × Space d → ℝ := fun z => (gagliardoDifference s f z) ^ 2
  have hQ : MeasurableSet Q := measurableSet_ball.prod measurableSet_ball
  have hfm : AEMeasurable f volume := hv.aestronglyMeasurable.aemeasurable
  let f' := hfm.mk f
  have hff : gagliardoDifference s f =ᵐ[volume] gagliardoDifference s f' := by
    rw [space_pair_volume_eq_prod]
    filter_upwards [ae_pair_of_ae hfm.ae_eq_mk hfm.ae_eq_mk] with z hz
    change (f z.1 - f z.2) / _ = (f' z.1 - f' z.2) / _
    rw [hz.1, hz.2]
  have hFm : AEStronglyMeasurable F volume :=
    (((measurable_gagliardoDifference s hfm.measurable_mk).aemeasurable.congr
      hff.symm).pow_const 2).aestronglyMeasurable
  have hpoint (z : Space d × Space d) : F z ≤ lambda⁻¹ * E z := by
    by_cases hz : z.1 = z.2
    · simp only [F, E, gagliardoDifference, hz, sub_self, zero_div, zero_pow
        (by norm_num : 2 ≠ 0), zero_mul, mul_zero, le_refl]
    · have hk := (kernel_toReal_bounds hK hlambda hLambda t hz).1
      have hh := mul_le_mul_of_nonneg_left hk (sq_nonneg (f z.1 - f z.2))
      have hscaled : lambda * F z ≤ E z := by
        dsimp only [F]
        rw [gagliardoDifference_sq]
        dsimp [E]
        calc
          _ = (f z.1 - f z.2) ^ 2 *
              (lambda / ‖z.1 - z.2‖ ^ ((d : ℝ) + 2 * s)) := by ring
          _ ≤ _ := hh
      calc
        F z = lambda⁻¹ * (lambda * F z) := by rw [← mul_assoc, inv_mul_cancel₀ hlambda.ne', one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hlambda.le)
  have hFnear : Integrable F (volume.restrict Q) := by
    apply (hE.const_mul lambda⁻¹).mono' hFm.restrict
    exact Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint z
  have hJ : Integrable J volume := by
    have hfst := integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1
      (by norm_num : (0 : ℝ) < 1 / 4) hv
    have hsnd := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1
      (by norm_num : (0 : ℝ) < 1 / 4) hv
    convert hfst.add hsnd using 1
    funext z
    exact add_mul _ _ _
  have hJ0 (z : Space d × Space d) : 0 ≤ J z :=
    mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (cutoffEnergyRadialMajorant_nonneg s (1 / 4) _)
  have hFfar : Integrable F (volume.restrict Qᶜ) := by
    apply hJ.integrableOn.mono' hFm.restrict
    filter_upwards [ae_restrict_mem hQ.compl] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcross := ballCutoff_gagliardo_sq_cross_le s (0 : Space d)
      (1 / 4) (by norm_num) v z.1 z.2
      (by simpa only [Q, Set.mem_compl_iff, Prod.eta, show 2 * ((1 : ℝ) / 4) = 1 / 2 by norm_num]
        using hz)
    simpa only [F, J, f, add_mul] using hcross
  have hFI : Integrable F volume := by
    have hh : IntegrableOn F (Q ∪ Qᶜ) volume := integrableOn_union.mpr ⟨hFnear, hFfar⟩
    simpa only [union_compl_self, integrableOn_univ] using hh
  have hHs : MemHs s f := by
    apply (memHs_iff_memLp_gagliardo s f).2
    exact ⟨hv, (memLp_two_iff_integrable_sq
      ((measurable_gagliardoDifference s hfm.measurable_mk).aemeasurable.congr
        hff.symm).aestronglyMeasurable).2 hFI⟩
  have hnear : (∫ z in Q, F z) ≤ lambda⁻¹ * ∫ z in Q, E z := by
    have hh := integral_mono hFnear (hE.const_mul lambda⁻¹) hpoint
    simpa only [integral_const_mul] using hh
  have hfar : (∫ z in Qᶜ, F z) ≤ ∫ z, J z := by
    calc
      _ ≤ ∫ z in Qᶜ, J z := by
        apply integral_mono_ae hFfar hJ.integrableOn
        filter_upwards [ae_restrict_mem hQ.compl] with z hz
        have hh := ballCutoff_gagliardo_sq_cross_le s (0 : Space d)
          (1 / 4) (by norm_num) v z.1 z.2
          (by simpa only [Q, Set.mem_compl_iff, Prod.eta, show 2 * ((1 : ℝ) / 4) =
            1 / 2 by norm_num] using hz)
        simpa only [F, J, f, add_mul] using hh
      _ ≤ _ := setIntegral_le_integral hJ (Eventually.of_forall hJ0)
  refine ⟨hHs, hJ, ?_⟩
  rw [fractionalEnergy_toReal_eq_integral_gagliardo_sq s f hFI,
    ← integral_add_compl hQ hFI]
  exact add_le_add hnear hfar

/-- The exterior majorant is exactly an actual L2 mass times cutoff energy.
This is an identity of finite ordinary integrals, proved after integrability. -/
private theorem signed_power_cutoff_exterior_integral
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {f : Space d → ℝ} (hf : MemLp f 2 volume) :
    (∫ z : Space d × Space d,
      (f z.1 ^ 2 + f z.2 ^ 2) *
        cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) =
      2 * (∫ x, f x ^ 2) *
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * (1 / 4 : ℝ) ^ (-2 * s)) := by
  have hfst := integrable_sq_mul_cutoffEnergyRadialMajorant_fst hd hs0 hs1
    (by norm_num : (0 : ℝ) < 1 / 4) hf
  have hsnd := integrable_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1
    (by norm_num : (0 : ℝ) < 1 / 4) hf
  have hswap :
      (∫ z : Space d × Space d, f z.1 ^ 2 *
        cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)) =
      ∫ z : Space d × Space d, f z.2 ^ 2 *
        cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2) := by
    rw [space_pair_volume_eq_prod]
    rw [← integral_prod_swap (fun z : Space d × Space d =>
      f z.1 ^ 2 * cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2))]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      dsimp only [Prod.swap]
      rw [show z.2 - z.1 = -(z.1 - z.2) by abel,
        cutoffEnergyRadialMajorant_neg]
  simp_rw [add_mul]
  rw [integral_add hfst hsnd, hswap,
    integral_sq_mul_cutoffEnergyRadialMajorant hd hs0 hs1 (by norm_num) hf,
    integral_cutoffEnergyRadialMajorant hd hs0 hs1 (by norm_num : (0 : ℝ) < 1 / 4)]
  ring

/-- The weak equation supplies global fractional-energy membership for the cutoff signed power,
with the regional kernel energy and buffered exterior term kept separate. -/
theorem publicWeak_translation_signed_power_global_spatial_energy
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (p : ℝ) (hp : 2 ≤ p)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0)
    (htrans : ∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (h : Space d) (hh : ‖h‖ ≤ (1 : ℝ) / 8) :
    let I : Set ℝ := Ioo (-1 : ℝ) 0
    let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
    let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
    let V : ℝ → ℝ := fun a => |a| ^ ((p - 1) / 2) * a
    let f : SpaceTime d → ℝ := fun z => eta z.2 * V (w z)
    let N : Set (Space d) := ball 0 (1 / 2)
    let Q : Set (Space d × Space d) := N ×ˢ N
    MemLp f 2 (volume.restrict (I ×ˢ univ)) ∧
    ∀ᵐ t ∂volume.restrict I,
      let E : Space d × Space d → ℝ := fun z =>
        (f (t, z.1) - f (t, z.2)) ^ 2 * (K t z.1 z.2).toReal
      let R : Space d × Space d → ℝ := fun z =>
        (eta z.1 - eta z.2) ^ 2 *
          (|w (t, z.1)| ^ (p + 1) + |w (t, z.2)| ^ (p + 1)) *
          (K t z.1 z.2).toReal
      let P := energyIntegrand K t (fun x => w (t, x))
        (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))
      let J : Space d × Space d → ℝ := fun z =>
        (f (t, z.1) ^ 2 + f (t, z.2) ^ 2) *
          cutoffEnergyRadialMajorant s (1 / 4) (z.1 - z.2)
      MemHs s (fun x => f (t, x)) ∧
      Integrable E (volume.restrict Q) ∧ Integrable R (volume.restrict Q) ∧
      Integrable P (volume.restrict Q) ∧ Integrable J volume ∧
      (∫ z, J z) = 2 * (∫ x, f (t, x) ^ 2) *
        (((d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) *
          ((2 - 2 * s)⁻¹ + (2 * s)⁻¹)) * (1 / 4 : ℝ) ^ (-2 * s)) ∧
      (fractionalEnergy s univ univ (fun x => f (t, x))).toReal ≤
        lambda⁻¹ * (∫ z in Q, E z) + ∫ z, J z ∧
      (1 / (4 * (p + 1))) * (∫ z in Q, E z) ≤
        (∫ z in Q, P z) + 16 * (∫ z in Q, R z) := by
  intro I w eta V f N Q
  obtain ⟨hw, hwtail, hwbound⟩ := publicWeak_translation_difference_tail
    hd hs0 hs1 hu htrans htail hlocal h hh
  obtain ⟨_, _, hregional⟩ := publicWeak_translation_signed_power_regional_energy
    hd hs0 hs1 hlambda hLambda p hp hK hu htrans htail hlocal h hh
  have hwm := hw.2.2.2.1.aemeasurable
  let W : SpaceTime d → ℝ := hwm.mk w
  have hW : Measurable W := hwm.measurable_mk
  have hsec : ∀ᵐ t ∂volume.restrict I,
      (fun x => w (t, x)) =ᵐ[volume] (fun x => W (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      ae_slices_of_ae_spacetime_restrict (D := univ) hwm.ae_eq_mk
  have hVcont : Continuous V :=
    (continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ (p - 1) / 2))).mul
      continuous_id
  let : IsFiniteMeasure ((volume : Measure (Space d)).restrict N) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have heta : Measurable eta :=
    (ballCutoff_contDiff (0 : Space d) (1 / 4) (by norm_num)).continuous.measurable
  have hfmeas : AEStronglyMeasurable f (volume.restrict (I ×ˢ univ)) :=
    ((heta.comp measurable_snd).aemeasurable.mul
      (hVcont.measurable.comp_aemeasurable hwm)).aestronglyMeasurable
  let A : Set (SpaceTime d) := I ×ˢ N
  have hA : MeasurableSet A := measurableSet_Ioo.prod measurableSet_ball
  have hsub : A ⊆ I ×ˢ (univ : Set (Space d)) := fun _ hz => ⟨hz.1, mem_univ _⟩
  let : IsFiniteMeasure ((volume : Measure (SpaceTime d)).restrict A) := by
    rw [spacetime_restrict_eq_prod]
    infer_instance
  have hWbound : ∀ᵐ z ∂volume.restrict A, |W z| ≤ 2 := by
    rw [spacetime_restrict_eq_prod]
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (continuous_abs.measurable.comp hW)
      measurable_const)).2
    filter_upwards [hsec, hwbound] with t ht hb
    have hbN := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
    have htN : (fun x => w (t, x)) =ᵐ[volume.restrict N]
        (fun x => W (t, x)) := ae_restrict_of_ae ht
    filter_upwards [hbN, htN] with x hx heq
    change |W (t, x)| ≤ 2
    rw [← heq]
    exact hx
  have hwA : ∀ᵐ z ∂volume.restrict A, |w z| ≤ 2 := by
    have heq := ae_restrict_of_ae_restrict_of_subset hsub hwm.ae_eq_mk
    filter_upwards [hWbound, heq] with z hz heq
    change w z = W z at heq
    rwa [heq]
  have hfA : MemLp f 2 (volume.restrict A) := by
    apply MemLp.of_bound
      (hfmeas.mono_measure (Measure.restrict_mono hsub le_rfl))
      ((2 : ℝ) ^ ((p - 1) / 2) * 2)
    filter_upwards [hwA] with z hz
    have hη := ballCutoff_mem_Icc (0 : Space d) (1 / 4) (by norm_num) z.2
    have hv : |V (w z)| ≤ (2 : ℝ) ^ ((p - 1) / 2) * 2 := by
      dsimp only [V]
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul
        (Real.rpow_le_rpow (abs_nonneg _) hz (by linarith : 0 ≤ (p - 1) / 2))
        hz (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hη.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hη.2).trans hv
  have hfIndicator : MemLp (A.indicator f) 2 volume :=
    (memLp_indicator_iff_restrict hA.nullMeasurableSet).2 hfA
  have hfJoint : MemLp f 2 (volume.restrict (I ×ˢ univ)) := by
    apply MemLp.ae_eq (f := A.indicator f) (g := f) ?_
      (hfIndicator.mono_measure Measure.restrict_le_self)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
    by_cases hx : z.2 ∈ N
    · exact indicator_of_mem (show z ∈ A from ⟨hz.1, hx⟩) f
    · have hη : eta z.2 = 0 := by
        by_contra hne
        have hsupp : z.2 ∈ ball (0 : Space d) (3 * (1 / 4) / 4) := by
          rw [← ballCutoff_support (0 : Space d) (1 / 4) (by norm_num)]
          exact hne
        exact hx (ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 1 / 2) hsupp)
      rw [indicator_of_notMem (fun hza : z ∈ A => hx hza.2)]
      dsimp only [f]
      rw [hη, zero_mul]
  refine ⟨hfJoint, ?_⟩
  filter_upwards [hregional, hwbound, hsec] with t ht hb hs
  obtain ⟨hE, hR, hP, hE0, hR0, hcoerc⟩ := ht
  have hwmeas : AEMeasurable (fun x => w (t, x)) volume :=
    (hW.comp (measurable_const.prodMk measurable_id)).aemeasurable.congr hs.symm
  have hvmeas : AEStronglyMeasurable (fun x => V (w (t, x))) (volume.restrict N) :=
    (hVcont.measurable.comp_aemeasurable
      (hwmeas.mono_measure Measure.restrict_le_self)).aestronglyMeasurable
  have hbN : ∀ᵐ x ∂volume.restrict N, |w (t, x)| ≤ 2 :=
    ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
  have hvLp : MemLp (fun x => V (w (t, x))) 2 (volume.restrict N) := by
    apply MemLp.of_bound hvmeas ((2 : ℝ) ^ ((p - 1) / 2) * 2)
    filter_upwards [hbN] with x hx
    dsimp only [V]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith : 0 ≤ (p - 1) / 2))
      hx (abs_nonneg _) (Real.rpow_nonneg (by norm_num) _)
  have hfLp : MemLp (fun x => f (t, x)) 2 volume := by
    apply ballCutoff_mul_memLp_of_ball (0 : Space d) (1 / 4) (by norm_num)
    simpa only [show 2 * ((1 : ℝ) / 4) = 1 / 2 by norm_num] using hvLp
  obtain ⟨hHs, hJ, hglobal⟩ := signed_power_cutoff_globalize hd hs0 hs1
    hlambda hLambda hK t (fun x => V (w (t, x))) hfLp hE
  have hmass := signed_power_cutoff_exterior_integral hd hs0 hs1 hfLp
  exact ⟨hHs, hE, hR, hP, hJ, hmass, hglobal, hcoerc⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
