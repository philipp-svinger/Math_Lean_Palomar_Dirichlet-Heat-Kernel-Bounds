/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Euler inequality and order for a regional one-phase minimum. The minimum is an interaction
lift, and its same-exterior differences and variations lie in global `Hˢ`. See Ros-Oton–Weidner,
lines 784–822. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Set Filter
open scoped ENNReal Topology

private theorem interactionEuler_nonpos_of_small_linear_bound (a b : ℝ)
    (h : ∀ e : ℝ, 0 < e → a ≤ e * b) : a ≤ 0 := by
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℝ)⁻¹) * b) atTop (𝓝 0) := by
    simpa only [zero_mul, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const b)
  apply ge_of_tendsto hlim
  exact Eventually.of_forall fun n => h _ (by positivity)

private theorem interactionEuler_activeEnergy_congr_ae
    {d : ℕ} (K : Kernel d) (t : ℝ) (D : Set (Space d))
    {f g : Space d → ℝ} (h : f =ᵐ[volume] g) :
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t f f z) =
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t g g z := by
  have hp := ae_pair_of_ae h h
  rw [← space_pair_volume_eq_prod] at hp
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hp] with z hz
  simp only [energyIntegrand, hz.1, hz.2]

/-- A literal regional variational minimum gives the Euler inequality for
every actual nonnegative zero-exterior energy test. -/
theorem onePhase_interactionLift_minimizer_subsolution
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (_hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (M : ℝ) (hM : 0 ≤ M)
    (u : Variational.InteractionLift d s D)
    (hminimum : ∀ v : Variational.InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal) :
    ∀ p : HsZero d s D,
      (∀ᵐ x ∂volume, 0 ≤ (Hs.toL2 s (p : Hs d s) : Space d → ℝ) x) →
      energyForm K t u (Hs.toL2 s (p : Hs d s)) ≤ 0 := by
  intro p hp
  let q : Hs d s := p
  let f : Space d → ℝ := Hs.toL2 s q
  apply interactionEuler_nonpos_of_small_linear_bound
    (energyForm K t u (Hs.toL2 s q)) (hsEnergyForm K t q q / 2)
  intro e he
  let w : HsZero d s D := (-e) • p
  let v : Variational.InteractionLift d s D :=
    ⟨(fun x => u x + Hs.toL2 s (w : Hs d s) x),
      (interactionLift_add_HsZero_admissible hd hs D hD hb u w).2.1,
      (interactionLift_add_HsZero_admissible hd hs D hD hb u w).2.2⟩
  have hwrep : (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => -e * f x) := by
    change (Hs.toL2 s ((-e) • q) : Space d → ℝ) =ᵐ[volume] _
    rw [Hs.toL2_smul]
    filter_upwards [Lp.coeFn_smul (-e) (Hs.toL2 s q)] with x hx
    simpa only [Pi.smul_apply, smul_eq_mul] using hx
  have hvrep : (v : Space d → ℝ) =ᵐ[volume] (fun x => u x - e * f x) := by
    filter_upwards [hwrep] with x hx
    change u x + Hs.toL2 s (w : Hs d s) x = _
    rw [hx]
    ring
  have hext : (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) :=
    (interactionLift_add_HsZero_admissible hd hs D hD hb u w).1
  have hphase : volume (D ∩ {x | 0 < v x}) ≤ volume (D ∩ {x | 0 < u x}) := by
    apply measure_mono_ae
    filter_upwards [hvrep, hp] with x hx hpx
    intro hxin
    refine ⟨hxin.1, ?_⟩
    have hpos : 0 < u x - e * f x := by
      simpa only [mem_ofPred_eq, hx] using hxin.2
    exact lt_of_lt_of_le hpos (sub_le_self _ (mul_nonneg he.le hpx))
  have hphasefin : volume (D ∩ {x | 0 < u x}) < ∞ :=
    (measure_mono inter_subset_left).trans_lt hb.measure_lt_top
  have hcost := mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hphasefin.ne hphase) hM
  have hmin := hminimum v hext
  have hJu : (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) ≤
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z := by
    linarith only [hmin, hcost]
  have haff := interactionLift_activeEnergy_affine hd hK hlower hupper t D
    hD.measurableSet u w
  have hwself : hsEnergyForm K t (w : Hs d s) (w : Hs d s) =
      e ^ 2 * hsEnergyForm K t q q := by
    change hsEnergyForm K t ((-e) • q) ((-e) • q) = _
    rw [hsEnergyForm_smul_left hd hK hlower hupper,
      hsEnergyForm_smul_right hd hK hlower hupper]
    ring
  have hwcross : energyForm K t u (Hs.toL2 s (w : Hs d s)) =
      -e * energyForm K t u (Hs.toL2 s q) :=
    Variational.interactionLift_smul_right hd hK hlower hupper t (-e) u p
  change (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) = _ at haff
  rw [hwself, hwcross] at haff
  have hprod : e * (2 * energyForm K t u (Hs.toL2 s q) -
      e * hsEnergyForm K t q q) ≤ 0 := by
    nlinarith only [hJu, haff]
  have hlinear : 2 * energyForm K t u (Hs.toL2 s q) -
      e * hsEnergyForm K t q q ≤ 0 := by
    by_contra hnot
    exact (not_lt_of_ge hprod) (mul_pos he (lt_of_not_ge hnot))
  linarith only [hlinear]

private theorem interactionEuler_positivePart_admissible
    {d : ℕ} {s : ℝ} {D : Set (Space d)}
    (u : Variational.InteractionLift d s D) :
    MemLocalEnergy s D univ (positivePart ∘ u) ∧
      weightedTailNorm s (positivePart ∘ u) < ∞ := by
  have hlocal : MemLocalEnergy s D univ (positivePart ∘ u) := by
    refine ⟨positivePart_lipschitz.continuous.measurable.comp_aemeasurable
      u.localEnergy.1, ?_, ?_⟩
    · exact positivePart_lipschitz.comp_memLp (by simp only [positivePart, max_self])
        u.localEnergy.2.1
    · exact (fractionalEnergy_positivePart_le s D univ u).trans_lt u.localEnergy.2.2
  refine ⟨hlocal, lt_of_le_of_lt ?_ u.tail⟩
  unfold weightedTailNorm
  apply lintegral_mono
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
  change |positivePart (u x)| ≤ |u x|
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_abs_self _) (abs_nonneg _)

private theorem interactionEuler_positivePart_sub (a : ℝ) :
    positivePart a - a = negativePart a := by
  unfold positivePart negativePart
  by_cases ha : 0 ≤ a
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), sub_self]
  · have ha' : a ≤ 0 := le_of_not_ge ha
    rw [max_eq_right ha', max_eq_left (neg_nonneg.mpr ha'), zero_sub]

/-- Nonnegative exterior data forces every literal regional one-phase
minimizer to be nonnegative globally almost everywhere. -/
theorem onePhase_interactionLift_minimizer_nonnegative
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (_hs1 : s < 1) {K : Kernel d}
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t : ℝ) (D : Set (Space d))
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (M : ℝ) (_hM : 0 ≤ M)
    (u : Variational.InteractionLift d s D)
    (hexterior : ∀ᵐ x ∂volume.restrict Dᶜ, 0 ≤ u x)
    (hminimum : ∀ v : Variational.InteractionLift d s D,
      (v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) →
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
          M * (volume (D ∩ {x | 0 < v x})).toReal) :
    ∀ᵐ x ∂volume, 0 ≤ u x := by
  let p : Variational.InteractionLift d s D :=
    ⟨positivePart ∘ u, (interactionEuler_positivePart_admissible u).1,
      (interactionEuler_positivePart_admissible u).2⟩
  have hpext : (p : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (u : Space d → ℝ) := by
    filter_upwards [hexterior] with x hx
    exact max_eq_left hx
  have hphase : volume (D ∩ {x | 0 < p x}) = volume (D ∩ {x | 0 < u x}) := by
    congr 1
    ext x
    simp only [p, Function.comp_apply, positivePart, mem_inter_iff, mem_ofPred_eq,
      lt_max_iff, lt_self_iff_false, or_false]
  have hmin := hminimum p hpext
  rw [hphase] at hmin
  have hJu : (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) ≤
      ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t p p z := by
    linarith only [hmin]
  let w : HsZero d s D :=
    Variational.interactionLift_sub_HsZero hD.measurableSet p u hpext
  let f : Space d → ℝ := Hs.toL2 s (w : Hs d s)
  have hwrep : f =ᵐ[volume] (fun x => p x - u x) :=
    Variational.interactionLift_sub_HsZero_ae hD.measurableSet p u hpext
  have hwneg : f =ᵐ[volume] (negativePart ∘ u) := by
    filter_upwards [hwrep] with x hx
    rw [hx]
    exact interactionEuler_positivePart_sub (u x)
  have hpaff : (p : Space d → ℝ) =ᵐ[volume] (fun x => u x + f x) := by
    filter_upwards [hwrep] with x hx
    rw [hx]
    ring
  have haff := interactionLift_activeEnergy_affine hd hK hlower hupper t D
    hD.measurableSet u w
  rw [← interactionEuler_activeEnergy_congr_ae K t D hpaff] at haff
  have hbudget : 0 ≤ 2 * hsEnergyForm K t (w : Hs d s) (w : Hs d s) +
      4 * energyForm K t u f := by
    linarith only [hJu, haff]
  have huwI : Integrable (energyIntegrand K t u f)
      (volume : Measure (Space d × Space d)) :=
    Variational.interactionLift_pair_integrable hd hK hlower hupper t u w
  have hf : MemHs s f := Hs.memHs_rep s (w : Hs d s)
  have hwwI : Integrable (energyIntegrand K t f f)
      (volume : Measure (Space d × Space d)) :=
    energyIntegrand_integrable hd hK hlower hupper t f f hf hf
  have hpair := ae_pair_of_ae hwneg hwneg
  rw [← space_pair_volume_eq_prod] at hpair
  have hpoint : ∀ᵐ z ∂(volume : Measure (Space d × Space d)),
      energyIntegrand K t u f z ≤ -energyIntegrand K t f f z := by
    filter_upwards [hpair] with z hz
    have hmul := mul_le_mul_of_nonneg_right
      (negativePart_increment (u z.1) (u z.2))
      (ENNReal.toReal_nonneg : 0 ≤ (K t z.1 z.2).toReal)
    simpa only [energyIntegrand, hz.1, hz.2, Function.comp_apply, pow_two,
      neg_mul] using hmul
  have hint := integral_mono_ae huwI hwwI.neg hpoint
  simp only [Pi.neg_apply, integral_neg] at hint
  have huw : energyForm K t u f =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, energyIntegrand K t u f z := by
    unfold energyForm
    rw [integral_space_pair_eq_iterated _ huwI]
    rfl
  have hww : hsEnergyForm K t (w : Hs d s) (w : Hs d s) =
      (1 / 2 : ℝ) * ∫ z : Space d × Space d, energyIntegrand K t f f z := by
    unfold hsEnergyForm
    exact energyForm_eq_productIntegral hd hK hlower hupper t f f hf hf
  have hcross : energyForm K t u f ≤
      -hsEnergyForm K t (w : Hs d s) (w : Hs d s) := by
    rw [huw, hww]
    linarith only [hint]
  have hE : hsEnergyForm K t (w : Hs d s) (w : Hs d s) ≤ 0 := by
    linarith only [hbudget, hcross]
  obtain ⟨c, hc, hco⟩ :=
    Variational.kernel_uniform_coercivity hd hs D hD hb hK hlower hupper
  have hcoercive := hco t w
  rw [kernelBilin_apply] at hcoercive
  have hn : ‖w‖ = 0 := by
    by_contra hn
    have hpw : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
    have hpos : 0 < c * ‖w‖ ^ 2 := mul_pos hc (sq_pos_of_pos hpw)
    exact (not_lt_of_ge (hcoercive.trans hE)) hpos
  have hwzero : w = 0 := norm_eq_zero.mp hn
  have hfzero : f =ᵐ[volume] (0 : Space d → ℝ) := by
    have hL2 : Hs.toL2 s (w : Hs d s) = 0 := by
      rw [hwzero]
      rfl
    change (Hs.toL2 s (w : Hs d s) : Space d → ℝ) =ᵐ[volume] _
    rw [hL2]
    exact Lp.coeFn_zero ℝ 2 volume
  filter_upwards [hpaff, hfzero] with x hx hz
  have hpx : 0 ≤ p x := le_max_right _ _
  simpa only [hx, hz, Pi.zero_apply, add_zero] using hpx

end MathLeanDirichletHeatKernelBounds.Internal
