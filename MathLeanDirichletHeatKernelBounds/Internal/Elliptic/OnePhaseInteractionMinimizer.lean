/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionActiveEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseInteractionFunctionalFatou
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Direct minimization of the literal active-pair one-phase functional.

The fixed exterior lift need not belong to global L² or global Hs. Only its
zero-exterior displacements are compactified in global L². All competitors
are genuine interaction lifts with the prescribed exterior values.
-/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Set
open scoped Topology ENNReal

variable {d : ℕ} {s lower upper : ℝ} {K : Kernel d}

private theorem onePhaseInteraction_functional_congr_ae
    (K : Kernel d) (t : ℝ) (D : Set (Space d)) (M : ℝ)
    (u v : Space d → ℝ) (heq : u =ᵐ[volume] v) :
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
        M * (volume (D ∩ {x | 0 < u x})).toReal =
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z) +
        M * (volume (D ∩ {x | 0 < v x})).toReal := by
  have hp := ae_pair_of_ae heq heq
  rw [← space_pair_volume_eq_prod] at hp
  have henergy :
      (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) =
        ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have hsets : (D ∩ {x | 0 < u x}) =ᵐ[volume] (D ∩ {x | 0 < v x}) := by
    filter_upwards [heq] with x hx
    simp only [mem_inter_iff, mem_ofPred_eq, hx]
  rw [henergy, measure_congr hsets]

private theorem onePhaseInteraction_activeEnergy_nonneg
    (K : Kernel d) (t : ℝ) (D : Set (Space d)) (v : Space d → ℝ) :
    0 ≤ ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t v v z := by
  apply integral_nonneg
  intro z
  exact mul_nonneg (mul_self_nonneg _) ENNReal.toReal_nonneg

/-- The regional one-phase functional has a minimizer for every genuine
interaction lift on a bounded open domain. The minimizing sequence, its
relative quadratic budget and its limit are constructed inside the proof.
The comparison is with every same-exterior interaction lift. Positivity is a
separate consequence when the datum is nonnegative. -/
theorem exists_interactionLift_onePhase_minimizer
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t M : ℝ) (hM : 0 ≤ M)
    (g : Variational.InteractionLift d s D) :
    ∃ w : HsZero d s D,
      let u : Space d → ℝ := fun x => g x + Hs.toL2 s (w : Hs d s) x
      u =ᵐ[volume.restrict Dᶜ] (g : Space d → ℝ) ∧
      MemLocalEnergy s D Set.univ u ∧ weightedTailNorm s u < ∞ ∧
      ∀ h : Variational.InteractionLift d s D,
        (h : Space d → ℝ) =ᵐ[volume.restrict Dᶜ] (g : Space d → ℝ) →
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t u u z) +
            M * (volume (D ∩ {x | 0 < u x})).toReal ≤
          (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t h h z) +
            M * (volume (D ∩ {x | 0 < h x})).toReal := by
  classical
  let lift : HsZero d s D → Variational.InteractionLift d s D := fun w =>
    ⟨(fun x => g x + Hs.toL2 s (w : Hs d s) x),
      (interactionLift_add_HsZero_admissible hd hs D hD hb g w).2.1,
      (interactionLift_add_HsZero_admissible hd hs D hD hb g w).2.2⟩
  let F : HsZero d s D → ℝ := fun w =>
    (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t (lift w) (lift w) z) +
      M * (volume (D ∩ {x | 0 < lift w x})).toReal
  let S : Set ℝ := Set.range F
  let m : ℝ := sInf S
  have hFnonneg (w : HsZero d s D) : 0 ≤ F w :=
    add_nonneg (onePhaseInteraction_activeEnergy_nonneg K t D (lift w))
      (mul_nonneg hM ENNReal.toReal_nonneg)
  have hSne : S.Nonempty := ⟨F 0, ⟨0, rfl⟩⟩
  have hSbelow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro a ⟨w, rfl⟩
    exact hFnonneg w
  have hm_le (w : HsZero d s D) : m ≤ F w :=
    csInf_le hSbelow ⟨w, rfl⟩
  have hm_zero : m ≤ F 0 := hm_le 0
  have heps_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have heps_le (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have happrox : ∀ n : ℕ, ∃ w : HsZero d s D,
      F w < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf S < m + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right m (heps_pos n)
    obtain ⟨a, haS, ha⟩ := exists_lt_of_csInf_lt hSne hlt
    obtain ⟨w, rfl⟩ := haS
    exact ⟨w, ha⟩
  choose u huF using happrox
  have hbudget (n : ℕ) : F (u n) ≤ F 0 + 1 :=
    (huF n).le.trans (add_le_add hm_zero (heps_le n))
  have hJg : 0 ≤ ∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t g g z :=
    onePhaseInteraction_activeEnergy_nonneg K t D g
  have hrelative (n : ℕ) :
      hsEnergyForm K t (u n : Hs d s) (u n : Hs d s) +
        2 * energyForm K t g (Hs.toL2 s (u n : Hs d s)) ≤ (F 0 + 1) / 2 := by
    have hphase : 0 ≤ M * (volume (D ∩ {x | 0 < lift (u n) x})).toReal :=
      mul_nonneg hM ENNReal.toReal_nonneg
    have hpart :
        (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand K t (lift (u n)) (lift (u n)) z) ≤ F (u n) :=
      le_add_of_nonneg_right hphase
    have haff := interactionLift_activeEnergy_affine
      hd hK hlower hupper t D hD.measurableSet g (u n)
    change (∫ z in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand K t (lift (u n)) (lift (u n)) z) = _ at haff
    have hbound := hbudget n
    linarith only [hpart, haff, hJg, hbound]
  obtain ⟨w, k, hk, _, hae, hext, hlocal, htail⟩ :=
    exists_interactionLift_HsZero_ae_subsequence_of_relative_budget
      hd hs hs1 D hD hb hK hlower hupper t g ((F 0 + 1) / 2) u hrelative
  have hupper_conv : Tendsto (fun n : ℕ => m + 1 / ((k n : ℝ) + 1))
      atTop (𝓝 m) := by
    have hsmall : Tendsto (fun n : ℕ => 1 / ((k n : ℝ) + 1))
        atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
    simpa only [add_zero] using tendsto_const_nhds.add hsmall
  have hmin : F w ≤ m := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hevent : ∀ᶠ n : ℕ in atTop,
        m + 1 / ((k n : ℝ) + 1) < m + ε :=
      hupper_conv.eventually (gt_mem_nhds (lt_add_of_pos_right m hε))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
    have htail_budget (n : ℕ) : F (u (k (n + N))) ≤ m + ε :=
      ((huF (k (n + N))).trans (hN (n + N) (Nat.le_add_left N n))).le
    have hae_tail : ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => lift (u (k (n + N))) x)
          atTop (𝓝 (lift w x)) := by
      filter_upwards [hae] with x hx
      exact hx.comp (Filter.tendsto_add_atTop_nat N)
    exact onePhase_interactionLift_functional_le_of_ae_and_bound
      hd hK hlower hupper t D hD.measurableSet hb.measure_lt_top M (m + ε) hM
      (fun n => lift (u (k (n + N)))) (lift w) hae_tail htail_budget
  refine ⟨w, hext, hlocal, htail, ?_⟩
  intro h hh
  let z : HsZero d s D := Variational.interactionLift_sub_HsZero hD.measurableSet h g hh
  have hz : (Hs.toL2 s (z : Hs d s) : Space d → ℝ) =ᵐ[volume]
      (fun x => h x - g x) :=
    Variational.interactionLift_sub_HsZero_ae hD.measurableSet h g hh
  have hzh : (lift z : Space d → ℝ) =ᵐ[volume] (h : Space d → ℝ) := by
    filter_upwards [hz] with x hx
    change g x + Hs.toL2 s (z : Hs d s) x = h x
    rw [hx]
    ring
  have hFz : F z =
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand K t h h q) +
        M * (volume (D ∩ {x | 0 < h x})).toReal :=
    onePhaseInteraction_functional_congr_ae K t D M (lift z) h hzh
  change F w ≤ _
  rw [← hFz]
  exact hmin.trans (hm_le z)

end MathLeanDirichletHeatKernelBounds.Internal
