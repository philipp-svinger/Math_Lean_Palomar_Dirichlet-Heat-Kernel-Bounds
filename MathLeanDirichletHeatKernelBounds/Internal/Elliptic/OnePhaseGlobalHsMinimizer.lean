/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseAffineCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseFunctionalFatou
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Existence of a global `Hˢ) one-phase minimizer for arbitrary signed global `Hˢ` exterior data.
The functional uses the full interaction energy, twice the half-normalized form. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter
open scoped Topology

variable {d : ℕ} {s lower upper : ℝ} {K : Kernel d}

/-- A bounded open set admits a minimizer of the literal global `Hs` one-phase
functional with prescribed exterior datum. Both the minimizing sequence and
its uniform kernel-energy budget are constructed in the proof. The result
applies to every positive dimension and every `0 < s < 1`.

The zero-exterior displacement is retained as well as a.e. exterior agreement.
No sign restriction is placed on the datum or on the competitors. -/
theorem exists_globalHs_onePhase_minimizer
    (hd : 0 < d) (hs : 0 < s) (hs1 : s < 1)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hK : IsEllipticKernel s lower upper K) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (t M : ℝ) (hM : 0 ≤ M) (g : Hs d s) :
    ∃ v : Hs d s, v - g ∈ HsZero d s D ∧
      (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
        (Hs.toL2 s g : Space d → ℝ) ∧
      ∀ w : Hs d s,
        (Hs.toL2 s w : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
          (Hs.toL2 s g : Space d → ℝ) →
        2 * hsEnergyForm K t v v +
            M * (volume (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x})).toReal ≤
          2 * hsEnergyForm K t w w +
            M * (volume (D ∩ {x | 0 < (Hs.toL2 s w : Space d → ℝ) x})).toReal := by
  classical
  let F : Hs d s → ℝ := fun v =>
    2 * hsEnergyForm K t v v +
      M * (volume (D ∩ {x | 0 < (Hs.toL2 s v : Space d → ℝ) x})).toReal
  let A : Set (Hs d s) := {v |
    (Hs.toL2 s v : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
      (Hs.toL2 s g : Space d → ℝ)}
  let S : Set ℝ := F '' A
  let m : ℝ := sInf S
  have hFnonneg (v : Hs d s) : 0 ≤ F v := by
    have henergy : 0 ≤ hsEnergyForm K t v v :=
      (mul_nonneg (div_nonneg hlower.le (by norm_num : (0 : ℝ) ≤ 2))
        ENNReal.toReal_nonneg).trans
          (hsEnergyForm_lower_bound hd hK hlower hupper t v)
    exact add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) henergy)
      (mul_nonneg hM ENNReal.toReal_nonneg)
  have hg : g ∈ A := by
    change (Hs.toL2 s g : Space d → ℝ) =ᵐ[volume.restrict Dᶜ]
      (Hs.toL2 s g : Space d → ℝ)
    exact Filter.EventuallyEq.rfl
  have hSne : S.Nonempty := ⟨F g, ⟨g, hg, rfl⟩⟩
  have hSbelow : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro a ⟨v, _, rfl⟩
    exact hFnonneg v
  have hm_le (w : Hs d s) (hw : w ∈ A) : m ≤ F w :=
    csInf_le hSbelow ⟨w, hw, rfl⟩
  have hm_g : m ≤ F g := hm_le g hg
  have heps_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have heps_le (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    apply (div_le_one₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have happrox : ∀ n : ℕ, ∃ w : Hs d s, w ∈ A ∧
      F w < m + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : sInf S < m + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right m (heps_pos n)
    obtain ⟨a, haS, ha⟩ := exists_lt_of_csInf_lt hSne hlt
    obtain ⟨w, hw, rfl⟩ := haS
    exact ⟨w, hw, ha⟩
  choose u hu huF using happrox
  have hbudget (n : ℕ) : F (u n) ≤ F g + 1 :=
    (huF n).le.trans (add_le_add hm_g (heps_le n))
  have henergy (n : ℕ) :
      hsEnergyForm K t (u n) (u n) ≤ (F g + 1) / 2 := by
    have hphase : 0 ≤ M *
        (volume (D ∩ {x | 0 < (Hs.toL2 s (u n) : Space d → ℝ) x})).toReal :=
      mul_nonneg hM ENNReal.toReal_nonneg
    have hpart : 2 * hsEnergyForm K t (u n) (u n) ≤ F (u n) :=
      le_add_of_nonneg_right hphase
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      hsEnergyForm K t (u n) (u n) * 2 =
          2 * hsEnergyForm K t (u n) (u n) := mul_comm _ _
      _ ≤ F (u n) := hpart
      _ ≤ F g + 1 := hbudget n
  obtain ⟨v, hzero, hvg, k, hk, _, hae⟩ :=
    exists_affine_Hs_ae_subsequence_of_kernel_energy
      hd hs hs1 D hD hb hK hlower hupper t g ((F g + 1) / 2) u hu henergy
  have hupper_conv : Tendsto (fun n : ℕ => m + 1 / ((k n : ℝ) + 1))
      atTop (𝓝 m) := by
    have hsmall : Tendsto (fun n : ℕ => 1 / ((k n : ℝ) + 1))
        atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hk.tendsto_atTop
    simpa only [add_zero] using tendsto_const_nhds.add hsmall
  have hmin : F v ≤ m := by
    apply le_of_forall_pos_le_add
    intro ε hε
    have hevent : ∀ᶠ n : ℕ in atTop,
        m + 1 / ((k n : ℝ) + 1) < m + ε :=
      hupper_conv.eventually (gt_mem_nhds (lt_add_of_pos_right m hε))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hevent
    have htail (n : ℕ) : F (u (k (n + N))) ≤ m + ε :=
      ((huF (k (n + N))).trans (hN (n + N) (Nat.le_add_left N n))).le
    have hae_tail : ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => (Hs.toL2 s (u (k (n + N))) : Space d → ℝ) x)
          atTop (𝓝 ((Hs.toL2 s v : Space d → ℝ) x)) := by
      filter_upwards [hae] with x hx
      exact hx.comp (Filter.tendsto_add_atTop_nat N)
    exact onePhase_globalHs_functional_le_of_ae_and_bound
      hd hK hlower hupper t D hD.measurableSet hb.measure_lt_top M (m + ε) hM
      (fun n => u (k (n + N))) v hae_tail htail
  refine ⟨v, hzero, hvg, ?_⟩
  intro w hw
  exact hmin.trans (hm_le w hw)

end MathLeanDirichletHeatKernelBounds.Internal
