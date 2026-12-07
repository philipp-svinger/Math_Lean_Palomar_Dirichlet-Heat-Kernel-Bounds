/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionOperator
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.PhysicalWeakHolderClosedTop
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEvolutionLocalBound
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEnergyEvolution
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEvolutionSections
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ContinuousAEBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Closed-top interior charts for the homogeneous Dirichlet evolution with a
measurable elliptic kernel on a bounded open domain. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Metric Set
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Interior
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity
open scoped ENNReal

/-- A fitted interior chart from the public weak equation and the original
uniform spatial L² budget. The budget is needed only on the backward interval of
radius `2 * r`. The structural exponent is independent of the domain and the
chart, and the chart constant is uniform in the kernel and the solution. -/
theorem dirichlet_rough_weak_interior_chart_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ beta : ℝ, 0 < beta ∧ beta < min 1 (2 * s) ∧
      ∀ (Ω : Set (Space d)), IsOpen Ω → Bornology.IsBounded Ω →
      ∀ r : ℝ, 0 < r →
      ∃ C : ℝ, 0 < C ∧
        ∀ (a b t₀ : ℝ) (x₀ : Space d),
          a < t₀ - (2 * r) ^ (2 * s) → t₀ ≤ b → closedBall x₀ (2 * r) ⊆ Ω →
          ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
          ∀ (u : SpaceTime d → ℝ) (M : ℝ), 0 ≤ M →
            IsWeakSolution s K (Ioo a b) Ω u 0 →
            (∀ z, z.2 ∉ Ω → u z = 0) →
            (∀ t ∈ backwardInterval s t₀ (2 * r),
              MemLp (fun x => u (t, x)) 2 (volume.restrict Ω) ∧
                (eLpNorm (fun x => u (t, x)) 2 (volume.restrict Ω)).toReal ≤ M) →
            let l := t₀ - (1 / 4 : ℝ) * r ^ (2 * s)
            let D := Ioc l t₀ ×ˢ ball x₀ (r / 4)
            ∃ v : SpaceTime d → ℝ, ContinuousOn v D ∧
              u =ᵐ[volume.restrict D] v ∧
              (∀ z ∈ D, |v z| ≤ C * M) ∧
              ∀ z ∈ D, ∀ w ∈ D, |v z - v w| ≤ C * M *
                (‖z.2 - w.2‖ ^ beta + |z.1 - w.1| ^ (beta / (2 * s))) := by
  obtain ⟨beta, H, hbeta, hbetaCap, hH, hHolder⟩ :=
    publicWeak_physical_bounded_parabolic_holder_closedTop_exists
      hd hs hs₁ lower upper hlower hupper
  refine ⟨beta, hbeta, hbetaCap, ?_⟩
  intro Ω hΩ hBounded r hr
  have hR : 0 < 2 * r := mul_pos zero_lt_two hr
  obtain ⟨A, hA, hLocal⟩ :=
    dirichletEvolution_local_bound hd hs hs₁ hds lower upper hlower hupper
      Ω hΩ hBounded (2 * r) hR
  let B : ℝ := (r / 2) ^ (-(d : ℝ)) *
    Real.sqrt ((volume : Measure (Space d)) Ω).toReal
  let L : ℝ := H * (A + B) / r ^ beta
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL : 0 < L := div_pos (mul_pos hH (add_pos_of_pos_of_nonneg hA hB))
    (Real.rpow_pos_of_pos hr _)
  refine ⟨A + L, add_pos hA hL, ?_⟩
  intro a b t₀ x₀ hstart htop hfit K hK u M hM hu hzero hsections l D
  let a₀ := t₀ - (2 * r) ^ (2 * s)
  have hOuter : backwardInterval s t₀ (2 * r) ⊆ Ioo a b :=
    fun _ ht => ⟨hstart.trans ht.1, ht.2.trans_le htop⟩
  have hStrip : IsWeakSolution s K (Ioo a₀ t₀) Ω u 0 :=
    IsWeakSolution.restrict s K (Ioo a b) (Ioo a₀ t₀) Ω Ω u 0
      hu isOpen_Ioo hOuter hΩ Subset.rfl
  have hInner : backwardInterval s t₀ r ⊆ Ioo a₀ t₀ := by
    have hpow : r ^ (2 * s) ≤ (2 * r) ^ (2 * s) :=
      Real.rpow_le_rpow hr.le (by linarith only [hr]) (mul_nonneg zero_le_two hs.le)
    exact backwardInterval_subset (sub_le_sub_left hpow t₀) le_rfl
  have hBall : ball x₀ r ⊆ Ω :=
    (ball_subset_ball (show r ≤ 2 * r by linarith only [hr])).trans
      (ball_subset_closedBall.trans hfit)
  have hWeak : IsWeakSolution s K (Ioo (t₀ - r ^ (2 * s)) t₀)
      (ball x₀ r) u (fun _ => 0) :=
    IsWeakSolution.restrict s K (Ioo a₀ t₀) (backwardInterval s t₀ r) Ω (ball x₀ r)
      u 0 hStrip isOpen_Ioo hInner isOpen_ball hBall
  have hBound := (hLocal a₀ t₀ t₀ x₀ K hK Subset.rfl u M hM
    hStrip hzero hsections).2
  have hHeight : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (t₀ - r ^ (2 * s)) t₀ ×ˢ ball x₀ r), |u z| ≤ A * M := by
    simpa only [centeredCylinder, univ_inter, backwardInterval,
      show 2 * r / 2 = r by ring] using hBound
  have hTailBound : tailTimeNorm ∞ (backwardInterval s t₀ r) s (r / 2) x₀ u ≤
      ENNReal.ofReal (B * M) :=
    (dirichlet_evolution_local_data hs Ω hΩ hBounded a₀ t₀ t₀ r x₀ hr
      hInner u M hM hStrip.2.2.2.1 hzero hsections).2.1
  have hTailFinite := hTailBound.trans_lt ENNReal.ofReal_lt_top
  have hTailReal : (tailTimeNorm ∞ (backwardInterval s t₀ r) s (r / 2) x₀ u).toReal ≤
      B * M :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hTailBound).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hB hM))
  obtain ⟨vD, hvD, hAgree, hPair⟩ :=
    hHolder t₀ x₀ r hr K hK u hWeak hTailFinite (A * M) (mul_nonneg hA.le hM) hHeight
  classical
  have hDmeas : MeasurableSet D := measurableSet_Ioc.prod measurableSet_ball
  let v (z : SpaceTime d) := if hz : z ∈ D then vD ⟨z, hz⟩ else 0
  have hvOn (z : SpaceTime d) (hz : z ∈ D) : v z = vD ⟨z, hz⟩ := dite_eq_left hz
  have hv : ContinuousOn v D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hEq : D.domRestrict v = vD := funext fun z => hvOn z.val z.property
    rw [hEq]
    exact hvD
  have hRep : u =ᵐ[volume.restrict D] v := by
    have hDep : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D,
        ∀ hz : z ∈ D, u z = vD ⟨z, hz⟩ := by
      apply (ae_restrict_iff_subtype hDmeas).mpr
      filter_upwards [hAgree] with z hz
      intro _
      exact hz
    filter_upwards [hDep, ae_restrict_mem hDmeas] with z hz hzD
    exact (hz hzD).trans (hvOn z hzD).symm
  have hBeforeTop : Ioo l t₀ ×ˢ ball x₀ (r / 4) ⊆
      Ioo (t₀ - r ^ (2 * s)) t₀ ×ˢ ball x₀ r := by
    refine Set.prod_mono ?_ (ball_subset_ball (by linarith only [hr]))
    intro t ht
    have hp := Real.rpow_pos_of_pos hr (2 * s)
    exact ⟨(show t₀ - r ^ (2 * s) ≤ l by dsimp [l]; linarith only [hp]).trans_lt ht.1, ht.2⟩
  have hHeightD : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D, |u z| ≤ A * M := by
    have h := ae_restrict_of_ae_restrict_of_subset hBeforeTop hHeight
    rw [spacetime_volume_restrict_Ioo_eq_Ioc l t₀ (ball x₀ (r / 4))] at h
    exact h
  have hHeightSub : ∀ᵐ z : D ∂(volume : Measure (SpaceTime d)).comap
      (Subtype.val : D → SpaceTime d), |vD z| ≤ A * M := by
    have h := (ae_restrict_iff_subtype hDmeas).mp
      (show ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict D,
        ∀ _ : z ∈ D, |u z| ≤ A * M by
          filter_upwards [hHeightD] with z hz using fun _ => hz)
    filter_upwards [h, hAgree] with z hz hvz
    rw [← hvz]
    exact hz z.property
  have hl : l < t₀ := sub_lt_self _ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hr _))
  have hvHeight := continuous_abs_le_closedTopCylinder l t₀ hl x₀ (r / 4)
    (by positivity) vD hvD (A * M) hHeightSub
  refine ⟨v, hv, hRep, ?_, ?_⟩
  · intro z hz
    rw [hvOn z hz]
    exact (hvHeight ⟨z, hz⟩).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL.le) hM)
  · intro z hz w hw
    rw [hvOn z hz, hvOn w hw]
    let G := ‖z.2 - w.2‖ ^ beta + |z.1 - w.1| ^ (beta / (2 * s))
    have hG : 0 ≤ G := add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
    have hScale :
        (‖z.2 - w.2‖ / r) ^ beta +
          (|z.1 - w.1| / r ^ (2 * s)) ^ (beta / (2 * s)) = G / r ^ beta := by
      rw [Real.div_rpow (norm_nonneg _) hr.le,
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, mul_div_cancel₀ beta (show 2 * s ≠ 0 by positivity)]
      exact (add_div _ _ _).symm
    have h := hPair ⟨z, hz⟩ ⟨w, hw⟩
    change |vD ⟨z, hz⟩ - vD ⟨w, hw⟩| ≤ H *
      ((‖z.2 - w.2‖ / r) ^ beta +
        (|z.1 - w.1| / r ^ (2 * s)) ^ (beta / (2 * s))) *
      (A * M + (tailTimeNorm ∞ (backwardInterval s t₀ r) s (r / 2) x₀ u).toReal) at h
    rw [hScale] at h
    calc
      _ ≤ H * (G / r ^ beta) * (A * M + B * M) :=
        h.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hTailReal)
          (mul_nonneg hH.le (div_nonneg hG (Real.rpow_nonneg hr.le _))))
      _ = L * M * G := by dsimp [L]; ring
      _ ≤ (A + L) * M * G :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) hM) hG

/-- One public weak representative of the canonical homogeneous evolution for
each L² load supplies every fitted interior chart. The continuous chart agrees
with the original evolution on every spatial section, including the top. -/
theorem dirichlet_rough_evolution_interior_chart_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) :
    ∃ beta : ℝ, 0 < beta ∧ beta < min 1 (2 * s) ∧
      ∀ (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω),
      ∃ C : Ioi (0 : ℝ) → ℝ, (∀ r, 0 < C r) ∧
        ∀ (a b : ℝ), a < b →
          ∀ (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
            (g : Lp ℝ 2 (volume.restrict Ω)),
            ∃ u : SpaceTime d → ℝ,
              IsWeakSolution s K (Ioo a b) Ω u 0 ∧
              (∀ t x, x ∉ Ω → u (t, x) = 0) ∧
              (∀ t, ∀ ht : t ∈ Icc a b,
                (fun x => u (t, x)) =ᵐ[volume.restrict Ω]
                  (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
                    a t ht.1 g : Space d → ℝ)) ∧
              ∀ (r : Ioi (0 : ℝ)) (t₀ : ℝ) (x₀ : Space d),
                a < t₀ - (2 * r.val) ^ (2 * s) →
                t₀ ≤ b → closedBall x₀ (2 * r.val) ⊆ Ω →
                let l := t₀ - (1 / 4 : ℝ) * r.val ^ (2 * s)
                let B := ball x₀ (r.val / 4)
                let J := Ioc l t₀
                let D := J ×ˢ B
                ∃ v : SpaceTime d → ℝ, ContinuousOn v D ∧
                  u =ᵐ[volume.restrict D] v ∧
                  (∀ z ∈ D, |v z| ≤ C r * ‖g‖) ∧
                  (∀ z ∈ D, ∀ w ∈ D, |v z - v w| ≤ C r * ‖g‖ *
                    (‖z.2 - w.2‖ ^ beta + |z.1 - w.1| ^ (beta / (2 * s)))) ∧
                  ∀ t ∈ J, (fun x => v (t, x)) =ᵐ[volume.restrict B] (fun x => u (t, x)) := by
  obtain ⟨beta, hbeta, hbetaCap, hCharts⟩ :=
    dirichlet_rough_weak_interior_chart_exists hd hs hs₁ hds hlower hupper
  refine ⟨beta, hbeta, hbetaCap, ?_⟩
  intro Ω hΩ hBounded
  classical
  have hChartsAt (r : Ioi (0 : ℝ)) := hCharts Ω hΩ hBounded r.val r.property
  choose C hC hChart using hChartsAt
  refine ⟨C, hC, ?_⟩
  intro a b hab K hK g
  have hg := Lp.memLp g
  obtain ⟨u, h, hu, hZero, hCont, _, hSec, hEvo, hNorm, _⟩ :=
    dirichlet_energy_evolution_exists hd hs hs₁ hab Ω hΩ hBounded hK hlower hupper
      (g : Space d → ℝ) hg
  rw [Lp.toLp_coeFn g hg] at hEvo hNorm
  have hSection (t : ℝ) (ht : t ∈ Icc a b) :
      (h t : Space d → ℝ) =ᵐ[volume.restrict Ω] (fun x => u (t, x)) := by
    obtain ⟨hm, heq⟩ := hSec t ht
    exact heq ▸ hm.coeFn_toLp
  refine ⟨u, hu, hZero, ?_, ?_⟩
  · intro t ht
    rw [dirichlet_evolution_operator_apply, ← hEvo t ht]
    exact (hSection t ht).symm
  intro ρ t₀ x₀ hstart htop hfit l B J D
  let r : ℝ := ρ.val
  have hr : 0 < r := ρ.property
  have hMass (t : ℝ) (ht : t ∈ backwardInterval s t₀ (2 * r)) :
      MemLp (fun x => u (t, x)) 2 (volume.restrict Ω) ∧
        (eLpNorm (fun x => u (t, x)) 2 (volume.restrict Ω)).toReal ≤ ‖g‖ := by
    have ht' : t ∈ Icc a b := ⟨(hstart.trans ht.1).le, ht.2.le.trans htop⟩
    obtain ⟨hm, heq⟩ := hSec t ht'
    refine ⟨hm, ?_⟩
    rw [← Lp.norm_toLp _ hm, heq]
    exact hNorm t ht'
  obtain ⟨v, hv, hAgree, hHeight, hPair⟩ :=
    hChart ρ a b t₀ x₀ hstart htop hfit K hK u ‖g‖ (norm_nonneg _) hu
      (fun z hz => hZero z.1 z.2 hz) hMass
  refine ⟨v, hv, hAgree, hHeight, hPair, ?_⟩
  have hBΩ : B ⊆ Ω :=
    (ball_subset_ball (show r / 4 ≤ 2 * r by linarith only [hr])).trans
      (ball_subset_closedBall.trans hfit)
  have hμ : (volume : Measure (Space d)).restrict B ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ hBΩ
  let R : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by simpa only [one_smul] using hμ)
  have hrpow : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr _
  have hlt : l < t₀ := sub_lt_self _ (mul_pos (by norm_num) hrpow)
  have hlowerFit : a ≤ l := by
    have hstart' : a < t₀ - (2 * r) ^ (2 * s) := hstart
    have hp : r ^ (2 * s) ≤ (2 * r) ^ (2 * s) :=
      Real.rpow_le_rpow hr.le (by linarith only [hr]) (mul_nonneg zero_le_two hs.le)
    change a ≤ t₀ - (1 / 4 : ℝ) * r ^ (2 * s)
    linarith only [hstart', hp, hrpow]
  have hJAB : J ⊆ Icc a b := fun _ ht => ⟨hlowerFit.trans ht.1.le, ht.2.trans htop⟩
  have hRestricted : ContinuousOn (fun t => R (h t)) J :=
    R.continuous.comp_continuousOn (hCont.mono hJAB)
  have hRestrictedSection (t : ℝ) (ht : t ∈ J) :
      (R (h t) : Space d → ℝ) =ᵐ[volume.restrict B] (fun x => u (t, x)) :=
    (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ (h t)).trans
      (ae_restrict_of_ae_restrict_of_subset hBΩ (hSection t (hJAB ht)))
  have hOpenAgree : v =ᵐ[volume.restrict (Ioo l t₀ ×ˢ B)] u := by
    rw [spacetime_volume_restrict_Ioo_eq_Ioc l t₀ B]
    exact hAgree.symm
  have hAligned := continuous_evolution_sections_eq_on hlt B isOpen_ball J
    Ioo_subset_Ioc_self Ioc_subset_Icc_self (fun t => R (h t)) hRestricted
    u v hv hOpenAgree hRestrictedSection
  exact fun t ht => (hAligned t ht).1

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
