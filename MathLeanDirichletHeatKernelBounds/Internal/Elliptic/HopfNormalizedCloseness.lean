/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfParentFreezing
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfDefectChildCorrection
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfWeightedCorrection
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfInitialQuotient
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfBoundaryQuotientModel
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfQuotientRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfMorreyRecurrence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfClosenessFromCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BarrierQuotientExcessAlgebra
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.BoundedOrdinaryTail

/-! Cap closeness for the actual pair of Hopf indicator barriers. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set Variational.Applications
open scoped ENNReal

private theorem hopf_quotient_tail_finite_of_bound
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) {Ω : Set (Space d)}
    {t₀ ε : ℝ} {x₀ : Space d} {ψ : Space d → ℝ} {u : SpaceTime d → ℝ}
    (hψ : Continuous ψ) (hψRange : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hu : AEStronglyMeasurable u (volume.restrict (backwardInterval s t₀ ε ×ˢ univ)))
    (huBound : ∀ z, |u z| ≤ 1) (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) :
    barrierQuotientTailNorm s Ω t₀ x₀ ψ u r (r / 128) < ∞ := by
  obtain ⟨Ct, hCt, hTail⟩ := bounded_ordinary_tail_time_memLp_all hd hs
  let I := backwardInterval s t₀ ε
  let q (z : SpaceTime d) := u z / ψ z.2
  let Iᵣ := backwardInterval s t₀ r
  let m := cylinderAverage s Ω t₀ x₀ r q
  let v := barrierQuotientShift s Ω t₀ x₀ ψ u r
  have hIr : Iᵣ ⊆ I := backwardInterval_subset
    (sub_le_sub_left (radius_two_mul_s_mono hs hr hrε) _) le_rfl
  have hvMeas : AEStronglyMeasurable v (volume.restrict (Iᵣ ×ˢ univ)) :=
    (hu.mono_measure (Measure.restrict_mono (prod_mono_left hIr) le_rfl)).sub
      ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hvBound : ∀ᵐ z ∂volume.restrict (Iᵣ ×ˢ univ), |v z| ≤ 1 + |m| :=
    Eventually.of_forall fun z => (abs_sub _ _).trans (add_le_add (huBound z) (by
      rw [abs_mul, abs_of_nonneg (hψRange z.2).1]
      exact mul_le_of_le_one_right (abs_nonneg _) (hψRange z.2).2))
  have hBound := (hTail (t₀ - r ^ (2 * s)) t₀ (sub_lt_self _ (Real.rpow_pos_of_pos hr _))
    x₀ (r / 128) (1 + |m|) (by positivity) (by positivity) ∞ v hvMeas hvBound).1
  exact (Interior.ordinaryTailTimeNorm_top_le_of_ae_bound Iᵣ s (r / 128) x₀ v hvMeas
    (Ct * (1 + |m|)) (by positivity) hBound).trans_lt ENNReal.ofReal_lt_top

private theorem hopf_defect_height_sq {ε Cp : ℝ} (hε : 0 < ε) (hCp : 0 ≤ Cp)
    (d σ : ℝ) :
    (Real.sqrt Cp * ε ^ (d / 2 + σ)) ^ 2 = Cp * ε ^ (d + 2 * σ) := by
  rw [mul_pow, Real.sq_sqrt hCp, pow_two (ε ^ (d / 2 + σ)), ← Real.rpow_add hε]
  congr 2
  ring

private theorem hopf_bounded_defect_integrable
    {d : ℕ} (hd : 0 < d) {s t₀ ε : ℝ} (hε : 0 < ε)
    {Ω : Set (Space d)} {x₀ : Space d} {u : SpaceTime d → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (backwardInterval s t₀ ε ×ˢ univ)))
    (huBound : ∀ z, |u z| ≤ 1) : IntegrableOn u (centeredCylinder s Ω t₀ x₀ ε) volume := by
  have hQsub : centeredCylinder s Ω t₀ x₀ ε ⊆
      backwardInterval s t₀ ε ×ˢ (univ : Set (Space d)) := prod_mono_right (subset_univ _)
  apply (integrableOn_const (centeredCylinder_volume_ne_top hd s t₀ ε x₀ hε Ω) (C :=
    (1 : ℝ))).mono' (hu.mono_measure (Measure.restrict_mono hQsub le_rfl))
  exact Eventually.of_forall fun z => (Real.norm_eq_abs _).symm ▸ huBound z

private theorem hopf_parent_mass_scale {ε : ℝ} (hε : 0 < ε) (Ch Cp d s σ : ℝ) :
    Ch * ε ^ (d / 2 + s) * (Real.sqrt Cp * ε ^ (d / 2 + σ)) =
      (Ch * Real.sqrt Cp) * ε ^ (d + 2 * s + σ - s) := by
  rw [show Ch * ε ^ (d / 2 + s) * (Real.sqrt Cp * ε ^ (d / 2 + σ)) =
    (Ch * Real.sqrt Cp) * (ε ^ (d / 2 + s) * ε ^ (d / 2 + σ)) by ring,
    ← Real.rpow_add hε]
  congr 2
  ring

private theorem hopf_indicator_zero_near_center
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω) {s t₀ ε : ℝ}
    {x₀ y₀ : Space d} (hε : 0 < ε) (hSep : 4 * ε ≤ dist y₀ x₀)
    {φ : SpaceTime d → ℝ}
    (hExt : ∀ t x, x ∉ Ω ∩ ball x₀ ε →
      φ (t, x) = (ball y₀ ε).indicator (fun _ => (1 : ℝ)) x) :
    φ =ᵐ[volume.restrict (backwardInterval s t₀ ε ×ˢ (ball x₀ ε \ Ω))] 0 := by
  filter_upwards [ae_restrict_mem
    (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.measurableSet))] with z hz
  have hNot : z.2 ∉ ball y₀ ε := by
    intro hb
    have htri := dist_triangle y₀ z.2 x₀
    rw [dist_comm y₀ z.2] at htri
    linarith only [htri, hSep, mem_ball.mp hb, mem_ball.mp hz.2.1, hε]
  exact (hExt z.1 z.2 (fun hx => hz.2.2 hx.1)).trans (indicator_of_notMem hNot _)

/-- The parent and child freezing errors control the cap-integrated difference of the two
indicator barriers. The parent Hardy bound controls the initial quotient mean. -/
theorem hopf_indicator_barriers_cap_closeness_on_patch_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper A : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hA : 0 ≤ A)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D)
    (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ y₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 →
        x₀ ∈ frontier Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ → 4 * ε ≤ dist y₀ x₀ →
      ∀ (φ φ₀ : SpaceTime d → ℝ),
        let I := backwardInterval s t₀ ε
        let E := Ω ∩ ball x₀ ε
        let a := t₀ - ε ^ (2 * s)
        let g := (ball y₀ ε).indicator (fun _ => (1 : ℝ))
        let K₀ := frozenKernel K t₀ x₀
        ∀ (H J : ℝ → Lp ℝ 2 (volume.restrict E)),
          IsWeakSolution s K I E φ 0 → IsWeakSolution s K₀ I E φ₀ 0 →
          (∀ t x, x ∉ E → φ (t, x) = g x) → (∀ t x, x ∉ E → φ₀ (t, x) = g x) →
          (∀ z, 0 ≤ φ z ∧ φ z ≤ 1) → (∀ z, 0 ≤ φ₀ z ∧ φ₀ z ≤ 1) →
          (∀ᵐ z ∂volume.restrict (centeredCylinder s univ t₀ x₀ (ε / 2)),
            |φ z| ≤ A * ε ^ (-s) * ‖z.2 - x₀‖ ^ s) →
          (∫⁻ t in I, fractionalEnergy s E univ (fun x => φ (t, x))) < ∞ →
          (∫⁻ t in I, fractionalEnergy s E univ (fun x => φ₀ (t, x))) < ∞ →
          ContinuousOn H (Icc a t₀) → H a = 0 →
          ContinuousOn J (Icc a t₀) → J a = 0 →
          (∀ t ∈ Icc a t₀, (H t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => φ (t, x)) →
          (∀ t ∈ Icc a t₀, (J t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => φ₀ (t, x)) →
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ ε →
          let P := centeredCylinder s Ω t₀ x₀ ρ
          IntegrableOn (fun z => φ z - φ₀ z) P volume ∧
          (∫ z in P, |φ z - φ₀ z|) ≤ C * ε ^ (σ - s) * ρ ^ ((d : ℝ) + 3 * s) := by
  let p := (d : ℝ) + 2 * s
  let γ := min (s / 2) σ
  let β := γ / 2
  have hγ : 0 < γ := lt_min (half_pos hs) hσ
  have hγs : γ < s := (min_le_left _ _).trans_lt (half_lt_self hs)
  have hβ : 0 < β := half_pos hγ
  have hβγ : β < γ := half_lt_self hγ
  have hβσ : β ≤ σ := hβγ.le.trans (min_le_right _ _)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hΩc : Ωᶜ.Nonempty := by
    rw [hΩ.1.frontier_eq] at h₀
    exact ⟨0, h₀.2⟩
  let F := frontier Ω ∩ closedBall (0 : Space d) 1
  have hF : IsCompact F := (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  obtain ⟨b, hb, hDensity⟩ := bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα hΩc hs 0 (1 / 8) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨g₀, bψ, Hψ, Aψ, Cψ, hbψ, hHψ, hAψ, hCψ, _, _, _, _, _, hModel⟩ :=
    hopf_boundary_quotient_model_exists hd hs hs₁ hds hlower hupper hα hαs
      hγ hγs Ω D hΩ hD h₀ hIn hOut
  obtain ⟨Cp, hCp, hParent⟩ := hopf_exterior_ball_parent_freezing_le
    hs hs₁ hds hσ hσs hlower hupper
  obtain ⟨Ch, Rh, hCh, hRh, hHardy⟩ :=
    hopf_boundary_correction_weighted_le_exists hd hs hα hΩ hΩc hF inter_subset_left
  obtain ⟨Cw, Rw, hCw, hRw, hChild⟩ :=
    hopf_defect_child_correction_exists hd hs hs₁ hds hα hσ hσs hlower hupper
      hΩ hΩc hF inter_subset_left
  let W := Cw * (1 + A)
  have hW : 0 < W := by dsimp only [W]; positivity
  obtain ⟨Cinit, hCinit, hInit⟩ :=
    hopf_initial_quotient_excess_and_mean_le_exists (σ := σ) hd hs hbψ hHψ hb
  obtain ⟨Cs, hCs, hStep⟩ :=
    hopf_quotient_step_of_child_corrections_exists hd hs hσ hγ hbψ hHψ hb hAψ hCψ hW
  obtain ⟨Ci, hCi, hIter⟩ := hopf_geometric_excess_decay_of_power_error_exists
    (a := p + γ) (β := p + β) (γ := p + σ) (κ := -s)
    (by positivity : 0 < p + β) (by linarith only [hβγ]) (by linarith only [hβσ]) hCs
  obtain ⟨Cc, hCc, hClose⟩ :=
    hopf_cap_l1_closeness_of_geometric_quotient_decay_exists (σ := σ) hd hs hβ hb hHψ
  let B := Ch * Real.sqrt Cp
  let N := max (Cinit * B) (Ci * (Cinit * B + Cs))
  let ε₀ := min (1 / 8 : ℝ) (min Rh Rw)
  have hB : 0 < B := mul_pos hCh (Real.sqrt_pos.2 hCp)
  have hN : 0 < N := (mul_pos hCinit hB).trans_le (le_max_left _ _)
  refine ⟨Cc * N, ε₀, mul_pos hCc hN, lt_min (by norm_num) (lt_min hRh hRw), min_le_left _ _, ?_⟩
  intro K hK hHolder t₀ x₀ y₀ ht₀ hx₀ ε hε hSmall hSep φ φ₀ I E a g K₀ H J
    hφ hφ₀ hExt hExt₀ hRange hRange₀ hHeight hEnergy hEnergy₀ hH hH₀ hJ hJ₀ hRepH hRepJ
  let u (z : SpaceTime d) := φ z - φ₀ z
  let Y := ∫⁻ t in I, fractionalEnergy s univ univ (fun x => u (t, x))
  let h (t : ℝ) := H t - J t
  let L := Real.sqrt Cp * ε ^ ((d : ℝ) / 2 + σ)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hε8 : ε ≤ 1 / 8 := hSmall.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := hε8.trans (by norm_num)
  have hxHalf : x₀ ∈ ball (0 : Space d) (1 / 2) := ball_subset_ball (by norm_num) hx₀.2
  have hCover (r : ℝ) (hr : r ≤ ε) : frontier Ω ∩ closedBall x₀ r ⊆ F :=
    inter_subset_inter_right _ (closedBall_subset_closedBall'
      (by linarith only [mem_ball.mp hx₀.2, hr, hε8]))
  have hHae : ∀ᵐ t ∂volume.restrict I, (H t : Space d → ℝ) =ᵐ[volume.restrict E]
      fun x => φ (t, x) :=
    (ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)).mono
      (fun t ht => hRepH t (Ioo_subset_Icc_self ht))
  have hJae : ∀ᵐ t ∂volume.restrict I, (J t : Space d → ℝ) =ᵐ[volume.restrict E]
      fun x => φ₀ (t, x) :=
    (ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)).mono
      (fun t ht => hRepJ t (Ioo_subset_Icc_self ht))
  obtain ⟨hY, hZero, hBudget⟩ := hParent Ω hΩ.1 t₀ ht₀ x₀ y₀ hxHalf ε hε hε8 hSep
    K hK hHolder φ φ₀ H J hφ hφ₀ hExt hExt₀ hRange hEnergy hEnergy₀
    hH hH₀ hJ hJ₀ hHae hJae
  have hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) :=
    hφ.2.2.2.1.sub hφ₀.2.2.2.1
  have huBound (z : SpaceTime d) : |u z| ≤ 1 := by
    dsimp only [u]
    exact abs_le.mpr ⟨by linarith only [(hRange z).1, (hRange₀ z).2],
      by linarith only [(hRange z).2, (hRange₀ z).1]⟩
  have hRep (t : ℝ) (ht : t ∈ Icc a t₀) :
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] fun x => u (t, x) :=
    (Lp.coeFn_sub (H t) (J t)).trans ((hRepH t ht).sub (hRepJ t ht))
  have hLsq : L ^ 2 = Cp * ε ^ ((d : ℝ) + 2 * σ) :=
    hopf_defect_height_sq hε hCp.le (d : ℝ) σ
  have hSq (t : ℝ) (ht : t ∈ Icc a t₀) : ‖h t‖ ^ 2 + Y.toReal ≤ L ^ 2 :=
    (hBudget t ht).trans_eq hLsq.symm
  obtain ⟨hSections, hYpow⟩ := hopf_barrier_defect_sections_le Ω hΩ.1 x₀ hL u h hRep hZero hSq
  obtain ⟨hUInt, hUMass⟩ := hHardy t₀ x₀ hx₀.1 hε
    ((hSmall.trans (min_le_right _ _)).trans (min_le_left _ _)) hL (hCover ε le_rfl)
    u hu hZero hY (hYpow (sub_le_self _ (Real.rpow_nonneg hε.le _)))
    (fun t ht => hSections t (Ioo_subset_Icc_self ht))
  have hPBudget := hUMass.trans_eq (hopf_parent_mass_scale hε Ch Cp (d : ℝ) s σ)
  have hφZero : φ =ᵐ[volume.restrict (I ×ˢ (ball x₀ ε \ Ω))] 0 :=
    hopf_indicator_zero_near_center hΩ.1 hε hSep hExt
  have huZero : u =ᵐ[volume.restrict (I ×ˢ (ball x₀ ε \ Ω))] 0 := by
    apply ae_restrict_of_forall_mem
      (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.1.measurableSet))
    exact fun z hz => hZero z.1 z.2 (fun hx => hz.2.2 hx.1)
  obtain ⟨ψ, _, hψ, _, hψZero, hψRange, _, hHold, hPowers, hHom⟩ :=
    hModel (K₀ 0) (frozenKernel_isElliptic hK t₀ x₀)
      (fun x y b => frozenKernel_translation_invariant K t₀ x₀ 0 b x y)
  have hBquarter : ball x₀ ε ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀.2, hε8]
  have hψE (x : Space d) (hx : x ∈ E) :
      bψ * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ Hψ * boundaryDistance Ω x ^ s :=
    hPowers x ⟨hx.1, hBquarter hx.2⟩
  have hψExt (x : Space d) (hx : x ∈ ball x₀ ε \ Ω) : ψ x = 0 :=
    hψZero x ⟨hBquarter hx.1, hx.2⟩
  have hxComp : x₀ ∈ Ωᶜ := by
    have hFront := hx₀.1
    rw [hΩ.1.frontier_eq] at hFront
    exact hFront.2
  let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
  let q (z : SpaceTime d) := u z / ψ z.2
  let X (r : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ u r (r / 128)
  let T (r : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ u r (r / 128)
  have hDen (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) :
      b * r ^ p ≤ (volume : Measure (SpaceTime d)).real (Q r) :=
    hDensity x₀ (frontier_subset_closure hx₀.1) hx₀.2 t₀ r hr (hrε.trans hε8)
  obtain ⟨hq, _, hXε, hMean⟩ := hInit Ω hΩ.1 hΩc t₀ x₀ hx₀.1 hε hB.le hL
    ψ hψ hHold (fun x hx => (hψE x hx).1) (hψExt x₀ ⟨mem_ball_self hε, hxComp⟩)
    u hu hZero ((ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)).mono
      (fun t ht => hSections t (Ioo_subset_Icc_self ht)))
    hUInt hPBudget hDen
  have hTailFin (r : ℝ) (hr : 0 < r) (hrε : r ≤ ε) : T r < ∞ :=
    hopf_quotient_tail_finite_of_bound hd hs hψ hψRange hu huBound r hr hrε
  have hStep' := hStep Ω hΩ.1 hΩc t₀ x₀ hx₀.1 hε ψ hψ hHold hψE hψExt K₀ u
    hu huZero hq hTailFin hDen
    (fun r hr hrε => hHom t₀ x₀ hx₀ hr
      ((hrε.trans (by linarith only [hε] : ε / 8 ≤ ε)).trans hε8))
  have hRec := hStep' (by
    intro r hr hrε
    have hrε' : r ≤ ε := hrε.trans (by linarith only [hε])
    obtain ⟨w, h', L', hL', hv, hz, _, _, _, hm, hsec, hi, hb'⟩ :=
      hChild t₀ x₀ ht₀ ⟨hx₀.1, hxHalf⟩ hε hε1 hr hrε
        (hrε'.trans ((hSmall.trans (min_le_right _ _)).trans (min_le_right _ _)))
        hA (hCover r hrε') K hK hHolder φ φ₀ hφ hφ₀ hφZero
        (Eventually.of_forall fun w => (abs_of_nonneg (hRange w).1).trans_le (hRange w).2) hHeight
    exact ⟨w, L', hL', hv, hz, hm,
      (ae_restrict_mem (measurableSet_Ioo : MeasurableSet (backwardInterval s t₀ r))).mono
        (fun t ht => hsec t (Ioo_subset_Icc_self ht)), hi, hb'⟩)
  have hX₀ (r : ℝ) (hr : 0 < r) : 0 ≤ X r :=
    barrierQuotientExcess_nonneg s Ω t₀ x₀ ψ u hr
  have hInitial : X ε ≤ (Cinit * B) * ε ^ ((p + σ) + -s) := by
    simpa only [sub_eq_add_neg] using hXε
  have hGeo (m : ℕ) :
      let r := ((128 : ℝ)⁻¹) ^ m * ε
      X r ≤ (N * ε ^ (σ - s - β)) * r ^ (p + β) := by
    intro r
    have h := hIter ε (Cinit * B) hε (mul_nonneg hCinit.le hB.le) X hX₀ hInitial hRec m
    rw [show (p + σ) + -s - (p + β) = σ - s - β by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hε.le _)) (by positivity))
  have hUQ : IntegrableOn u (Q ε) volume := hopf_bounded_defect_integrable hd hε hu huBound
  have hψSharp (x : Space d) (hx : x ∈ E) : 0 < ψ x ∧ ψ x ≤ Hψ * boundaryDistance Ω x ^ s := by
    obtain ⟨hl, hu⟩ := hψE x hx
    exact ⟨(mul_pos hbψ (Real.rpow_pos_of_pos (boundaryDistance_pos hΩ.1 hΩc hx.1) _)).trans_le
      hl, hu⟩
  have hM : |cylinderAverage s Ω t₀ x₀ ε q| ≤ N * ε ^ (σ - s) :=
    hMean.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.le _))
  intro ρ hρ hρε P
  have hClose' := hClose Ω hΩ.1 t₀ x₀ hx₀.1 hε u ψ N hN.le
    hUQ hq hψSharp hM hDen hGeo ρ hρ hρε
  have hExp : (d : ℝ) + 2 * s + s = (d : ℝ) + 3 * s := by ring
  exact ⟨hUQ.mono_set (centeredCylinder_mono hs hρ hρε),
    by simpa only [hExp, u, P] using hClose'⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
