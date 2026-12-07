/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedBlowupLocalEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedKernelWeightedEventualBudgetEnergyConvergence
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumAffineTransport
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhasePositiveVariations
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.LocalUniformWeightedBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.BallC1AlphaDomain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Harmonicity for the fixed physical kernel along one actual bounded-minimum
blow-up subsequence. The prelimit family and the exact kernel identity are
inputs; no different limiting operator or additional extraction is used. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

private theorem fixedBlowup_prelimit_harmonic
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K K0 : Space 1 → Space 1 → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K))
    (hK0 : IsEllipticKernel s lower upper (fun _ : ℝ => K0))
    (Ω : Set (Space 1)) (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hunit : closedBall (0 : Space 1) 1 ⊆ Ω)
    (M : ℝ) (hM : 0 ≤ M) (u : InteractionLift 1 s Ω)
    (hminimum : ∀ z : InteractionLift 1 s Ω,
      (z : Space 1 → ℝ) =ᵐ[volume.restrict Ωᶜ] (u : Space 1 → ℝ) →
      (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K) 0 u u q) +
          M * (volume (Ω ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ, energyIntegrand (fun _ : ℝ => K) 0 z z q) +
          M * (volume (Ω ∩ {x | 0 < z x})).toReal)
    (hpositive : ∀ x ∈ Ω, 0 < x 0 → 0 < u x)
    (R : ℝ) (hR : 0 < R)
    (hkernel : rescaleKernel (fun _ : ℝ => K) s 0 (0 : Space 1) R hR
      (LinearIsometryEquiv.refl ℝ (Space 1)) = (fun _ : ℝ => K0))
    (a : Space 1) (r : ℝ) (_hr : 0 < r)
    (hballpos : ∀ x ∈ ball a r, 0 < x 0)
    (hsmall : R * (‖a‖ + r) < 1) (p : HsZero 1 s (ball a r)) :
    energyForm (fun _ : ℝ => K0) 0
      (fun x => (R ^ s)⁻¹ * u (R • x)) (Hs.toL2 s (p : Hs 1 s)) = 0 := by
  let B : Set (Space 1) := ball a r
  let S := spatialAffine (0 : Space 1) R hR (LinearIsometryEquiv.refl ℝ (Space 1))
  let F : Set (Space 1) := S '' B
  have hS (x : Space 1) : S x = R • x := by
    simp only [S, spatialAffine_apply, zero_add, LinearIsometryEquiv.coe_refl, id_eq]
  have hFn : IsOpen F := S.isOpenMap B isOpen_ball
  have hnorm (x : Space 1) (hx : x ∈ B) : ‖x‖ < ‖a‖ + r := by
    have hx' : ‖x - a‖ < r := by simpa only [B, mem_ball, dist_eq_norm] using hx
    have ht := norm_add_le (x - a) a
    rw [sub_add_cancel] at ht
    linarith only [hx', ht]
  have hFΩ : F ⊆ Ω := by
    rintro z ⟨x, hx, rfl⟩
    apply hunit
    change dist (S x) 0 ≤ 1
    rw [dist_zero_right, hS, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact ((mul_lt_mul_of_pos_left (hnorm x hx) hR).trans hsmall).le
  have hpre : S ⁻¹' F = B := by
    ext x
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hyx' : y = x := S.injective hyx
      simpa only [hyx'] using hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hamp : 0 < (R ^ s)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos hR _)
  have hout := exists_interactionLift_minimum_spatialAffine_on_subset
    (by norm_num : 0 < 1) hs0 (fun _ : ℝ => K) hK hlower hupper
    Ω F hΩ hbΩ hFn.measurableSet hFΩ M u 0 0 R hR
    (LinearIsometryEquiv.refl ℝ (Space 1)) 0 hminimum (R ^ s)⁻¹ hamp
  change ∃ v : InteractionLift 1 s (S ⁻¹' F),
    (∀ x, v x = (R ^ s)⁻¹ * u (S x)) ∧
      ∀ z : InteractionLift 1 s (S ⁻¹' F),
        (z : Space 1 → ℝ) =ᵐ[volume.restrict (S ⁻¹' F)ᶜ] (v : Space 1 → ℝ) →
        (∫ q in ((S ⁻¹' F)ᶜ ×ˢ (S ⁻¹' F)ᶜ)ᶜ,
          energyIntegrand (rescaleKernel (fun _ : ℝ => K) s 0 0 R hR
            (LinearIsometryEquiv.refl ℝ (Space 1))) 0 v v q) +
            (M * ((R ^ s)⁻¹) ^ 2 * R ^ (2 * s)) *
              (volume ((S ⁻¹' F) ∩ {x | 0 < v x})).toReal ≤
          (∫ q in ((S ⁻¹' F)ᶜ ×ˢ (S ⁻¹' F)ᶜ)ᶜ,
            energyIntegrand (rescaleKernel (fun _ : ℝ => K) s 0 0 R hR
              (LinearIsometryEquiv.refl ℝ (Space 1))) 0 z z q) +
            (M * ((R ^ s)⁻¹) ^ 2 * R ^ (2 * s)) *
              (volume ((S ⁻¹' F) ∩ {x | 0 < z x})).toReal at hout
  rw [hpre, hkernel] at hout
  obtain ⟨w, hw, hwminimum⟩ := hout
  have hwfun : (w : Space 1 → ℝ) = (fun x => (R ^ s)⁻¹ * u (R • x)) := by
    funext x
    simpa only [hS] using hw x
  have hpenalty : 0 ≤ M * ((R ^ s)⁻¹) ^ 2 * R ^ (2 * s) :=
    mul_nonneg (mul_nonneg hM (sq_nonneg _)) (Real.rpow_pos_of_pos hR _).le
  have hwpositive : ∀ᵐ x ∂(volume : Measure (Space 1)).restrict B, 0 < w x := by
    apply ae_restrict_of_forall_mem measurableSet_ball
    intro x hx
    rw [hwfun]
    apply mul_pos hamp
    apply hpositive
    · rw [← hS]
      exact hFΩ ⟨x, hx, rfl⟩
    · simpa only [PiLp.smul_apply, smul_eq_mul] using mul_pos hR (hballpos x hx)
  have heuler := onePhase_interactionLift_minimizer_harmonic_on_open_positive_phase
    (by norm_num : 0 < 1) hs0 hs1 hK0 hlower hupper 0 B isOpen_ball isBounded_ball
    (M * ((R ^ s)⁻¹) ^ 2 * R ^ (2 * s)) hpenalty w hwminimum
    B isOpen_ball Subset.rfl hwpositive p
  rw [hwfun] at heuler
  exact heuler

/-- One subsequence of an actual bounded finite-interaction minimum family
has a continuous weighted limit harmonic for the prescribed fixed kernel on
every ball contained in the positive half-line. The exact rescaled-kernel
identity and prelimit positive half-phase remain explicit family inputs. -/
theorem onePhase_bounded_minimizer_blowup_fixed_kernel_harmonic_subsequence_exists
    {s lower upper : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K0 : Space 1 → Space 1 → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K0) →
        (∀ x y a : Space 1, K0 (x + a) (y + a) = K0 x y) →
      ∀ (K : ℕ → Space 1 → Space 1 → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
      ∀ (D : ℕ → Set (Space 1)), (∀ n, IsOpen (D n)) →
        (∀ n, Bornology.IsBounded (D n)) →
        (∀ n, closedBall (0 : Space 1) 1 ⊆ D n) →
      ∀ u : ∀ n, InteractionLift 1 s (D n),
        (∀ n, ∀ z : InteractionLift 1 s (D n),
          (z : Space 1 → ℝ) =ᵐ[volume.restrict (D n)ᶜ] (u n : Space 1 → ℝ) →
          (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => K n) 0 (u n) (u n) q) +
              M * (volume (D n ∩ {x | 0 < u n x})).toReal ≤
            (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
              energyIntegrand (fun _ : ℝ => K n) 0 z z q) +
              M * (volume (D n ∩ {x | 0 < z x})).toReal) →
        (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
        (∀ n, ContinuousOn (u n : Space 1 → ℝ) (D n)) →
        (∀ n, u n 0 = 0) →
        (∀ n x, x ∈ D n → 0 < x 0 → 0 < u n x) →
      ∀ (R : ℕ → ℝ) (hR : ∀ n, 0 < R n), Tendsto R atTop (𝓝 0) →
        (∀ n, rescaleKernel (fun _ : ℝ => K n) s 0 (0 : Space 1) (R n) (hR n)
          (LinearIsometryEquiv.refl ℝ (Space 1)) = (fun _ : ℝ => K0)) →
        ∃ v : Space 1 → ℝ, Continuous v ∧ weightedTailNorm s v < ⊤ ∧
          v 0 = 0 ∧ (∀ x, 0 ≤ v x) ∧ (∀ x, |v x| ≤ A * ‖x‖ ^ s) ∧
          ∃ σ : ℕ → ℕ, StrictMono σ ∧
            TendstoLocallyUniformly
              (fun n x => (R (σ n) ^ s)⁻¹ * u (σ n) (R (σ n) • x)) v atTop ∧
            Tendsto (fun n => weightedTailNorm s
              (fun x => (R (σ n) ^ s)⁻¹ * u (σ n) (R (σ n) • x) - v x)) atTop (𝓝 0) ∧
            (∀ L : ℝ, 0 < L → MemLocalEnergy s (ball (0 : Space 1) L) (ball 0 L) v) ∧
            ∀ (a : Space 1) (r : ℝ), 0 < r →
              (∀ x ∈ ball a r, 0 < x 0) → ∀ p : HsZero 1 s (ball a r),
                energyForm (fun _ : ℝ => K0) 0 v (Hs.toL2 s (p : Hs 1 s)) = 0 := by
  classical
  obtain ⟨A, hA, hfactory⟩ := onePhase_bounded_minimizer_blowup_localEnergy_subsequence_exists
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper M hM
  refine ⟨A, hA, ?_⟩
  intro K0 hK0 htrans0 K hK htrans D hDopen hDbounded hDunit u hminimum
    hrange hcontinuous hzero hpositive R hR hRzero hkernel
  obtain ⟨v, hvcont, hvtail, hvzero, hvnonneg, hvgrowth,
    σ, hσ, hlocal, _hcompact, hweighted, hpre, hlimit⟩ :=
    hfactory K hK htrans D hDopen hDbounded hDunit u hminimum
      hrange hcontinuous hzero R hR hRzero
  let f : ℕ → Space 1 → ℝ := fun n x =>
    (R (σ n) ^ s)⁻¹ * u (σ n) (R (σ n) • x)
  have hglobalMeas (n : ℕ) : AEMeasurable (u (σ n) : Space 1 → ℝ)
      (volume : Measure (Space 1)) := by
    simpa only [Measure.restrict_univ] using (u (σ n)).localEnergy.1
  have hmeas (n : ℕ) : AEMeasurable (f n) (volume : Measure (Space 1)) := by
    let S := spatialAffine (0 : Space 1) (R (σ n)) (hR (σ n))
      (LinearIsometryEquiv.refl ℝ (Space 1))
    have hq : QuasiMeasurePreserving S (volume : Measure (Space 1)) volume := by
      refine ⟨S.continuous.measurable.aemeasurable, ?_⟩
      change Measure.map (spatialAffine (0 : Space 1) (R (σ n)) (hR (σ n))
        (LinearIsometryEquiv.refl ℝ (Space 1))) volume ≪ volume
      rw [spatialAffine_map_volume]
      exact Measure.smul_absolutelyContinuous
    simpa only [f, S, Function.comp_def, spatialAffine_apply, zero_add,
      LinearIsometryEquiv.coe_refl, id_eq, Pi.mul_def] using
      (aemeasurable_const.mul ((hglobalMeas n).comp_quasiMeasurePreserving hq))
  obtain ⟨T, hT, hl2factory⟩ := exists_eventual_local_l2_and_weighted_tail_budgets
    s f v hmeas hvcont hvtail hlocal hweighted
  refine ⟨v, hvcont, hvtail, hvzero, hvnonneg, hvgrowth, σ, hσ, hlocal, hweighted,
    (fun L hL => (hlimit L hL).1), ?_⟩
  intro a r hr hballpos p
  let B : Set (Space 1) := ball a r
  let L : ℝ := ‖a‖ + r + 2
  let U : Set (Space 1) := ball 0 L
  have hL : 0 < L := by dsimp only [L]; linarith only [norm_nonneg a, hr]
  have hnormClosed (x : Space 1) (hx : x ∈ closedBall a r) : ‖x‖ ≤ ‖a‖ + r := by
    have hx' : ‖x - a‖ ≤ r := by simpa only [mem_closedBall, dist_eq_norm] using hx
    have ht := norm_add_le (x - a) a
    rw [sub_add_cancel] at ht
    linarith only [hx', ht]
  have hclosure : closure B ⊆ U := by
    intro x hx
    have hxc : x ∈ closedBall a r :=
      (closure_minimal ball_subset_closedBall isClosed_closedBall) hx
    have hxn := hnormClosed x hxc
    change dist x 0 < L
    rw [dist_zero_right]
    dsimp only [L]
    linarith only [hxn]
  have hBU : B ⊆ U := subset_trans subset_closure hclosure
  have hsep : ∀ x ∈ B, ∀ y ∈ Uᶜ, (1 : ℝ) ≤ ‖x - y‖ := by
    intro x hx y hy
    have hxn := hnormClosed x (ball_subset_closedBall hx)
    have hyn : L ≤ ‖y‖ := by
      simpa only [U, mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hy
    have ht := norm_sub_norm_le y x
    rw [norm_sub_rev] at ht
    dsimp only [L] at hyn
    linarith only [hxn, hyn, ht]
  obtain ⟨L2, hL2, hl2⟩ := hl2factory L
  let Eb : ℝ≥0∞ := ENNReal.ofReal (A * L ^ (1 : ℕ))
  have hbudget : ∀ᶠ n : ℕ in atTop,
      fractionalEnergy s B U (f n) ≤ Eb ∧
        eLpNorm (f n) 2 ((volume : Measure (Space 1)).restrict B) ≤ L2 ∧
        weightedTailNorm s (f n) ≤ T := by
    filter_upwards [hpre L hL, hl2] with n hn hnl2
    have hbig : fractionalEnergy s U U (f n) ≤ Eb := by
      calc
        _ = ENNReal.ofReal ((fractionalEnergy s U U (f n)).toReal) :=
          (ENNReal.ofReal_toReal hn.1.ne).symm
        _ ≤ Eb := ENNReal.ofReal_le_ofReal hn.2
    refine ⟨(fractionalEnergy_mono s (f n) hBU Subset.rfl).trans hbig, ?_, hnl2.2⟩
    exact (eLpNorm_mono_measure (f n) (Measure.restrict_mono_set volume hBU)).trans hnl2.1
  have hpairings := fixed_kernel_weighted_eventual_budget_energy_tendsto
    (by norm_num : 0 < 1) hs0 hs1 hlower hupper K0 hK0 htrans0
    (1 / 2) B U (isC1AlphaDomain_ball (by norm_num : 0 < 1)
      (1 / 2) (by norm_num) (by norm_num) a r hr) (by norm_num)
    isBounded_ball measurableSet_ball hclosure 1 zero_lt_one hsep
    f v hmeas hvcont.aemeasurable hweighted Eb L2 T ENNReal.ofReal_lt_top hL2 hT hbudget
  have hpMem : MemHs s (Hs.toL2 s (p : Hs 1 s)) := Hs.memHs_rep s (p : Hs 1 s)
  have hpZero := HsZero.exterior_ae_zero s B p
  have hconvPair := hpairings.2.2 (Hs.toL2 s (p : Hs 1 s)) hpMem hpZero
  have hRσzero : Tendsto (fun n => R (σ n)) atTop (𝓝 0) :=
    hRzero.comp hσ.tendsto_atTop
  have hscale : Tendsto (fun n => R (σ n) * (‖a‖ + r)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hRσzero.mul_const (‖a‖ + r)
  have hsmall : ∀ᶠ n : ℕ in atTop, R (σ n) * (‖a‖ + r) < 1 :=
    hscale.eventually (gt_mem_nhds zero_lt_one)
  have heventualZero : ∀ᶠ n : ℕ in atTop,
      energyForm (fun _ : ℝ => K0) 0 (f n) (Hs.toL2 s (p : Hs 1 s)) = 0 := by
    filter_upwards [hsmall] with n hn
    exact fixedBlowup_prelimit_harmonic hs0 hs1 hlower hupper (K (σ n)) K0
      (hK (σ n)) hK0 (D (σ n)) (hDopen (σ n)) (hDbounded (σ n)) (hDunit (σ n))
      M hM (u (σ n)) (hminimum (σ n)) (hpositive (σ n))
      (R (σ n)) (hR (σ n)) (hkernel (σ n)) a r hr hballpos hn p
  have hzeroLimit : Tendsto
      (fun n => energyForm (fun _ : ℝ => K0) 0 (f n) (Hs.toL2 s (p : Hs 1 s)))
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [heventualZero] with n hn
    exact hn.symm
  exact tendsto_nhds_unique hconvPair hzeroLimit

end MathLeanDirichletHeatKernelBounds.Internal
