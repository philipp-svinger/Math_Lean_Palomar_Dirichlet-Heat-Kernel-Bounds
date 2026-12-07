/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalDirichletLimitCarrier
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalGrowingDomainKernelStability
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EventualLocalHolderCompactness
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual coupled compactness for signed weak profiles on growing domains.
Common global growth and eventual local Holder bounds are genuine analytic
inputs; the limit energy carrier and weak equation are derived. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology InnerProductSpace ContDiff

private theorem nhgdpc_cap_equation_of_subset
    {d : ℕ} (s : ℝ) (K : Kernel d) (f : Space d → ℝ)
    {D E : Set (Space d)} (hsub : D ⊆ E)
    (he : ∀ p : HsZero d s E,
      energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0) :
    ∀ p : HsZero d s D,
      energyForm K 0 f (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro p
  have hcoe : (HsZero.mono s hsub p : Hs d s) = (p : Hs d s) := by
    unfold HsZero.mono
    exact Submodule.coe_inclusion _ p
  have hp := he (HsZero.mono s hsub p)
  rw [hcoe] at hp
  exact hp

private theorem nhgdpc_zero_on_closed_halfspace
    {d : ℕ} (nu : Space d) (hnu : ‖nu‖ = 1)
    (v : Space d → ℝ) (hv : Continuous v)
    (hnegative : ∀ x, inner ℝ x nu < 0 → v x = 0) :
    ∀ x, inner ℝ x nu ≤ 0 → v x = 0 := by
  intro x hx
  have hnn : inner ℝ nu nu = 1 := by
    rw [real_inner_self_eq_norm_sq, hnu, one_pow]
  have hpath : Continuous (fun t : ℝ => v (x - t • nu)) :=
    hv.comp (continuous_const.sub (continuous_id.smul continuous_const))
  have hlimit : Tendsto (fun t : ℝ => v (x - t • nu)) (𝓝[>] 0) (𝓝 (v x)) := by
    simpa only [zero_smul, sub_zero] using
      (hpath.tendsto 0).mono_left nhdsWithin_le_nhds
  have hzeroEq : (fun _ : ℝ => (0 : ℝ)) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => v (x - t • nu)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    symm
    apply hnegative
    have htinner : inner ℝ (t • nu) nu = t := by
      rw [real_inner_comm, inner_smul_right, hnn, mul_one]
    rw [inner_sub_left, htinner]
    exact sub_neg.mpr (lt_of_le_of_lt hx (show (0 : ℝ) < t from ht))
  have hzeroLimit : Tendsto (fun t : ℝ => v (x - t • nu))
      (𝓝[>] 0) (𝓝 (0 : ℝ)) := tendsto_const_nhds.congr' hzeroEq
  exact tendsto_nhds_unique hlimit hzeroLimit

/-- One subsequence carries actual signed profile compactness, both full
kernel convergence relations and the complete halfspace limit equation.
The input equations hold on the growing physical caps, and all limit energy
and tail data are derived from their common global subcritical growth. -/
theorem exists_natural_growing_domain_profile_kernel_subsequence
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (nu : Space d) (hnu : ‖nu‖ = 1)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y)
    (Omega : ℕ → Set (Space d)) (hOmega : ∀ n, IsOpen (Omega n))
    (rn : ℕ → ℝ) (hrn : Tendsto rn atTop atTop)
    (hinterior : ∀ Q : Set (Space d), IsCompact Q →
      Q ⊆ {x | 0 < inner ℝ x nu} → ∀ᶠ n : ℕ in atTop, Q ⊆ Omega n)
    (hexterior : ∀ x : Space d, inner ℝ x nu < 0 →
      ∀ᶠ n : ℕ in atTop, x ∉ Omega n)
    (un : ℕ → Space d → ℝ)
    (hcont : ∀ n, Continuous (un n))
    (hlocal : ∀ n R, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) (un n))
    (hzero : ∀ n x, x ∈ ball (0 : Space d) (rn n) \ Omega n → un n x = 0)
    (heq : ∀ n, ∀ p : HsZero d s (Omega n ∩ ball (0 : Space d) (rn n)),
      energyForm (fun _ : ℝ => Kn n) 0 (un n) (Hs.toL2 s (p : Hs d s)) = 0)
    (α : ℝ) (hα : 0 < α)
    (hholder : ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |un n x - un n y| ≤ A * ‖x - y‖ ^ α)
    (β Cg : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 2 * s) (hCg : 0 ≤ Cg)
    (hgrowth : ∀ n x, |un n x| ≤ Cg * (1 + ‖x‖) ^ β) :
    let μ : Measure (Space d) := (volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞)
        (v : Space d → ℝ),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      (∀ (g : Space d → ℝ), MemLp g 2 μ →
        (∀ n, Integrable (fun h =>
          g h * ((Kn (σ n) 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) μ) ∧
        Integrable (fun h =>
          g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) μ ∧
        Tendsto (fun n => ∫ h,
          g h * ((Kn (σ n) 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂μ)
          atTop (𝓝 (∫ h,
            g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂μ))) ∧
      (∀ (φ : Space d → ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        ∀ x : Space d,
          (∀ n, Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal) volume) ∧
          Integrable (fun h =>
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal) volume ∧
          Tendsto (fun n => ∫ h,
            (2 * φ x - φ (x + h) - φ (x - h)) * (Kn (σ n) 0 h).toReal)
            atTop (𝓝 (∫ h,
              (2 * φ x - φ (x + h) - φ (x - h)) * (Kinf 0 h).toReal))) ∧
      Continuous v ∧
      (∀ x, inner ℝ x nu ≤ 0 → v x = 0) ∧
      (∀ x, |v x| ≤ Cg * (1 + ‖x‖) ^ β) ∧
      weightedTailNorm s v < ⊤ ∧
      (∀ R, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      (∀ R, 0 < R →
        ∀ p : HsZero d s (ball (0 : Space d) R ∩ {x | 0 < inner ℝ x nu}),
          energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) = 0) ∧
      TendstoLocallyUniformly (fun n => un (σ n)) v atTop ∧
      Tendsto (fun n => weightedTailNorm s (fun x => un (σ n) x - v x))
        atTop (𝓝 0) := by
  dsimp only
  have hbounds : ∀ R : ℝ, 0 < R → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ closedBall (0 : Space d) R, |un n x| ≤ B) ∧
      (∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |un n x - un n y| ≤ B * ‖x - y‖ ^ α) := by
    intro R hR
    obtain ⟨A, hA, hmod⟩ := hholder R hR
    refine ⟨max (Cg * (1 + R) ^ β) A, hA.trans (le_max_right _ _), ?_⟩
    filter_upwards [hmod] with n hn
    constructor
    · intro x hx
      have hnorm : ‖x‖ ≤ R := by
        simpa only [mem_closedBall, dist_zero_right] using hx
      have hpow : (1 + ‖x‖) ^ β ≤ (1 + R) ^ β :=
        Real.rpow_le_rpow (by positivity) (add_le_add le_rfl hnorm) hβ0
      exact (hgrowth n x).trans
        ((mul_le_mul_of_nonneg_left hpow hCg).trans (le_max_left _ _))
    · intro x hx y hy
      exact (hn x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨v, hvcont, σf, hσf, hlocalConv, hcompact⟩ :=
    exists_locally_uniformly_convergent_subsequence_of_eventual_local_holder_bounds
      hα un hbounds
  let f : ℕ → Space d → ℝ := fun n => un (σf n)
  let Kf : ℕ → Space d → Space d → ℝ≥0∞ := fun n => Kn (σf n)
  let OmegaF : ℕ → Set (Space d) := fun n => Omega (σf n)
  let rf : ℕ → ℝ := fun n => rn (σf n)
  have hrf : Tendsto rf atTop atTop := hrn.comp hσf.tendsto_atTop
  have hpoint (x : Space d) : Tendsto (fun n => f n x) atTop (𝓝 (v x)) :=
    (hlocalConv.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
  have hvGrowth : ∀ x, |v x| ≤ Cg * (1 + ‖x‖) ^ β := by
    intro x
    exact le_of_tendsto (hpoint x).abs
      (Filter.Eventually.of_forall (fun n => hgrowth (σf n) x))
  have hvNegative : ∀ x, inner ℝ x nu < 0 → v x = 0 := by
    intro x hx
    have houtside := hσf.tendsto_atTop.eventually (hexterior x hx)
    have hball := hrf.eventually (eventually_gt_atTop ‖x‖)
    have hzeroEq : (fun _ : ℕ => (0 : ℝ)) =ᶠ[atTop] (fun n => f n x) := by
      filter_upwards [houtside, hball] with n hout hrad
      symm
      apply hzero (σf n) x
      refine ⟨?_, hout⟩
      simpa only [mem_ball, dist_zero_right, rf] using hrad
    have hz : Tendsto (fun n => f n x) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.congr' hzeroEq
    exact tendsto_nhds_unique (hpoint x) hz
  have hvZero := nhgdpc_zero_on_closed_halfspace nu hnu v hvcont hvNegative
  have hDirichlet : ∀ R : ℝ, 0 < R → ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ ball (0 : Space d) (2 * R) \ OmegaF n, f n x = 0) ∧
      (∀ p : HsZero d s (OmegaF n ∩ ball (0 : Space d) (2 * R)),
        energyForm (fun _ : ℝ => Kf n) 0 (f n)
          (Hs.toL2 s (p : Hs d s)) = 0) := by
    intro R hR
    filter_upwards [hrf.eventually (eventually_ge_atTop (2 * R))] with n hn
    have hballs : ball (0 : Space d) (2 * R) ⊆ ball 0 (rn (σf n)) :=
      ball_subset_ball hn
    constructor
    · intro x hx
      exact hzero (σf n) x ⟨hballs hx.1, hx.2⟩
    · apply nhgdpc_cap_equation_of_subset s (fun _ : ℝ => Kf n) (f n)
        (E := OmegaF n ∩ ball (0 : Space d) (rn (σf n)))
      · exact fun _ hx => ⟨hx.1, hballs hx.2⟩
      · exact heq (σf n)
  have hconvAE : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => f n x) atTop (𝓝 (v x)) :=
    Filter.Eventually.of_forall hpoint
  have hftail (n : ℕ) : weightedTailNorm s (f n) < ⊤ :=
    weightedTailNorm_lt_top_of_ae_subcritical_growth hd s β Cg hs0 hβ0 hβ hCg
      (hcont (σf n)).measurable.aemeasurable
      (Filter.Eventually.of_forall (hgrowth (σf n)))
  have hweighted : Tendsto (fun n => weightedTailNorm s (fun x => f n x - v x))
      atTop (𝓝 0) :=
    weightedTailNorm_tendsto_zero_of_ae_tendsto_of_common_subcritical_growth
      hd s β Cg hs0 hβ0 hβ hCg f v
      (fun n => (hcont (σf n)).measurable.aemeasurable) hvcont.measurable.aemeasurable
      hconvAE (fun n => Filter.Eventually.of_forall (hgrowth (σf n)))
  obtain ⟨hvtail, hvlocal⟩ :=
    natural_dirichlet_limit_memLocalEnergy_of_eventual_equations_and_common_growth
      hd hs0 hs1 hlower hupper OmegaF (fun n => hOmega (σf n))
      Kf (fun n => hK (σf n)) f (fun n => hcont (σf n))
      (fun n => hlocal (σf n)) hDirichlet β Cg hβ0 hβ hCg
      (fun n => hgrowth (σf n)) v hvcont.measurable.aemeasurable hconvAE
  have hInteriorF : ∀ Q : Set (Space d), IsCompact Q →
      Q ⊆ {x | 0 < inner ℝ x nu} → ∀ᶠ n : ℕ in atTop, Q ⊆ OmegaF n := by
    intro Q hQ hQH
    exact hσf.tendsto_atTop.eventually (hinterior Q hQ hQH)
  obtain ⟨τ, Kinf, hτ, hKinf, htransInf, hweak, hOp, hveq⟩ :=
    exists_natural_growing_domain_weak_kernel_limit
      hd hs0 hs1 hlower hupper nu hnu Kf (fun n => hK (σf n))
      (fun n => htrans (σf n)) OmegaF (fun n => hOmega (σf n)) rf hrf
      hInteriorF f (fun n => hcont (σf n)) (fun n => hlocal (σf n)) hftail
      (fun n => heq (σf n)) v hvcont hvlocal hvtail hweighted
  let σ : ℕ → ℕ := fun n => σf (τ n)
  have hσ : StrictMono σ := hσf.comp hτ
  have hfinalCompact : ∀ Q : Set (Space d), IsCompact Q →
      TendstoUniformlyOn (fun n => un (σ n)) v atTop Q := by
    intro Q hQ
    exact (hcompact Q hQ).seq_tendstoUniformlyOn τ hτ.tendsto_atTop
  have hfinalLocal : TendstoLocallyUniformly (fun n => un (σ n)) v atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr hfinalCompact
  have hfinalWeighted :
      Tendsto (fun n => weightedTailNorm s (fun x => un (σ n) x - v x)) atTop (𝓝 0) :=
    hweighted.comp hτ.tendsto_atTop
  refine ⟨σ, Kinf, v, hσ, hKinf, htransInf, ?_, ?_, hvcont,
    hvZero, hvGrowth, hvtail, hvlocal, hveq, hfinalLocal, hfinalWeighted⟩
  · intro g hg
    obtain ⟨hgAll, hgInf, hgConv⟩ := hweak g hg
    exact ⟨fun n => hgAll (τ n), hgInf, hgConv⟩
  · intro φ hφ hcompactPhi x
    obtain ⟨hphiAll, hphiInf, hphiConv⟩ := hOp φ hφ hcompactPhi x
    exact ⟨fun n => hphiAll (τ n), hphiInf, hphiConv⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
