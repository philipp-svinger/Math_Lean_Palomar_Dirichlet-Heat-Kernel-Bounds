/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OpenDomainRelativeComparisonLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseMinimumLocalization
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Relative comparison passage for actual bounded finite-domain minima with
fixed bounded exterior data. Strong weighted convergence and all local
comparison inputs are derived, while regional energy and a locally uniform
candidate limit remain explicit source premises.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

private theorem finite_domain_weightedTailNorm_le_one_of_ae_range
    {d : ℕ} (s : ℝ) (v : Space d → ℝ)
    (hv : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x ∧ v x ≤ 1) :
    weightedTailNorm s v ≤ weightedTailNorm s (fun _ : Space d => (1 : ℝ)) := by
  unfold weightedTailNorm
  apply lintegral_mono_ae
  filter_upwards [hv] with x hx
  apply ENNReal.ofReal_le_ofReal
  have habs : |v x| ≤ |(1 : ℝ)| := by
    simpa only [abs_of_nonneg hx.1, abs_one] using hx.2
  exact div_le_div_of_nonneg_right habs (Real.rpow_nonneg (by positivity) _)

/-- Actual bounded same-exterior finite minima pass their full interior
relative comparisons to a given locally uniform candidate limit with the
source regional energy bounds. One kernel witness is chosen before the
domain, exterior datum, profiles, candidate, coefficient, and tests. The
whole original sequence converges in weighted tail norm; no global L² or Hˢ
membership of the profiles is assumed.
-/
theorem exists_ellipticKernel_finite_domain_bounded_minimum_limit
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ Ω : Set (Space d), IsOpen Ω → Bornology.IsBounded Ω →
        ∀ g : Space d → ℝ, AEMeasurable g (volume : Measure (Space d)) →
          (∀ x, 0 ≤ g x ∧ g x ≤ 1) →
          ∀ M : ℝ, 0 ≤ M → ∀ u : ℕ → InteractionLift d s Ω,
            (∀ n, ∀ z : InteractionLift d s Ω,
              (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Ωᶜ]
                (u n : Space d → ℝ) →
              (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => Kn n) 0 (u n) (u n) q) +
                  M * (volume (Ω ∩ {x | 0 < u n x})).toReal ≤
              (∫ q in (Ωᶜ ×ˢ Ωᶜ)ᶜ,
                energyIntegrand (fun _ : ℝ => Kn n) 0 z z q) +
                  M * (volume (Ω ∩ {x | 0 < z x})).toReal) →
            (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
            (∀ n, (u n : Space d → ℝ) =ᵐ[
              (volume : Measure (Space d)).restrict Ωᶜ] g) →
            ∀ v : Space d → ℝ, AEMeasurable v (volume : Measure (Space d)) →
              TendstoLocallyUniformlyOn (fun n x => u n x) v atTop Ω →
              v =ᵐ[(volume : Measure (Space d)).restrict Ωᶜ] g →
              (∀ (x₀ : Space d) (r : ℝ), 0 < r → closedBall x₀ (4 * r) ⊆ Ω →
                ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
                  fractionalEnergy s (ball x₀ (4 * r)) (ball x₀ (4 * r))
                    (u n : Space d → ℝ) ≤ B) →
              weightedTailNorm s v < ⊤ ∧
                Tendsto (fun n => weightedTailNorm s (fun x => u n x - v x))
                  atTop (𝓝 0) ∧
                ∀ (x₀ : Space d) (r : ℝ), 0 < r → closedBall x₀ (4 * r) ⊆ Ω →
                  MemLocalEnergy s (ball x₀ r) (ball x₀ (2 * r)) v ∧
                  ∀ w : Space d → ℝ, MemHs s w →
                    (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ r)ᶜ,
                      w x = 0) → ∀ c : ℝ,
                    Integrable
                      (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                          (fun x => v x + c * w x) (fun x => v x + c * w x) z -
                        energyIntegrand (fun _ : ℝ => Kinf) 0 v v z)
                      (volume : Measure (Space d × Space d)) ∧
                    Integrable
                      (fun z => energyIntegrand (fun _ : ℝ => Kinf) 0
                          (fun x => v x + c * w x) (fun x => v x + c * w x) z -
                        energyIntegrand (fun _ : ℝ => Kinf) 0 v v z)
                      ((volume : Measure (Space d × Space d)).restrict
                        (((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ)) ∧
                    0 ≤ (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
                      energyIntegrand (fun _ : ℝ => Kinf) 0
                          (fun x => v x + c * w x) (fun x => v x + c * w x) z -
                        energyIntegrand (fun _ : ℝ => Kinf) 0 v v z) +
                      M * ((volume (ball x₀ r ∩ {x | 0 < v x + c * w x})).toReal -
                        (volume (ball x₀ r ∩ {x | 0 < v x})).toReal) := by
  obtain ⟨σ, Kinf, hσ, hKinf, htransInf, hlimitFactory⟩ :=
    exists_ellipticKernel_open_domain_relative_comparison_limit
      hd hs0 hs1 hlower hupper Kn hK htrans
  refine ⟨σ, Kinf, hσ, hKinf, htransInf, ?_⟩
  intro Ω hΩ hΩbounded g _hg hgrange M hM u hminimum hrange huext
    v hv hlocal hvext hregional
  let un : ℕ → Space d → ℝ := fun n x => u n x
  have humeas (n : ℕ) : AEMeasurable (un n) (volume : Measure (Space d)) := by
    simpa only [un, Measure.restrict_univ] using (u n).localEnergy.1
  have hlocalRaw : TendstoLocallyUniformlyOn un v atTop Ω := hlocal
  have huextGlobal (n : ℕ) : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∉ Ω → un n x = g x :=
    (ae_restrict_iff' hΩ.measurableSet.compl).mp (huext n)
  have huextAll : ∀ᵐ x ∂(volume : Measure (Space d)),
      ∀ n, x ∉ Ω → un n x = g x := ae_all_iff.mpr huextGlobal
  have hvextGlobal : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∉ Ω → v x = g x :=
    (ae_restrict_iff' hΩ.measurableSet.compl).mp hvext
  have hpointwise : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => un n x) atTop (𝓝 (v x)) := by
    filter_upwards [huextAll, hvextGlobal] with x hux hvx
    by_cases hx : x ∈ Ω
    · exact hlocalRaw.tendsto_at hx
    · have heq : (fun n => un n x) = (fun _ : ℕ => v x) := by
        funext n
        exact (hux n hx).trans (hvx hx).symm
      rw [heq]
      exact tendsto_const_nhds
  have hvrange : ∀ᵐ x ∂(volume : Measure (Space d)), 0 ≤ v x ∧ v x ≤ 1 := by
    filter_upwards [hvextGlobal] with x hvx
    by_cases hx : x ∈ Ω
    · have ht := hlocalRaw.tendsto_at hx
      exact ⟨ge_of_tendsto ht (Filter.Eventually.of_forall fun n => (hrange n x).1),
        le_of_tendsto ht (Filter.Eventually.of_forall fun n => (hrange n x).2)⟩
    · rw [hvx hx]
      exact hgrange x
  have honeTail : weightedTailNorm s (fun _ : Space d => (1 : ℝ)) < ⊤ :=
    Variational.weightedTailNorm_one_lt_top hd hs0
  have hvtail : weightedTailNorm s v < ⊤ :=
    (finite_domain_weightedTailNorm_le_one_of_ae_range s v hvrange).trans_lt honeTail
  have huTail (n : ℕ) : weightedTailNorm s (un n) ≤
      weightedTailNorm s (fun _ : Space d => (1 : ℝ)) :=
    finite_domain_weightedTailNorm_le_one_of_ae_range s (un n)
      (Filter.Eventually.of_forall fun x => hrange n x)
  have hweighted := weightedTailNorm_tendsto_zero_of_ae_tendsto_of_common_subcritical_growth
    hd s 0 1 hs0 le_rfl (by positivity) zero_le_one un v humeas hv hpointwise
    (fun n => Filter.Eventually.of_forall fun x => by
      simpa only [un, Real.rpow_zero, mul_one, abs_of_nonneg (hrange n x).1] using (hrange n x).2)
  have hbudgets : ∀ (x₀ : Space d) (r : ℝ), 0 < r → closedBall x₀ (4 * r) ⊆ Ω →
      ∃ B L T : ℝ≥0∞, B < ⊤ ∧ L < ⊤ ∧ T < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
        fractionalEnergy s (ball x₀ (2 * r)) (ball x₀ (4 * r)) (un n) ≤ B ∧
          eLpNorm (un n) 2
            ((volume : Measure (Space d)).restrict (ball x₀ (2 * r))) ≤ L ∧
          weightedTailNorm s (un n) ≤ T := by
    intro x₀ r hr hclosed
    obtain ⟨B, hB, hE⟩ := hregional x₀ r hr hclosed
    let L : ℝ≥0∞ := eLpNorm (fun _ : Space d => (1 : ℝ)) 2
      ((volume : Measure (Space d)).restrict (ball x₀ (2 * r)))
    let : IsFiniteMeasure ((volume : Measure (Space d)).restrict (ball x₀ (2 * r))) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hL : L < ⊤ := (memLp_const (1 : ℝ)).eLpNorm_lt_top
    have hsmall : ball x₀ (2 * r) ⊆ ball x₀ (4 * r) :=
      ball_subset_ball (by linarith only [hr])
    refine ⟨B, L, weightedTailNorm s (fun _ : Space d => (1 : ℝ)),
      hB, hL, honeTail, ?_⟩
    filter_upwards [hE] with n hn
    refine ⟨(fractionalEnergy_mono s (un n) hsmall Subset.rfl).trans hn, ?_, huTail n⟩
    apply eLpNorm_mono_ae_real ((humeas n).restrict.aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by
      simpa only [un, Real.norm_eq_abs, abs_of_nonneg (hrange n x).1]
        using (hrange n x).2
  have hprecomparison : ∀ (x₀ : Space d) (r : ℝ), 0 < r → closedBall x₀ r ⊆ Ω →
      ∀ w : Space d → ℝ, MemHs s w →
        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball x₀ r)ᶜ, w x = 0) →
        ∀ c : ℝ, ∀ᶠ n : ℕ in atTop,
          0 ≤ (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
            energyIntegrand (fun _ : ℝ => Kn n) 0
                (fun x => un n x + c * w x) (fun x => un n x + c * w x) z -
              energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) +
            M * ((volume (ball x₀ r ∩ {x | 0 < un n x + c * w x})).toReal -
              (volume (ball x₀ r ∩ {x | 0 < un n x})).toReal) := by
    intro x₀ r _hr hclosed w hw hwsupport c
    apply Filter.Eventually.of_forall
    intro n
    let wLift : HsZero d s (ball x₀ r) := HsZero.ofMemHs s _ w hw hwsupport
    let wrep : Space d → ℝ := Hs.toL2 s (Hs.ofMemHs s w hw)
    have hwrep : wrep =ᵐ[(volume : Measure (Space d))] w := Hs.ofMemHs_ae s w hw
    have hlocalized := interactionLift_relative_onePhase_comparison_on_subset_of_minimum
      hd hs0 (hK n) hlower hupper 0 Ω (ball x₀ r) hΩ hΩbounded
      isOpen_ball.measurableSet (ball_subset_closedBall.trans hclosed)
      M (u n) (hminimum n) wLift c
    have hcanonical :
        0 ≤ (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Kn n) 0
              (fun x => un n x + c * wrep x) (fun x => un n x + c * wrep x) z -
            energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) +
          M * ((volume (ball x₀ r ∩ {x | 0 < un n x + c * wrep x})).toReal -
            (volume (ball x₀ r ∩ {x | 0 < un n x})).toReal) := by
      simpa only [un, wrep, wLift, HsZero.ofMemHs] using hlocalized.2.2
    have henergyAE :
        (fun z => energyIntegrand (fun _ : ℝ => Kn n) 0
            (fun x => un n x + c * wrep x) (fun x => un n x + c * wrep x) z -
          energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) =ᵐ[
            (volume : Measure (Space d × Space d))]
        (fun z => energyIntegrand (fun _ : ℝ => Kn n) 0
            (fun x => un n x + c * w x) (fun x => un n x + c * w x) z -
          energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) := by
      have hp := ae_pair_of_ae hwrep hwrep
      rw [← space_pair_volume_eq_prod] at hp
      filter_upwards [hp] with z hz
      simp only [energyIntegrand, hz.1, hz.2]
    have henergyIntegral :
        (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Kn n) 0
              (fun x => un n x + c * wrep x) (fun x => un n x + c * wrep x) z -
            energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) =
        (∫ z in ((ball x₀ r)ᶜ ×ˢ (ball x₀ r)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Kn n) 0
              (fun x => un n x + c * w x) (fun x => un n x + c * w x) z -
            energyIntegrand (fun _ : ℝ => Kn n) 0 (un n) (un n) z) :=
      integral_congr_ae (ae_restrict_of_ae henergyAE)
    have hphaseSet :
        ball x₀ r ∩ {x | 0 < un n x + c * wrep x} =ᵐ[volume]
          ball x₀ r ∩ {x | 0 < un n x + c * w x} := by
      filter_upwards [hwrep] with x hx
      simp only [mem_inter_iff, mem_ofPred_eq, hx]
    have hphase :
        (volume (ball x₀ r ∩ {x | 0 < un n x + c * wrep x})).toReal =
          (volume (ball x₀ r ∩ {x | 0 < un n x + c * w x})).toReal :=
      congrArg ENNReal.toReal (measure_congr hphaseSet)
    rw [henergyIntegral, hphase] at hcanonical
    exact hcanonical
  have hrecovery := hlimitFactory Ω hΩ un v humeas hv hlocalRaw hweighted hbudgets
    (fun _ : ℕ => M) M (fun _ => hM) tendsto_const_nhds hprecomparison
  refine ⟨hvtail, ?_, ?_⟩
  · exact hweighted
  · intro x₀ r hr hclosed
    exact (hrecovery x₀ r hr hclosed).2

end MathLeanDirichletHeatKernelBounds.Internal

end
