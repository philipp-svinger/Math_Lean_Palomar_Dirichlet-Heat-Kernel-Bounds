/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedBlowupLocalEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.LocallyUniformOnePhaseComparisonLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ScaledOnePhaseMinimum
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.LocalUniformWeightedBudgets
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.KernelScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Full relative comparisons for the limit of one actual bounded finite
InteractionLift minimum blow-up family. All prelimit comparison and budget
inputs to the comparison-limit theorem are produced from the original minima.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set
open Variational
open scoped ENNReal Topology

private theorem onePhase_normalized_relative_comparison
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Space d → Space d → ℝ≥0∞} (hK : IsEllipticKernel s lower upper (fun _ => K))
    {R L : ℝ} (hR : 0 < R) {D : Set (Space d)} (hDopen : IsOpen D)
    (hDbounded : Bornology.IsBounded D) (hphysicalSubset : ball (0 : Space d) (R * L) ⊆ D)
    (u : InteractionLift d s D) (M : ℝ)
    (hminimum : ∀ z : InteractionLift d s D,
      (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] (u : Space d → ℝ) →
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K) 0 u u q) +
          M * (volume (D ∩ {x | 0 < u x})).toReal ≤
        (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ => K) 0 z z q) +
          M * (volume (D ∩ {x | 0 < z x})).toReal)
    (w : Space d → ℝ) (hw : MemHs s w)
    (hwsupport : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 L)ᶜ, w x = 0) (c : ℝ) :
    let f : Space d → ℝ := fun x => (R ^ s)⁻¹ * u (R • x)
    let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
    let Khat := rescaleKernel (fun _ : ℝ => K) s 0 (0 : Space d) R hR O 0
    0 ≤ (∫ z in ((ball (0 : Space d) L)ᶜ ×ˢ (ball 0 L)ᶜ)ᶜ,
      energyIntegrand (fun _ : ℝ => Khat) 0
        (fun x => f x + c * w x) (fun x => f x + c * w x) z -
      energyIntegrand (fun _ : ℝ => Khat) 0 f f z) +
      M * ((volume (ball 0 L ∩ {x | 0 < f x + c * w x})).toReal -
        (volume (ball 0 L ∩ {x | 0 < f x})).toReal) := by
  intro f O Khat
  have hKscaledEq : energyFormScaledKernel (fun _ : ℝ => K) s 0 (0 : Space d) R hR O =
      (fun _ : ℝ => Khat) := by
    funext t x y
    rfl
  have hpenalty :
      M * ((R ^ s)⁻¹) ^ 2 * R ^ (2 * s) = M := by
    have hpositive : 0 < R ^ s :=
      Real.rpow_pos_of_pos (hR) s
    have hsquare : R ^ (2 * s) = (R ^ s) ^ 2 := by
      calc
        R ^ (2 * s) = R ^ (s + s) := by congr 1; ring
        _ = R ^ s * R ^ s :=
          Real.rpow_add (hR) s s
        _ = (R ^ s) ^ 2 := by ring
    rw [hsquare, mul_assoc, ← mul_pow, inv_mul_cancel₀ hpositive.ne', one_pow, mul_one]
  have hpreimage :
      spatialAffine (0 : Space d) R (hR) O ⁻¹'
        ball 0 (R * L) = ball (0 : Space d) L := by
    simpa only [spatialAffine_apply, map_zero, smul_zero, zero_add, add_zero] using
      spatialAffine_preimage_ball (0 : Space d) R
        (hR) O 0 L
  let wLift : HsZero d s
      (spatialAffine (0 : Space d) R (hR) O ⁻¹'
        ball 0 (R * L)) :=
    HsZero.ofMemHs s _ w hw (by rw [hpreimage]; exact hwsupport)
  let wrep : Space d → ℝ := Hs.toL2 s (Hs.ofMemHs s w hw)
  have hwrep : wrep =ᵐ[(volume : Measure (Space d))] w :=
    Hs.ofMemHs_ae s w hw
  have hscaled := interactionLift_relative_onePhase_comparison_spatialAffine_of_minimum
    hd hs hK hlower hupper
    D (ball 0 (R * L))
    hDopen hDbounded isOpen_ball.measurableSet
    hphysicalSubset M u 0 (0 : Space d)
    R (hR) O 0 hminimum
    ((R ^ s)⁻¹)
    (inv_pos.mpr (Real.rpow_pos_of_pos (hR) s)) wLift c
  have hcanonical :
      0 ≤ (∫ z in ((ball (0 : Space d) L)ᶜ ×ˢ (ball 0 L)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Khat) 0
            (fun x => f x + c * wrep x) (fun x => f x + c * wrep x) z -
          energyIntegrand (fun _ : ℝ => Khat) 0 (f) (f) z) +
        M * ((volume (ball 0 L ∩ {x | 0 < f x + c * wrep x})).toReal -
          (volume (ball 0 L ∩ {x | 0 < f x})).toReal) := by
    have hc := hscaled.2.2
    dsimp only [wLift, HsZero.ofMemHs] at hc
    rw [hpreimage, hKscaledEq, hpenalty] at hc
    simpa only [spatialAffine_apply, O, LinearIsometryEquiv.coe_refl,
      id_eq, zero_add, f, wrep] using hc
  have henergyAE :
      (fun z => energyIntegrand (fun _ : ℝ => Khat) 0
          (fun x => f x + c * wrep x) (fun x => f x + c * wrep x) z -
        energyIntegrand (fun _ : ℝ => Khat) 0 (f) (f) z) =ᵐ[
          (volume : Measure (Space d × Space d))]
      (fun z => energyIntegrand (fun _ : ℝ => Khat) 0
          (fun x => f x + c * w x) (fun x => f x + c * w x) z -
        energyIntegrand (fun _ : ℝ => Khat) 0 (f) (f) z) := by
    have hp := ae_pair_of_ae hwrep hwrep
    rw [← space_pair_volume_eq_prod] at hp
    filter_upwards [hp] with z hz
    simp only [energyIntegrand, hz.1, hz.2]
  have henergyIntegral :
      (∫ z in ((ball (0 : Space d) L)ᶜ ×ˢ (ball 0 L)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Khat) 0
            (fun x => f x + c * wrep x) (fun x => f x + c * wrep x) z -
          energyIntegrand (fun _ : ℝ => Khat) 0 (f) (f) z) =
      (∫ z in ((ball (0 : Space d) L)ᶜ ×ˢ (ball 0 L)ᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Khat) 0
            (fun x => f x + c * w x) (fun x => f x + c * w x) z -
          energyIntegrand (fun _ : ℝ => Khat) 0 (f) (f) z) :=
    integral_congr_ae (ae_restrict_of_ae henergyAE)
  have hphaseSet :
      ball (0 : Space d) L ∩ {x | 0 < f x + c * wrep x} =ᵐ[volume]
        ball 0 L ∩ {x | 0 < f x + c * w x} := by
    filter_upwards [hwrep] with x hx
    simp only [mem_inter_iff, mem_ofPred_eq, hx]
  have hphase :
      (volume (ball (0 : Space d) L ∩ {x | 0 < f x + c * wrep x})).toReal =
        (volume (ball (0 : Space d) L ∩ {x | 0 < f x + c * w x})).toReal :=
    congrArg ENNReal.toReal (measure_congr hphaseSet)
  rw [henergyIntegral, hphase] at hcanonical
  exact hcanonical

/-- Bounded finite-interaction one-phase minima have a blow-up subsequence
whose same continuous profile is a relative minimum on every ball. The
structural growth constant precedes the entire family, and the phase
coefficient of the limit is exactly the original `M`.
-/
theorem onePhase_bounded_minimizer_blowup_relative_minimum_subsequence_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower)
    (hupper : lower ≤ upper) (M : ℝ) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
        ∀ (D : ℕ → Set (Space d)),
          (∀ n, IsOpen (D n)) →
          (∀ n, Bornology.IsBounded (D n)) →
          (∀ n, closedBall (0 : Space d) 1 ⊆ D n) →
          ∀ (u : ∀ n, InteractionLift d s (D n)),
            (∀ n, ∀ z : InteractionLift d s (D n),
              (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict (D n)ᶜ]
                (u n : Space d → ℝ) →
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 (u n) (u n) q) +
                  M * (volume (D n ∩ {x | 0 < u n x})).toReal ≤
              (∫ q in ((D n)ᶜ ×ˢ (D n)ᶜ)ᶜ,
                energyIntegrand (fun _ => K n) 0 z z q) +
                  M * (volume (D n ∩ {x | 0 < z x})).toReal) →
            (∀ n x, 0 ≤ u n x ∧ u n x ≤ 1) →
            (∀ n, ContinuousOn (u n : Space d → ℝ) (D n)) →
            (∀ n, u n 0 = 0) →
            ∀ (R : ℕ → ℝ), (∀ n, 0 < R n) → Tendsto R atTop (𝓝 0) →
              ∃ v : Space d → ℝ, Continuous v ∧ weightedTailNorm s v < ⊤ ∧
                v 0 = 0 ∧ (∀ x, 0 ≤ v x) ∧
                (∀ x, |v x| ≤ A * ‖x‖ ^ s) ∧
                ∃ σ : ℕ → ℕ, StrictMono σ ∧
                  ∃ Kinf : Space d → Space d → ℝ≥0∞,
                    IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
                    (∀ x y a, Kinf (x + a) (y + a) = Kinf x y) ∧
                    TendstoLocallyUniformly
                      (fun n x => (R (σ n) ^ s)⁻¹ *
                        u (σ n) (R (σ n) • x)) v atTop ∧
                    Tendsto (fun n => weightedTailNorm s
                      (fun x => (R (σ n) ^ s)⁻¹ *
                        u (σ n) (R (σ n) • x) - v x)) atTop (𝓝 0) ∧
                    ∀ L : ℝ, 0 < L →
                      MemLocalEnergy s (ball 0 L) (ball 0 (2 * L)) v ∧
                      ∀ w : Space d → ℝ, MemHs s w →
                        (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 L)ᶜ,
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
                            (((ball (0 : Space d) L)ᶜ ×ˢ (ball 0 L)ᶜ)ᶜ)) ∧
                        0 ≤ (∫ z in ((ball (0 : Space d) L)ᶜ ×ˢ (ball 0 L)ᶜ)ᶜ,
                          energyIntegrand (fun _ : ℝ => Kinf) 0
                              (fun x => v x + c * w x) (fun x => v x + c * w x) z -
                            energyIntegrand (fun _ : ℝ => Kinf) 0 v v z) +
                          M *
                            ((volume (ball 0 L ∩ {x | 0 < v x + c * w x})).toReal -
                              (volume (ball 0 L ∩ {x | 0 < v x})).toReal) := by
  classical
  obtain ⟨A, hA, hcompactFactory⟩ :=
    onePhase_bounded_minimizer_blowup_localEnergy_subsequence_exists
      hd hs hs1 hlower hupper M hM
  refine ⟨A, hA, ?_⟩
  intro K hK htrans D hDopen hDbounded hDunit u hminimum hrange
    hcontinuous hzero R hR hRzero
  obtain ⟨v, hvcontinuous, hvtail, hvzero, hvnonneg, hvgrowth,
      sigma0, hsigma0, hlocal, hcompact, hweighted, hpre, _⟩ :=
    hcompactFactory K hK htrans D hDopen hDbounded hDunit u hminimum
      hrange hcontinuous hzero R hR hRzero
  let f : ℕ → Space d → ℝ := fun n x =>
    (R (sigma0 n) ^ s)⁻¹ * u (sigma0 n) (R (sigma0 n) • x)
  let O : Space d ≃ₗᵢ[ℝ] Space d := LinearIsometryEquiv.refl ℝ (Space d)
  let Khat : ℕ → Space d → Space d → ℝ≥0∞ := fun n x y =>
    rescaleKernel (fun _ : ℝ => K (sigma0 n)) s 0 (0 : Space d)
      (R (sigma0 n)) (hR (sigma0 n)) O 0 x y
  have hKhatEq (n : ℕ) :
      (fun _ : ℝ => Khat n) =
        rescaleKernel (fun _ : ℝ => K (sigma0 n)) s 0 (0 : Space d)
          (R (sigma0 n)) (hR (sigma0 n)) O := by
    funext t x y
    rfl
  have hKhat : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Khat n) := by
    intro n
    rw [hKhatEq n]
    exact IsEllipticKernel.rescale (hK (sigma0 n)) 0 (0 : Space d)
      (R (sigma0 n)) (hR (sigma0 n)) O
  have htranshat : ∀ n, ∀ x y a : Space d,
      Khat n (x + a) (y + a) = Khat n x y := by
    intro n x y a
    simp only [Khat, rescaleKernel, spatialAffine_apply, O,
      LinearIsometryEquiv.coe_refl, id_eq]
    have hx : (0 : Space d) + R (sigma0 n) • (x + a) =
        ((0 : Space d) + R (sigma0 n) • x) + R (sigma0 n) • a := by
      simp only [smul_add, add_assoc]
    have hy : (0 : Space d) + R (sigma0 n) • (y + a) =
        ((0 : Space d) + R (sigma0 n) • y) + R (sigma0 n) • a := by
      simp only [smul_add, add_assoc]
    rw [hx, hy, htrans (sigma0 n)
      ((0 : Space d) + R (sigma0 n) • x)
      ((0 : Space d) + R (sigma0 n) • y) (R (sigma0 n) • a)]
  have hglobalMeas (n : ℕ) :
      AEMeasurable (u (sigma0 n) : Space d → ℝ) (volume : Measure (Space d)) := by
    simpa only [Measure.restrict_univ] using (u (sigma0 n)).localEnergy.1
  have hmeas (n : ℕ) : AEMeasurable (f n) (volume : Measure (Space d)) := by
    let S := spatialAffine (0 : Space d) (R (sigma0 n)) (hR (sigma0 n)) O
    have hq : QuasiMeasurePreserving S
        (volume : Measure (Space d)) volume := by
      refine ⟨S.continuous.measurable.aemeasurable, ?_⟩
      change Measure.map (spatialAffine (0 : Space d) (R (sigma0 n))
        (hR (sigma0 n)) O) volume ≪ volume
      rw [spatialAffine_map_volume]
      exact Measure.smul_absolutelyContinuous
    simpa only [f, S, O, Function.comp_def, spatialAffine_apply, zero_add,
      LinearIsometryEquiv.coe_refl, id_eq, Pi.mul_def] using
      (aemeasurable_const.mul ((hglobalMeas n).comp_quasiMeasurePreserving hq))
  have hregional (L : ℝ) (hL : 0 < L) :
      ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
        fractionalEnergy s (ball (0 : Space d) L) (ball 0 L) (f n) ≤ B := by
    refine ⟨ENNReal.ofReal (A * L ^ d), ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [hpre L hL] with n hn
    calc
      fractionalEnergy s (ball (0 : Space d) L) (ball 0 L) (f n) =
          ENNReal.ofReal ((fractionalEnergy s (ball (0 : Space d) L)
            (ball 0 L) (f n)).toReal) :=
        (ENNReal.ofReal_toReal (ne_of_lt hn.1)).symm
      _ ≤ ENNReal.ofReal (A * L ^ d) := ENNReal.ofReal_le_ofReal hn.2
  obtain ⟨T, hT, hlocalBudgets⟩ :=
    exists_eventual_local_l2_and_weighted_tail_budgets s f v hmeas
      hvcontinuous hvtail hlocal hweighted
  have hbudgets : ∀ L : ℝ, 0 < L → ∃ B Lb Tb : ℝ≥0∞,
      B < ⊤ ∧ Lb < ⊤ ∧ Tb < ⊤ ∧ ∀ᶠ n : ℕ in atTop,
        fractionalEnergy s (ball 0 L) (ball 0 (2 * L)) (f n) ≤ B ∧
          eLpNorm (f n) 2 ((volume : Measure (Space d)).restrict (ball 0 L)) ≤ Lb ∧
          weightedTailNorm s (f n) ≤ Tb := by
    intro L hL
    obtain ⟨Lb, hLb, hLT⟩ := hlocalBudgets L
    obtain ⟨B, hB, hE⟩ := hregional (2 * L) (mul_pos (by norm_num) hL)
    have hsmall : ball (0 : Space d) L ⊆ ball 0 (2 * L) :=
      ball_subset_ball (by linarith only [hL])
    refine ⟨B, Lb, T, hB, hLb, hT, ?_⟩
    filter_upwards [hE, hLT] with n hnE hnLT
    exact ⟨(fractionalEnergy_mono s (f n) hsmall Subset.rfl).trans hnE, hnLT⟩
  have hprecomparison : ∀ L : ℝ, 0 < L → ∀ w : Space d → ℝ, MemHs s w →
      (∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 L)ᶜ, w x = 0) →
      ∀ c : ℝ, ∀ᶠ n : ℕ in atTop,
        0 ≤ (∫ z in ((ball (0 : Space d) L)ᶜ ×ˢ (ball 0 L)ᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Khat n) 0
              (fun x => f n x + c * w x) (fun x => f n x + c * w x) z -
            energyIntegrand (fun _ : ℝ => Khat n) 0 (f n) (f n) z) +
          M * ((volume (ball 0 L ∩ {x | 0 < f n x + c * w x})).toReal -
            (volume (ball 0 L ∩ {x | 0 < f n x})).toReal) := by
    intro L hL w hw hwsupport c
    have hscalezero : Tendsto (fun n => R (sigma0 n) * L) atTop (𝓝 (0 : ℝ)) := by
      simpa only [Function.comp_def, zero_mul] using
        (hRzero.comp hsigma0.tendsto_atTop).mul_const L
    filter_upwards [hscalezero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hphysicalSubset : ball (0 : Space d) (R (sigma0 n) * L) ⊆ D (sigma0 n) :=
      (ball_subset_ball hn.le).trans (ball_subset_closedBall.trans (hDunit (sigma0 n)))
    exact onePhase_normalized_relative_comparison hd hs hlower hupper
      (hK (sigma0 n)) (hR (sigma0 n)) (hDopen (sigma0 n)) (hDbounded (sigma0 n))
      hphysicalSubset (u (sigma0 n)) M (hminimum (sigma0 n)) w hw hwsupport c
  obtain ⟨tau, Kinf, htau, hKinf, htransInf, hlimitFactory⟩ :=
    exists_ellipticKernel_locally_uniform_relative_one_phase_comparison_limit
      hd hs hs1 hlower hupper Khat hKhat htranshat
  have hrecovery := hlimitFactory f v hmeas hvcontinuous.aemeasurable hlocal
    hweighted hbudgets (fun _ : ℕ => M) M (fun _ => hM)
    tendsto_const_nhds hprecomparison
  let sigma : ℕ → ℕ := fun n => sigma0 (tau n)
  have hsigma : StrictMono sigma := hsigma0.comp htau
  have hcompactFinal : ∀ Q : Set (Space d), IsCompact Q →
      TendstoUniformlyOn (fun n x => f (tau n) x) v atTop Q := by
    intro Q hQ
    exact (hcompact Q hQ).seq_tendstoUniformlyOn tau htau.tendsto_atTop
  have hlocalFinal : TendstoLocallyUniformly (fun n x => f (tau n) x) v atTop :=
    tendstoLocallyUniformly_iff_forall_isCompact.mpr hcompactFinal
  have hweightedFinal : Tendsto (fun n => weightedTailNorm s
      (fun x => f (tau n) x - v x)) atTop (𝓝 0) :=
    hweighted.comp htau.tendsto_atTop
  refine ⟨v, hvcontinuous, hvtail, hvzero, hvnonneg, hvgrowth,
    sigma, hsigma, Kinf, hKinf, htransInf, ?_, ?_, ?_⟩
  · simpa only [sigma, f] using hlocalFinal
  · simpa only [sigma, f] using hweightedFinal
  · exact hrecovery.2

end MathLeanDirichletHeatKernelBounds.Internal

end
