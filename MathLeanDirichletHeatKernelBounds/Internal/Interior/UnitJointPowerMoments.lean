/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitLogarithmicDistribution
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.UnitPowerReverseGain
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteMeasureMoserBG
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Joint finite positive and negative moments for unforced symmetric weak solutions, using the
same offset in both logarithmic tails. See Kassmann–Weidner's Lemma MSgen and Clément–Zacher's
Lemma 2.6. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

private theorem joint_scaled_norm {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) (p : ℝ≥0∞) {k : ℝ} (hk : 0 ≤ k) :
    eLpNorm (fun x => k * f x) p μ = ENNReal.ofReal k * eLpNorm f p μ := by
  change eLpNorm (k • f) p μ = ENNReal.ofReal k * eLpNorm f p μ
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hk]

/-- Analytic adapter on a fixed finite geometric half-slab. The input
one-gain and source norms are actual volume norms. The output constant is
chosen before raw/model/k; the inverse scalar is retained exactly. -/
private theorem joint_half_moment_exists {d : ℕ}
    (c theta gamma m A c0 : ℝ)
    (hθ0 : 0 < theta) (hθ1 : theta < 1) (hγ : 1 < gamma)
    (hm : 0 < m) (hA : 1 ≤ A) (hc0 : 0 < c0) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (raw model : SpaceTime d → ℝ) (k : ℝ), 0 < k →
      Measurable model → (∀ z, 0 < model z) →
      raw =ᵐ[volume.restrict
        (Ioo (c - 1 / 2) (c + 1 / 2) ×ˢ Metric.ball (0 : Space d) (1 / 2))] model →
      (∀ level : ℝ, 0 < level →
        (volume.restrict
          (Ioo (c - 1 / 2) (c + 1 / 2) ×ˢ Metric.ball (0 : Space d) (1 / 2)))
          {z | level < Real.log (k * model z)} ≤ ENNReal.ofReal (c0 / level)) →
      (∀ R : ℝ, theta < R → R < 1 → ∀ p : ℝ, 0 < p → p < 1 / 2 →
        eLpNorm raw (ENNReal.ofReal p) (volume.restrict
          (Ioo (c - R / 2) (c + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2))) < ∞) →
      (∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
        ∀ p : ℝ, 0 < p → p < 1 / 2 →
        eLpNorm raw (ENNReal.ofReal (p * gamma)) (volume.restrict
          (Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2))) ≤
          ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
            eLpNorm raw (ENNReal.ofReal p) (volume.restrict
              (Ioo (c - R / 2) (c + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2)))) →
      eLpNorm raw (ENNReal.ofReal (1 / 2 : ℝ)) (volume.restrict
        (Ioo (c - theta / 2) (c + theta / 2) ×ˢ
          Metric.ball (0 : Space d) (theta / 2))) ≤ ENNReal.ofReal (k⁻¹ * M) := by
  let B : Set (SpaceTime d) :=
    Ioo (c - 1 / 2) (c + 1 / 2) ×ˢ Metric.ball (0 : Space d) (1 / 2)
  let μ : Measure (SpaceTime d) := volume.restrict B
  let U : ℝ → Set (SpaceTime d) := fun r =>
    Ioo (c - r / 2) (c + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2)
  have hfinite : μ univ < ∞ := by
    rw [Measure.restrict_apply_univ]
    change volume (Ioo (c - 1 / 2) (c + 1 / 2) ×ˢ
      Metric.ball (0 : Space d) (1 / 2)) < ∞
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (ball_volume_pos_finite (0 : Space d) (by norm_num : (0 : ℝ) < 1 / 2)).2
  have hsub (r : ℝ) (hr : r < 1) : U r ⊆ B := by
    intro z hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith only [hz.1.1, hr]
    · linarith only [hz.1.2, hr]
    · exact Metric.ball_subset_ball (by linarith only [hr]) hz.2
  have hrestrict (r : ℝ) (hr : r < 1) : μ.restrict (U r) = volume.restrict (U r) :=
    Measure.restrict_restrict_of_subset (hsub r hr)
  have hUmeas : ∀ r : ℝ, theta ≤ r → r < 1 → MeasurableSet (U r) := by
    intro r _ _
    exact measurableSet_Ioo.prod measurableSet_ball
  have hUnested : ∀ r R : ℝ, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R := by
    intro r R _ hrR _ z hz
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · linarith only [hz.1.1, hrR]
    · linarith only [hz.1.2, hrR]
    · exact Metric.ball_subset_ball (by linarith only [hrR]) hz.2
  obtain ⟨M, hM, hBG⟩ := finite_measure_moser_bg_exists μ hfinite
    theta gamma (1 / 2) (1 / 2) m A c0
    hθ0 hθ1 hγ (by norm_num) (by norm_num) (by norm_num) hm hA hc0
  refine ⟨M, hM, ?_⟩
  intro raw model k hk hmodel hmodelpos hae htail hsource hgain
  let f : SpaceTime d → ℝ := fun z => k * model z
  have hf : Measurable f := measurable_const.mul hmodel
  have hfpos (z : SpaceTime d) : 0 < f z := mul_pos hk (hmodelpos z)
  have heq (r : ℝ) (hr : r < 1) : raw =ᵐ[volume.restrict (U r)] model :=
    hae.filter_mono (ae_mono (Measure.restrict_mono (hsub r hr) le_rfl))
  have hnorm (r : ℝ) (hr : r < 1) (p : ℝ≥0∞) :
      eLpNorm f p (μ.restrict (U r)) =
        ENNReal.ofReal k * eLpNorm raw p (volume.restrict (U r)) := by
    rw [hrestrict r hr, joint_scaled_norm _ model p hk.le,
      ← eLpNorm_congr_ae (heq r hr)]
  have hsourcef : ∀ R : ℝ, theta < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < 1 / 2 →
      eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞ := by
    intro R hθR hR p hp hpq
    rw [hnorm R hR]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hsource R hθR hR p hp hpq)
  have hgainf : ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < 1 / 2 →
      eLpNorm f (ENNReal.ofReal (p * gamma)) (μ.restrict (U r)) ≤
        ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
          eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
    intro r R hθr hrR hR p hp hpq
    rw [hnorm r (hrR.trans hR), hnorm R hR]
    calc
      _ ≤ ENNReal.ofReal k *
          (ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
            eLpNorm raw (ENNReal.ofReal p) (volume.restrict (U R))) :=
        by gcongr; exact hgain r R hθr hrR hR p hp hpq
      _ = _ := by ac_rfl
  have hbound := hBG f hf hfpos U hUmeas hUnested htail hsourcef hgainf
  rw [hrestrict theta hθ1] at hbound
  have hunscale : model = fun z => k⁻¹ * f z := by
    funext z
    dsimp only [f]
    rw [← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul]
  calc
    _ = eLpNorm model (ENNReal.ofReal (1 / 2 : ℝ)) (volume.restrict (U theta)) :=
      eLpNorm_congr_ae (heq theta hθ1)
    _ = ENNReal.ofReal (k⁻¹) *
        eLpNorm f (ENNReal.ofReal (1 / 2 : ℝ)) (volume.restrict (U theta)) := by
      rw [hunscale, joint_scaled_norm _ f _ (inv_pos.mpr hk).le]
    _ ≤ ENNReal.ofReal (k⁻¹) * ENNReal.ofReal M := by
      gcongr
    _ = _ := (ENNReal.ofReal_mul (inv_pos.mpr hk).le).symm

/-- Data-only joint actual finite moments at independently selected radii
in `(0,1)`, of a regularized original weak solution and its reciprocal. There is one common
  logarithmic offset internally,
which cancels exactly. No target moment, boundedness, logarithmic family, or
strong time derivative is supplied by the caller. -/
theorem publicWeak_unit_joint_power_moments_at_radii_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (thetaPast thetaFuture : ℝ)
    (hPast0 : 0 < thetaPast) (hPast1 : thetaPast < 1)
    (hFuture0 : 0 < thetaFuture) (hFuture1 : thetaFuture < 1) :
    ∃ q C : ℝ, q = 1 / 2 ∧ 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∀ ε : ℝ, 0 < ε →
        let Qpast : Set (SpaceTime d) :=
          Ioo (-1 / 2 - thetaPast / 2 : ℝ) (-1 / 2 + thetaPast / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaPast / 2)
        let Qfuture : Set (SpaceTime d) :=
          Ioo (1 / 2 - thetaFuture / 2 : ℝ) (1 / 2 + thetaFuture / 2) ×ˢ
            Metric.ball (0 : Space d) (thetaFuture / 2)
        eLpNorm (fun z => u z + ε) (ENNReal.ofReal q) (volume.restrict Qpast) < ∞ ∧
        eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q) (volume.restrict Qfuture) < ∞ ∧
        eLpNorm (fun z => u z + ε) (ENNReal.ofReal q) (volume.restrict Qpast) *
          eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q) (volume.restrict Qfuture) ≤
            ENNReal.ofReal C := by
  obtain ⟨gamma, Cgain, m, hγ, _hγ2, hCgain, hm, hproducer⟩ :=
    publicWeak_unit_power_reverse_gain hd hs0 hs1 hlambda hLambda
  obtain ⟨Clog, hClog, hlog⟩ :=
    publicWeak_unit_logarithmic_distribution_exists hd hs0 hs1 hlambda hLambda
  let A : ℝ := Cgain * (2 : ℝ) ^ m
  have hCgain0 : 0 ≤ Cgain := zero_le_one.trans hCgain
  have htwo : (1 : ℝ) ≤ (2 : ℝ) ^ m := Real.one_le_rpow (by norm_num) hm.le
  have hCA : Cgain ≤ A := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left htwo hCgain0
  have hA : 1 ≤ A := hCgain.trans hCA
  obtain ⟨MPast, hMPast, hPastBG⟩ := joint_half_moment_exists (d := d)
    (-1 / 2) thetaPast gamma m A Clog hPast0 hPast1 hγ hm hA hClog
  obtain ⟨MFuture, hMFuture, hFutureBG⟩ := joint_half_moment_exists (d := d)
    (1 / 2) thetaFuture gamma m A Clog hFuture0 hFuture1 hγ hm hA hClog
  refine ⟨1 / 2, MPast * MFuture, rfl, by norm_num, by norm_num,
    mul_pos hMPast hMFuture, ?_⟩
  intro K hK u hu pTail hpTail htail hnonneg ε hε
  dsimp only
  let P : Set (SpaceTime d) := Ioo (-1) 1 ×ˢ (univ : Set (Space d))
  let BPast : Set (SpaceTime d) := Ioo (-1) 0 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  let BFuture : Set (SpaceTime d) := Ioo 0 1 ×ˢ Metric.ball (0 : Space d) (1 / 2)
  have hum : AEStronglyMeasurable u (volume.restrict P) := hu.2.2.2.1
  let um : SpaceTime d → ℝ := hum.aemeasurable.mk u
  let V : SpaceTime d → ℝ := fun z => max (um z) 0 + ε
  have hV : Measurable V :=
    (hum.aemeasurable.measurable_mk.max measurable_const).add measurable_const
  have hVpos (z : SpaceTime d) : 0 < V z :=
    add_pos_of_nonneg_of_pos (le_max_right _ _) hε
  have hrep : (fun z => u z + ε) =ᵐ[volume.restrict P] V := by
    filter_upwards [hum.aemeasurable.ae_eq_mk, hnonneg] with z hz hz0
    dsimp only [V, um]
    rw [← hz, max_eq_left hz0]
  have hBPast : BPast ⊆ P := by
    intro z hz
    exact ⟨⟨hz.1.1, by linarith only [hz.1.2]⟩, mem_univ _⟩
  have hBFuture : BFuture ⊆ P := by
    intro z hz
    exact ⟨⟨by linarith only [hz.1.1], hz.1.2⟩, mem_univ _⟩
  have hrepPast := hrep.filter_mono
    (ae_mono (Measure.restrict_mono hBPast le_rfl))
  have hrepFuture := hrep.filter_mono
    (ae_mono (Measure.restrict_mono hBFuture le_rfl))
  obtain ⟨a, ha⟩ := hlog K hK u hu pTail hpTail htail hnonneg ε hε
  have hlogPast : ∀ level : ℝ, 0 < level →
      (volume.restrict BPast) {z | level < Real.log (Real.exp a * V z)} ≤
        ENNReal.ofReal (Clog / level) := by
    intro level hlevel
    have heq : {z | level < Real.log (Real.exp a * V z)} =ᵐ[volume.restrict BPast]
        {z | level - a < Real.log (u z + ε)} := by
      filter_upwards [hrepPast] with z hz
      rw [Real.log_mul (Real.exp_pos a).ne' (hVpos z).ne', Real.log_exp, ← hz]
      constructor <;> intro h <;> linarith only [h]
    exact (measure_congr heq).le.trans (ha level hlevel).2
  have hlogFuture : ∀ level : ℝ, 0 < level →
      (volume.restrict BFuture) {z | level < Real.log (Real.exp (-a) * (V z)⁻¹)} ≤
        ENNReal.ofReal (Clog / level) := by
    intro level hlevel
    have heq : {z | level < Real.log (Real.exp (-a) * (V z)⁻¹)} =ᵐ[volume.restrict BFuture]
        {z | Real.log (u z + ε) < -level - a} := by
      filter_upwards [hrepFuture] with z hz
      rw [Real.log_mul (Real.exp_pos (-a)).ne' (inv_pos.mpr (hVpos z)).ne',
        Real.log_exp, Real.log_inv, ← hz]
      constructor <;> intro h <;> linarith only [h]
    exact (measure_congr heq).le.trans (ha level hlevel).1
  have hactual := hproducer K hK u hu pTail hpTail htail hnonneg ε hε
  have hpositiveSource : ∀ R : ℝ, thetaPast < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < 1 / 2 →
      eLpNorm (fun z => u z + ε) (ENNReal.ofReal p) (volume.restrict
        (Ioo (-1 / 2 - R / 2) (-1 / 2 + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2))) < ∞ := by
    intro R hθR hR p hp hpq
    exact ((hactual (-1 / 2) (by norm_num) ((thetaPast + R) / 2) R
      (by linarith only [hθR, hPast0]) (by linarith only [hθR]) hR).1 p hp hpq.le).1
  have hinverseSource : ∀ R : ℝ, thetaFuture < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < 1 / 2 →
      eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal p) (volume.restrict
        (Ioo (1 / 2 - R / 2) (1 / 2 + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2))) < ∞ := by
    intro R hθR hR p hp _hpq
    exact ((hactual (1 / 2) (by norm_num) ((thetaFuture + R) / 2) R
      (by linarith only [hθR, hFuture0]) (by linarith only [hθR]) hR).2 p hp).1
  have hpositiveGain : ∀ r R : ℝ, thetaPast ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < 1 / 2 →
      eLpNorm (fun z => u z + ε) (ENNReal.ofReal (p * gamma)) (volume.restrict
        (Ioo (-1 / 2 - r / 2) (-1 / 2 + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2))) ≤
        ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
          eLpNorm (fun z => u z + ε) (ENNReal.ofReal p) (volume.restrict
            (Ioo (-1 / 2 - R / 2) (-1 / 2 + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2))) := by
    intro r R hθr hrR hR p hp hpq
    have hg := ((hactual (-1 / 2) (by norm_num) r R
      (by linarith only [hθr, hPast0]) hrR hR).1 p hp hpq.le).2
    apply hg.trans
    gcongr 1
    apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hp).le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (sub_pos.mpr hrR).le _)
  have hinverseGain : ∀ r R : ℝ, thetaFuture ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < 1 / 2 →
      eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal (p * gamma)) (volume.restrict
        (Ioo (1 / 2 - r / 2) (1 / 2 + r / 2) ×ˢ Metric.ball (0 : Space d) (r / 2))) ≤
        ENNReal.ofReal (A * (R - r) ^ (-m)) ^ (1 / p) *
          eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal p) (volume.restrict
            (Ioo (1 / 2 - R / 2) (1 / 2 + R / 2) ×ˢ Metric.ball (0 : Space d) (R / 2))) := by
    intro r R hθr hrR hR p hp hpq
    have hg := ((hactual (1 / 2) (by norm_num) r R
      (by linarith only [hθr, hFuture0]) hrR hR).2 p hp).2
    have hsmall : (1 + p) ^ m ≤ (2 : ℝ) ^ m :=
      Real.rpow_le_rpow (by linarith only [hp]) (by linarith only [hpq]) hm.le
    have hcoeff : Cgain * (1 + p) ^ m ≤ A :=
      mul_le_mul_of_nonneg_left hsmall hCgain0
    apply hg.trans
    gcongr 1
    apply ENNReal.rpow_le_rpow _ (one_div_pos.mpr hp).le
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (sub_pos.mpr hrR).le _)
  have hPastModel : (fun z => u z + ε) =ᵐ[volume.restrict
      (Ioo (-1 / 2 - 1 / 2 : ℝ) (-1 / 2 + 1 / 2) ×ˢ
        Metric.ball (0 : Space d) (1 / 2))] V := by
    convert hrepPast using 1; norm_num [BPast]
  have hFutureModel : (fun z => (u z + ε)⁻¹) =ᵐ[volume.restrict
      (Ioo (1 / 2 - 1 / 2 : ℝ) (1 / 2 + 1 / 2) ×ˢ
        Metric.ball (0 : Space d) (1 / 2))] (fun z => (V z)⁻¹) := by
    have heq : (fun z => (u z + ε)⁻¹) =ᵐ[volume.restrict BFuture] (fun z => (V z)⁻¹) :=
      hrepFuture.fun_comp (fun x : ℝ => x⁻¹)
    convert heq using 1; norm_num [BFuture]
  have hPastTail : ∀ level : ℝ, 0 < level →
      (volume.restrict (Ioo (-1 / 2 - 1 / 2 : ℝ) (-1 / 2 + 1 / 2) ×ˢ
        Metric.ball (0 : Space d) (1 / 2)))
        {z | level < Real.log (Real.exp a * V z)} ≤ ENNReal.ofReal (Clog / level) := by
    convert hlogPast using 1; norm_num [BPast]
  have hFutureTail : ∀ level : ℝ, 0 < level →
      (volume.restrict (Ioo (1 / 2 - 1 / 2 : ℝ) (1 / 2 + 1 / 2) ×ˢ
        Metric.ball (0 : Space d) (1 / 2)))
        {z | level < Real.log (Real.exp (-a) * (V z)⁻¹)} ≤ ENNReal.ofReal (Clog / level) := by
    convert hlogFuture using 1; norm_num [BFuture]
  have hPast := hPastBG (fun z => u z + ε) V (Real.exp a)
    (Real.exp_pos a) hV hVpos hPastModel hPastTail hpositiveSource hpositiveGain
  have hFuture := hFutureBG (fun z => (u z + ε)⁻¹) (fun z => (V z)⁻¹) (Real.exp (-a))
    (Real.exp_pos (-a)) hV.inv (fun z => inv_pos.mpr (hVpos z))
    hFutureModel hFutureTail hinverseSource hinverseGain
  refine ⟨hPast.trans_lt ENNReal.ofReal_lt_top, hFuture.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  calc
    _ ≤ ENNReal.ofReal ((Real.exp a)⁻¹ * MPast) *
        ENNReal.ofReal ((Real.exp (-a))⁻¹ * MFuture) := mul_le_mul' hPast hFuture
    _ = ENNReal.ofReal
        (((Real.exp a)⁻¹ * MPast) * ((Real.exp (-a))⁻¹ * MFuture)) :=
      (ENNReal.ofReal_mul (mul_pos (inv_pos.mpr (Real.exp_pos a)) hMPast).le).symm
    _ = ENNReal.ofReal (MPast * MFuture) := by
      congr 1
      have hcancel : (Real.exp a)⁻¹ * (Real.exp (-a))⁻¹ = 1 := by
        rw [← mul_inv_rev, ← Real.exp_add]
        simp only [neg_add_cancel, Real.exp_zero, inv_one]
      calc
        _ = ((Real.exp a)⁻¹ * (Real.exp (-a))⁻¹) * (MPast * MFuture) := by ring
        _ = MPast * MFuture := by rw [hcancel, one_mul]

/-- Fixed geometry specialization of the joint actual finite moments. -/
theorem publicWeak_unit_joint_power_moments_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ q C : ℝ, q = 1 / 2 ∧ 0 < q ∧ q < 1 ∧ 0 < C ∧
      ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
      ∀ (u : SpaceTime d → ℝ),
      IsWeakSolution s K (Ioo (-1) 1) (Metric.ball (0 : Space d) (16 / 7)) u 0 →
      ∀ pTail : ℝ≥0∞, 2 ≤ pTail →
      tailTimeNorm pTail (Ioo (-1) 1) s (8 / 7) 0 u < ∞ →
      (∀ᵐ z ∂volume.restrict (Ioo (-1) 1 ×ˢ (univ : Set (Space d))), 0 ≤ u z) →
      ∀ ε : ℝ, 0 < ε →
        let Qpast : Set (SpaceTime d) :=
          Ioo (-1 / 2 - (1 / 2) / 2 : ℝ) (-1 / 2 + (1 / 2) / 2) ×ˢ
            Metric.ball (0 : Space d) ((1 / 2) / 2)
        let Qfuture : Set (SpaceTime d) :=
          Ioo (1 / 2 - (3 / 4) / 2 : ℝ) (1 / 2 + (3 / 4) / 2) ×ˢ
            Metric.ball (0 : Space d) ((3 / 4) / 2)
        eLpNorm (fun z => u z + ε) (ENNReal.ofReal q) (volume.restrict Qpast) < ∞ ∧
        eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q) (volume.restrict Qfuture) < ∞ ∧
        eLpNorm (fun z => u z + ε) (ENNReal.ofReal q) (volume.restrict Qpast) *
          eLpNorm (fun z => (u z + ε)⁻¹) (ENNReal.ofReal q) (volume.restrict Qfuture) ≤
            ENNReal.ofReal C := by
  exact publicWeak_unit_joint_power_moments_at_radii_exists hd hs0 hs1 hlambda hLambda
    (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end MathLeanDirichletHeatKernelBounds.Internal.Interior
