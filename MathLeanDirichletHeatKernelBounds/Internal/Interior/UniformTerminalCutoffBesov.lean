/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.FiniteTerminalBesovGain
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.AEUniformTranslations
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyCutoff
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Global Besov bounds after spatial cutoff on one full-measure set of times, using the
first-difference product rule. See Brasco–Lindgren–Schikorra, lines 625–700, and Byun2023, lines
1390–1490. -/

public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Metric Set Filter
open scoped ENNReal

/-- A compact cutoff has finite global mass using only a local bound on the
raw function; no global integrability of that function is required. -/
private theorem terminalCutoff_mass
    {d : ℕ} (q : ENNReal) (R : ℝ) (_hR : 0 < R)
    (χ v : Space d → ℝ) (hχm : Continuous χ)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχzero : ∀ x, R / 16 ≤ ‖x‖ → χ x = 0)
    (hv : AEStronglyMeasurable v volume)
    (hvbound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 2), |v x| ≤ 1)
    (hRsmall : R ≤ 1 / 8) :
    MemLp (fun x => χ x * v x) q volume ∧
    eLpNorm (fun x => χ x * v x) q volume ≤
      eLpNorm ((ball (0 : Space d) (R / 16)).indicator (fun _ => (1 : ℝ))) q volume := by
  let B := ball (0 : Space d) (R / 16)
  let b : Space d → ℝ := B.indicator (fun _ => 1)
  have hb : MemLp b q volume := memLp_indicator_const q measurableSet_ball.nullMeasurableSet 1
    (Or.inr measure_ball_ne_top)
  have hm : AEStronglyMeasurable (fun x => χ x * v x) volume :=
    hχm.measurable.aestronglyMeasurable.mul hv
  have hlocal : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ ball (0 : Space d) 2 →
      |v x| ≤ 1 := (ae_restrict_iff' measurableSet_ball).1 hvbound
  have hpoint : ∀ᵐ x ∂(volume : Measure (Space d)), ‖χ x * v x‖ ≤ ‖b x‖ := by
    filter_upwards [hlocal] with x hx
    by_cases hxb : x ∈ B
    · have hxnorm : ‖x‖ < R / 16 := by
        simpa only [B, mem_ball, dist_eq_norm, sub_zero] using hxb
      have hx2 : x ∈ ball (0 : Space d) 2 := by
        rw [mem_ball, dist_eq_norm, sub_zero]
        linarith only [hxnorm, hRsmall]
      simpa only [b, indicator_of_mem hxb, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (hχ x).1, abs_one] using
        (mul_le_of_le_one_left (abs_nonneg (v x)) (hχ x).2).trans (hx hx2)
    · have hxnorm : R / 16 ≤ ‖x‖ := by
        simpa only [B, mem_ball, dist_eq_norm, sub_zero, not_lt] using hxb
      simp only [hχzero x hxnorm, zero_mul, norm_zero]
      exact norm_nonneg _
  exact ⟨hb.of_le hm hpoint, eLpNorm_mono_ae hm hpoint⟩

/-- The small-shift spatial localization. The terminal estimate here is an
analytic input for one shift only, discharged by the PDE producer below. -/
private theorem terminalCutoff_small
    {d : ℕ} (q : ENNReal) (hq : 1 ≤ q)
    (β R L Ct V : ℝ) (hβ : β < 1) (hR : 0 < R) (hRsmall : R ≤ 1 / 8)
    (hL : 0 ≤ L) (hV : 0 ≤ V) (hCt : 0 ≤ Ct)
    (χ v : Space d → ℝ) (hχm : Continuous χ)
    (hχ : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχzero : ∀ x, 3 * R / 64 ≤ ‖x‖ → χ x = 0)
    (hLip : ∀ x y, |χ x - χ y| ≤ L * dist x y)
    (hv : AEStronglyMeasurable v volume)
    (hvbound : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 2), |v x| ≤ 1)
    (hVnorm : eLpNorm ((ball (0 : Space d) (R / 8)).indicator
      (fun _ => (1 : ℝ))) q volume = ENNReal.ofReal V)
    (h : Space d) (hh : ‖h‖ ≤ R / 256)
    (hterminal : eLpNorm (fun x => v (x + h) - v x) q
      (volume.restrict (ball (0 : Space d) (R / 8))) ≤
      ENNReal.ofReal (Ct * ‖h‖ ^ β)) :
    eLpNorm (fun x => χ (x + h) * v (x + h) - χ x * v x) q volume ≤
      ENNReal.ofReal ((Ct + L * V) * ‖h‖ ^ β) := by
  let B := ball (0 : Space d) (R / 8)
  let b : Space d → ℝ := B.indicator (fun _ => 1)
  let w : Space d → ℝ := fun x => v (x + h) - v x
  let P : Space d → ℝ := fun x => χ (x + h) * w x
  let E : Space d → ℝ := fun x => v x * (χ (x + h) - χ x)
  have hshift : AEStronglyMeasurable (fun x => v (x + h)) volume :=
    hv.comp_measurePreserving (measurePreserving_add_right (volume : Measure (Space d)) h)
  have hcm : AEStronglyMeasurable (fun x => χ (x + h)) volume :=
    (hχm.comp (continuous_id.add continuous_const)).measurable.aestronglyMeasurable
  have hPm : AEStronglyMeasurable P volume := hcm.mul (hshift.sub hv)
  have hEm : AEStronglyMeasurable E volume :=
    hv.mul (hcm.sub hχm.measurable.aestronglyMeasurable)
  have hout (x : Space d) (hx : x ∉ B) : χ x = 0 ∧ χ (x + h) = 0 := by
    have hxnorm : R / 8 ≤ ‖x‖ := by
      simpa only [B, mem_ball, dist_eq_norm, sub_zero, not_lt] using hx
    have hxshift : ‖x‖ ≤ ‖x + h‖ + ‖h‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + h) h
    exact ⟨hχzero x (by linarith only [hxnorm, hR]),
      hχzero (x + h) (by linarith only [hxnorm, hxshift, hh, hR])⟩
  have hPpoint : ∀ x, ‖P x‖ ≤ ‖B.indicator w x‖ := by
    intro x
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      simpa only [P, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hχ _).1] using
        mul_le_of_le_one_left (abs_nonneg (w x)) (hχ _).2
    · simp only [P, (hout x hx).2, zero_mul, norm_zero]
      exact norm_nonneg _
  have hPN : eLpNorm P q volume ≤ ENNReal.ofReal (Ct * ‖h‖ ^ β) := by
    calc
      _ ≤ eLpNorm (B.indicator w) q volume := eLpNorm_mono hPm hPpoint
      _ = eLpNorm w q (volume.restrict B) :=
        eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet
      _ ≤ _ := hterminal
  have hlocal : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ ball (0 : Space d) 2 →
      |v x| ≤ 1 := (ae_restrict_iff' measurableSet_ball).1 hvbound
  have hEpoint : ∀ᵐ x ∂(volume : Measure (Space d)),
      ‖E x‖ ≤ (L * ‖h‖) * ‖b x‖ := by
    filter_upwards [hlocal] with x hx
    by_cases hxb : x ∈ B
    · have hxnorm : ‖x‖ < R / 8 := by
        simpa only [B, mem_ball, dist_eq_norm, sub_zero] using hxb
      have hx2 : x ∈ ball (0 : Space d) 2 := by
        rw [mem_ball, dist_eq_norm, sub_zero]
        linarith only [hxnorm, hRsmall]
      have hdiff : |χ (x + h) - χ x| ≤ L * ‖h‖ := by
        simpa only [dist_eq_norm, add_sub_cancel_left] using hLip (x + h) x
      simp only [E, b, indicator_of_mem hxb, Real.norm_eq_abs, abs_mul, abs_one, mul_one]
      calc
        _ ≤ 1 * (L * ‖h‖) :=
          mul_le_mul (hx hx2) hdiff (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    · rcases hout x hxb with ⟨hx0, hxh0⟩
      simp only [E, hx0, hxh0, sub_self, mul_zero, norm_zero]
      positivity
  have hEN : eLpNorm E q volume ≤ ENNReal.ofReal (L * V * ‖h‖ ^ β) := by
    calc
      _ ≤ ENNReal.ofReal (L * ‖h‖) * eLpNorm b q volume :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hEm hEpoint q
      _ = ENNReal.ofReal ((L * ‖h‖) * V) := by
        rw [hVnorm, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hr : ‖h‖ ≤ ‖h‖ ^ β := Real.self_le_rpow_of_le_one (norm_nonneg h)
          (by linarith only [hh, hRsmall]) hβ.le
        calc
          _ = (L * V) * ‖h‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hr (mul_nonneg hL hV)
  have heq : (fun x => χ (x + h) * v (x + h) - χ x * v x) = P + E := by
    funext x
    dsimp [P, E, w]
    ring
  rw [heq]
  calc
    _ ≤ eLpNorm P q volume + eLpNorm E q volume := eLpNorm_add_le hq
    _ ≤ ENNReal.ofReal (Ct * ‖h‖ ^ β) +
        ENNReal.ofReal (L * V * ‖h‖ ^ β) := add_le_add hPN hEN
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg hCt (Real.rpow_nonneg (norm_nonneg h) _))
        (mul_nonneg (mul_nonneg hL hV) (Real.rpow_nonneg (norm_nonneg h) _))]
      congr 1
      ring

/-- The original normalized PDE class produces actual global cutoff Lp and
all-shift Besov bounds on ONE common good-time set. Numerical witnesses are
chosen before the kernel and original weak solution. -/
theorem publicWeak_uniform_terminal_cutoff_besov
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda)
    (hLambda : lambda ≤ Lambda) (gamma : ℝ)
    (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    ∃ pReal beta R Cdata : ℝ, ∃ hR : 0 < R,
      1 < pReal ∧ 0 < beta ∧ beta < 1 ∧
      gamma < beta - (d : ℝ) / pReal ∧
      R ≤ (1 : ℝ) / 8 ∧ R ^ (2 * s) ≤ (1 : ℝ) / 2 ∧ 0 < Cdata ∧
    ∀ {K : Kernel d}, IsEllipticKernel s lambda Lambda K →
    ∀ {u : SpaceTime d → ℝ},
      IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0 →
      (∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y) →
      (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
        (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1) →
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u ≤ 1 →
      let χ := ballCutoff (0 : Space d) (R / 16) (by positivity)
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-(R ^ (2 * s)) / 2) 0),
        MemLp (fun x => χ x * u (t, x)) (ENNReal.ofReal pReal) volume ∧
        ∀ h : Space d,
          MemLp (fun x => χ (x + h) * u (t, x + h) - χ x * u (t, x))
            (ENNReal.ofReal pReal) volume ∧
          eLpNorm (fun x => χ (x + h) * u (t, x + h) - χ x * u (t, x))
            (ENNReal.ofReal pReal) volume ≤ ENNReal.ofReal (Cdata * ‖h‖ ^ beta) := by
  obtain ⟨p, β, R, Ct, hp, hβ, hβ1, hgain, hR, hRsmall, hRtime, hCt, hterminal⟩ :=
    publicWeak_finite_terminal_besov_gain hd hs0 hs1 hlambda hLambda gamma hgamma hgammaMax
  let q := ENNReal.ofReal p
  let I := Ioo (-(R ^ (2 * s)) / 2) (0 : ℝ)
  let μ : Measure ℝ := volume.restrict I
  let χ : Space d → ℝ := ballCutoff 0 (R / 16) (by positivity)
  let bs : Space d → ℝ := (ball (0 : Space d) (R / 16)).indicator (fun _ => 1)
  let bb : Space d → ℝ := (ball (0 : Space d) (R / 8)).indicator (fun _ => 1)
  have hbs : MemLp bs q volume := memLp_indicator_const q measurableSet_ball.nullMeasurableSet 1
    (Or.inr measure_ball_ne_top)
  have hbb : MemLp bb q volume := memLp_indicator_const q measurableSet_ball.nullMeasurableSet 1
    (Or.inr measure_ball_ne_top)
  let Vs : ℝ := (eLpNorm bs q volume).toReal
  let Vb : ℝ := (eLpNorm bb q volume).toReal
  have hVs : 0 ≤ Vs := ENNReal.toReal_nonneg
  have hVb : 0 ≤ Vb := ENNReal.toReal_nonneg
  have hVsnorm : eLpNorm bs q volume = ENNReal.ofReal Vs :=
    (ENNReal.ofReal_toReal hbs.eLpNorm_ne_top).symm
  have hVbnorm : eLpNorm bb q volume = ENNReal.ofReal Vb :=
    (ENNReal.ofReal_toReal hbb.eLpNorm_ne_top).symm
  obtain ⟨L₀, hL₀⟩ := ballCutoff_lipschitz_scale (d := d)
  let L : ℝ := (L₀ : ℝ) * ‖(R / 16)⁻¹‖
  have hL : 0 ≤ L := mul_nonneg L₀.coe_nonneg (norm_nonneg _)
  let h₀ : ℝ := R / 256
  have hh₀ : 0 < h₀ := by dsimp [h₀]; positivity
  have hpow : 0 < h₀ ^ β := Real.rpow_pos_of_pos hh₀ _
  let D : ℝ := 2 * Vs / h₀ ^ β
  have hD : 0 ≤ D := div_nonneg (by positivity) hpow.le
  let Cdata : ℝ := Ct + L * Vb + D + 1
  have hCdata : 0 < Cdata := by dsimp [Cdata]; positivity
  have hq : 1 ≤ q := by
    simpa only [q, ← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hχm : Continuous χ := (ballCutoff_contDiff 0 (R / 16) (by positivity)).continuous
  have hχ (x : Space d) : 0 ≤ χ x ∧ χ x ≤ 1 :=
    ballCutoff_mem_Icc 0 (R / 16) (by positivity) x
  have hχzero (x : Space d) (hx : 3 * R / 64 ≤ ‖x‖) : χ x = 0 := by
    by_contra hn
    have hs : x ∈ Function.support χ := hn
    rw [ballCutoff_support] at hs
    have hs' : ‖x‖ < 3 * (R / 16) / 4 := by
      simpa only [mem_ball, dist_eq_norm, sub_zero] using hs
    linarith only [hx, hs']
  have hχzero' (x : Space d) (hx : R / 16 ≤ ‖x‖) : χ x = 0 :=
    hχzero x (by linarith only [hx, hR])
  have hLip (x y : Space d) : |χ x - χ y| ≤ L * dist x y := by
    simpa only [χ, L, Real.dist_eq, NNReal.coe_mul, coe_nnNorm] using
      (hL₀ 0 (R / 16) (by positivity)).dist_le_mul x y
  refine ⟨p, β, R, Cdata, hR, hp, hβ, hβ1, hgain, hRsmall, hRtime, hCdata, ?_⟩
  intro K hK u hu htrans hlocal htail
  change ∀ᵐ t ∂μ, MemLp (fun x => χ x * u (t, x)) q volume ∧ _
  have hI : I ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨by dsimp [I] at ht; linarith only [ht.1, hRtime], ht.2⟩
  have hμ : μ ≤ (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0) :=
    Measure.restrict_mono hI le_rfl
  have hum := hu.2.2.2.1
  let U : SpaceTime d → ℝ := hum.mk u
  have hUm : Measurable U := hum.measurable_mk
  have hsections : ∀ᵐ t ∂μ,
      AEStronglyMeasurable (fun x => u (t, x)) volume := by
    have hs := ae_slices_of_ae_spacetime_restrict (D := univ) hum.ae_eq_mk
    filter_upwards [ae_mono hμ hs] with t ht
    have heq : (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
      exact ae_mono (by simp only [Measure.restrict_univ]; exact le_rfl) ht
    exact (hUm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.congr heq.symm
  have hbounds : ∀ᵐ t ∂μ,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 2), |u (t, x)| ≤ 1 :=
    ae_mono hμ (ae_slices_of_ae_spacetime_restrict hlocal)
  let f : ℝ → Space d → ℝ := fun t x => χ x * u (t, x)
  have hmass : ∀ᵐ t ∂μ, MemLp (f t) q volume ∧
      eLpNorm (f t) q volume ≤ ENNReal.ofReal Vs := by
    filter_upwards [hsections, hbounds] with t ht hb
    obtain ⟨hm, hn⟩ := terminalCutoff_mass q R hR χ (fun x => u (t, x))
      hχm hχ hχzero' ht hb hRsmall
    exact ⟨hm, hn.trans hVsnorm.le⟩
  have hbound : ∀ h : Space d, ∀ᵐ t ∂μ,
      eLpNorm (fun x => f t (x + h) - f t x) q volume ≤
        ENNReal.ofReal (Cdata * ‖h‖ ^ β) := by
    intro h
    by_cases hh : ‖h‖ ≤ h₀
    · have ht := hterminal hK hu htrans hlocal htail h hh
      filter_upwards [hsections, hbounds, ht] with t htmeas htbound htterm
      have hn := terminalCutoff_small q hq β R L Ct Vb hβ1 hR hRsmall hL hVb hCt.le
        χ (fun x => u (t, x)) hχm hχ hχzero hLip htmeas htbound hVbnorm
        h hh htterm.2
      apply hn.trans
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg h) _)
      dsimp [Cdata]
      linarith only [hD]
    · have hhlarge : h₀ ≤ ‖h‖ := (lt_of_not_ge hh).le
      have hratio : 2 * Vs ≤ D * ‖h‖ ^ β := by
        have hrpow : h₀ ^ β ≤ ‖h‖ ^ β :=
          Real.rpow_le_rpow hh₀.le hhlarge hβ.le
        calc
          2 * Vs = D * h₀ ^ β := by dsimp [D]; rw [div_mul_cancel₀ _ hpow.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left hrpow hD
      filter_upwards [hmass] with t ht
      have hshiftNorm : eLpNorm (fun x => f t (x + h)) q volume =
          eLpNorm (f t) q volume :=
        eLpNorm_comp_measurePreserving ht.1.aestronglyMeasurable
          (measurePreserving_add_right (volume : Measure (Space d)) h)
      calc
        _ ≤ eLpNorm (fun x => f t (x + h)) q volume + eLpNorm (f t) q volume :=
          eLpNorm_sub_le hq
        _ ≤ ENNReal.ofReal Vs + ENNReal.ofReal Vs := by
          rw [hshiftNorm]
          exact add_le_add ht.2 ht.2
        _ = ENNReal.ofReal (2 * Vs) := by
          rw [← ENNReal.ofReal_add hVs hVs]
          congr 1
          ring
        _ ≤ ENNReal.ofReal (Cdata * ‖h‖ ^ β) := by
          apply ENNReal.ofReal_le_ofReal
          apply hratio.trans
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (norm_nonneg h) _)
          dsimp [Cdata]
          linarith only [hCt, mul_nonneg hL hVb]
  have hall := ae_uniform_spatial_difference_bound hq ENNReal.ofReal_ne_top hβ
    hCdata.le f (hmass.mono fun _ ht => ht.1) hbound
  filter_upwards [hmass, hall] with t hm ht
  exact ⟨hm.1, ht⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
