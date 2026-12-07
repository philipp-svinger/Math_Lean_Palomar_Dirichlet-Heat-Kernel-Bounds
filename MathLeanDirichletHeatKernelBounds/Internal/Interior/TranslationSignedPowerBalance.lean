/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.TranslationDifferenceWeak
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.SignedClippedPowerPotential
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OriginalScalarBalance
import MathLeanDirichletHeatKernelBounds.Internal.Interior.BufferedTailTimeNorm
import MathLeanDirichletHeatKernelBounds.Internal.Interior.ClosedTraceUpperBound
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.EnergyTailScaling
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Signed-power testing for spatial differences of a homogeneous weak solution with a globally
translation-invariant kernel. One continuous localized L² trace works for every exponent `p ≥ 2`
and all closed endpoints. See `Byun2023-main.tex`, lines 1180–1314. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Metric Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal NNReal Topology Interval

/-- Translation of the actual extended tail, using only an AE section identity
with a measurable section. No pointwise measurability of the original data. -/
private theorem tail_translation_of_section_eq
    {d : ℕ} (hd : 0 < d) {s r : ℝ} (hs : 0 < s) (hr : 0 < r)
    (u : SpaceTime d → ℝ) (t : ℝ) (h : Space d)
    (v : Space d → ℝ) (hv : Measurable v)
    (heq : (fun x => u (t, x)) =ᵐ[volume] v) :
    tail s r 0 (fun z => u (z.1, z.2 + h)) t = tail s r h u t := by
  let V : SpaceTime d → ℝ := fun z => v z.2
  have hV : Measurable V := hv.comp measurable_snd
  have hshift : (fun x => u (t, x + h)) =ᵐ[volume] (fun x => v (x + h)) :=
    (measurePreserving_add_right (volume : Measure (Space d)) h).quasiMeasurePreserving.ae heq
  have haff := tail_spatialAffine hd s hs V hV 0 h 1 zero_lt_one
    (LinearIsometryEquiv.refl ℝ (Space d)) t 0 r hr
  have haff' : tail s r 0 (fun z => v (z.2 + h)) t = tail s r h V t := by
    simpa [V, timeAffine_apply, spatialAffine_apply, Real.one_rpow, add_comm] using haff
  exact (tail_congr_ae s r 0 t hshift).trans
    (haff'.trans (tail_congr_ae s r h t heq).symm)

/-- The two original translated AE bounds imply the actual difference bound.
The full-measure spatial set may depend on the time and on the shift. -/
private theorem translation_difference_ae_bound
    {d : ℕ} {u : SpaceTime d → ℝ} {I : Set ℝ}
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (I ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (h : Space d) (hh : ‖h‖ ≤ (1 : ℝ) / 8) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 1),
        |u (t, x + h) - u (t, x)| ≤ 2 := by
  filter_upwards [ae_slices_of_ae_spacetime_restrict hlocal] with t ht
  have htall : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ ball (0 : Space d) 2 → |u (t, x)| ≤ 1 :=
    (ae_restrict_iff' measurableSet_ball).1 ht
  have htshift :=
    (measurePreserving_add_right (volume : Measure (Space d)) h).quasiMeasurePreserving.ae htall
  filter_upwards [ae_restrict_of_ae htall, ae_restrict_of_ae htshift,
    ae_restrict_mem measurableSet_ball] with x hx hxh hxball
  have hxnorm : ‖x‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hxball
  have hx2 : x ∈ ball (0 : Space d) 2 :=
    ball_subset_ball (by norm_num : (1 : ℝ) ≤ 2) hxball
  have hxh2 : x + h ∈ ball (0 : Space d) 2 := by
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (norm_add_le x h) (by linarith only [hxnorm, hh])
  calc
    |u (t, x + h) - u (t, x)| ≤ |u (t, x + h)| + |u (t, x)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (hxh hxh2) (hx hx2)
    _ = 2 := by norm_num

/-- An AE spatial absolute bound propagates along a continuous L² trace to
all closed times. This uses the existing upper-cone lemma twice. -/
private theorem continuousOn_lp_ae_abs_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {a b M : ℝ} (hab : a < b) (H : ℝ → Lp ℝ 2 μ)
    (hH : ContinuousOn H (Icc a b))
    (hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂μ, |(H t : α → ℝ) x| ≤ M) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, |(H t : α → ℝ) x| ≤ M := by
  have hupper : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂μ, (H t : α → ℝ) x ≤ M := by
    filter_upwards [hbound] with t ht
    exact ht.mono fun x hx => (abs_le.mp hx).2
  have hnegupper : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b),
      ∀ᵐ x ∂μ, ((-H t : Lp ℝ 2 μ) : α → ℝ) x ≤ M := by
    filter_upwards [hbound] with t ht
    filter_upwards [ht, Lp.coeFn_neg (H t)] with x hx hn
    rw [hn]
    exact neg_le.mpr (abs_le.mp hx).1
  have hplus := continuousOn_lp_ae_upper_bound μ hab H hH hupper
  have hminus := continuousOn_lp_ae_upper_bound μ hab (fun t => -H t) hH.neg hnegupper
  intro t ht
  filter_upwards [hplus t ht, hminus t ht, Lp.coeFn_neg (H t)] with x hp hm hn
  rw [hn] at hm
  exact abs_le.mpr ⟨neg_le.mp hm, hp⟩

/-- Actual finite-difference weak equation and finite extended infinity-tail,
produced from the original PDE, original radius-one infinity-tail and original
local AE bound. There is no difference-tail response premise. -/
theorem publicWeak_translation_difference_tail
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {K : Kernel d} {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0)
    (htrans : ∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (h : Space d) (hh : ‖h‖ ≤ (1 : ℝ) / 8) :
    let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
    IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 (4 / 7)) w 0 ∧
      tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s (2 / 7) 0 w < ∞ ∧
      (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0),
        ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 1), |w (t, x)| ≤ 2) := by
  let I : Set ℝ := Ioo (-1 : ℝ) 0
  let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  have hw : IsWeakSolution s K I (ball 0 (4 / 7)) w 0 :=
    (publicWeak_spatialTranslation_difference hd hs0 hs1 (by norm_num : (0 : ℝ) < 2)
      hu htrans h (by norm_num : (0 : ℝ) < 4 / 7)
      (by linarith only [hh] : (4 : ℝ) / 7 + ‖h‖ ≤ 2)).2.1
  have hum := hu.2.2.2.1
  have hwm := hw.2.2.2.1
  obtain ⟨hS, hbase⟩ := ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s 1 0 u hum htail
  let C : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) / (2 * s)
  let A : ℝ := (2 : ℝ) ^ ((d : ℝ) + 2 * s)
  let S : ℝ := (tailTimeNorm ∞ I s 1 0 u).toReal
  let M : ℝ := C + A * S
  have hC : 0 ≤ C := (tail_radial_coefficient_pos hd hs0).le
  have hA : 0 ≤ A := Real.rpow_nonneg (by norm_num) _
  have hM : 0 ≤ M := add_nonneg hC (mul_nonneg hA hS)
  obtain ⟨C', _, hCeq, hcenters⟩ := ordinaryTail_buffered_center_le_ae_time_exists hd hs0
  have hcenters' := hcenters 2 (by norm_num) 0 1 (by norm_num) I u hlocal
  have hUm := hum.aemeasurable
  let U : SpaceTime d → ℝ := hUm.mk u
  have hU : Measurable U := hUm.measurable_mk
  have hsections : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      (fun x => u (t, x)) =ᵐ[volume] (fun x => U (t, x)) := by
    simpa only [Measure.restrict_univ, Filter.EventuallyEq] using
      (ae_slices_of_ae_spacetime_restrict (D := univ) hUm.ae_eq_mk)
  have htailBound : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (2 / 7) 0 w t ≤ ENNReal.ofReal (M + M) := by
    filter_upwards [hsections, hcenters', hbase] with t ht hc hb
    have hcent : dist h (0 : Space d) ≤ (2 : ℝ) / 4 := by
      rw [dist_zero_right]
      linarith only [hh]
    have hc0 := hc 0 (by norm_num) (2 / 7) (by norm_num) (by norm_num)
    have hch := hc h hcent (2 / 7) (by norm_num) (by norm_num)
    rw [hCeq] at hc0 hch
    have hcenterBound : ∀ y : Space d,
        tail s (2 / 7) y u t ≤ ENNReal.ofReal C + ENNReal.ofReal A * tail s 1 0 u t →
          tail s (2 / 7) y u t ≤ ENNReal.ofReal M := by
      intro y hy
      calc
        _ ≤ ENNReal.ofReal C + ENNReal.ofReal A * tail s 1 0 u t := hy
        _ ≤ ENNReal.ofReal C + ENNReal.ofReal A * ENNReal.ofReal S :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hb bot_le)
        _ = _ := by rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add hC (mul_nonneg hA hS)]
    have hc0' : tail s (2 / 7) 0 u t ≤ ENNReal.ofReal M := by
      apply hcenterBound 0
      simpa only [mul_one, show (2 : ℝ) / 2 = 1 by norm_num] using hc0
    have hch' : tail s (2 / 7) h u t ≤ ENNReal.ofReal M := by
      apply hcenterBound h
      simpa only [mul_one, show (2 : ℝ) / 2 = 1 by norm_num] using hch
    have hshiftEq : (fun x => u (t, x + h)) =ᵐ[volume] (fun x => U (t, x + h)) :=
      (measurePreserving_add_right (volume : Measure (Space d)) h).quasiMeasurePreserving.ae ht
    have hus : AEMeasurable (fun x => u (t, x + h)) volume :=
      ((hU.comp (measurable_const.prodMk (measurable_id.add_const h))).aemeasurable).congr
        hshiftEq.symm
    have huu : AEMeasurable (fun x => u (t, x)) volume :=
      ((hU.comp (measurable_const.prodMk measurable_id)).aemeasurable).congr ht.symm
    have htriangle := tail_add_le_ae s (2 / 7) 0
      (u := fun z => u (z.1, z.2 + h)) (v := fun z => -u z) t hus huu.neg
    have hneg : tail s (2 / 7) 0 (fun z => -u z) t = tail s (2 / 7) 0 u t := by
      simpa only [neg_one_mul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using
        tail_smul s (2 / 7) (-1) 0 u t
    have hshift := tail_translation_of_section_eq hd hs0 (by norm_num : (0 : ℝ) < 2 / 7)
      u t h (fun x => U (t, x)) (hU.comp (measurable_const.prodMk measurable_id)) ht
    calc
      tail s (2 / 7) 0 w t ≤
          tail s (2 / 7) 0 (fun z => u (z.1, z.2 + h)) t +
            tail s (2 / 7) 0 (fun z => -u z) t := by
        simpa only [w, sub_eq_add_neg] using htriangle
      _ = tail s (2 / 7) h u t + tail s (2 / 7) 0 u t := by rw [hshift, hneg]
      _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := add_le_add hch' hc0'
      _ = _ := (ENNReal.ofReal_add hM hM).symm
  have hnorm := ordinaryTailTimeNorm_top_le_of_ae_bound I s (2 / 7) 0 w hwm
    (M + M) (add_nonneg hM hM) htailBound
  exact ⟨hw, hnorm.trans_lt ENNReal.ofReal_lt_top, translation_difference_ae_bound hlocal h hh⟩

/-- Pure analytic conversion of an already produced scalar factory. All
carriers are fixed explicitly; this helper constructs no PDE source objects. -/
private theorem translation_signed_power_of_scalar_balance
    {d : ℕ} {K : Kernel d} (w : SpaceTime d → ℝ)
    (H : ℝ → Lp ℝ 2 (volume.restrict (ball (0 : Space d) (1 / 2))))
    (hwbound : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ∀ᵐ x ∂volume.restrict (ball (0 : Space d) 1), |w (t, x)| ≤ 2)
    (hbound : ∀ t ∈ Icc (-1 : ℝ) 0,
      ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (1 / 2)),
        |(H t : Space d → ℝ) x| ≤ 2)
    (htests : ∀ (Φ g : ℝ → ℝ) (L B : ℝ≥0),
      (∀ q, HasDerivAt Φ (g q) q) → LipschitzWith L g →
      (∀ q, ‖g q‖ ≤ (B : ℝ)) →
      Integrable (fun t => energyForm K t (fun x => w (t, x))
        (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2 * g (w (t, x))))
          (volume.restrict (Ioo (-1 : ℝ) 0)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        Integrable (energyIntegrand K t (fun x => w (t, x))
          (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2 * g (w (t, x)))) volume) ∧
      AbsolutelyContinuousOnInterval
        (fun t => weightedScalarPotential Φ
          (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2) (H t)) (-1) 0 ∧
      ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 → b ∈ Icc (-1 : ℝ) 0 → a ≤ b →
        weightedScalarPotential Φ
            (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2) (H b) -
          weightedScalarPotential Φ
            (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2) (H a) +
          (∫ t in a..b, energyForm K t (fun x => w (t, x))
            (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2 * g (w (t, x)))) = 0) :
    let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
    ∀ p : ℝ, 2 ≤ p → ∃ (Φ g : ℝ → ℝ) (L B : ℝ≥0),
      (∀ q, g q = |(projIcc (-2 : ℝ) 2 (by norm_num) q : ℝ)| ^ (p - 1) *
        (projIcc (-2 : ℝ) 2 (by norm_num) q : ℝ)) ∧
      (∀ q, Φ q = ∫ z in (0 : ℝ)..q, g z) ∧
      L = Real.toNNReal (p * (2 : ℝ) ^ (p - 1)) ∧
      B = Real.toNNReal ((2 : ℝ) ^ p) ∧
      (∀ q, HasDerivAt Φ (g q) q) ∧ LipschitzWith L g ∧
      (∀ q, ‖g q‖ ≤ (B : ℝ)) ∧ Φ 0 = 0 ∧
      (∀ q, |q| ≤ 2 → g q = |q| ^ (p - 1) * q ∧ Φ q = |q| ^ (p + 1) / (p + 1)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        (fun x => eta x ^ 2 * g (w (t, x))) =ᵐ[volume]
          (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) ∧
      Integrable (fun t => energyForm K t (fun x => w (t, x))
        (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x))))
        (volume.restrict (Ioo (-1 : ℝ) 0)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        Integrable (energyIntegrand K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) volume) ∧
      AbsolutelyContinuousOnInterval
        (fun t => weightedScalarPotential Φ (fun x => eta x ^ 2) (H t)) (-1) 0 ∧
      AbsolutelyContinuousOnInterval
        (fun t => weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
          (fun x => eta x ^ 2) (H t)) (-1) 0 ∧
      (∀ t ∈ Icc (-1 : ℝ) 0,
        Integrable (fun x => eta x ^ 2 *
          (|(H t : Space d → ℝ) x| ^ (p + 1) / (p + 1)))
          (volume.restrict (ball (0 : Space d) (1 / 2)))) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0,
        weightedScalarPotential Φ (fun x => eta x ^ 2) (H t) =
          weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
            (fun x => eta x ^ 2) (H t)) ∧
      ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 → b ∈ Icc (-1 : ℝ) 0 → a ≤ b →
        weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
          (fun x => eta x ^ 2) (H b) -
        weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
          (fun x => eta x ^ 2) (H a) +
        (∫ t in a..b, energyForm K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) = 0 := by
  let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
  have hhalf : 2 * ((1 : ℝ) / 4) = 1 / 2 := by norm_num
  let : IsFiniteMeasure (volume.restrict (ball (0 : Space d) (1 / 2))) := by
    simpa only [hhalf] using
      scalarTestBall_finiteMeasure (0 : Space d) (1 / 4) (by norm_num)
  dsimp only
  intro p hp
  obtain ⟨Φ, g, L, B, hformula, hprimitive, hL, hBval, hΦ, hg, hB, hzero, hrange⟩ :=
    signed_clipped_power_potential_exists hp (by norm_num : (0 : ℝ) < 2)
  have htestEq : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      (fun x => eta x ^ 2 * g (w (t, x))) =ᵐ[volume]
        (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x))) := by
    filter_upwards [hwbound] with t ht
    have htall : ∀ᵐ x ∂(volume : Measure (Space d)), x ∈ ball (0 : Space d) 1 →
        |w (t, x)| ≤ 2 := (ae_restrict_iff' measurableSet_ball).1 ht
    filter_upwards [htall] with x hx
    by_cases he : eta x = 0
    · simp only [he, zero_pow (by norm_num : 2 ≠ 0), zero_mul]
    · have hsupp : x ∈ ball (0 : Space d) (3 * (1 / 4) / 4) := by
        change x ∈ Function.support (ballCutoff 0 (1 / 4) (by norm_num)) at he
        rw [ballCutoff_support] at he
        exact he
      have hx1 : x ∈ ball (0 : Space d) 1 :=
        ball_subset_ball (by norm_num : 3 * ((1 : ℝ) / 4) / 4 ≤ 1) hsupp
      rw [(hrange _ (hx hx1)).1]
  obtain ⟨hEInt, hspatial, hAC, hend⟩ := htests Φ g L B hΦ hg hB
  have henergyEq :
      (fun t => energyForm K t (fun x => w (t, x)) (fun x => eta x ^ 2 * g (w (t, x))))
        =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0)]
      (fun t => energyForm K t (fun x => w (t, x))
        (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) := by
    filter_upwards [htestEq] with t ht
    exact energyForm_congr_ae K t Filter.EventuallyEq.rfl ht
  have hpotential : ∀ t ∈ Icc (-1 : ℝ) 0,
      weightedScalarPotential Φ (fun x => eta x ^ 2) (H t) =
        weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1)) (fun x => eta x ^ 2) (H t) := by
    intro t ht
    unfold weightedScalarPotential
    apply integral_congr_ae
    filter_upwards [hbound t ht] with x hx
    rw [(hrange _ hx).2]
  have hspatialPower : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      Integrable (energyIntegrand K t (fun x => w (t, x))
        (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) volume := by
    filter_upwards [hspatial, htestEq] with t hst ht
    apply hst.congr
    filter_upwards [ae_pair_difference_product
      (Filter.EventuallyEq.rfl : (fun x => w (t, x)) =ᵐ[volume] (fun x => w (t, x))) ht]
      with z hz
    exact congrArg (fun q : ℝ => q * (K t z.1 z.2).toReal) hz
  have hACPower : AbsolutelyContinuousOnInterval
      (fun t => weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
        (fun x => eta x ^ 2) (H t)) (-1) 0 := by
    apply hAC.congr
    intro t ht
    exact hpotential t (by simpa only [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using ht)
  have hintegrablePower : ∀ t ∈ Icc (-1 : ℝ) 0,
      Integrable (fun x => eta x ^ 2 *
        (|(H t : Space d → ℝ) x| ^ (p + 1) / (p + 1)))
        (volume.restrict (ball (0 : Space d) (1 / 2))) := by
    intro t ht
    have hweighted := weightedScalarPotential_integrable
      (fun x : Space d => eta x ^ 2)
      (scalarTestCutoff_sq_measurable (0 : Space d) (1 / 4) (by norm_num))
      (scalarTestCutoff_sq_mem_Icc (0 : Space d) (1 / 4) (by norm_num)) hΦ hg hB (H t)
    apply hweighted.congr
    filter_upwards [hbound t ht] with x hx
    rw [(hrange _ hx).2]
  have hendPower : ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 → b ∈ Icc (-1 : ℝ) 0 → a ≤ b →
      weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
          (fun x => eta x ^ 2) (H b) -
        weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
          (fun x => eta x ^ 2) (H a) +
        (∫ t in a..b, energyForm K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) = 0 := by
    intro a b ha hb hab
    have he := hend a b ha hb hab
    rw [hpotential b hb, hpotential a ha] at he
    have heqOn := ae_restrict_of_ae_restrict_of_subset
      (show Ioo a b ⊆ Ioo (-1 : ℝ) 0 from
        fun t ht => ⟨lt_of_le_of_lt ha.1 ht.1, lt_of_lt_of_le ht.2 hb.2⟩) henergyEq
    have heqOn' :
        (fun t => energyForm K t (fun x => w (t, x)) (fun x => eta x ^ 2 * g (w (t, x))))
          =ᵐ[volume.restrict (Ι a b)]
        (fun t => energyForm K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) := by
      rw [uIoc_of_le hab, ← restrict_Ioo_eq_restrict_Ioc]
      exact heqOn
    rw [intervalIntegral.integral_congr_ae_restrict heqOn'] at he
    exact he
  refine ⟨Φ, ?_⟩
  refine ⟨g, ?_⟩
  refine ⟨L, ?_⟩
  refine ⟨B, ?_⟩
  refine ⟨hformula, ?_⟩
  refine ⟨hprimitive, ?_⟩
  refine ⟨hL, ?_⟩
  refine ⟨hBval, ?_⟩
  refine ⟨hΦ, ?_⟩
  refine ⟨hg, ?_⟩
  refine ⟨hB, ?_⟩
  refine ⟨hzero, ?_⟩
  refine ⟨hrange, ?_⟩
  refine ⟨htestEq, ?_⟩
  refine ⟨hEInt.congr henergyEq, ?_⟩
  refine ⟨hspatialPower, ?_⟩
  refine ⟨hAC, ?_⟩
  refine ⟨hACPower, ?_⟩
  refine ⟨hintegrablePower, ?_⟩
  refine ⟨hpotential, ?_⟩
  exact hendPower

/-- A single actual trace and signed-power testing balance for all `p ≥ 2`.
The gradient and primitive are characterized literally, hence depend only on
`p` (clipping height two), irrespective of the PDE, shift or trace. The last
identity uses the original kernel pairing and the actual power potential of
the genuine trace at every ordered pair of closed endpoints. -/
theorem publicWeak_translation_signed_power_balance
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    {u : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 2) u 0)
    (htrans : ∀ (t : ℝ) (x y a : Space d), K t (x + a) (y + a) = K t x y)
    (htail : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 0 u < ∞)
    (hlocal : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 2), |u z| ≤ 1)
    (h : Space d) (hh : ‖h‖ ≤ (1 : ℝ) / 8) :
    let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
    let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
    ∃ H : ℝ → Lp ℝ 2 (volume.restrict (ball (0 : Space d) (1 / 2))),
      ContinuousOn H (Icc (-1 : ℝ) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        (H t : Space d → ℝ) =ᵐ[volume.restrict (ball 0 (1 / 2))]
          (fun x => ballCutoff 0 (4 / 7) (by norm_num) x * w (t, x))) ∧
      (∀ t ∈ Icc (-1 : ℝ) 0,
        ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (1 / 2)), |(H t : Space d → ℝ) x| ≤ 2) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (2 / 7)),
          (H t : Space d → ℝ) x = w (t, x)) ∧
      ∀ p : ℝ, 2 ≤ p → ∃ (Φ g : ℝ → ℝ) (L B : ℝ≥0),
        (∀ q, g q = |(projIcc (-2 : ℝ) 2 (by norm_num) q : ℝ)| ^ (p - 1) *
          (projIcc (-2 : ℝ) 2 (by norm_num) q : ℝ)) ∧
        (∀ q, Φ q = ∫ z in (0 : ℝ)..q, g z) ∧
        L = Real.toNNReal (p * (2 : ℝ) ^ (p - 1)) ∧
        B = Real.toNNReal ((2 : ℝ) ^ p) ∧
        (∀ q, HasDerivAt Φ (g q) q) ∧ LipschitzWith L g ∧
        (∀ q, ‖g q‖ ≤ (B : ℝ)) ∧ Φ 0 = 0 ∧
        (∀ q, |q| ≤ 2 → g q = |q| ^ (p - 1) * q ∧ Φ q = |q| ^ (p + 1) / (p + 1)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
          (fun x => eta x ^ 2 * g (w (t, x))) =ᵐ[volume]
            (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) ∧
        Integrable (fun t => energyForm K t (fun x => w (t, x))
          (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x))))
          (volume.restrict (Ioo (-1 : ℝ) 0)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
          Integrable (energyIntegrand K t (fun x => w (t, x))
            (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) volume) ∧
        AbsolutelyContinuousOnInterval
          (fun t => weightedScalarPotential Φ (fun x => eta x ^ 2) (H t)) (-1) 0 ∧
        AbsolutelyContinuousOnInterval
          (fun t => weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
            (fun x => eta x ^ 2) (H t)) (-1) 0 ∧
        (∀ t ∈ Icc (-1 : ℝ) 0,
          Integrable (fun x => eta x ^ 2 *
            (|(H t : Space d → ℝ) x| ^ (p + 1) / (p + 1)))
            (volume.restrict (ball (0 : Space d) (1 / 2)))) ∧
        (∀ t ∈ Icc (-1 : ℝ) 0,
          weightedScalarPotential Φ (fun x => eta x ^ 2) (H t) =
            weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
              (fun x => eta x ^ 2) (H t)) ∧
        ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 → b ∈ Icc (-1 : ℝ) 0 → a ≤ b →
          weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
            (fun x => eta x ^ 2) (H b) -
          weightedScalarPotential (fun q => |q| ^ (p + 1) / (p + 1))
            (fun x => eta x ^ 2) (H a) +
          (∫ t in a..b, energyForm K t (fun x => w (t, x))
            (fun x => eta x ^ 2 * (|w (t, x)| ^ (p - 1) * w (t, x)))) = 0 := by
  let w : SpaceTime d → ℝ := fun z => u (z.1, z.2 + h) - u z
  let eta : Space d → ℝ := ballCutoff 0 (1 / 4) (by norm_num)
  obtain ⟨hw, hwtail, hwbound⟩ := publicWeak_translation_difference_tail hd hs0 hs1
    hu htrans htail hlocal h hh
  change IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball 0 (4 / 7)) w 0 at hw
  change tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s (2 / 7) 0 w < ∞ at hwtail
  change (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
    ∀ᵐ x ∂volume.restrict (ball (0 : Space d) 1), |w (t, x)| ≤ 2) at hwbound
  have houter : 16 * ((1 : ℝ) / 4) / 7 = 4 / 7 := by norm_num
  have htailRadius : 8 * ((1 : ℝ) / 4) / 7 = 2 / 7 := by norm_num
  have hhalf : 2 * ((1 : ℝ) / 4) = 1 / 2 := by norm_num
  have hwOriginal : IsWeakSolution s K (Ioo (-1 : ℝ) 0)
      (ball 0 (16 * (1 / 4) / 7)) w 0 := by
    rw [houter]
    exact hw
  have htailOriginal : tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s
      (8 * (1 / 4) / 7) 0 w < ∞ := by
    rw [htailRadius]
    exact hwtail
  -- Abstract the entire factory over its measure, including every hidden Lp
  -- carrier in the scalar potentials. Transport it before choosing its trace.
  let traceFactory (μ : Measure (Space d)) : Prop :=
    ∃ H : ℝ → Lp ℝ 2 μ,
      ContinuousOn H (Icc (-1 : ℝ) 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
        (H t : Space d → ℝ) =ᵐ[μ]
          (fun x => ballCutoff 0 (4 / 7) (by norm_num) x * w (t, x))) ∧
      ∀ (Φ g : ℝ → ℝ) (L B : ℝ≥0),
        (∀ q, HasDerivAt Φ (g q) q) → LipschitzWith L g →
        (∀ q, ‖g q‖ ≤ (B : ℝ)) →
        Integrable (fun t => energyForm K t (fun x => w (t, x))
          (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2 * g (w (t, x))))
            (volume.restrict (Ioo (-1 : ℝ) 0)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
          Integrable (energyIntegrand K t (fun x => w (t, x))
            (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2 * g (w (t, x)))) volume) ∧
        AbsolutelyContinuousOnInterval
          (fun t => weightedScalarPotential Φ
            (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2) (H t)) (-1) 0 ∧
        ∀ a b : ℝ, a ∈ Icc (-1 : ℝ) 0 → b ∈ Icc (-1 : ℝ) 0 → a ≤ b →
          weightedScalarPotential Φ
              (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2) (H b) -
            weightedScalarPotential Φ
              (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2) (H a) +
            (∫ t in a..b, energyForm K t (fun x => w (t, x))
              (fun x => (ballCutoff 0 (1 / 4) (by norm_num) x) ^ 2 * g (w (t, x)))) = 0
  have hnative : traceFactory
      ((volume : Measure (Space d)).restrict (ball 0 (2 * ((1 : ℝ) / 4)))) := by
    dsimp only [traceFactory]
    simpa only [houter] using
      (publicWeak_original_scalar_balance hd hs0 hs1
        (by norm_num : (-1 : ℝ) < 0) (0 : Space d) (r := 1 / 4) (by norm_num)
        hK hlambda hLambda hwOriginal ∞ (by simp) htailOriginal)
  have hcarrier :
      (volume : Measure (Space d)).restrict (ball 0 (2 * ((1 : ℝ) / 4))) =
        volume.restrict (ball 0 (1 / 2)) := by
    rw [hhalf]
  have hbalance : traceFactory
      ((volume : Measure (Space d)).restrict (ball 0 (1 / 2))) :=
    Eq.mp (congrArg traceFactory hcarrier) hnative
  dsimp only [traceFactory] at hbalance
  obtain ⟨H, hHcont, hrep, htests⟩ := hbalance
  let : IsFiniteMeasure (volume.restrict (ball (0 : Space d) (1 / 2))) := by
    simpa only [hhalf] using
      scalarTestBall_finiteMeasure (0 : Space d) (1 / 4) (by norm_num)
  have hboundAE : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (1 / 2)), |(H t : Space d → ℝ) x| ≤ 2 := by
    filter_upwards [hrep, hwbound] with t ht hb
    have hb' := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (1 : ℝ) / 2 ≤ 1)) hb
    filter_upwards [ht, hb'] with x hx hbx
    rw [hx, abs_mul]
    have hchi := ballCutoff_mem_Icc (0 : Space d) (4 / 7) (by norm_num) x
    rw [abs_of_nonneg hchi.1]
    calc
      _ ≤ 1 * 2 := mul_le_mul hchi.2 hbx (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  have hbound : ∀ t ∈ Icc (-1 : ℝ) 0,
      ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (1 / 2)),
        |(H t : Space d → ℝ) x| ≤ 2 := by
    exact continuousOn_lp_ae_abs_bound
      (volume.restrict (ball (0 : Space d) (1 / 2)))
      (a := -1) (b := 0) (M := 2)
      (by norm_num : (-1 : ℝ) < 0) H hHcont hboundAE
  have hinner : ∀ᵐ t ∂volume.restrict (Ioo (-1 : ℝ) 0),
      ∀ᵐ x ∂volume.restrict (ball (0 : Space d) (2 / 7)),
        (H t : Space d → ℝ) x = w (t, x) := by
    filter_upwards [hrep] with t ht
    have ht' := ae_restrict_of_ae_restrict_of_subset
      (ball_subset_ball (by norm_num : (2 : ℝ) / 7 ≤ 1 / 2)) ht
    filter_upwards [ht', ae_restrict_mem measurableSet_ball] with x hx hxball
    have hchi : ballCutoff (0 : Space d) (4 / 7) (by norm_num) x = 1 := by
      apply ballCutoff_one
      apply Metric.mem_closedBall.mpr
      have := Metric.mem_ball.mp hxball
      linarith only [this]
    simpa only [hchi, one_mul] using hx
  refine ⟨H, ?_⟩
  refine ⟨hHcont, ?_⟩
  refine ⟨hrep, ?_⟩
  refine ⟨hbound, ?_⟩
  refine ⟨hinner, ?_⟩
  exact translation_signed_power_of_scalar_balance w H hwbound hbound htests

end MathLeanDirichletHeatKernelBounds.Internal.Interior
