/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.MixedForcing

/-! All-dimension bounded mixed-source approximation in the original strict
parabolic range. The spatial reciprocal is capped at one, retaining the
admissible spatial L¹ endpoint. These are analytic density statements only. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The strict parabolic gap permits finite lower source exponents. This is
an algebraic choice independent of the cylinder and the source. Positive
dimension suffices; the spatial lower exponent may equal one. -/
theorem all_dimension_mixedSource_finite_lower_exponents {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s) :
    ∃ Q P : ℝ≥0∞, 1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧
      1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s := by
  let α := invExponent q
  let β := invExponent r
  have hα : 0 ≤ α := ENNReal.toReal_nonneg
  have hβ : 0 ≤ β := ENNReal.toReal_nonneg
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hdNat
  have hgap' : 2 * s * α + (d : ℝ) * β < 2 * s := hgap
  have hα1 : α < 1 := by
    nlinarith only [hgap', mul_nonneg hd0.le hβ, hs]
  have hβinv : r⁻¹ ≤ (1 : ℝ≥0∞) := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr hr
  have hβ1 : β ≤ 1 := by
    simpa only [β, invExponent, ENNReal.toReal_one] using
      ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hβinv
  have hsum : 0 < 2 * s + (d : ℝ) := by positivity
  let k := min (1 - α)
    ((2 * s - (2 * s * α + (d : ℝ) * β)) / (2 * s + (d : ℝ)))
  have hk : 0 < k := lt_min (sub_pos.mpr hα1)
    (div_pos (sub_pos.mpr hgap') hsum)
  let δ := k / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδk : δ < k := by dsimp [δ]; linarith only [hk]
  have hδα : δ < 1 - α := hδk.trans_le (min_le_left _ _)
  have hδgap : δ * (2 * s + (d : ℝ)) <
      2 * s - (2 * s * α + (d : ℝ) * β) :=
    (lt_div_iff₀ hsum).mp (hδk.trans_le (min_le_right _ _))
  let B := min 1 (β + δ)
  have hA : 0 < α + δ := add_pos_of_nonneg_of_pos hα hδ
  have hB : 0 < B := lt_min zero_lt_one (add_pos_of_nonneg_of_pos hβ hδ)
  have hA1 : α + δ ≤ 1 := by linarith only [hδα]
  have hB1 : B ≤ 1 := min_le_left _ _
  have hβB : β ≤ B := le_min hβ1 (le_add_of_nonneg_right hδ.le)
  have hBupper : B ≤ β + δ := min_le_right _ _
  have hchoose (p : ℝ≥0∞) (hp : 1 ≤ p) (a : ℝ) (ha : 0 < a)
      (ha1 : a ≤ 1) (hap : invExponent p ≤ a) :
      1 ≤ ENNReal.ofReal a⁻¹ ∧ ENNReal.ofReal a⁻¹ ≤ p := by
    constructor
    · simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
        ((one_le_inv₀ ha).mpr ha1)
    · rw [ENNReal.ofReal_inv_of_pos ha]
      apply ENNReal.inv_le_inv.mp
      rw [inv_inv, ← ENNReal.ofReal_toReal
        (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le hp)))]
      exact ENNReal.ofReal_le_ofReal hap
  obtain ⟨hQ1, hQq⟩ := hchoose q hq (α + δ) hA hA1 (le_add_of_nonneg_right hδ.le)
  obtain ⟨hP1, hPr⟩ := hchoose r hr B hB hB1 hβB
  refine ⟨ENNReal.ofReal (α + δ)⁻¹, ENNReal.ofReal B⁻¹,
    hQ1, hQq, ENNReal.ofReal_lt_top, hP1, hPr, ENNReal.ofReal_lt_top, ?_⟩
  have hval (a : ℝ) (ha : 0 < a) : invExponent (ENNReal.ofReal a⁻¹) = a := by
    simp only [invExponent, ENNReal.ofReal_inv_of_pos ha, inv_inv,
      ENNReal.toReal_ofReal ha.le]
  rw [hval _ hA, hval _ hB]
  have hspace : (d : ℝ) * B ≤ (d : ℝ) * (β + δ) :=
    mul_le_mul_of_nonneg_left hBupper hd0.le
  nlinarith only [hδgap, hspace]

/-- One bounded measurable L² sequence has uniform original-exponent bounds
and converges in finite admissible lower exponents. When both original
exponents are finite it also converges in the original mixed norm. In
particular, this never asserts L∞ norm density. -/
theorem all_dimension_mixedSource_bounded_approximation {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (D : Set (Space d)) (hD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ) (hf : Measurable f)
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞) :
    ∃ Q P : ℝ≥0∞, 1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧
      1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s ∧
      mixedLpNorm Q P (Ioo a b) D f < ∞ ∧
      (∀ n, Measurable (boundedSourceApprox f n) ∧
        (∀ z, ‖boundedSourceApprox f n z‖ ≤ (n : ℝ)) ∧
        MemLp (boundedSourceApprox f n) 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox f n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      Filter.Tendsto (fun n => mixedLpNorm Q P (Ioo a b) D
        (fun z => boundedSourceApprox f n z - f z)) Filter.atTop (nhds 0) ∧
      (q ≠ ∞ → r ≠ ∞ → Filter.Tendsto
        (fun n => mixedLpNorm q r (Ioo a b) D
          (fun z => boundedSourceApprox f n z - f z)) Filter.atTop (nhds 0)) := by
  obtain ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP⟩ :=
    all_dimension_mixedSource_finite_lower_exponents hs hdNat q r hq hr hgap
  have hI : volume (Ioo a b) < ∞ := by simp
  have hDm : volume D < ∞ := hD.measure_lt_top
  have hspace := mixedLpNorm_space_embedding Q P r hQ1 hP1 hPr (Ioo a b) D hDm f hf
  have htime := mixedLpNorm_time_embedding Q q r hQ1 hQq (Ioo a b) hI D f hf
  have hrecip (p P : ℝ≥0∞) (hp : 1 ≤ p) (hpP : p ≤ P) :
      0 ≤ 1 / p.toReal - 1 / P.toReal := by
    simpa only [one_div, sub_nonneg, ENNReal.toReal_inv] using
      ENNReal.toReal_mono
        (ENNReal.inv_ne_top.mpr (ne_of_gt (zero_lt_one.trans_le hp)))
        (ENNReal.inv_le_inv.mpr hpP)
  have htimefinite := htime.trans_lt (ENNReal.mul_lt_top hN
    (ENNReal.rpow_lt_top_of_nonneg (hrecip Q q hQ1 hQq) hI.ne))
  have hlow : mixedLpNorm Q P (Ioo a b) D f < ∞ := hspace.trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (hrecip P r hP1 hPr) hDm.ne) htimefinite)
  refine ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, hlow, ?_,
    mixedSource_finite_approximation Q P (ne_of_gt (zero_lt_one.trans_le hQ1)) hQ.ne
      (ne_of_gt (zero_lt_one.trans_le hP1)) hP.ne (Ioo a b) D f hf hlow, ?_⟩
  · intro n
    obtain ⟨hm, hb, h2⟩ := boundedSourceApprox_memLp hD f hf n (a := a) (b := b)
    exact ⟨hm, hb, h2, (mixedSource_boundedApprox_uniform q r (Ioo a b) D f hf n).1⟩
  · intro hqf hrf
    exact mixedSource_finite_approximation q r (ne_of_gt (zero_lt_one.trans_le hq)) hqf
      (ne_of_gt (zero_lt_one.trans_le hr)) hrf (Ioo a b) D f hf hN

/-- The bounded approximation construction for the actual a.e. strongly
measurable source class. The sequence is measurable everywhere, its uniform
norm is the original source norm, and errors converge against the original
representative rather than only against the chosen measurable version. -/
theorem all_dimension_mixedSource_ae_bounded_approximation {d : ℕ} {s : ℝ}
    (hs : 0 < s) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (a b : ℝ) (D : Set (Space d)) (hD : Bornology.IsBounded D)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞) :
    ∃ Q P : ℝ≥0∞, 1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧
      1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s ∧
      (∀ n, Measurable (boundedSourceApprox (hf.mk f) n) ∧
        (∀ z, ‖boundedSourceApprox (hf.mk f) n z‖ ≤ (n : ℝ)) ∧
        MemLp (boundedSourceApprox (hf.mk f) n) 2 (volume.restrict (Ioo a b ×ˢ D)) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      Filter.Tendsto (fun n => mixedLpNorm Q P (Ioo a b) D
        (fun z => boundedSourceApprox (hf.mk f) n z - f z)) Filter.atTop (nhds 0) ∧
      (q ≠ ∞ → r ≠ ∞ → Filter.Tendsto
        (fun n => mixedLpNorm q r (Ioo a b) D
          (fun z => boundedSourceApprox (hf.mk f) n z - f z)) Filter.atTop (nhds 0)) := by
  have hNm : mixedLpNorm q r (Ioo a b) D (hf.mk f) < ∞ :=
    (mixedLpNorm_congr_ae q r (Ioo a b) D hf.ae_eq_mk) ▸ hN
  obtain ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, _, ha, ht, htf⟩ :=
    all_dimension_mixedSource_bounded_approximation hs hdNat q r hq hr hgap a b D hD
      (hf.mk f) hf.measurable_mk hNm
  have he (Q P : ℝ≥0∞) (n : ℕ) :
      mixedLpNorm Q P (Ioo a b) D (fun z => boundedSourceApprox (hf.mk f) n z - f z) =
      mixedLpNorm Q P (Ioo a b) D (fun z => boundedSourceApprox (hf.mk f) n z - hf.mk f z) := by
    apply mixedLpNorm_congr_ae
    filter_upwards [hf.ae_eq_mk] with z hz
    rw [hz]
  refine ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(ha n).1, (ha n).2.1, (ha n).2.2.1, ?_⟩
    exact (ha n).2.2.2.trans_eq (mixedLpNorm_congr_ae q r (Ioo a b) D hf.ae_eq_mk).symm
  · simpa only [he] using ht
  · intro hqf hrf
    simpa only [he] using htf hqf hrf

end MathLeanDirichletHeatKernelBounds.Internal.Variational
