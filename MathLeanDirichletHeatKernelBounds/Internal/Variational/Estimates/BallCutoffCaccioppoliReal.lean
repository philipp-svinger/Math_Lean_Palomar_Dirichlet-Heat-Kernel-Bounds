/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoliTimeTail

/-! Real finite-norm form of the original-data Caccioppoli estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

private theorem caccioppoli_real_of_extended
    {X E M T F : ℝ≥0∞} {C a b c : ℝ}
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hM : M < ∞) (hT : T < ∞) (hF : F < ∞)
    (h : X + E ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal C *
      ((ENNReal.ofReal a * M + ENNReal.ofReal b * T) + ENNReal.ofReal c * F)) :
    X < ∞ ∧ E < ∞ ∧ X.toReal + Real.sqrt E.toReal ≤
      C * ((a * M.toReal + b * T.toReal) + c * F.toReal) := by
  have hAM : ENNReal.ofReal a * M < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hM
  have hBT : ENNReal.ofReal b * T < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT
  have hCF : ENNReal.ofReal c * F < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hF
  have hAB := ENNReal.add_lt_top.mpr ⟨hAM, hBT⟩
  have hsum := ENNReal.add_lt_top.mpr ⟨hAB, hCF⟩
  have hright := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hsum
  have hparts := ENNReal.add_lt_top.mp (lt_of_le_of_lt h hright)
  have hE : E < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp hparts.2
  refine ⟨hparts.1, hE, ?_⟩
  have hreal := ENNReal.toReal_mono hright.ne h
  simpa only [ENNReal.toReal_add hparts.1.ne hparts.2.ne,
    ENNReal.toReal_add hAB.ne hCF.ne, ENNReal.toReal_add hAM.ne hBT.ne,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, ENNReal.toReal_ofReal hc,
    ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] using hreal

/-- For finite original source and public time-tail norms, the inner norm and
regional energy are finite and satisfy the real Caccioppoli bound. The constant
is chosen before p, geometry and data. Original mass finiteness is derived from
the public weak solution and local zero exterior condition. -/
theorem publicWeak_mixed_ballCutoff_caccioppoli_timeTail_real
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
        ∀ (p : ℝ≥0∞), 2 ≤ p →
        ∀ (t₀ : ℝ) (x₀ : Space d) (R : ℝ) (_hR : 0 < R)
          (Ω : Set (Space d)) (_hΩ : IsOpen Ω) (K : Kernel d)
          (_hK : IsEllipticKernel s lambda Lambda K)
          (u f : SpaceTime d → ℝ),
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Ih : Set ℝ := Ioo (t₀ - (R / 2) ^ (2 * s)) t₀
          let Bh : Set (Space d) := Metric.ball x₀ (R / 2)
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          mixedLpNorm q r I D f < ∞ →
          tailTimeNorm p I s (R / 2) x₀ u < ∞ →
          mixedLpNorm ∞ 2 Ih Bh u < ∞ ∧
          (∫⁻ t in Ih, fractionalEnergy s Bh Bh
            (fun x => u (t, x))) < ∞ ∧
          (mixedLpNorm ∞ 2 Ih Bh u).toReal +
              Real.sqrt (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                  (fun x => u (t, x))).toReal ≤
            C *
              ((R ^ (-s) *
                  (eLpNorm u 2 (volume.restrict (I ×ˢ B))).toReal +
                R ^ ((d : ℝ) / 2 - 2 * s * invExponent p) *
                  (tailTimeNorm p I s (R / 2) x₀ u).toReal) +
                (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
                    2 * s * invExponent q)) *
                  (mixedLpNorm q r I D f).toReal) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  have data := publicWeak_mixed_ballCutoff_caccioppoli_timeTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let C : ℝ := Classical.choose data
  have hC : 0 < C := (Classical.choose_spec data).1
  have hbound := (Classical.choose_spec data).2
  refine ⟨C, hC, ?_⟩
  intro p hp t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero hfnorm htail
  have hzeroD : u =ᵐ[volume.restrict (I ×ˢ (B \ D))] 0 := by
    have hsets : B \ D = B \ Ω := by
      ext x
      simp only [D, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hsets]
    exact hzero
  have hregional := publicWeak_localZero_regionalData hd hs0 a t₀ K D B u f
    hu Metric.isOpen_ball.measurableSet hzeroD
  have hmass : eLpNorm u 2 (volume.restrict (I ×ˢ B)) < ∞ := hregional.1.eLpNorm_lt_top
  exact caccioppoli_real_of_extended hC.le
    (Real.rpow_pos_of_pos hR _).le (Real.rpow_pos_of_pos hR _).le
    (Real.rpow_pos_of_pos hR _).le hmass htail hfnorm
    (hbound p hp t₀ x₀ R hR Ω hΩ K hK u f hu hzero)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
