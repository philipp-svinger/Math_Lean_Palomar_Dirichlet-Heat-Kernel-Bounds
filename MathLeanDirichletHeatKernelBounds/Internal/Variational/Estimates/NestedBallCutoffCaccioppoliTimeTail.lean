/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.NestedBallCutoffInnerEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailNormComparison
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff

/-! Extended-valued all-time-exponent form of the arbitrary two-radius inner
Caccioppoli estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval

variable {d : ℕ}

private theorem ordinaryTail_finite_ae_of_publicWeak
    (hd : 0 < d) {s : ℝ} (hs : 0 < s)
    {K : Kernel d} {I : Set ℝ} {D : Set (Space d)}
    {u f : SpaceTime d → ℝ} (hsol : IsWeakSolution s K I D u f)
    (x₀ : Space d) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      tail s (R / 2) x₀ u t < ∞ := by
  rcases hsol with ⟨_, _, _, hmeasU, _, _, _, _, hweighted, _⟩
  let huAE := hmeasU.aemeasurable
  let w := huAE.mk u
  have hw : Measurable w := huAE.measurable_mk
  have hslice := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := Set.univ) huAE.ae_eq_mk
  have hweightedMeasurable : AEMeasurable
      (fun t => weightedTailNorm s (fun y => u (t, y)))
      ((volume : Measure ℝ).restrict I) := by
    apply (measurable_weightedTailNorm_time s hw).aemeasurable.restrict.congr
    filter_upwards [hslice] with t ht
    have ht' : (fun y => u (t, y)) =ᵐ[volume]
        (fun y => w (t, y)) := by
      change ∀ᵐ y ∂volume, u (t, y) = w (t, y)
      simpa only [Measure.restrict_univ] using ht
    exact (weightedTailNorm_congr_ae s ht').symm
  have hweightedFiniteAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      weightedTailNorm s (fun y => u (t, y)) < ∞ :=
    ae_lt_top' hweightedMeasurable hweighted.ne
  have hRhalf : 0 < R / 2 := by linarith
  filter_upwards [hweightedFiniteAE] with t ht
  have hwrapped := tail_lt_top_of_weightedTailNorm_lt_top hd s hs
    (v := fun y => u (t, y)) ht x₀ (R / 2) hRhalf
  simpa only [tail] using hwrapped

private theorem ordinaryTail_time_L2_control
    (s R : ℝ) (hR : 0 < R) (p : ℝ≥0∞) (hp : 2 ≤ p)
    (x₀ : Space d) (u : SpaceTime d → ℝ) (t₀ : ℝ)
    (hTailAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict
      (Ioo (t₀ - R ^ (2 * s)) t₀),
        tail s (R / 2) x₀ u t ≠ ∞) :
    ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
        eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
          (volume.restrict (Ioo (t₀ - R ^ (2 * s)) t₀)) ≤
      ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
        tailTimeNorm p (Ioo (t₀ - R ^ (2 * s)) t₀) s (R / 2) x₀ u := by
  let I : Set ℝ := Ioo (t₀ - R ^ (2 * s)) t₀
  let tailReal : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let μ : Measure ℝ := volume.restrict I
  let tailNorm : ℝ≥0∞ := tailTimeNorm p I s (R / 2) x₀ u
  have hcompare : eLpNorm tailReal p μ ≤ tailNorm := by
    simpa only [tailReal, μ, tailNorm] using
      (tailTimeNorm_toReal_eq_of_ae_ne_top p I s (R / 2) x₀ u hTailAE).le
  by_cases htailFinite : tailNorm < ∞
  · have htailRealFinite : eLpNorm tailReal p μ < ∞ :=
      lt_of_le_of_lt hcompare htailFinite
    have htailMem : MemLp tailReal p μ :=
      (memLp_iff_eLpNorm_of_ne_zero
        (((by norm_num : (0 : ℝ≥0∞) < 2).trans_le hp).ne')).2 htailRealFinite
    have h2p := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (p := 2) (q := p) hp htailMem.aestronglyMeasurable
    have hIvolume : (volume : Measure ℝ) I = ENNReal.ofReal (R ^ (2 * s)) := by
      dsimp [I]
      rw [Real.volume_Ioo]
      congr 1
      ring
    have hμvolume : μ Set.univ = ENNReal.ofReal (R ^ (2 * s)) := by
      dsimp [μ]
      rw [Measure.restrict_apply_univ, hIvolume]
    have hinv : invExponent p ≤ 1 / 2 := by
      have hinvENN : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp
      have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
      have hinvReal := ENNReal.toReal_mono
        (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞) hinvENN
      simpa [invExponent, ENNReal.toReal_inv] using hinvReal
    have hbeta : 0 ≤ (1 / 2 : ℝ) - invExponent p := by
      linarith
    have hexponent :
        1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal =
          (1 / 2 : ℝ) - invExponent p := by
      simp [invExponent, ENNReal.toReal_inv]
    have hfactor :
        μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) =
          ENNReal.ofReal (R ^ (s - 2 * s * invExponent p)) := by
      rw [hexponent, hμvolume,
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_pos_of_pos hR _).le hbeta]
      apply congrArg ENNReal.ofReal
      calc
        (R ^ (2 * s)) ^ ((1 / 2 : ℝ) - invExponent p) =
            R ^ ((2 * s) * ((1 / 2 : ℝ) - invExponent p)) :=
          (Real.rpow_mul hR.le (2 * s) ((1 / 2 : ℝ) - invExponent p)).symm
        _ = R ^ (s - 2 * s * invExponent p) := by congr 1; ring
    have htailL2 : eLpNorm tailReal 2 μ ≤
        tailNorm * ENNReal.ofReal (R ^ (s - 2 * s * invExponent p)) := by
      calc
        eLpNorm tailReal 2 μ ≤
            eLpNorm tailReal p μ * μ Set.univ ^
              (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) := h2p
        _ ≤ tailNorm * μ Set.univ ^
              (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal) :=
          mul_le_mul_of_nonneg_right hcompare (by positivity)
        _ = _ := by rw [hfactor]
    have hcoefficient :
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
            ENNReal.ofReal (R ^ (s - 2 * s * invExponent p)) =
          ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hR _).le]
      congr 1
      rw [← Real.rpow_add hR]
      congr 1
      ring
    calc
      _ ≤ ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
            (tailNorm * ENNReal.ofReal (R ^ (s - 2 * s * invExponent p))) :=
        mul_le_mul_of_nonneg_left htailL2 zero_le
      _ = ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
            tailNorm := by rw [← hcoefficient]; ac_rfl
  · have htailTop : tailNorm = ∞ := ENNReal.not_lt_top.mp htailFinite
    have htailTermTop :
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) * tailNorm = ∞ := by
      rw [htailTop]
      exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos hR _)))
    rw [htailTermTop]
    exact le_top

private theorem eLpNorm_two_toReal_sq_eq_integral_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (g : α → ℝ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    (eLpNorm g 2 μ).toReal ^ 2 = ∫ x, g x ^ 2 ∂μ := by
  have hnorm : eLpNorm g 2 μ = ENNReal.ofReal
      (Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) := by
    have h := hg.eLpNorm_eq_integral_rpow_norm
      (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
    simpa [Real.sqrt_eq_rpow] using h
  rw [hnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · exact integral_nonneg (fun x => sq_nonneg ‖g x‖)

private theorem ennreal_sq_eq_ofReal_toReal_sq
    {x : ℝ≥0∞} (hx : x < ∞) :
    ENNReal.ofReal (x.toReal ^ 2) = x ^ 2 := by
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx.ne]

private theorem norm_lt_top_of_scaled_sq_lt_top {c : ℝ} {a : ℝ≥0∞} (hc : 0 < c)
    (h : ENNReal.ofReal c * a ^ 2 < ∞) : a < ∞ := by
  have ha := ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_pos.mpr hc).ne'
  simpa only [ENNReal.pow_lt_top_iff, show (2 : ℕ) ≠ 0 by decide, or_false] using ha

private theorem scaled_sq_eq_ofReal {c : ℝ} (hc : 0 ≤ c) {a : ℝ≥0∞} (ha : a < ∞) :
    ENNReal.ofReal c * a ^ 2 = ENNReal.ofReal (c * a.toReal ^ 2) := by
  rw [ENNReal.ofReal_mul hc, ennreal_sq_eq_ofReal_toReal_sq ha]

private theorem ordinaryTail_time_L2_control_sq
    {R A B : ℝ} (hR : 0 < R) {m n : ℝ≥0∞} (hn : n < ∞)
    (h : ENNReal.ofReal (R ^ A) * m ≤ ENNReal.ofReal (R ^ B) * n) :
    R ^ (A * 2) * m.toReal ^ 2 ≤ R ^ (B * 2) * n.toReal ^ 2 := by
  have hReal := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn).ne h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)] at hReal
  have hSq := (sq_le_sq₀ (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)
    (mul_nonneg (Real.rpow_nonneg hR.le _) ENNReal.toReal_nonneg)).2 hReal
  simpa only [mul_pow, ← Real.rpow_mul_natCast hR.le, Nat.cast_ofNat] using hSq

/-- The arbitrary two-radius signed Caccioppoli bound with the original
extended-valued ordinary time-tail norm, for every exponent `p ≥ 2` including
`p = ∞`. Its positive constant is chosen before `p`, geometry, and data. -/
theorem publicWeak_nestedBallCutoff_inner_energy_timeTail_bound_exists
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hds : 2 * s < (d : ℝ))
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (lambda Lambda : ℝ) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), 2 ≤ p →
      ∀ (t₀ : ℝ) (x₀ : Space d) (R rho sigma : ℝ), 0 < R →
        R / 2 ≤ rho → rho < sigma → sigma ≤ R →
        ∀ (Ω : Set (Space d)), IsOpen Ω → ∀ (K : Kernel d),
          IsEllipticKernel s lambda Lambda K →
        ∀ (u f : SpaceTime d → ℝ),
          let a : ℝ := t₀ - R ^ (2 * s)
          let I : Set ℝ := Ioo a t₀
          let B : Set (Space d) := Metric.ball x₀ R
          let D : Set (Space d) := Ω ∩ B
          let Ih : Set ℝ := Ioo (t₀ - rho ^ (2 * s)) t₀
          let Bh : Set (Space d) := Metric.ball x₀ rho
          IsWeakSolution s K I D u f →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          (mixedLpNorm ∞ 2 Ih Bh u) ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => u (t, x))) ≤
            ENNReal.ofReal
                (C * (R / (sigma - rho)) ^
                  (2 * (d : ℝ) + 2 * s + 2)) *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                    (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                  ENNReal.ofReal (R ^ ((d : ℝ) - 4 * s * invExponent p)) *
                    (tailTimeNorm p I s (R / 2) x₀ u) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  obtain ⟨C, hC, hinnerBound⟩ :=
    publicWeak_nestedBallCutoff_inner_energy_bound_exists
      hd hs0 hs1 hds q r hq hr hgap lambda Lambda hlambda hLambda
  refine ⟨C, hC, ?_⟩
  intro p hp t₀ x₀ R rho sigma hR hrho hrs hsigma Ω hΩ K hK u f a I B D Ih Bh hsol hzero
  let μ : Measure (SpaceTime d) := volume.restrict (I ×ˢ B)
  let massNorm : ℝ≥0∞ := eLpNorm u 2 μ
  let tailNorm : ℝ≥0∞ := tailTimeNorm p I s (R / 2) x₀ u
  let sourceNorm : ℝ≥0∞ := mixedLpNorm q r I D f
  let massCoefficient : ℝ := R ^ (-2 * s)
  let tailCoefficient : ℝ := R ^ ((d : ℝ) - 4 * s * invExponent p)
  let sourceCoefficient : ℝ :=
    R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
      4 * s * invExponent q)
  let massTerm : ℝ≥0∞ :=
    ENNReal.ofReal massCoefficient * massNorm ^ 2
  let tailTerm : ℝ≥0∞ :=
    ENNReal.ofReal tailCoefficient * tailNorm ^ 2
  let sourceTerm : ℝ≥0∞ :=
    ENNReal.ofReal sourceCoefficient * sourceNorm ^ 2
  let rhsBase : ℝ≥0∞ := (massTerm + tailTerm) + sourceTerm
  let delta : ℝ := sigma - rho
  let P : ℝ := 2 * (d : ℝ) + 2 * s + 2
  let ratio : ℝ := R / delta
  let outerCoefficient : ℝ := C * ratio ^ P
  let targetRhs : ℝ≥0∞ := ENNReal.ofReal outerCoefficient * rhsBase
  change (mixedLpNorm ∞ 2 Ih Bh u) ^ 2 +
      (∫⁻ t in Ih, fractionalEnergy s Bh Bh (fun x => u (t, x))) ≤ targetRhs
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hratio : 0 < ratio := by dsimp [ratio]; exact div_pos hR hdelta
  have houterCoefficient : 0 < outerCoefficient := by
    dsimp [outerCoefficient]
    exact mul_pos hC (Real.rpow_pos_of_pos hratio _)
  have hmassCoefficientPos : 0 < massCoefficient := Real.rpow_pos_of_pos hR _
  have htailCoefficientPos : 0 < tailCoefficient := Real.rpow_pos_of_pos hR _
  have hsourceCoefficientPos : 0 < sourceCoefficient := Real.rpow_pos_of_pos hR _
  by_cases hRhsFinite : targetRhs < ∞
  · have hbaseFinite : rhsBase < ∞ :=
      ENNReal.lt_top_of_mul_ne_top_right hRhsFinite.ne
        (ENNReal.ofReal_pos.mpr houterCoefficient).ne'
    obtain ⟨hMTfinite, hSTfinite⟩ := ENNReal.add_lt_top.mp hbaseFinite
    obtain ⟨hMfinite, hTfinite⟩ := ENNReal.add_lt_top.mp hMTfinite
    have hmassFinite := norm_lt_top_of_scaled_sq_lt_top hmassCoefficientPos hMfinite
    have htailFinite := norm_lt_top_of_scaled_sq_lt_top htailCoefficientPos hTfinite
    have hsourceFinite := norm_lt_top_of_scaled_sq_lt_top hsourceCoefficientPos hSTfinite
    let htailFiniteAE := ordinaryTail_finite_ae_of_publicWeak
      hd hs0 hsol x₀ hR
    have hTailAE : ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
        tail s (R / 2) x₀ u t ≠ ∞ :=
      htailFiniteAE.mono fun _ ht => ne_of_lt ht
    have htailControl := ordinaryTail_time_L2_control
      (d := d) s R hR p hp x₀ u t₀ hTailAE
    have htailControlFinite :
        ENNReal.ofReal (R ^ ((d : ℝ) / 2 - 2 * s * invExponent p)) *
          tailNorm < ∞ := by
      apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top htailFinite
    have htailRealNormFinite :
        eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2 (volume.restrict I) < ∞ :=
      ENNReal.lt_top_of_mul_ne_top_right (htailControl.trans_lt htailControlFinite).ne
        (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hR _)).ne'
    have htailRealMemLp :
        MemLp (fun t => (tail s (R / 2) x₀ u t).toReal) 2
          (volume.restrict I) :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 htailRealNormFinite
    have hinner := hinnerBound t₀ x₀ R rho sigma hR hrho hrs hsigma
      Ω hΩ K hK u f hsol hzero htailRealMemLp hsourceFinite
    obtain ⟨hinnerNormFinite, hinnerEnergyFinite, hrealBound⟩ := hinner
    have hmassMemLp : MemLp u 2 μ :=
      (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 hmassFinite
    have hmassIdentity :
        massNorm.toReal ^ 2 = ∫ z in I ×ˢ B, (u z) ^ 2 := by
      simpa only [massNorm, μ] using
        eLpNorm_two_toReal_sq_eq_integral_sq u hmassMemLp
    let tailReal : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
    have htailIdentity :
        (eLpNorm tailReal 2 (volume.restrict I)).toReal ^ 2 =
          ∫ t in I, tailReal t ^ 2 := by
      simpa only [tailReal] using
        eLpNorm_two_toReal_sq_eq_integral_sq tailReal htailRealMemLp
    have htailScaleReal :
        R ^ ((d : ℝ) - 2 * s) *
          (∫ t in I, tailReal t ^ 2) ≤
        R ^ ((d : ℝ) - 4 * s * invExponent p) * tailNorm.toReal ^ 2 := by
      rw [← htailIdentity]
      have hsq := ordinaryTail_time_L2_control_sq hR htailFinite htailControl
      rw [show ((d : ℝ) / 2 - s) * 2 = (d : ℝ) - 2 * s by ring,
        show ((d : ℝ) / 2 - 2 * s * invExponent p) * 2 =
          (d : ℝ) - 4 * s * invExponent p by ring] at hsq
      exact hsq
    let massReal : ℝ := massCoefficient * massNorm.toReal ^ 2
    let tailRealTerm : ℝ := tailCoefficient * tailNorm.toReal ^ 2
    let sourceReal : ℝ := sourceCoefficient * sourceNorm.toReal ^ 2
    let realBase : ℝ := (massReal + tailRealTerm) + sourceReal
    have hmassRealNonneg : 0 ≤ massReal := by dsimp [massReal]; positivity
    have htailRealTermNonneg : 0 ≤ tailRealTerm := by
      dsimp [tailRealTerm]
      positivity
    have hsourceRealNonneg : 0 ≤ sourceReal := by
      dsimp [sourceReal]
      positivity
    have hbaseEq : rhsBase = ENNReal.ofReal realBase := by
      dsimp only [rhsBase, realBase]
      rw [show massTerm = ENNReal.ofReal massReal from
          scaled_sq_eq_ofReal hmassCoefficientPos.le hmassFinite,
        show tailTerm = ENNReal.ofReal tailRealTerm from
          scaled_sq_eq_ofReal htailCoefficientPos.le htailFinite,
        show sourceTerm = ENNReal.ofReal sourceReal from
          scaled_sq_eq_ofReal hsourceCoefficientPos.le hsourceFinite,
        ← ENNReal.ofReal_add hmassRealNonneg htailRealTermNonneg,
        ← ENNReal.ofReal_add (add_nonneg hmassRealNonneg htailRealTermNonneg) hsourceRealNonneg]
    have hleftEq :
        (mixedLpNorm ∞ 2 Ih Bh u) ^ 2 +
            (∫⁻ t in Ih, fractionalEnergy s Bh Bh
              (fun x => u (t, x))) =
          ENNReal.ofReal
            ((mixedLpNorm ∞ 2 Ih Bh u).toReal ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => u (t, x))).toReal) := by
      calc
        _ = ENNReal.ofReal ((mixedLpNorm ∞ 2 Ih Bh u).toReal ^ 2) +
              ENNReal.ofReal
                (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                  (fun x => u (t, x))).toReal := by
            exact congrArg₂ (fun x y : ℝ≥0∞ => x + y)
              (ennreal_sq_eq_ofReal_toReal_sq hinnerNormFinite).symm
              (ENNReal.ofReal_toReal hinnerEnergyFinite.ne).symm
        _ = _ := (ENNReal.ofReal_add (sq_nonneg _) ENNReal.toReal_nonneg).symm
    have hbaseLe :
        ((R ^ (-2 * s) * (∫ z in I ×ˢ B, (u z) ^ 2)) +
          (R ^ ((d : ℝ) - 2 * s) *
            (∫ t in I, (tail s (R / 2) x₀ u t).toReal ^ 2)) +
          (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q) * sourceNorm.toReal ^ 2)) ≤ realBase := by
      apply add_le_add
      · apply add_le_add
        · dsimp [massReal]
          rw [← hmassIdentity]
        · exact htailScaleReal
      · rfl
    have hrealConclusion := hrealBound.trans
      (mul_le_mul_of_nonneg_left hbaseLe houterCoefficient.le)
    have houterEq : targetRhs = ENNReal.ofReal (outerCoefficient * realBase) := by
      dsimp [targetRhs]
      rw [hbaseEq, ← ENNReal.ofReal_mul (le_of_lt houterCoefficient)]
    calc
      _ = ENNReal.ofReal
            ((mixedLpNorm ∞ 2 Ih Bh u).toReal ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => u (t, x))).toReal) := hleftEq
      _ ≤ ENNReal.ofReal (outerCoefficient * realBase) :=
        ENNReal.ofReal_le_ofReal hrealConclusion
      _ = targetRhs := houterEq.symm
  · have hRhsTop : targetRhs = ∞ := ENNReal.not_lt_top.mp hRhsFinite
    rw [hRhsTop]
    exact le_top

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
