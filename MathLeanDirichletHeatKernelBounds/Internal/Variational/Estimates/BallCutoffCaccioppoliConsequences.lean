/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Estimates.BallCutoffCaccioppoli

/-! Extended-valued and square-root consequences of the finite-tail ball-cutoff Caccioppoli
estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Interval InnerProductSpace

variable {d : ℕ}

private theorem caccioppoli_ofReal_pos_mul_top {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c * (∞ : ℝ≥0∞) = ∞ := by
  exact ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hc))

private theorem caccioppoli_ofReal_pos_mul_sq_top {c : ℝ} (hc : 0 < c)
    {x : ℝ≥0∞} (hx : x = ∞) :
    ENNReal.ofReal c * x ^ 2 = ∞ := by
  rw [hx, ENNReal.top_pow (by norm_num : (2 : ℕ) ≠ 0)]
  exact caccioppoli_ofReal_pos_mul_top hc

/-- The squared exact-radius Caccioppoli estimate with an extended-valued right
side. The finite-tail theorem is used only on its finite branch; an infinite
original source or ordinary tail norm makes the corresponding positive RHS
term infinite. -/
theorem publicWeak_mixed_ballCutoff_caccioppoli_sq
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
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
          (mixedLpNorm ∞ 2 Ih Bh u) ^ 2 +
              (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                (fun x => u (t, x))) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) *
                  (eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) ^ 2) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                    4 * s * invExponent q)) *
                  (mixedLpNorm q r I D f) ^ 2) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let finiteTailData := publicWeak_mixed_ballCutoff_caccioppoli_sq_finiteTail
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let C : ℝ := Classical.choose finiteTailData
  have hC : 0 < C := (Classical.choose_spec finiteTailData).1
  have hfiniteTailBound := (Classical.choose_spec finiteTailData).2
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero
  let tailFunction : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let tailNorm : ℝ≥0∞ := eLpNorm tailFunction 2 (volume.restrict I)
  let sourceNorm : ℝ≥0∞ := mixedLpNorm q r I D f
  let tailCoefficient : ℝ := R ^ ((d : ℝ) - 2 * s)
  let sourceCoefficient : ℝ :=
    R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
      4 * s * invExponent q)
  have htailCoefficient : 0 < tailCoefficient := by
    dsimp [tailCoefficient]
    exact Real.rpow_pos_of_pos hR _
  have hsourceCoefficient : 0 < sourceCoefficient := by
    dsimp [sourceCoefficient]
    exact Real.rpow_pos_of_pos hR _
  by_cases hsourceFinite : sourceNorm < ∞
  · by_cases htailFinite : tailNorm < ∞
    · have htail : MemLp tailFunction 2 (volume.restrict I) :=
        (memLp_iff_eLpNorm_of_ne_zero (p := 2) (by norm_num)).2 htailFinite
      exact hfiniteTailBound t₀ x₀ R hR Ω hΩ K hK u f
        hu hzero hsourceFinite htail
    · have htailTop : tailNorm = ∞ := ENNReal.not_lt_top.mp htailFinite
      have htailTermTop :
          ENNReal.ofReal tailCoefficient * tailNorm ^ 2 = ∞ :=
        caccioppoli_ofReal_pos_mul_sq_top htailCoefficient htailTop
      have hrightTop :
          ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-2 * s)) *
                    (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                  ENNReal.ofReal tailCoefficient * tailNorm ^ 2) +
                ENNReal.ofReal sourceCoefficient * sourceNorm ^ 2) = ∞ := by
        rw [htailTermTop]
        calc
          _ = ENNReal.ofReal C * ∞ := by simp
          _ = ∞ := caccioppoli_ofReal_pos_mul_top hC
      rw [hrightTop]
      exact le_top
  · have hsourceTop : sourceNorm = ∞ := ENNReal.not_lt_top.mp hsourceFinite
    have hsourceTermTop :
        ENNReal.ofReal sourceCoefficient * sourceNorm ^ 2 = ∞ :=
      caccioppoli_ofReal_pos_mul_sq_top hsourceCoefficient hsourceTop
    have hrightTop :
        ENNReal.ofReal C *
            ((ENNReal.ofReal (R ^ (-2 * s)) *
                  (eLpNorm u 2 (volume.restrict (I ×ˢ B))) ^ 2 +
                ENNReal.ofReal tailCoefficient * tailNorm ^ 2) +
              ENNReal.ofReal sourceCoefficient * sourceNorm ^ 2) = ∞ := by
      rw [hsourceTermTop]
      calc
        _ = ENNReal.ofReal C * ∞ := by simp
        _ = ∞ := caccioppoli_ofReal_pos_mul_top hC
    rw [hrightTop]
    exact le_top

private theorem caccioppoli_real_square_budget {d : ℕ} {s R squareConstant : ℝ}
    {q r : ℝ≥0∞} {massNorm tailNorm sourceNorm innerNorm innerEnergy : ℝ≥0∞}
    (hR : 0 < R) (hsquareConstant : 0 < squareConstant)
    (hmassFinite : massNorm < ∞) (htailFinite : tailNorm < ∞) (hsourceFinite : sourceNorm < ∞)
    (hsq : innerNorm ^ 2 + innerEnergy ≤ ENNReal.ofReal squareConstant *
      ((ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2 +
          ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2) +
        ENNReal.ofReal (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q)) * sourceNorm ^ 2)) :
    innerNorm < ∞ ∧ innerEnergy < ∞ ∧
      innerNorm.toReal ^ 2 + innerEnergy.toReal ≤ squareConstant *
        ((R ^ (-2 * s) * massNorm.toReal ^ 2 +
          R ^ ((d : ℝ) - 2 * s) * tailNorm.toReal ^ 2) +
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) * sourceNorm.toReal ^ 2) := by
  have hmassSqFinite : massNorm ^ 2 < ∞ := ENNReal.pow_lt_top hmassFinite
  have htailSqFinite : tailNorm ^ 2 < ∞ := ENNReal.pow_lt_top htailFinite
  have hsourceSqFinite : sourceNorm ^ 2 < ∞ := ENNReal.pow_lt_top hsourceFinite
  have hmassTermFinite :
      ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2 < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmassSqFinite
  have htailTermFinite :
      ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2 < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top htailSqFinite
  have hsourceTermFinite :
      ENNReal.ofReal
          (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q)) * sourceNorm ^ 2 < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsourceSqFinite
  have hfirstPairFinite :
      (ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2 +
        ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hmassTermFinite, htailTermFinite⟩
  have hsumFinite :
      ((ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2 +
          ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2) +
        ENNReal.ofReal
            (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q)) * sourceNorm ^ 2) < ∞ :=
    ENNReal.add_lt_top.mpr ⟨hfirstPairFinite, hsourceTermFinite⟩
  have hrightFinite :
      ENNReal.ofReal squareConstant *
          ((ENNReal.ofReal (R ^ (-2 * s)) * massNorm ^ 2 +
              ENNReal.ofReal (R ^ ((d : ℝ) - 2 * s)) * tailNorm ^ 2) +
            ENNReal.ofReal
                (R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
                  4 * s * invExponent q)) * sourceNorm ^ 2) < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsumFinite
  have hleftFinite : innerNorm ^ 2 + innerEnergy < ∞ :=
    lt_of_le_of_lt hsq hrightFinite
  have hleftParts := ENNReal.add_lt_top.mp hleftFinite
  have hinnerSqFinite : innerNorm ^ 2 < ∞ := hleftParts.1
  have henergyFinite : innerEnergy < ∞ := hleftParts.2
  have hinnerFinite : innerNorm < ∞ := by
    have hpow := (ENNReal.pow_lt_top_iff).mp hinnerSqFinite
    rcases hpow with hnorm | hzeroPow
    · exact hnorm
    · norm_num at hzeroPow
  have hrealSq := ENNReal.toReal_mono hrightFinite.ne hsq
  change (innerNorm ^ 2 + innerEnergy).toReal ≤ _ at hrealSq
  have hrealSq' :
      innerNorm.toReal ^ 2 + innerEnergy.toReal ≤
        squareConstant *
          ((R ^ (-2 * s) * massNorm.toReal ^ 2 +
              R ^ ((d : ℝ) - 2 * s) * tailNorm.toReal ^ 2) +
            R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q) * sourceNorm.toReal ^ 2) := by
    simpa only
      [ENNReal.toReal_add hinnerSqFinite.ne henergyFinite.ne,
        ENNReal.toReal_pow, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le (-2 * s)),
        ENNReal.toReal_ofReal
          (Real.rpow_nonneg hR.le ((d : ℝ) - 2 * s)),
        ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le
          ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q)),
        ENNReal.toReal_add hfirstPairFinite.ne hsourceTermFinite.ne,
        ENNReal.toReal_add hmassTermFinite.ne htailTermFinite.ne,
        ENNReal.toReal_ofReal hsquareConstant.le] using hrealSq
  exact ⟨hinnerFinite, henergyFinite, hrealSq'⟩

private theorem caccioppoli_root_budget
    (d : ℕ) {s R squareConstant : ℝ} {q r : ℝ≥0∞}
    {massNorm tailNorm sourceNorm innerNorm innerEnergy : ℝ≥0∞}
    (hR : 0 < R) (hsquareConstant : 0 < squareConstant)
    (hmassFinite : massNorm < ∞) (htailFinite : tailNorm < ∞) (hsourceFinite : sourceNorm < ∞)
    (hinnerFinite : innerNorm < ∞) (henergyFinite : innerEnergy < ∞)
    (hrealSq' : innerNorm.toReal ^ 2 + innerEnergy.toReal ≤ squareConstant *
      ((R ^ (-2 * s) * massNorm.toReal ^ 2 +
        R ^ ((d : ℝ) - 2 * s) * tailNorm.toReal ^ 2) +
      R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
        4 * s * invExponent q) * sourceNorm.toReal ^ 2)) :
    let C := Real.sqrt (2 * squareConstant)
    let massCoefficient := R ^ (-s)
    let tailCoefficient := R ^ ((d : ℝ) / 2 - s)
    let sourceCoefficient :=
      R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r - 2 * s * invExponent q)
    innerNorm + ENNReal.rpow innerEnergy (1 / 2 : ℝ) ≤ ENNReal.ofReal C *
      ((ENNReal.ofReal massCoefficient * massNorm + ENNReal.ofReal tailCoefficient * tailNorm) +
        ENNReal.ofReal sourceCoefficient * sourceNorm) := by
  intro C massCoefficient tailCoefficient sourceCoefficient
  have hC : 0 < C := Real.sqrt_pos.2 (by positivity)
  have hmassCoefficient : 0 < massCoefficient := Real.rpow_pos_of_pos hR _
  have htailCoefficient : 0 < tailCoefficient := Real.rpow_pos_of_pos hR _
  have hsourceCoefficient : 0 < sourceCoefficient := Real.rpow_pos_of_pos hR _
  have hmassPow : (R ^ (-s)) ^ 2 = R ^ (-2 * s) := by
    calc
      (R ^ (-s)) ^ 2 = R ^ ((-s) * (2 : ℝ)) := by
        simp only [Real.rpow_mul hR.le, Real.rpow_two]
      _ = R ^ (-2 * s) := by
        rw [show (-s) * (2 : ℝ) = -2 * s by ring]
  have htailPow : (R ^ ((d : ℝ) / 2 - s)) ^ 2 =
      R ^ ((d : ℝ) - 2 * s) := by
    calc
      (R ^ ((d : ℝ) / 2 - s)) ^ 2 =
          R ^ (((d : ℝ) / 2 - s) * (2 : ℝ)) := by
        simp only [Real.rpow_mul hR.le, Real.rpow_two]
      _ = R ^ ((d : ℝ) - 2 * s) := by
        rw [show ((d : ℝ) / 2 - s) * (2 : ℝ) = (d : ℝ) - 2 * s by ring]
  have hsourcePow :
      (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
          2 * s * invExponent q)) ^ 2 =
        R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) := by
    calc
      (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
          2 * s * invExponent q)) ^ 2 =
          R ^ (((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
            2 * s * invExponent q) * (2 : ℝ)) := by
        simp only [Real.rpow_mul hR.le, Real.rpow_two]
      _ = R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
          4 * s * invExponent q) := by
        rw [show ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
            2 * s * invExponent q) * (2 : ℝ) =
            (d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q by ring]
  let massTerm : ℝ := massCoefficient * massNorm.toReal
  let tailTerm : ℝ := tailCoefficient * tailNorm.toReal
  let sourceTerm : ℝ := sourceCoefficient * sourceNorm.toReal
  have htermNonneg :
      0 ≤ massTerm ∧ 0 ≤ tailTerm ∧ 0 ≤ sourceTerm :=
    ⟨mul_nonneg hmassCoefficient.le ENNReal.toReal_nonneg,
      mul_nonneg htailCoefficient.le ENNReal.toReal_nonneg,
      mul_nonneg hsourceCoefficient.le ENNReal.toReal_nonneg⟩
  have htermNonneg' := htermNonneg
  dsimp [massTerm, tailTerm, sourceTerm, massCoefficient,
    tailCoefficient, sourceCoefficient] at htermNonneg'
  have hsumSqLe :
      R ^ (-2 * s) * massNorm.toReal ^ 2 +
          R ^ ((d : ℝ) - 2 * s) * tailNorm.toReal ^ 2 +
          R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
            4 * s * invExponent q) * sourceNorm.toReal ^ 2 ≤
        (massTerm + tailTerm + sourceTerm) ^ 2 := by
    rw [← hmassPow, ← htailPow, ← hsourcePow]
    dsimp [massTerm, tailTerm, sourceTerm, massCoefficient,
      tailCoefficient, sourceCoefficient]
    nlinarith only
      [mul_nonneg htermNonneg'.1 htermNonneg'.2.1,
        mul_nonneg htermNonneg'.1 htermNonneg'.2.2,
        mul_nonneg htermNonneg'.2.1 htermNonneg'.2.2]
  have hrootEnergySq :
      (Real.sqrt innerEnergy.toReal) ^ 2 = innerEnergy.toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hrootL1Sq :
      (innerNorm.toReal + Real.sqrt innerEnergy.toReal) ^ 2 ≤
        2 * (innerNorm.toReal ^ 2 + innerEnergy.toReal) := by
    nlinarith only [hrootEnergySq,
      sq_nonneg (innerNorm.toReal - Real.sqrt innerEnergy.toReal)]
  have hrootRhsNonneg : 0 ≤
      C * (massTerm + tailTerm + sourceTerm) := by
    exact mul_nonneg hC.le
      (add_nonneg (add_nonneg htermNonneg.1 htermNonneg.2.1)
        htermNonneg.2.2)
  have hrootRhsSq :
      (innerNorm.toReal + Real.sqrt innerEnergy.toReal) ^ 2 ≤
        (C * (massTerm + tailTerm + sourceTerm)) ^ 2 := by
    calc
      (innerNorm.toReal + Real.sqrt innerEnergy.toReal) ^ 2 ≤
          2 * (innerNorm.toReal ^ 2 + innerEnergy.toReal) := hrootL1Sq
      _ ≤ 2 * (squareConstant *
          (R ^ (-2 * s) * massNorm.toReal ^ 2 +
            R ^ ((d : ℝ) - 2 * s) * tailNorm.toReal ^ 2 +
            R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q) * sourceNorm.toReal ^ 2)) :=
        mul_le_mul_of_nonneg_left hrealSq' (by norm_num)
      _ = (2 * squareConstant) *
          (R ^ (-2 * s) * massNorm.toReal ^ 2 +
            R ^ ((d : ℝ) - 2 * s) * tailNorm.toReal ^ 2 +
            R ^ ((d : ℝ) + 4 * s - 2 * (d : ℝ) * invExponent r -
              4 * s * invExponent q) * sourceNorm.toReal ^ 2) := by ring
      _ ≤ (2 * squareConstant) *
          (massTerm + tailTerm + sourceTerm) ^ 2 :=
        mul_le_mul_of_nonneg_left hsumSqLe
          (mul_nonneg (by norm_num) hsquareConstant.le)
      _ = (C * (massTerm + tailTerm + sourceTerm)) ^ 2 := by
        dsimp [C]
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * squareConstant)]
  have hrealConclusion :
      innerNorm.toReal + Real.sqrt innerEnergy.toReal ≤
        C * (massTerm + tailTerm + sourceTerm) :=
    (sq_le_sq₀ (by positivity) hrootRhsNonneg).1 hrootRhsSq
  have henergyRootFinite :
      ENNReal.rpow innerEnergy (1 / 2 : ℝ) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) henergyFinite.ne
  have henergyRootEq :
      ENNReal.rpow innerEnergy (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt innerEnergy.toReal) := by
    calc
      _ = ENNReal.ofReal (ENNReal.rpow innerEnergy (1 / 2 : ℝ)).toReal :=
        (ENNReal.ofReal_toReal henergyRootFinite.ne).symm
      _ = ENNReal.ofReal (Real.sqrt innerEnergy.toReal) := by
        exact congrArg ENNReal.ofReal
          ((ENNReal.toReal_rpow innerEnergy (1 / 2 : ℝ)).symm.trans
            (Real.sqrt_eq_rpow innerEnergy.toReal).symm)
  have hleftEq :
      innerNorm + ENNReal.rpow innerEnergy (1 / 2 : ℝ) =
        ENNReal.ofReal
          (innerNorm.toReal + Real.sqrt innerEnergy.toReal) := by
    calc
      _ = ENNReal.ofReal innerNorm.toReal +
          ENNReal.ofReal (Real.sqrt innerEnergy.toReal) :=
        congrArg₂ (fun x y : ℝ≥0∞ => x + y)
          (ENNReal.ofReal_toReal hinnerFinite.ne).symm henergyRootEq
      _ = _ := (ENNReal.ofReal_add ENNReal.toReal_nonneg
        (Real.sqrt_nonneg _)).symm
  have hmassTermEq :
      ENNReal.ofReal massCoefficient * massNorm =
        ENNReal.ofReal (massCoefficient * massNorm.toReal) := by
    calc
      _ = ENNReal.ofReal massCoefficient * ENNReal.ofReal massNorm.toReal :=
        congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal massCoefficient * x)
          (ENNReal.ofReal_toReal hmassFinite.ne).symm
      _ = _ := (ENNReal.ofReal_mul hmassCoefficient.le).symm
  have htailTermEq :
      ENNReal.ofReal tailCoefficient * tailNorm =
        ENNReal.ofReal (tailCoefficient * tailNorm.toReal) := by
    calc
      _ = ENNReal.ofReal tailCoefficient * ENNReal.ofReal tailNorm.toReal :=
        congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal tailCoefficient * x)
          (ENNReal.ofReal_toReal htailFinite.ne).symm
      _ = _ := (ENNReal.ofReal_mul htailCoefficient.le).symm
  have hsourceTermEq :
      ENNReal.ofReal sourceCoefficient * sourceNorm =
        ENNReal.ofReal (sourceCoefficient * sourceNorm.toReal) := by
    calc
      _ = ENNReal.ofReal sourceCoefficient * ENNReal.ofReal sourceNorm.toReal :=
        congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal sourceCoefficient * x)
          (ENNReal.ofReal_toReal hsourceFinite.ne).symm
      _ = _ := (ENNReal.ofReal_mul hsourceCoefficient.le).symm
  have hrightPairEq :
      (ENNReal.ofReal massCoefficient * massNorm +
          ENNReal.ofReal tailCoefficient * tailNorm) +
        ENNReal.ofReal sourceCoefficient * sourceNorm =
      ENNReal.ofReal (massTerm + tailTerm + sourceTerm) := by
    rw [hmassTermEq, htailTermEq, hsourceTermEq,
      ← ENNReal.ofReal_add htermNonneg.1 htermNonneg.2.1,
      ← ENNReal.ofReal_add (add_nonneg htermNonneg.1 htermNonneg.2.1)
        htermNonneg.2.2]
  have hrightEq :
      ENNReal.ofReal C *
          ((ENNReal.ofReal massCoefficient * massNorm +
              ENNReal.ofReal tailCoefficient * tailNorm) +
            ENNReal.ofReal sourceCoefficient * sourceNorm) =
        ENNReal.ofReal (C * (massTerm + tailTerm + sourceTerm)) := by
    rw [hrightPairEq, ← ENNReal.ofReal_mul hC.le]
  calc
    innerNorm + ENNReal.rpow innerEnergy (1 / 2 : ℝ) =
        ENNReal.ofReal
          (innerNorm.toReal + Real.sqrt innerEnergy.toReal) := hleftEq
    _ ≤ ENNReal.ofReal (C * (massTerm + tailTerm + sourceTerm)) :=
      ENNReal.ofReal_le_ofReal hrealConclusion
    _ = ENNReal.ofReal C *
          ((ENNReal.ofReal massCoefficient * massNorm +
              ENNReal.ofReal tailCoefficient * tailNorm) +
            ENNReal.ofReal sourceCoefficient * sourceNorm) := hrightEq.symm

/-- The exact-radius square-root Caccioppoli estimate. Its right side is
extended-valued; the proof takes real square roots only after the mass, ordinary
tail, source, and left-side quantities have been shown finite. -/
theorem publicWeak_mixed_ballCutoff_caccioppoli
    (hd : 0 < d) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∀ (_hds : 2 * s < (d : ℝ)) (lambda Lambda : ℝ)
      (_hlambda : 0 < lambda) (_hLambda : lambda ≤ Lambda)
      {q r : ℝ≥0∞} (_hq : 1 ≤ q) (_hr : 1 ≤ r)
      (_hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s),
      ∃ C : ℝ, 0 < C ∧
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
          mixedLpNorm ∞ 2 Ih Bh u +
              ENNReal.rpow
                (∫⁻ t in Ih, fractionalEnergy s Bh Bh
                  (fun x => u (t, x))) (1 / 2 : ℝ) ≤
            ENNReal.ofReal C *
              ((ENNReal.ofReal (R ^ (-s)) *
                  eLpNorm u 2 (volume.restrict (I ×ˢ B)) +
                ENNReal.ofReal (R ^ ((d : ℝ) / 2 - s)) *
                  eLpNorm (fun t => (tail s (R / 2) x₀ u t).toReal) 2
                    (volume.restrict I)) +
                ENNReal.ofReal
                  (R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
                    2 * s * invExponent q)) *
                  mixedLpNorm q r I D f) := by
  intro hds lambda Lambda hlambda hLambda q r hq hr hgap
  let squareData := publicWeak_mixed_ballCutoff_caccioppoli_sq
    hd hs0 hs1 hds lambda Lambda hlambda hLambda (q := q) (r := r) hq hr hgap
  let squareConstant : ℝ := Classical.choose squareData
  have hsquareConstant : 0 < squareConstant :=
    (Classical.choose_spec squareData).1
  have hsquareBound := (Classical.choose_spec squareData).2
  let C : ℝ := Real.sqrt (2 * squareConstant)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro t₀ x₀ R hR Ω hΩ K hK u f a I B D Ih Bh hu hzero
  let innerNorm : ℝ≥0∞ := mixedLpNorm ∞ 2 Ih Bh u
  let innerEnergy : ℝ≥0∞ :=
    ∫⁻ t in Ih, fractionalEnergy s Bh Bh (fun x => u (t, x))
  let massNorm : ℝ≥0∞ := eLpNorm u 2 (volume.restrict (I ×ˢ B))
  let tailFunction : ℝ → ℝ := fun t => (tail s (R / 2) x₀ u t).toReal
  let tailNorm : ℝ≥0∞ := eLpNorm tailFunction 2 (volume.restrict I)
  let sourceNorm : ℝ≥0∞ := mixedLpNorm q r I D f
  let massCoefficient : ℝ := R ^ (-s)
  let tailCoefficient : ℝ := R ^ ((d : ℝ) / 2 - s)
  let sourceCoefficient : ℝ :=
    R ^ ((d : ℝ) / 2 + 2 * s - (d : ℝ) * invExponent r -
      2 * s * invExponent q)
  have hmassCoefficient : 0 < massCoefficient := by
    dsimp [massCoefficient]
    exact Real.rpow_pos_of_pos hR _
  have htailCoefficient : 0 < tailCoefficient := by
    dsimp [tailCoefficient]
    exact Real.rpow_pos_of_pos hR _
  have hsourceCoefficient : 0 < sourceCoefficient := by
    dsimp [sourceCoefficient]
    exact Real.rpow_pos_of_pos hR _
  by_cases hmassFinite : massNorm < ∞
  · by_cases htailFinite : tailNorm < ∞
    · by_cases hsourceFinite : sourceNorm < ∞
      · have hsq := hsquareBound t₀ x₀ R hR Ω hΩ K hK u f hu hzero
        obtain ⟨hinnerFinite, henergyFinite, hrealSq⟩ :=
          caccioppoli_real_square_budget (d := d) hR hsquareConstant
            hmassFinite htailFinite hsourceFinite hsq
        exact caccioppoli_root_budget d hR hsquareConstant hmassFinite htailFinite
          hsourceFinite hinnerFinite henergyFinite hrealSq
      · have hsourceTop : sourceNorm = ∞ := ENNReal.not_lt_top.mp hsourceFinite
        have htermTop : ENNReal.ofReal sourceCoefficient * sourceNorm = ∞ :=
          by
            rw [hsourceTop]
            exact caccioppoli_ofReal_pos_mul_top hsourceCoefficient
        have hsumTop :
            (ENNReal.ofReal massCoefficient * massNorm +
                ENNReal.ofReal tailCoefficient * tailNorm) +
              ENNReal.ofReal sourceCoefficient * sourceNorm = ∞ := by
          rw [htermTop]
          simp
        rw [hsumTop]
        rw [caccioppoli_ofReal_pos_mul_top hC]
        exact le_top
    · have htailTop : tailNorm = ∞ := ENNReal.not_lt_top.mp htailFinite
      have htermTop : ENNReal.ofReal tailCoefficient * tailNorm = ∞ :=
        by
            rw [htailTop]
            exact caccioppoli_ofReal_pos_mul_top htailCoefficient
      have hsumTop :
          (ENNReal.ofReal massCoefficient * massNorm +
              ENNReal.ofReal tailCoefficient * tailNorm) +
            ENNReal.ofReal sourceCoefficient * sourceNorm = ∞ := by
        rw [htermTop]
        simp
      rw [hsumTop]
      rw [caccioppoli_ofReal_pos_mul_top hC]
      exact le_top
  · have hmassTop : massNorm = ∞ := ENNReal.not_lt_top.mp hmassFinite
    have htermTop : ENNReal.ofReal massCoefficient * massNorm = ∞ :=
      by
            rw [hmassTop]
            exact caccioppoli_ofReal_pos_mul_top hmassCoefficient
    have hsumTop :
        (ENNReal.ofReal massCoefficient * massNorm +
            ENNReal.ofReal tailCoefficient * tailNorm) +
          ENNReal.ofReal sourceCoefficient * sourceNorm = ∞ := by
      rw [htermTop]
      simp
    rw [hsumTop]
    rw [caccioppoli_ofReal_pos_mul_top hC]
    exact le_top

end MathLeanDirichletHeatKernelBounds.Internal.Variational

end
