/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BGFiniteContraction
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.BGRadiusIteration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-target Bombieri–Giusti iteration for every finite positive target exponent. Reverse
moments and logarithmic tail control give a one-step contraction and its radius iteration. See
Clément–Zacher, Lemma 2.6, pp. 6–7. -/

public section

open MeasureTheory
open scoped ENNReal

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

private theorem reverse_moment_target_finite {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (U : ℝ → Set α)
    {theta q eta m C : ℝ} (hq : 0 < q) (hη0 : 0 < eta) (hη1 : eta < 1)
    (hCpos : 0 < C)
    (hreverse : ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < min 1 (eta * q) →
        eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≤
          ENNReal.ofReal (C * (R - r) ^ (-m)) ^ (1 / p - 1 / q) *
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)))
    (hsourceFinite : ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
      ∀ p : ℝ, 0 < p → p < min 1 (eta * q) →
        eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞) :
    ∀ r, theta ≤ r → r < 1 → eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) < ∞ := by
  intro r hθr hr1
  let R : ℝ := (r + 1) / 2
  have hrR : r < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  let p : ℝ := min 1 (eta * q) / 2
  have hp : 0 < p := by dsimp [p]; positivity
  have hpmin : p < min 1 (eta * q) := by
    dsimp [p]
    have hmin : 0 < min 1 (eta * q) := lt_min one_pos (mul_pos hη0 hq)
    linarith
  have hetaQ : eta * q < q := by
    simpa using mul_lt_mul_of_pos_right hη1 hq
  have hpq : p < q :=
    lt_of_lt_of_le hpmin (le_trans (min_le_right _ _) hetaQ.le)
  have hExp : 0 < 1 / p - 1 / q := by
    rw [sub_pos]
    exact (div_lt_div_iff₀ hq hp).2 (by nlinarith [hpq])
  have hRev := hreverse r R hθr hrR hR1 p hp hpmin
  have hpFinite := hsourceFinite r R hθr hrR hR1 p hp hpmin
  let G : ℝ := C * (R - r) ^ (-m)
  have hG : 0 < G := by
    dsimp [G]
    exact mul_pos hCpos (Real.rpow_pos_of_pos (sub_pos.mpr hrR) _)
  have hFactor : ENNReal.ofReal G ^ (1 / p - 1 / q) < ∞ := by
    rw [ENNReal.ofReal_rpow_of_nonneg hG.le hExp.le]
    exact ENNReal.ofReal_lt_top
  have hProduct :
      ENNReal.ofReal G ^ (1 / p - 1 / q) *
        eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞ :=
    ENNReal.mul_lt_top hFactor hpFinite
  exact lt_of_le_of_lt (by simpa [G] using hRev) (by simpa [G] using hProduct)

private theorem positive_function_restricted_norm_ne_zero
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (U : ℝ → Set α)
    {theta q : ℝ} (hq : 0 < q) (hfpos : ∀ x, 0 < f x)
    (hUmeas : ∀ r, theta ≤ r → r < 1 → MeasurableSet (U r))
    (hUnested : ∀ r R, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R)
    (hθmasspos : 0 < μ (U theta)) :
    ∀ r, theta ≤ r → r < 1 → eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≠ 0 := by
  intro r hθr hr1 hzero
  have hθrset : U theta ⊆ U r := hUnested theta r le_rfl hθr hr1
  have hμrpos : 0 < μ (U r) :=
    lt_of_lt_of_le hθmasspos (measure_mono hθrset)
  have hAEzero : f =ᵐ[μ.restrict (U r)] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_ne_zero_iff.mpr hq)).mp
      hzero
  have hFalse : ∀ᵐ x ∂μ.restrict (U r), False := by
    filter_upwards [Filter.Eventually.of_forall hfpos, hAEzero] with x hx hxf
    exact (ne_of_gt hx) hxf
  have hrestrict0 : μ.restrict (U r) Set.univ = 0 := by
    simpa using (ae_iff.mp hFalse)
  have hmassEq : μ.restrict (U r) Set.univ = μ (U r) := by
    rw [Measure.restrict_apply' (hUmeas r hθr hr1)]
    simp
  rw [hmassEq] at hrestrict0
  exact (ne_of_gt hμrpos) hrestrict0

/-- A normalized finite-target Bombieri--Giusti conclusion from the genuine
log-tail and reverse-moment hypotheses.  The constant is selected from the
scalar data before the measure, function, or nested family are introduced.
The reverse-moment source norms are required finite, but no target q-norm or
integrability premise is assumed. -/
theorem normalized_finite_bg_exists {α : Type*} [MeasurableSpace α]
    (theta q eta m C c0 : ℝ)
    (hθ0 : 0 < theta) (hθ1 : theta < 1) (hq : 0 < q)
    (hη0 : 0 < eta) (hη1 : eta < 1) (hm : 0 < m)
    (hC : 1 ≤ C) (hc0 : 0 < c0) :
    ∃ M : ℝ, 0 < M ∧
      ∀ μ : Measure α, μ Set.univ ≤ 1 →
      ∀ f : α → ℝ, Measurable f → (∀ x, 0 < f x) →
      ∀ U : ℝ → Set α,
        (∀ r, theta ≤ r → r < 1 → MeasurableSet (U r)) →
        (∀ r R, theta ≤ r → r ≤ R → R < 1 → U r ⊆ U R) →
        (∀ level : ℝ, 0 < level →
          μ {x | level < Real.log (f x)} ≤ ENNReal.ofReal (c0 / level)) →
        (∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
          ∀ p : ℝ, 0 < p → p < min 1 (eta * q) →
            eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r)) ≤
              ENNReal.ofReal (C * (R - r) ^ (-m)) ^ (1 / p - 1 / q) *
                eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R))) →
        (∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
          ∀ p : ℝ, 0 < p → p < min 1 (eta * q) →
            eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) < ∞) →
        eLpNorm f (ENNReal.ofReal q) (μ.restrict (U theta)) ≤ ENNReal.ofReal M := by
  obtain ⟨ψ0, hψ0, hBG⟩ := bg_finite_contraction (α := α) hc0 hq hη0
  obtain ⟨Cᵣ, _hCᵣ, hRadius⟩ :=
    bg_radius_iteration_exists (2 * m) theta (by positivity) hθ1
  let K : ℝ := ψ0 + 4 * c0 * C ^ 2 + Real.log 2 / q + 1
  let M : ℝ := Real.exp (Cᵣ * K)
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogterm : 0 < Real.log 2 / q := div_pos hlog2 hq
  have hK : 0 < K := by
    dsimp [K]
    nlinarith [hψ0, hlogterm, mul_nonneg (le_of_lt hc0) (sq_nonneg C)]
  refine ⟨M, Real.exp_pos _, ?_⟩
  intro μ hμ f hf hfpos U hUmeas hUnested htail hreverse hsourceFinite
  have hμfinite : μ Set.univ < ∞ := lt_of_le_of_lt hμ ENNReal.one_lt_top
  let : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
  by_cases hθmass : μ (U theta) = 0
  · rw [Measure.restrict_zero_set hθmass]
    simp
  · have hθmasspos : 0 < μ (U theta) :=
      lt_of_le_of_ne zero_le (Ne.symm hθmass)
    let N : ℝ → ℝ≥0∞ := fun r =>
      eLpNorm f (ENNReal.ofReal q) (μ.restrict (U r))
    let Psi : ℝ → ℝ := fun r => Real.log ((N r).toReal)
    have hNfinite : ∀ r, theta ≤ r → r < 1 → N r < ∞ :=
      reverse_moment_target_finite μ f U hq hη0 hη1 hCpos hreverse hsourceFinite
    have hNnezero : ∀ r, theta ≤ r → r < 1 → N r ≠ 0 :=
      positive_function_restricted_norm_ne_zero μ f U hq hfpos hUmeas hUnested hθmasspos
    have hNrealpos (r : ℝ) (hθr : theta ≤ r) (hr1 : r < 1) :
        0 < (N r).toReal :=
      ENNReal.toReal_pos (hNnezero r hθr hr1) (hNfinite r hθr hr1).ne
    have hPsiMono : MonotoneOn Psi (Set.Ico theta 1) := by
      intro r hr R hR hrR
      have hset : U r ⊆ U R := hUnested r R hr.1 hrR hR.2
      have hmeasure : μ.restrict (U r) ≤ μ.restrict (U R) :=
        Measure.restrict_mono hset le_rfl
      have hnorm : N r ≤ N R := by
        dsimp [N]
        exact eLpNorm_mono_measure f hmeasure
      have hnormReal : (N r).toReal ≤ (N R).toReal :=
        ENNReal.toReal_mono (hNfinite R hR.1 hR.2).ne hnorm
      exact Real.log_le_log (hNrealpos r hr.1 hr.2) hnormReal
    have hContract :
        ∀ r R : ℝ, theta ≤ r → r < R → R < 1 →
          Psi r ≤ (3 / 4 : ℝ) * Psi R + K * (R - r) ^ (-(2 * m)) := by
      intro r R hθr hrR hR1
      have hr1 : r < 1 := hrR.trans hR1
      have hgap : 0 < R - r := sub_pos.mpr hrR
      have hgapLe : R - r ≤ 1 := by nlinarith [hθ0, hθr, hR1]
      let G : ℝ := C * (R - r) ^ (-m)
      have hGpos : 0 < G := by
        dsimp [G]
        exact mul_pos hCpos (Real.rpow_pos_of_pos hgap _)
      have hgapPow : 1 ≤ (R - r) ^ (-m) := by
        exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hgap hgapLe (by linarith)
      have hGone : 1 ≤ G := by
        dsimp [G]
        calc
          1 = 1 * 1 := by ring
          _ ≤ 1 * (R - r) ^ (-m) :=
            mul_le_mul_of_nonneg_left hgapPow (by norm_num)
          _ ≤ C * (R - r) ^ (-m) :=
            mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hgap.le _)
      let d : ℝ := (R - r) ^ (-(2 * m))
      have hpow2 : ((R - r) ^ (-m)) ^ 2 = (R - r) ^ (-(2 * m)) := by
        calc
          ((R - r) ^ (-m)) ^ (2 : ℕ) =
              ((R - r) ^ (-m)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
          _ = (R - r) ^ ((-m) * 2) := (Real.rpow_mul hgap.le (-m) 2).symm
          _ = (R - r) ^ (-(2 * m)) := by congr 1; ring
      have hd : 1 ≤ d := by
        dsimp [d]
        rw [← hpow2]
        nlinarith [hgapPow, sq_nonneg ((R - r) ^ (-m) - 1)]
      have hGsq : G ^ 2 = C ^ 2 * d := by
        dsimp [G, d]
        rw [mul_pow, hpow2]
      let A : ℝ := 4 * c0 * C ^ 2
      let B : ℝ := Real.log 2 / q
      have hB : 0 < B := by dsimp [B]; exact hlogterm
      have hAB : A + B ≤ K := by
        dsimp [A, B, K]
        linarith [hψ0]
      have hconstant : 4 * c0 * G ^ 2 + Real.log 2 / q ≤ K * d := by
        calc
          4 * c0 * G ^ 2 + Real.log 2 / q = A * d + B := by
            rw [hGsq]
            dsimp [A, B, d]
            ring
          _ ≤ (A + B) * d := by
            nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hd)]
          _ ≤ K * d := mul_le_mul_of_nonneg_right hAB (le_trans (by norm_num) hd)
      by_cases hlarge : ψ0 ≤ Psi R
      · have hmassR : (μ.restrict (U R)) Set.univ ≤ 1 := by
          calc
            μ.restrict (U R) Set.univ = μ (Set.univ ∩ U R) :=
              Measure.restrict_apply' (hUmeas R (le_trans hθr (le_of_lt hrR)) hR1)
            _ ≤ μ Set.univ := measure_mono Set.inter_subset_left
            _ ≤ 1 := hμ
        have htailR : ∀ level : ℝ, 0 < level →
            (μ.restrict (U R)) {x | level < Real.log (f x)} ≤ ENNReal.ofReal (c0 / level) := by
          intro level hlevel
          let Alevel : Set α := {x | level < Real.log (f x)}
          have hAlevel : MeasurableSet Alevel :=
            measurableSet_lt measurable_const (Real.measurable_log.comp hf)
          calc
            (μ.restrict (U R)) Alevel = μ (Alevel ∩ U R) := Measure.restrict_apply hAlevel
            _ ≤ μ Alevel := measure_mono Set.inter_subset_left
            _ ≤ ENNReal.ofReal (c0 / level) := by simpa [Alevel] using htail level hlevel
        have hreverseR : ∀ p : ℝ, 0 < p → p < 1 → p < eta * q →
            ENNReal.ofReal ((N r).toReal) ≤
              ENNReal.ofReal (G ^ (1 / p - 1 / q)) *
                eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
          intro p hp hp1 hpη
          have hpmin : p < min 1 (eta * q) := lt_min hp1 hpη
          have hsource := hreverse r R hθr hrR hR1 p hp hpmin
          have hsource' : N r ≤
              ENNReal.ofReal G ^ (1 / p - 1 / q) *
                eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
            simpa only [N, G] using hsource
          calc
            ENNReal.ofReal ((N r).toReal) ≤
                ENNReal.ofReal G ^ (1 / p - 1 / q) *
                  eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
              rw [ENNReal.ofReal_toReal (hNfinite r hθr hr1).ne]
              exact hsource'
            _ = ENNReal.ofReal (G ^ (1 / p - 1 / q)) *
                  eLpNorm f (ENNReal.ofReal p) (μ.restrict (U R)) := by
              rw [ENNReal.ofReal_rpow_of_pos hGpos]
        have hmemLpR : MemLp f (ENNReal.ofReal q) (μ.restrict (U R)) :=
          (memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hq)).mpr
            (hNfinite R (le_trans hθr (le_of_lt hrR)) hR1)
        have hnormR : eLpNorm f (ENNReal.ofReal q) (μ.restrict (U R)) =
            ENNReal.ofReal (Real.exp (Psi R)) := by
          change N R = ENNReal.ofReal (Real.exp (Psi R))
          dsimp [Psi]
          rw [Real.exp_log (hNrealpos R (le_trans hθr (le_of_lt hrR)) hR1),
            ENNReal.ofReal_toReal
              (hNfinite R (le_trans hθr (le_of_lt hrR)) hR1).ne]
        have hstep := hBG G hGone (μ.restrict (U R)) hmassR f hf hfpos
          ((N r).toReal) (Psi R) (hNrealpos r hθr hr1) hlarge hmemLpR hnormR
          htailR hreverseR
        have hlargeContract :
            Psi r ≤ (3 / 4 : ℝ) * Psi R + K * d := by
          calc
            Psi r = Real.log ((N r).toReal) := rfl
            _ ≤ (3 / 4 : ℝ) * Psi R + 4 * c0 * G ^ 2 + Real.log 2 / q := hstep
            _ ≤ (3 / 4 : ℝ) * Psi R + K * d := by linarith [hconstant]
        simpa [d] using hlargeContract
      · have hPsiMonoR : Psi r ≤ Psi R :=
          hPsiMono ⟨hθr, hr1⟩ ⟨le_trans hθr (le_of_lt hrR), hR1⟩ (le_of_lt hrR)
        have hKd : K ≤ K * d := by
          calc
            K = K * 1 := by ring
            _ ≤ K * d := mul_le_mul_of_nonneg_left hd (le_of_lt hK)
        have hKψ0 : ψ0 ≤ K := by
          dsimp [K]
          nlinarith [hlogterm, mul_nonneg (le_of_lt hc0) (sq_nonneg C)]
        have hsmallContract : Psi R ≤ (3 / 4 : ℝ) * Psi R + K * d := by
          nlinarith [lt_of_not_ge hlarge, hKd, hKψ0]
        exact hPsiMonoR.trans hsmallContract
    have hPsiTheta : Psi theta ≤ Cᵣ * K :=
      hRadius K (le_of_lt hK) Psi hPsiMono hContract
    have hthetaNpos : 0 < (N theta).toReal := hNrealpos theta le_rfl hθ1
    calc
      N theta = ENNReal.ofReal ((N theta).toReal) :=
        (ENNReal.ofReal_toReal (hNfinite theta le_rfl hθ1).ne).symm
      _ = ENNReal.ofReal (Real.exp (Psi theta)) := by
        rw [Real.exp_log hthetaNpos]
      _ ≤ ENNReal.ofReal (Real.exp (Cᵣ * K)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hPsiTheta)
      _ = ENNReal.ofReal M := rfl

end MathLeanDirichletHeatKernelBounds.Internal.Interior
