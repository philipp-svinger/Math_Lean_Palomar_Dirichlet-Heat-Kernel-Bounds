/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.MorreyInitialExcess
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.AuxiliaryBarrierTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.RadialIntegrals
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.ExteriorPowerTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial Morrey estimate for the boundary Harnack quotient. The effective tail order `s - σ
/ 2` gives a convergent radial integral under `σ < s` at the sharp boundary height. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

/-- The ordinary tail estimate for an almost-everywhere exterior power
bound. The exponent `κ` is retained exactly. -/
theorem tail_le_of_ae_exterior_power_exists
    {d : ℕ} (hd : 0 < d) {a κ : ℝ} (hκ : κ < 2 * a) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (u : Space d → ℝ) (x : Space d) (r A : ℝ),
        0 < r → 0 ≤ A →
        (∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x r)ᶜ,
          |u y| ≤ A * ‖y - x‖ ^ κ) →
        tail a r x (fun z => u z.2) 0 ≤ ENNReal.ofReal (C * A * r ^ κ) := by
  let p : ℝ := κ - ((d : ℝ) + 2 * a)
  let V : ℝ := (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1)
  let C := V / (2 * a - κ)
  have hC : 0 < C := div_pos
    (mul_pos (Nat.cast_pos.mpr hd) (unit_ball_volume_real_pos hd)) (sub_pos.mpr hκ)
  have hp : p < -(d : ℝ) := by dsimp [p]; linarith
  refine ⟨C, hC, ?_⟩
  intro u x r A hr hA hPower
  have hpoint : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x r)ᶜ,
      ENNReal.ofReal (|u y| / ‖y - x‖ ^ ((d : ℝ) + 2 * a)) ≤
        ENNReal.ofReal A * ENNReal.ofReal (‖y - x‖ ^ p) := by
    filter_upwards [hPower, ae_restrict_mem measurableSet_ball.compl] with y hy hyC
    have hyout : y ∉ ball x r := by simpa only [Set.mem_compl_iff] using hyC
    have hyx : y ≠ x := fun h => hyout (h ▸ mem_ball_self hr)
    have hpos : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    rw [← ENNReal.ofReal_mul hA]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [p]
    rw [Real.rpow_sub hpos, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hy (Real.rpow_nonneg hpos.le _)
  have hInt := lintegral_mono_ae hpoint
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_norm_rpow_compl_ball hd hp x hr] at hInt
  unfold tail
  apply (mul_le_mul' (le_refl _) hInt).trans_eq
  rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  congr 1
  have he₁ : (d : ℝ) + p = κ - 2 * a := by dsimp [p]; ring
  have he₂ : -(d : ℝ) - p = 2 * a - κ := by dsimp [p]; ring
  rw [he₁, he₂]
  calc
    _ = C * A * (r ^ (2 * a) * r ^ (κ - 2 * a)) := by dsimp only [C, V]; ring
    _ = _ := by rw [← Real.rpow_add hr, show 2 * a + (κ - 2 * a) = κ by ring]

/-- The sharp boundary height and an actual bounded cutoff control the
unmodified cap tail at every time slice, including centers whose depth is
larger than the radius. The depth contribution is retained as `b^s`. -/
theorem boundary_harnack_sharp_modified_tail_bound_exists
    {d : ℕ} (hd : 0 < d) {s σ : ℝ} (hs : 0 < s) (hσs : σ < s) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Set (Space d)) (x₀ : Space d) (R A M : ℝ),
        x₀ ∈ ball (0 : Space d) (1 / 8) → 0 < R → 0 ≤ A → 0 ≤ M →
        let b := max R (boundaryDistance Ω x₀)
        ∀ (u : SpaceTime d → ℝ) (t : ℝ),
          (∀ᵐ x ∂(volume : Measure (Space d)).restrict
              (ball (0 : Space d) (1 / 2)),
            |u (t, x)| ≤ A * boundaryDistance Ω x ^ s) →
          (∀ᵐ x ∂(volume : Measure (Space d)).restrict
              (ball (0 : Space d) 1), |u (t, x)| ≤ M) →
          modifiedTail s σ (ball (0 : Space d) 1) (R / 128) x₀ u t ≤
            ENNReal.ofReal (C * (A + M) * b ^ s) := by
  obtain ⟨C₀, hC₀, hExterior⟩ :=
    tail_le_of_ae_exterior_power_exists hd
      (a := s - σ / 2) (κ := s) (by linarith)
  let C := C₀ * ((2 : ℝ) ^ s + 4 ^ s)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω x₀ R A M hx₀ hR hA hM b u t hLocal hGlobal
  let r := R / 128
  let δ := boundaryDistance Ω x₀
  let M₀ := A * 2 ^ s * δ ^ s
  let H := 4 ^ s * (A + M)
  let v : Space d → ℝ := (ball (0 : Space d) 1).indicator (fun x => u (t, x))
  have hr : 0 < r := by dsimp [r]; positivity
  have hδ : 0 ≤ δ := boundaryDistance_nonneg Ω x₀
  have hM₀ : 0 ≤ M₀ := by dsimp [M₀]; positivity
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hLocalImp : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ ball (0 : Space d) (1 / 2) →
        |v x| ≤ A * boundaryDistance Ω x ^ s := by
    have h := (ae_restrict_iff' measurableSet_ball).mp hLocal
    filter_upwards [h] with x hx hxb
    have hxb' : x ∈ ball (0 : Space d) 1 := ball_subset_ball (by norm_num) hxb
    simpa only [v, Set.indicator_of_mem hxb'] using hx hxb
  have hGlobalImp : ∀ᵐ x ∂(volume : Measure (Space d)),
      x ∈ ball (0 : Space d) 1 → |v x| ≤ M := by
    have h := (ae_restrict_iff' measurableSet_ball).mp hGlobal
    filter_upwards [h] with x hx hxb
    simpa only [v, Set.indicator_of_mem hxb] using hx hxb
  have hPowerImp : ∀ᵐ y ∂(volume : Measure (Space d)),
      y ∉ ball x₀ r → |v y| ≤ M₀ + H * ‖y - x₀‖ ^ s := by
    filter_upwards [hLocalImp, hGlobalImp] with y hLoc hGlob hyout
    by_cases hyUnit : y ∈ ball (0 : Space d) 1
    · by_cases hyLocal : y ∈ ball (0 : Space d) (1 / 2)
      · have hdepth := boundaryDistance_le_add_dist Ω y x₀
        rw [dist_eq_norm] at hdepth
        have hsum : boundaryDistance Ω y ≤ 2 * max δ ‖y - x₀‖ := by
          have hmax₁ := le_max_left δ ‖y - x₀‖
          have hmax₂ := le_max_right δ ‖y - x₀‖
          have hdy : 0 ≤ boundaryDistance Ω y := boundaryDistance_nonneg Ω y
          linarith
        have hpow := Real.rpow_le_rpow
          (boundaryDistance_nonneg Ω y) hsum hs.le
        have hmaxpow : max δ ‖y - x₀‖ ^ s ≤ δ ^ s + ‖y - x₀‖ ^ s := by
          by_cases h : δ ≤ ‖y - x₀‖
          · rw [max_eq_right h]
            exact le_add_of_nonneg_left (Real.rpow_nonneg hδ _)
          · rw [max_eq_left (le_of_not_ge h)]
            exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
        have hpow' : boundaryDistance Ω y ^ s ≤
            2 ^ s * (δ ^ s + ‖y - x₀‖ ^ s) := by
          calc
            _ ≤ (2 * max δ ‖y - x₀‖) ^ s := hpow
            _ = 2 ^ s * max δ ‖y - x₀‖ ^ s := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]
            _ ≤ _ := mul_le_mul_of_nonneg_left hmaxpow
              (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
        have hCoef : A * 2 ^ s ≤ H := by
          dsimp [H]
          calc
            A * 2 ^ s ≤ A * 4 ^ s :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by norm_num) (by norm_num) hs.le) hA
            _ ≤ (A + M) * 4 ^ s :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by norm_num) _)
            _ = 4 ^ s * (A + M) := by ring
        calc
          |v y| ≤ A * boundaryDistance Ω y ^ s := hLoc hyLocal
          _ ≤ A * (2 ^ s * (δ ^ s + ‖y - x₀‖ ^ s)) :=
            mul_le_mul_of_nonneg_left hpow' hA
          _ = M₀ + (A * 2 ^ s) * ‖y - x₀‖ ^ s := by dsimp [M₀]; ring
          _ ≤ M₀ + H * ‖y - x₀‖ ^ s :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hCoef
              (Real.rpow_nonneg (norm_nonneg _) _))
      · have hy0 : ¬ ‖y‖ < 1 / 2 := by
          intro hy'
          exact hyLocal (by simpa only [mem_ball, dist_zero_right] using hy')
        have hyNorm : 1 / 2 ≤ ‖y‖ := le_of_not_gt hy0
        have hxNorm : ‖x₀‖ < 1 / 8 := by
          simpa only [mem_ball, dist_zero_right] using hx₀
        have hdist : 3 / 8 ≤ ‖y - x₀‖ := by
          have htri := norm_sub_norm_le y x₀
          linarith
        have hfour : 1 ≤ 4 * ‖y - x₀‖ := by linarith
        have hpow := Real.one_le_rpow hfour hs.le
        have hfarCoef : M * 4 ^ s ≤ H := by
          dsimp [H]
          calc
            M * 4 ^ s ≤ (A + M) * 4 ^ s :=
              mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by norm_num) _)
            _ = 4 ^ s * (A + M) := by ring
        calc
          |v y| ≤ M := hGlob hyUnit
          _ ≤ M * (4 * ‖y - x₀‖) ^ s := by
            calc
              M = M * 1 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hpow hM
          _ = M * 4 ^ s * ‖y - x₀‖ ^ s := by
            rw [Real.mul_rpow (by norm_num) (norm_nonneg _), mul_assoc]
          _ ≤ H * ‖y - x₀‖ ^ s :=
            mul_le_mul_of_nonneg_right hfarCoef (Real.rpow_nonneg (norm_nonneg _) _)
          _ ≤ M₀ + H * ‖y - x₀‖ ^ s := le_add_of_nonneg_left hM₀
    · simp only [v, Set.indicator_of_notMem hyUnit, abs_zero]
      exact add_nonneg hM₀ (mul_nonneg hH (Real.rpow_nonneg (norm_nonneg _) _))
  have hPower : ∀ᵐ y ∂(volume : Measure (Space d)).restrict (ball x₀ r)ᶜ,
      |v y| ≤ (M₀ * r ^ (-s) + H) * ‖y - x₀‖ ^ s := by
    rw [ae_restrict_iff' measurableSet_ball.compl]
    filter_upwards [hPowerImp] with y hy
    intro hyout
    have hdist : r ≤ ‖y - x₀‖ := by
      have hy' : y ∉ ball x₀ r := hyout
      simpa only [mem_ball, dist_eq_norm, not_lt] using hy'
    have hdiv : 1 ≤ ‖y - x₀‖ / r := (one_le_div hr).2 hdist
    have hratioPow : 1 ≤ (‖y - x₀‖ / r) ^ s := Real.one_le_rpow hdiv hs.le
    have hratioEq : r ^ (-s) * ‖y - x₀‖ ^ s = (‖y - x₀‖ / r) ^ s := by
      rw [Real.div_rpow (norm_nonneg _) hr.le, Real.rpow_neg hr.le]
      field_simp
    have hratio : 1 ≤ r ^ (-s) * ‖y - x₀‖ ^ s := by rw [hratioEq]; exact hratioPow
    have hbase : M₀ ≤ M₀ * r ^ (-s) * ‖y - x₀‖ ^ s := by
      calc
        M₀ = M₀ * 1 := by ring
        _ ≤ M₀ * (r ^ (-s) * ‖y - x₀‖ ^ s) := mul_le_mul_of_nonneg_left hratio hM₀
        _ = _ := by ring
    calc
      |v y| ≤ M₀ + H * ‖y - x₀‖ ^ s := hy hyout
      _ ≤ M₀ * r ^ (-s) * ‖y - x₀‖ ^ s + H * ‖y - x₀‖ ^ s :=
        add_le_add hbase le_rfl
      _ = _ := by ring
  have hCoef : 0 ≤ M₀ * r ^ (-s) + H := by positivity
  have hTail := hExterior v x₀ r (M₀ * r ^ (-s) + H) hr hCoef hPower
  have hScale : (M₀ * r ^ (-s) + H) * r ^ s = M₀ + H * r ^ s := by
    calc
      _ = M₀ * (r ^ (-s) * r ^ s) + H * r ^ s := by ring
      _ = _ := by
        rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
        ring
  rw [mul_assoc C₀, hScale] at hTail
  have hEff := modifiedTail_le_effective_ordinary_tail s σ (ball (0 : Space d) 1)
    r x₀ (fun z => v z.2) 0
  have hCut : modifiedTail s σ (ball (0 : Space d) 1) r x₀
      (fun z => v z.2) 0 = modifiedTail s σ (ball (0 : Space d) 1) r x₀ u t := by
    unfold modifiedTail
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff measurableSet_ball)] with y hy
    simp only [v, Set.indicator_of_mem hy.1]
  have hDepth : δ ^ s ≤ (max R δ) ^ s :=
    Real.rpow_le_rpow hδ (le_max_right _ _) hs.le
  have hRadius : (R / 128) ^ s ≤ (max R δ) ^ s := by
    apply Real.rpow_le_rpow (by positivity) _ hs.le
    exact (div_le_self hR.le (by norm_num : (1 : ℝ) ≤ 128)).trans (le_max_left _ _)
  have hBound : M₀ + H * r ^ s ≤ ((2 : ℝ) ^ s + 4 ^ s) * (A + M) * (max R δ) ^ s := by
    have hAdepth : M₀ ≤ (A + M) * 2 ^ s * (max R δ) ^ s := by
      dsimp only [M₀]
      calc
        _ ≤ A * 2 ^ s * (max R δ) ^ s := mul_le_mul_of_nonneg_left hDepth (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) (by positivity)) (by positivity)
    calc
      _ ≤ (A + M) * 2 ^ s * (max R δ) ^ s + H * (max R δ) ^ s :=
        add_le_add hAdepth (mul_le_mul_of_nonneg_left hRadius hH)
      _ = _ := by dsimp only [H]; ring
  have hAll : modifiedTail s σ (ball (0 : Space d) 1) r x₀ u t ≤
      ENNReal.ofReal (C * (A + M) * (max R δ) ^ s) := by
    calc
      _ = modifiedTail s σ (ball (0 : Space d) 1) r x₀
          (fun z => v z.2) 0 := hCut.symm
      _ ≤ tail (s - σ / 2) r x₀ (fun z => v z.2) 0 := hEff
      _ ≤ ENNReal.ofReal (C₀ * (M₀ + H * r ^ s)) := hTail
      _ ≤ ENNReal.ofReal (C₀ * (((2 : ℝ) ^ s + 4 ^ s) * (A + M) * (max R δ) ^ s)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hBound hC₀.le)
      _ = _ := congrArg ENNReal.ofReal (by dsimp only [C]; ring)
  exact hAll

/-- Local sharp boundary height controls the full-ball weighted mass at its
literal parabolic scale. Integrability is supplied by the existing initial
Morrey theorem; the estimate itself uses the local height on the whole ball. -/
theorem sharp_morrey_local_weighted_mass_le
    {d : ℕ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) {Ω : Set (Space d)}
    (t₀ : ℝ) (x₀ : Space d) (R A : ℝ)
    (hx₀ : x₀ ∈ ball (0 : Space d) (1 / 8)) (hR : 0 < R)
    (hRsmall : R ≤ 1 / 8) (hA : 0 ≤ A) (u : SpaceTime d → ℝ)
    (hInt : IntegrableOn
      (fun z => |u z| / boundaryDistance Ω z.2 ^ s)
      (backwardInterval s t₀ R ×ˢ (Ω ∩ ball x₀ R)) volume)
    (hHeight : ∀ᵐ z ∂volume.restrict
      (backwardInterval s t₀ R ×ˢ ball (0 : Space d) (1 / 2)),
        |u z| ≤ A * boundaryDistance Ω z.2 ^ s) :
    (∫ z in backwardInterval s t₀ R ×ˢ (Ω ∩ ball x₀ R),
      |u z| / boundaryDistance Ω z.2 ^ s) ≤
        A * (volume : Measure (Space d)).real (ball 0 1) *
          R ^ ((d : ℝ) + 2 * s) := by
  let I := backwardInterval s t₀ R
  let D := Ω ∩ ball x₀ R
  let Q := I ×ˢ D
  let W (z : SpaceTime d) := |u z| / boundaryDistance Ω z.2 ^ s
  have hx₀norm : ‖x₀‖ < 1 / 8 := by
    simpa only [mem_ball, dist_zero_right] using hx₀
  have hDsmall : D ⊆ ball (0 : Space d) (1 / 2) := by
    intro x hx
    have hxR : dist x x₀ < R := hx.2
    have hxnorm : ‖x‖ ≤ dist x x₀ + ‖x₀‖ := by
      calc
        ‖x‖ = dist x 0 := by rw [dist_zero_right]
        _ ≤ dist x x₀ + dist x₀ 0 := dist_triangle x x₀ 0
        _ = dist x x₀ + ‖x₀‖ := by rw [dist_zero_right]
    have hR' : R ≤ 1 / 8 := hRsmall
    have hx' : ‖x‖ < 1 / 2 := by linarith
    simpa only [mem_ball, dist_zero_right] using hx'
  have hHeightQ : ∀ᵐ z ∂volume.restrict Q,
      |u z| ≤ A * boundaryDistance Ω z.2 ^ s :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono_right hDsmall) hHeight
  have hWbound : ∀ᵐ z ∂volume.restrict Q, W z ≤ A := by
    filter_upwards [hHeightQ] with z hz
    by_cases hzero : boundaryDistance Ω z.2 = 0
    · simpa only [W, hzero, Real.zero_rpow hs.ne', div_zero] using hA
    · have hdepth : 0 < boundaryDistance Ω z.2 :=
        lt_of_le_of_ne (boundaryDistance_nonneg Ω z.2) (Ne.symm hzero)
      have hden : 0 < boundaryDistance Ω z.2 ^ s := Real.rpow_pos_of_pos hdepth _
      exact (div_le_iff₀ hden).2 (by simpa [W] using hz)
  let μt : Measure ℝ := volume.restrict I
  let μx : Measure (Space d) := volume.restrict D
  have hItop : volume I < ∞ := measure_Ioo_lt_top
  have hDtop : volume D < ∞ := lt_of_le_of_lt
    (measure_mono (show D ⊆ ball x₀ R from inter_subset_right)) measure_ball_lt_top
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr hItop.ne
  let : IsFiniteMeasure μx := isFiniteMeasure_restrict.mpr hDtop.ne
  have hConstInt : IntegrableOn (fun _ : SpaceTime d => A) Q volume := by
    rw [IntegrableOn, spacetime_restrict_eq_prod]
    exact integrable_const A
  have hMassConst : (∫ z in Q, (A : ℝ)) ≤
      A * (volume : Measure (Space d)).real (ball 0 1) *
        R ^ ((d : ℝ) + 2 * s) := by
    rw [integral_spacetime_restrict_eq_iterated_of_integrable I D
      (fun _ => A) hConstInt]
    have hTime : μt.real univ = R ^ (2 * s) := by
      rw [Measure.real_def, show μt univ = volume I from Measure.restrict_apply_univ _,
        show I = Ioo (t₀ - R ^ (2 * s)) t₀ from rfl,
        Real.volume_Ioo, sub_sub_cancel,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hR.le _)]
    have hDreal : μx.real univ ≤ R ^ (d : ℝ) *
        (volume : Measure (Space d)).real (ball 0 1) := by
      have hBallFin : (volume : Measure (Space d)) (ball x₀ R) < ∞ := measure_ball_lt_top
      have hreal := ENNReal.toReal_mono hBallFin.ne
        (measure_mono (show D ⊆ ball x₀ R from inter_subset_right))
      rw [show μx.real univ = volume.real D from measureReal_restrict_apply_univ D,
        Real.rpow_natCast, ← ball_volume_real_eq_radius_pow hd x₀ hR]
      exact hreal
    calc
      _ = μt.real univ * (μx.real univ * A) := by
        rw [integral_const, smul_eq_mul, integral_const, smul_eq_mul]
      _ ≤ R ^ (2 * s) *
          (R ^ (d : ℝ) * (volume : Measure (Space d)).real (ball 0 1) * A) := by
        rw [hTime]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDreal hA)
          (Real.rpow_nonneg hR.le _)
      _ = _ := by
        rw [show R ^ (2 * s) * (R ^ (d : ℝ) * volume.real (ball (0 : Space d) 1) * A) =
          A * volume.real (ball (0 : Space d) 1) * (R ^ (d : ℝ) * R ^ (2 * s)) by ring,
          ← Real.rpow_add hR]
  have hMass := integral_mono_ae hInt hConstInt hWbound
  exact hMass.trans hMassConst

/-- Sharp local height on the actual normalized cap gives the exact initial
Morrey excess bound, uniformly for closure centers and including strict
interior centers. The ordinary initial theorem supplies weighted
integrability; the sharp tail lemma supplies the shifted-tail budget. -/
theorem boundary_harnack_sharp_morrey_initial_excess_exists
    {d : ℕ} (hd : 0 < d) {s α σ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hα : α ∈ Ioo 0 1)
    (hσ : 0 < σ) (hσs : σ < s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ (t₀ : ℝ) (x₀ : Space d),
        x₀ ∈ closure Ω ∩ ball (0 : Space d) (1 / 8) →
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ (u : SpaceTime d → ℝ) (A M : ℝ), 0 ≤ A → 0 ≤ M →
        let I := backwardInterval s t₀ R
        let D := Ω ∩ ball x₀ R
        let _b := max R (boundaryDistance Ω x₀)
        AEStronglyMeasurable u (volume.restrict (I ×ˢ univ)) →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        (∀ᵐ z ∂volume.restrict (I ×ˢ ball (0 : Space d) (1 / 2)),
          |u z| ≤ A * boundaryDistance Ω z.2 ^ s) →
        IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s)
          (I ×ˢ D) volume ∧
        modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u < ∞ ∧
        morreyExcess s σ Ω t₀ x₀ R u ≤ C * (A + M) * R ^ ((d : ℝ) + 2 * s) := by
  have hσ2s : σ < 2 * s := by linarith
  obtain ⟨Cinit, Rinit, hCinit, hRinit, hInitial⟩ :=
    morrey_initial_excess_le_of_local_height_exists hd hs hs₁ hα hσ2s hΩ hΩc
  obtain ⟨Ctail, hCtail, hTail⟩ :=
    boundary_harnack_sharp_modified_tail_bound_exists hd hs hσs
  let C := (volume : Measure (Space d)).real (ball 0 1) + Ctail
  let R₀ := min Rinit (1 / 8)
  have hC : 0 < C := by dsimp [C]; positivity
  have hR₀ : 0 < R₀ := lt_min hRinit (by norm_num)
  refine ⟨C, R₀, hC, hR₀, ?_⟩
  intro t₀ x₀ hx₀ R hR hR₀R u A M hA hM I D b hu hGlobal hHeight
  have hx₀ball : x₀ ∈ ball (0 : Space d) (1 / 8) := hx₀.2
  have hx₀half : x₀ ∈ ball (0 : Space d) (1 / 2) :=
    ball_subset_ball (by norm_num) hx₀ball
  have hRinitR : R ≤ Rinit := hR₀R.trans (min_le_left _ _)
  have hRsmall : R ≤ 1 / 8 := hR₀R.trans (min_le_right _ _)
  have hInitData := hInitial t₀ x₀ hx₀half R hR hRinitR u M hM hu hGlobal
  have hMass := sharp_morrey_local_weighted_mass_le hd hs t₀ x₀ R A
    hx₀ball hR hRsmall hA u hInitData.1 hHeight
  have hLocalSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := ball (0 : Space d) (1 / 2)) hHeight
  have hGlobalSlices := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := ball (0 : Space d) 1) hGlobal
  let T := Ctail * (A + M) * b ^ s
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTailAE : ∀ᵐ t ∂volume.restrict I,
      modifiedTail s σ (ball 0 1) (R / 128) x₀ u t ≤ ENNReal.ofReal T := by
    filter_upwards [hLocalSlices, hGlobalSlices] with t hLoc hGlob
    have h := hTail Ω x₀ R A M hx₀ball hR hA hM u t (hLoc) (hGlob)
    simpa only [T] using h
  have hTailNorm :=
    (modifiedTailTimeNorm_top_le_iff_ae s σ (R / 128) I (ball 0 1) x₀ u hu
      (ENNReal.ofReal T)).2 hTailAE
  have hTailFinite : modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u < ∞ :=
    hTailNorm.trans_lt ENNReal.ofReal_lt_top
  have hb : 0 < b := hR.trans_le (le_max_left R _)
  have hTailReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hTailNorm
  rw [ENNReal.toReal_ofReal hT] at hTailReal
  have hWeightedTail : b ^ (-s) * R ^ ((d : ℝ) + 2 * s) *
      (modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u).toReal ≤
      Ctail * (A + M) * R ^ ((d : ℝ) + 2 * s) := by
    calc
      _ ≤ b ^ (-s) * R ^ ((d : ℝ) + 2 * s) *
          (Ctail * (A + M) * b ^ s) :=
        mul_le_mul_of_nonneg_left hTailReal (by positivity)
      _ = Ctail * (A + M) * R ^ ((d : ℝ) + 2 * s) := by
        calc
          _ = Ctail * (A + M) * R ^ ((d : ℝ) + 2 * s) * (b ^ (-s) * b ^ s) := by ring
          _ = _ := by rw [← Real.rpow_add hb, neg_add_cancel, Real.rpow_zero, mul_one]
  refine ⟨hInitData.1, hTailFinite, ?_⟩
  unfold morreyExcess
  change (∫ z in I ×ˢ D, |u z| / boundaryDistance Ω z.2 ^ s) +
      b ^ (-s) * R ^ ((d : ℝ) + 2 * s) *
        (modifiedTailTimeNorm ∞ I s σ (ball 0 1) (R / 128) x₀ u).toReal ≤ _
  calc
    _ ≤ A * (volume : Measure (Space d)).real (ball 0 1) *
          R ^ ((d : ℝ) + 2 * s) +
        Ctail * (A + M) * R ^ ((d : ℝ) + 2 * s) :=
      add_le_add hMass hWeightedTail
    _ ≤ (A + M) * (volume : Measure (Space d)).real (ball 0 1) *
          R ^ ((d : ℝ) + 2 * s) + Ctail * (A + M) * R ^ ((d : ℝ) + 2 * s) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM) ENNReal.toReal_nonneg)
        (Real.rpow_nonneg hR.le _)) le_rfl
    _ = _ := by dsimp only [C]; ring

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
