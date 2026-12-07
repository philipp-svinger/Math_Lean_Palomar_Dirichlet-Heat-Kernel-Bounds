/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalDirichletSignedUniformEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyFatou
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Natural local energy of signed limits with eventual local Dirichlet
 equations and one common subcritical growth bound. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

variable {d : ℕ}

private theorem ndlc_common_growth_tail_budget
    (hd : 0 < d) {s β Cg : ℝ} (hs : 0 < s)
    (hβ0 : 0 ≤ β) (hβ : β < 2 * s) (hCg : 0 ≤ Cg)
    (un : ℕ → Space d → ℝ)
    (hgrowth : ∀ n x, |un n x| ≤ Cg * (1 + ‖x‖) ^ β) :
    ∃ T : ℝ≥0∞, T < ⊤ ∧ ∀ n, weightedTailNorm s (un n) ≤ T := by
  let φ : Space d → ℝ := fun x => (1 + ‖x‖) ^ β
  have hφcont : Continuous φ := by
    dsimp [φ]
    fun_prop
  have hφmeas : AEMeasurable φ (volume : Measure (Space d)) :=
    hφcont.measurable.aemeasurable
  have hφnonneg (x : Space d) : 0 ≤ φ x :=
    Real.rpow_nonneg (by positivity) _
  have hφgrowth : ∀ᵐ x ∂(volume : Measure (Space d)),
      |φ x| ≤ (1 : ℝ) * (1 + ‖x‖) ^ β := by
    filter_upwards [] with x
    simpa only [abs_of_nonneg (hφnonneg x), one_mul] using (le_rfl : φ x ≤ φ x)
  have hφfinite := weightedTailNorm_lt_top_of_ae_subcritical_growth
    hd s β 1 hs hβ0 hβ (by norm_num) hφmeas hφgrowth
  let T : ℝ≥0∞ := ENNReal.ofReal Cg * weightedTailNorm s φ
  have hTfinite : T < ⊤ := by
    dsimp [T]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφfinite
  refine ⟨T, hTfinite, ?_⟩
  intro n
  unfold weightedTailNorm
  calc
    (∫⁻ x, ENNReal.ofReal
        (|un n x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))) ≤
      ∫⁻ x, ENNReal.ofReal Cg * ENNReal.ofReal
        (|φ x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
      apply lintegral_mono_ae
      filter_upwards [] with x
      have hden : 0 < (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hratio :
          |un n x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) ≤
            Cg * (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
        calc
          _ ≤ (Cg * φ x) / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s) :=
            div_le_div_of_nonneg_right (hgrowth n x) hden.le
          _ = _ := by rw [mul_div_assoc]
      calc
        _ ≤ ENNReal.ofReal
            (Cg * (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s))) :=
          ENNReal.ofReal_le_ofReal hratio
        _ = ENNReal.ofReal Cg * ENNReal.ofReal
            (φ x / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := ENNReal.ofReal_mul hCg
        _ = ENNReal.ofReal Cg * ENNReal.ofReal
            (|φ x| / (1 + ‖x‖) ^ ((d : ℝ) + 2 * s)) := by
          rw [abs_of_nonneg (hφnonneg x)]
    _ = T := by
      dsimp [T]
      rw [weightedTailNorm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Eventual local signed Dirichlet equations and common subcritical growth
produce the genuine natural local-energy carrier of an AE pointwise limit.
The time-independent domains may vary, and their equations are only eventual
at each fixed radius. No energy or tail budget is an input. -/
theorem natural_dirichlet_limit_memLocalEnergy_of_eventual_equations_and_common_growth
    (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Omega : ℕ → Set (Space d)) (hOmega : ∀ n, IsOpen (Omega n))
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (un : ℕ → Space d → ℝ)
    (hcont : ∀ n, Continuous (un n))
    (hlocal : ∀ n R, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) (un n))
    (hDirichlet : ∀ R : ℝ, 0 < R → ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ ball (0 : Space d) (2 * R) \ Omega n, un n x = 0) ∧
      (∀ p : HsZero d s (Omega n ∩ ball (0 : Space d) (2 * R)),
        energyForm (fun _ : ℝ => Kn n) 0 (un n)
          (Hs.toL2 s (p : Hs d s)) = 0))
    (β Cg : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 2 * s) (hCg : 0 ≤ Cg)
    (hgrowth : ∀ n x, |un n x| ≤ Cg * (1 + ‖x‖) ^ β)
    (v : Space d → ℝ) (hv : AEMeasurable v (volume : Measure (Space d)))
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => un n x) atTop (𝓝 (v x))) :
    weightedTailNorm s v < ⊤ ∧
      ∀ R : ℝ, 0 < R →
        MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v := by
  obtain ⟨Tinf, hTinf, hTailUniform⟩ :=
    ndlc_common_growth_tail_budget hd hs0 hβ0 hβ hCg un hgrowth
  let Treal : ℝ := Tinf.toReal
  have hTreal : 0 ≤ Treal := by
    dsimp only [Treal]
    exact ENNReal.toReal_nonneg
  have hTailReal (n : ℕ) :
      (weightedTailNorm s (un n)).toReal ≤ Treal := by
    dsimp only [Treal]
    exact ENNReal.toReal_mono hTinf.ne (hTailUniform n)
  have hAt (R : ℝ) (hR : 0 < R) :
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v ∧
        weightedTailNorm s v < ⊤ := by
    obtain ⟨CE, hCE, hEnergyProducer⟩ :=
      natural_dirichlet_signed_uniform_regional_energy_bound_exists
        hd hs0 hs1 hlower hupper R hR
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hDirichlet R hR)
    let f : ℕ → Space d → ℝ := fun n => un (n + N)
    have hAfter (n : ℕ) :
        (∀ x ∈ ball (0 : Space d) (2 * R) \ Omega (n + N), un (n + N) x = 0) ∧
        (∀ p : HsZero d s (Omega (n + N) ∩ ball (0 : Space d) (2 * R)),
          energyForm (fun _ : ℝ => Kn (n + N)) 0 (un (n + N))
            (Hs.toL2 s (p : Hs d s)) = 0) :=
      hN (n + N) (Nat.le_add_left N n)
    have hfconv : ∀ᵐ x ∂(volume : Measure (Space d)),
        Tendsto (fun n => f n x) atTop (𝓝 (v x)) := by
      filter_upwards [hconv] with x hx
      simpa only [f, Function.comp_def] using hx.comp (Filter.tendsto_add_atTop_nat N)
    let MR : ℝ := Cg * (1 + 4 * R) ^ β
    have hMR : 0 ≤ MR := by dsimp only [MR]; positivity
    have hMbound (n : ℕ) :
        ∀ x ∈ ball (0 : Space d) (4 * R), |un n x| ≤ MR := by
      intro x hx
      have hxnorm : ‖x‖ < 4 * R := by
        simpa only [mem_ball, dist_zero_right] using hx
      have hpow : (1 + ‖x‖) ^ β ≤ (1 + 4 * R) ^ β :=
        Real.rpow_le_rpow (by positivity) (by linarith) hβ0
      calc
        |un n x| ≤ Cg * (1 + ‖x‖) ^ β := hgrowth n x
        _ ≤ Cg * (1 + 4 * R) ^ β :=
          mul_le_mul_of_nonneg_left hpow hCg
        _ = MR := rfl
    let Bref : ℝ≥0∞ := ENNReal.ofReal (CE * (MR ^ 2 + Treal ^ 2))
    have hBref : Bref < ⊤ := ENNReal.ofReal_lt_top
    let Lref : ℝ≥0∞ := eLpNorm (fun _ : Space d => MR) 2
      ((volume : Measure (Space d)).restrict (ball (0 : Space d) R))
    let : IsFiniteMeasure
        ((volume : Measure (Space d)).restrict (ball (0 : Space d) R)) :=
      isFiniteMeasure_restrict.mpr measure_ball_ne_top
    have hLref : Lref < ⊤ := by
      dsimp only [Lref]
      exact (memLp_const MR).eLpNorm_lt_top
    have hEnergyBound (n : ℕ) :
        fractionalEnergy s (ball (0 : Space d) R) (ball 0 R) (f n) ≤ Bref := by
      have hEn := hEnergyProducer (Omega (n + N)) (hOmega (n + N))
        (Kn (n + N)) (hK (n + N)) (un (n + N)) (hcont (n + N))
        (hAfter n).1 (hlocal (n + N))
        (lt_of_le_of_lt (hTailUniform (n + N)) hTinf) (hAfter n).2
        MR Treal hMR hTreal (hMbound (n + N)) (hTailReal (n + N))
      calc
        fractionalEnergy s (ball (0 : Space d) R) (ball 0 R) (f n) =
            ENNReal.ofReal
              (fractionalEnergy s (ball (0 : Space d) R) (ball 0 R) (un (n + N))).toReal :=
          (ENNReal.ofReal_toReal hEn.1.ne).symm
        _ ≤ Bref := ENNReal.ofReal_le_ofReal hEn.2
    have hL2Bound (n : ℕ) :
        eLpNorm (f n) 2
          ((volume : Measure (Space d)).restrict (ball (0 : Space d) R)) ≤ Lref := by
      dsimp only [Lref]
      apply eLpNorm_mono_ae_real
        (((hcont (n + N)).measurable.aemeasurable.restrict).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      have hx4 : x ∈ ball (0 : Space d) (4 * R) :=
        ball_subset_ball (by linarith only [hR] : R ≤ 4 * R) hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg hMR] using hMbound (n + N) x hx4
    have hTailBound (n : ℕ) : weightedTailNorm s (f n) ≤ Tinf := hTailUniform (n + N)
    have hLimit := memLocalEnergy_of_ae_tendsto_of_uniform_budgets
      s (ball (0 : Space d) R) (ball 0 R) f v
      (fun n => (hcont (n + N)).measurable.aemeasurable) hv hfconv
      Bref Lref Tinf hEnergyBound hL2Bound hTailBound hBref hLref hTinf
    exact ⟨hLimit.1, hLimit.2.2.2.2⟩
  have hAtOne := hAt 1 (by norm_num)
  refine ⟨hAtOne.2, ?_⟩
  intro R hR
  exact (hAt R hR).1

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
