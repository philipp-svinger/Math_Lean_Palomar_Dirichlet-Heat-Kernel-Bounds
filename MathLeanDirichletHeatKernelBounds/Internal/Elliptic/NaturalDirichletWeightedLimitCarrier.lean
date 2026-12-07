/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.NaturalDirichletSignedUniformEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyFatou
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.Tails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual local Dirichlet energy of a strongly weighted convergent limit.
No global pointwise growth or input uniform energy/tail budget is needed.
The actual weighted convergence may be supplied by local convergence and
PDE-derived exterior tail tightness. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open MeasureTheory Set Filter Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology

private theorem ndwlc_eventual_tail_budget
    {d : ℕ} (s : ℝ) (un : ℕ → Space d → ℝ) (v : Space d → ℝ)
    (hu : ∀ n, AEMeasurable (un n) volume) (hv : AEMeasurable v volume)
    (htail : ∀ n, weightedTailNorm s (un n) < ⊤)
    (hstrong : Tendsto (fun n => weightedTailNorm s (fun x => un n x - v x))
      atTop (𝓝 0)) :
    weightedTailNorm s v < ⊤ ∧
      ∃ T : ℝ≥0∞, T < ⊤ ∧ ∀ᶠ n : ℕ in atTop, weightedTailNorm s (un n) ≤ T := by
  have hsmall : ∀ᶠ n : ℕ in atTop,
      weightedTailNorm s (fun x => un n x - v x) ≤ 1 :=
    (ENNReal.tendsto_nhds_zero.mp hstrong) 1 (by norm_num)
  have hdelta (n : ℕ) : AEMeasurable (fun x => un n x - v x) volume :=
    (hu n).sub hv
  obtain ⟨n0, hn0⟩ := hsmall.exists
  have hneg : weightedTailNorm s (fun x => -(un n0 x - v x)) =
      weightedTailNorm s (fun x => un n0 x - v x) := by
    simp only [weightedTailNorm, abs_neg]
  have hsum := weightedTailNorm_add_le_ae s (hu n0) (hdelta n0).neg
  have hfun : (fun x => un n0 x + -(un n0 x - v x)) = v := by
    funext x
    ring
  change weightedTailNorm s (fun x => un n0 x + -(un n0 x - v x)) ≤
    weightedTailNorm s (un n0) +
      weightedTailNorm s (fun x => -(un n0 x - v x)) at hsum
  rw [hfun, hneg] at hsum
  have hvfinite : weightedTailNorm s v < ⊤ :=
    hsum.trans_lt (ENNReal.add_lt_top.mpr
      ⟨htail n0, hn0.trans_lt (by norm_num)⟩)
  refine ⟨hvfinite, weightedTailNorm s v + 1,
    ENNReal.add_lt_top.mpr ⟨hvfinite, by norm_num⟩, ?_⟩
  filter_upwards [hsmall] with n hn
  have htriangle := weightedTailNorm_add_le_ae s hv (hdelta n)
  have heq : (fun x => v x + (un n x - v x)) = un n := by
    funext x
    ring
  rw [heq] at htriangle
  exact htriangle.trans (add_le_add le_rfl hn)

/-- Strong convergence in the actual weighted norm, eventual local boundedness,
and actual eventual local Dirichlet equations derive the limit's finite linear
tail and every regional energy carrier. No limit carrier, global growth,
uniform energy budget, or uniform tail bound is an input. -/
theorem natural_dirichlet_limit_memLocalEnergy_of_weighted_convergence
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Omega : ℕ → Set (Space d)) (hOmega : ∀ n, IsOpen (Omega n))
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (un : ℕ → Space d → ℝ) (hcont : ∀ n, Continuous (un n))
    (hlocal : ∀ n R, 0 < R →
      MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) (un n))
    (htail : ∀ n, weightedTailNorm s (un n) < ⊤)
    (hDirichlet : ∀ R : ℝ, 0 < R → ∀ᶠ n : ℕ in atTop,
      (∀ x ∈ ball (0 : Space d) (2 * R) \ Omega n, un n x = 0) ∧
      (∀ p : HsZero d s (Omega n ∩ ball (0 : Space d) (2 * R)),
        energyForm (fun _ : ℝ => Kn n) 0 (un n)
          (Hs.toL2 s (p : Hs d s)) = 0))
    (hbound : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x ∈ ball (0 : Space d) R, |un n x| ≤ M)
    (v : Space d → ℝ) (hv : AEMeasurable v volume)
    (hconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => un n x) atTop (𝓝 (v x)))
    (hstrong : Tendsto (fun n => weightedTailNorm s (fun x => un n x - v x))
      atTop (𝓝 0)) :
    weightedTailNorm s v < ⊤ ∧
      ∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v := by
  obtain ⟨hvTail, Tinf, hTinf, hTailEventually⟩ :=
    ndwlc_eventual_tail_budget s un v
      (fun n => (hcont n).measurable.aemeasurable) hv htail hstrong
  let Treal : ℝ := Tinf.toReal
  have hTreal : 0 ≤ Treal := ENNReal.toReal_nonneg
  refine ⟨hvTail, ?_⟩
  intro R hR
  obtain ⟨CE, hCE, hEnergyProducer⟩ :=
    natural_dirichlet_signed_uniform_regional_energy_bound_exists
      hd hs0 hs1 hlower hupper R hR
  obtain ⟨M, hM, hMEventually⟩ := hbound (4 * R) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((hDirichlet R hR).and hMEventually).and hTailEventually)
  let f : ℕ → Space d → ℝ := fun n => un (n + N)
  have hAfter (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hfconv : ∀ᵐ x ∂(volume : Measure (Space d)),
      Tendsto (fun n => f n x) atTop (𝓝 (v x)) := by
    filter_upwards [hconv] with x hx
    simpa only [f, Function.comp_def] using hx.comp (Filter.tendsto_add_atTop_nat N)
  let Bref : ℝ≥0∞ := ENNReal.ofReal (CE * (M ^ 2 + Treal ^ 2))
  have hBref : Bref < ⊤ := ENNReal.ofReal_lt_top
  let Lref : ℝ≥0∞ := eLpNorm (fun _ : Space d => M) 2
    ((volume : Measure (Space d)).restrict (ball (0 : Space d) R))
  let : IsFiniteMeasure
      ((volume : Measure (Space d)).restrict (ball (0 : Space d) R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_ne_top
  have hLref : Lref < ⊤ := by
    dsimp only [Lref]
    exact (memLp_const M).eLpNorm_lt_top
  have hEnergyBound (n : ℕ) :
      fractionalEnergy s (ball (0 : Space d) R) (ball 0 R) (f n) ≤ Bref := by
    have hTailReal : (weightedTailNorm s (un (n + N))).toReal ≤ Treal :=
      ENNReal.toReal_mono hTinf.ne (hAfter n).2
    have hEn := hEnergyProducer (Omega (n + N)) (hOmega (n + N))
      (Kn (n + N)) (hK (n + N)) (un (n + N)) (hcont (n + N))
      (hAfter n).1.1.1 (hlocal (n + N)) (htail (n + N)) (hAfter n).1.1.2
      M Treal hM hTreal (hAfter n).1.2 hTailReal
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
    simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using (hAfter n).1.2 x hx4
  have hTailBound (n : ℕ) : weightedTailNorm s (f n) ≤ Tinf := (hAfter n).2
  have hLimit := memLocalEnergy_of_ae_tendsto_of_uniform_budgets
    s (ball (0 : Space d) R) (ball 0 R) f v
    (fun n => (hcont (n + N)).measurable.aemeasurable) hv hfconv
    Bref Lref Tinf hEnergyBound hL2Bound hTailBound hBref hLref hTinf
  exact hLimit.1

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
