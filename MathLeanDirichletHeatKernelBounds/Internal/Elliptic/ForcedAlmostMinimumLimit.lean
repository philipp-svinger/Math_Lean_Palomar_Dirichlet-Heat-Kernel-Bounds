/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.InteractionForcedVariation
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedL2WeakCompactness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.QuadraticPerturbationLimit
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyFormOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Fixed-domain first variations of actual forced almost minima.

Energy convergence against every zero-exterior test is an explicit external
input to this helper. This file neither extracts kernels/functions nor proves
that convergence. The literal unhalved active energy gives `4 * energyForm`,
and the forcing coefficient is arbitrary throughout. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- Competitor inequalities, weak L² convergence of the forcing, and convergence of the energy
increments give the limiting first variation. Ellipticity controls the quadratic term. -/
theorem forced_almost_minimum_firstVariation_limit
    {d : ℕ} {s lower upper : ℝ} {D : Set (Space d)}
    (hd : 0 < d) (hD : MeasurableSet D)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (g : ℕ → InteractionLift d s D) (u : Space d → ℝ) (Kinf : Kernel d)
    (f : ℕ → Lp ℝ 2 (volume.restrict D))
    (fInf : Lp ℝ 2 (volume.restrict D))
    (hweak : ∀ ℓ : Lp ℝ 2 (volume.restrict D) →L[ℝ] ℝ,
      Tendsto (fun n => ℓ (f n)) atTop (𝓝 (ℓ fInf)))
    (κ : ℝ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hmin : ∀ n, ∀ z : HsZero d s D,
      ((∫ p in (Dᶜ ×ˢ Dᶜ)ᶜ,
          energyIntegrand (fun _ : ℝ => Kn n) 0 (g n) (g n) p) -
        κ * ∫ x in D, f n x * g n x) ≤
      ((∫ p in (Dᶜ ×ˢ Dᶜ)ᶜ, energyIntegrand (fun _ : ℝ => Kn n) 0
          (fun x => g n x + Hs.toL2 s (z : Hs d s) x)
          (fun x => g n x + Hs.toL2 s (z : Hs d s) x) p) -
        κ * ∫ x in D, f n x * (g n x + Hs.toL2 s (z : Hs d s) x)) + ε n)
    (henergy : ∀ w : HsZero d s D,
      Tendsto (fun n => energyForm (fun _ : ℝ => Kn n) 0 (g n)
        (Hs.toL2 s (w : Hs d s))) atTop
        (𝓝 (energyForm Kinf 0 u (Hs.toL2 s (w : Hs d s))))) :
    ∀ w : HsZero d s D,
      (∀ n, Integrable (fun x => f n x * Hs.toL2 s (w : Hs d s) x)
        (volume.restrict D)) ∧
      Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
        (volume.restrict D) ∧
      4 * energyForm Kinf 0 u (Hs.toL2 s (w : Hs d s)) =
        κ * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := by
  intro w
  have hw : MemLp (Hs.toL2 s (w : Hs d s) : Space d → ℝ) 2
      (volume.restrict D) :=
    (Hs.memHs_rep s (w : Hs d s)).1.mono_measure Measure.restrict_le_self
  have hforcing :
      (∀ n, Integrable (fun x => f n x * Hs.toL2 s (w : Hs d s) x)
        (volume.restrict D)) ∧
      Integrable (fun x => fInf x * Hs.toL2 s (w : Hs d s) x)
        (volume.restrict D) ∧
      Tendsto (fun n => ∫ x in D, f n x * Hs.toL2 s (w : Hs d s) x) atTop
        (𝓝 (∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x)) := by
    simpa only [Real.inner_apply, mul_comm] using
      weakL2_testIntegral_convergence (volume.restrict D) hweak
        (Hs.toL2 s (w : Hs d s)) hw
  -- This coefficient is fixed before the sequence index is introduced.
  let C : ℝ := 2 * ((upper / 2) * ‖(w : Hs d s)‖ * ‖(w : Hs d s)‖)
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg
        (div_nonneg (hlower.le.trans hupper) (by norm_num)) (norm_nonneg _))
        (norm_nonneg _))
  have hquad : ∀ n,
      2 * hsEnergyForm (fun _ : ℝ => Kn n) 0 (w : Hs d s) (w : Hs d s) ≤ C := by
    intro n
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans
        (hsEnergyForm_norm_bound hd (hK n) hlower hupper 0
          (w : Hs d s) (w : Hs d s))) (by norm_num)
  have hvariation (n : ℕ) (c : ℝ) :
      0 ≤ 2 * c * (2 * energyForm (fun _ : ℝ => Kn n) 0 (g n)
          (Hs.toL2 s (w : Hs d s))) +
        c ^ 2 * (2 * hsEnergyForm (fun _ : ℝ => Kn n) 0
          (w : Hs d s) (w : Hs d s)) -
        κ * c * (∫ x in D, f n x * Hs.toL2 s (w : Hs d s) x) + ε n := by
    have h := interactionLift_forced_variation_nonneg_of_almost_minimum
      hd (hK n) hlower hupper 0 D hD (g n) (f n) (Lp.memLp (f n))
      κ (ε n) (hmin n) w c
    convert h using 1
    ring
  have hlimit := quadratic_firstVariation_limit
    (fun n => 2 * energyForm (fun _ : ℝ => Kn n) 0 (g n)
      (Hs.toL2 s (w : Hs d s)))
    (fun n => 2 * hsEnergyForm (fun _ : ℝ => Kn n) 0
      (w : Hs d s) (w : Hs d s))
    (fun n => ∫ x in D, f n x * Hs.toL2 s (w : Hs d s) x) ε
    (2 * energyForm Kinf 0 u (Hs.toL2 s (w : Hs d s)))
    (∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x) C κ hC
    ((henergy w).const_mul 2) hforcing.2.2 hε hquad hvariation
  refine ⟨hforcing.1, hforcing.2.1, ?_⟩
  calc
    4 * energyForm Kinf 0 u (Hs.toL2 s (w : Hs d s)) =
        2 * (2 * energyForm Kinf 0 u (Hs.toL2 s (w : Hs d s))) := by ring
    _ = κ * ∫ x in D, fInf x * Hs.toL2 s (w : Hs d s) x := hlimit

end MathLeanDirichletHeatKernelBounds.Internal
