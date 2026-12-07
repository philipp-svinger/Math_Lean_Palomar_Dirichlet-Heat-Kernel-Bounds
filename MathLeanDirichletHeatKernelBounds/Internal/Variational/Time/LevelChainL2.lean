/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.ConvexChainL2
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.LevelPotential

/-! Nonnegative shifted levels in the actual zero-exterior weak time chain
rule. The constant level is used through a zero-preserving scalar contraction;
it is never treated as a global L² function. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped Topology Interval

/-- Expose the level contraction before applying generic composition APIs. -/
theorem hsZero_levelPositivePart_eq_comp {d : ℕ} (s : ℝ) (D : Set (Space d))
    {k : ℝ} (hk : 0 ≤ k) :
    (fun v : HsZero d s D => HsZero.levelPositivePart s D v hk) =
      (fun v => HsZero.comp_lipschitz s D v (levelPositivePart_lipschitz k)
        (levelPositivePart_zero hk)) := rfl

/-- The level map is continuous in the full energy norm. -/
theorem hsZero_levelPositivePart_continuous {d : ℕ} (s : ℝ) (D : Set (Space d))
    {k : ℝ} (hk : 0 ≤ k) :
    Continuous (fun v : HsZero d s D => HsZero.levelPositivePart s D v hk) := by
  rw [hsZero_levelPositivePart_eq_comp]
  exact hsZero_comp_lipschitz_continuous s D (levelPositivePart_lipschitz k)
    (levelPositivePart_zero hk)

/-- The level map decreases the norm of each individual energy element. -/
theorem hsZero_levelPositivePart_norm_le {d : ℕ} (s : ℝ) (D : Set (Space d))
    {k : ℝ} (hk : 0 ≤ k) (v : HsZero d s D) :
    ‖HsZero.levelPositivePart s D v hk‖ ≤ ‖v‖ :=
  hsZero_comp_lipschitz_norm_le s D (levelPositivePart_lipschitz k)
    (levelPositivePart_zero hk) v

/-- Compatibility of the actual level test and the canonical domain pivot. -/
theorem energyTriple_inclusion_levelPositivePart {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    {k : ℝ} (hk : 0 ≤ k) (v : HsZero d s D) :
    (energyTriple hd s hs0 hs1 D hD).inclusion (HsZero.levelPositivePart s D v hk) =
      levelPositivePartL2 hk ((energyTriple hd s hs0 hs1 D hD).inclusion v) :=
  (energyTriple_inclusion_apply hd s hs0 hs1 D hD (HsZero.levelPositivePart s D v hk)).trans
    ((hsZero_levelPositivePart_toL2Domain s D v hk).trans
      (congrArg (levelPositivePartL2 hk)
        (energyTriple_inclusion_apply hd s hs0 hs1 D hD v).symm))

/-- The literal level dual pairing is integrable, without differentiating
the original path in the pivot space. -/
theorem energy_levelPositivePart_pair_integrable {d : ℕ}
    (s : ℝ) (D : Set (Space d)) {k : ℝ} (hk : 0 ≤ k)
    {μ : Measure ℝ} (u : Lp (HsZero d s D) 2 μ)
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 μ) :
    Integrable (fun t => g t (HsZero.levelPositivePart s D (u t) hk)) μ :=
  normDecreasingComposition_pair_integrable
    (fun v => HsZero.levelPositivePart s D v hk)
    (hsZero_levelPositivePart_continuous s D hk)
    (hsZero_levelPositivePart_norm_le s D hk) u g

/-- The weak shifted-level identity on every admissible closed subinterval,
with the genuine trace at both endpoints and only an L² dual derivative. -/
theorem energy_levelPositivePart_chain_rule {d : ℕ} (hd : 0 < d)
    (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (D : Set (Space d)) (hD : IsOpen D)
    {k : ℝ} (hk : 0 ≤ k) (a b : ℝ) (hab : a < b)
    (u : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (g : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (hw : HasEnergyTimeDerivative (energyTriple hd s hs0 hs1 D hD) (Ioo a b) u g)
    (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b) (hrt : r ≤ t) :
    (∫ τ in r..t, g τ (HsZero.levelPositivePart s D (u τ) hk)) =
      (1 / 2 : ℝ) * ‖levelPositivePartL2 hk
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ t)‖ ^ 2 -
      (1 / 2 : ℝ) * ‖levelPositivePartL2 hk
        (energyTraceRep (energyTriple hd s hs0 hs1 D hD) a b hab ⟨(u, g), hw⟩ r)‖ ^ 2 := by
  have hi := energy_potential_chain_rule (energyTriple hd s hs0 hs1 D hD)
    (fun v => HsZero.levelPositivePart s D v hk)
    (hsZero_levelPositivePart_continuous s D hk)
    (hsZero_levelPositivePart_norm_le s D hk)
    (levelPositivePartL2 hk) (levelPositivePartPotential hk)
    (contDiff_levelPositivePartPotential hk).continuous
    (hasFDerivAt_levelPositivePartPotential hk)
    (energyTriple_inclusion_levelPositivePart hd s hs0 hs1 D hD hk)
    a b hab u g hw r t hr ht hrt
  simpa only [levelPositivePartPotential] using hi

end MathLeanDirichletHeatKernelBounds.Internal.Variational
