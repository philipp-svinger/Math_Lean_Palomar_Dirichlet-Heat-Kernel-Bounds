/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ForcedStationaryDilation
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.LocalEnergyPairing
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ZeroExteriorEnergy

/-! Positive dilation of a forced weak equation for a raw profile with one
regional Sobolev buffer. -/

@[expose] public section

namespace MathLeanDirichletHeatKernelBounds.Internal

open MeasureTheory Filter Set Metric
open scoped ENNReal

/-- Positive dilation transports the forced stationary equation for a raw
profile with local energy on one buffer `D ⊂⊂ U`. Pair integrability follows
from that buffer and the finite weighted tail; global continuity and global
Sobolev energy are not assumed. -/
theorem rough_natural_stationary_dilation_forced_equation
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (K₀ : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s lower upper (fun _ : ℝ => K₀))
    (D U : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hclosure : closure D ⊆ U)
    (u : Space d → ℝ) (huMeas : AEMeasurable u (volume : Measure (Space d)))
    (huLocal : MemLocalEnergy s D U u) (huTail : weightedTailNorm s u < ⊤)
    (R : ℝ) (hR : 0 < R)
    (f : Space d → ℝ) (hf : MemLp f ⊤ (volume.restrict D))
    (hEq : ∀ p : HsZero d s D,
      energyForm (fun _ : ℝ => K₀) 0 u (Hs.toL2 s (p : Hs d s)) =
        ∫ x in D, f x * (Hs.toL2 s (p : Hs d s)) x) :
    let O := LinearIsometryEquiv.refl ℝ (Space d)
    let S := spatialAffine (0 : Space d) R hR O
    let Kᵣ : Space d → Space d → ℝ≥0∞ := fun x y =>
      ENNReal.ofReal (R ^ ((d : ℝ) + 2 * s)) * K₀ (S x) (S y)
    let v : Space d → ℝ := fun x => u (S x)
    ∀ q : HsZero d s (S ⁻¹' D),
      let w : Space d → ℝ := Hs.toL2 s (q : Hs d s)
      IntegrableOn (fun x => (R ^ (2 * s) * f (S x)) * w x) (S ⁻¹' D) ∧
        energyForm (fun _ : ℝ => Kᵣ) 0 v w =
          ∫ x in S ⁻¹' D, (R ^ (2 * s) * f (S x)) * w x := by
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  apply stationary_dilation_forced_equation_of_integrable K₀ u R hR D hD.measurableSet
    _ f (hf.mono_exponent (p := 2) (by simp)) hEq
  intro p
  obtain ⟨δ, hδ, hsep⟩ := Variational.publicBuffer_separation hDb hU hclosure
  exact localEnergy_testPair_integrable hd hs hK hlower hupper 0 D U hDb
    hD.measurableSet hU.measurableSet hclosure δ hδ hsep u _ huLocal
    huMeas.restrict huTail (Hs.memHs_rep s (p : Hs d s)) (HsZero.exterior_ae_zero s D p)

end MathLeanDirichletHeatKernelBounds.Internal
