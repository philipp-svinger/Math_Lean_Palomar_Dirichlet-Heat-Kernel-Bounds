/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Energy.EnergyTruncation

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.EnergyTruncation

open MeasureTheory

/-- The legal positive-part test is represented in `HsZero`, and its elliptic
form is controlled under the actual zero-exterior and kernel hypotheses. -/
theorem zeroExterior_positivePart_form {d : ℕ} (hd : 0 < d)
    {s «λ» Λ : ℝ} {K : Kernel d} {D : Set (Space d)}
    (hK : IsEllipticKernel s «λ» Λ K) (hlambda : 0 < «λ»)
    (hLambda : «λ» ≤ Λ) (t : ℝ) (u : HsZero d s D) :
    ∃ p : HsZero d s D,
      (Hs.toL2 s (p : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (positivePart ∘ (Hs.toL2 s (u : Hs d s) : Space d → ℝ)) ∧
      energyForm K t
          (positivePart ∘ (Hs.toL2 s (u : Hs d s) : Space d → ℝ))
          (positivePart ∘ (Hs.toL2 s (u : Hs d s) : Space d → ℝ)) ≤
        energyForm K t (Hs.toL2 s (u : Hs d s))
          (positivePart ∘ (Hs.toL2 s (u : Hs d s) : Space d → ℝ)) := by
  let v : Space d → ℝ := Hs.toL2 s (u : Hs d s)
  have hv : MemHs s v := Hs.memHs_rep s (u : Hs d s)
  have hp : MemHs s (positivePart ∘ v) := hv.positivePart s
  refine ⟨HsZero.positivePart s D u, ?_, ?_⟩
  · change (Hs.toL2 s (Hs.ofMemHs s (positivePart ∘ v) hp) : Space d → ℝ) =ᵐ[volume]
      (positivePart ∘ v)
    exact Hs.ofMemHs_ae s (positivePart ∘ v) hp
  · exact energyForm_positivePart_le hd hK hlambda hLambda t v hv

end MathLeanDirichletHeatKernelBounds.Internal.EnergyTruncation
