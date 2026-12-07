/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.CauchyDiracFromDomination
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceShiftDensity

/-! The terminal Dirac trace of the Cauchy kernel at an arbitrary physical time. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped Topology

/-- At each real terminal time and each spatial pole, the Cauchy row
converges weakly to the Dirac mass against every bounded continuous test. -/
theorem wholeSpace_cauchy_terminal_dirac_trace
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
    (hds : 2 * s < (d : ℝ)) (hlower : 0 < lower) (hupper : lower ≤ upper)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) (b : ℝ) (x : Space d)
    (ρ : ∀ t (ht : t < b), ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper t b ht.le))
    (ψ : Space d → ℝ) (hψ : Continuous ψ) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ y, ‖ψ y‖ ≤ B) :
    Tendsto (fun t => ∫ y, (if ht : t < b then (ρ t ht).density (x,y) else 0) * ψ y)
      (𝓝[<] b) (𝓝 (ψ x)) := by
  let c := b - 1 / 2
  let hJ := IsEllipticKernel.timeTranslate hK c
  obtain ⟨q, hq⟩ := exists_wholeSpace_cauchy_terminal_dirac_trace_on_ball hd hs hs₁ hds
    hlower hupper hJ (b := 1 / 2) (by constructor <;> norm_num) x
  have hClock : Tendsto (fun t : ℝ => t - c) (𝓝[<] b) (𝓝[<] (1 / 2 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hId : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [show b - c = 1 / 2 by dsimp [c]; ring] using
        hId.sub (tendsto_const_nhds (x := c))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t < b at ht
      change t - c < 1 / 2
      dsimp [c]
      linarith
  refine ((hq ψ hψ B hB hBound).comp hClock).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < b at ht
  have htr : t - c < 1 / 2 := by dsimp [c]; linarith
  change (∫ y, (if hr : t - c < 1 / 2 then (q (t - c) hr).density (x, y) else 0) * ψ y) = _
  simp only [dite_eq_left htr, dite_eq_left ht]
  have he : wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper t b ht.le =
      wholeSpaceEndpointEvolution hd hs hs₁ hJ hlower hupper (t-c) (1/2) htr.le := by
    convert! wholeSpace_evolution_time_translate hd hs hs₁ hlower hupper hK
      (t-c) (1/2) c htr using 2 <;> dsimp [c] <;> ring
  let p := ρ t ht
  let v := q (t-c) htr
  let v' : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper t b ht.le) :=
    ⟨v.density, v.continuous_density, v.nonnegative, v.row_memLp, fun f => by
      rw [he]
      exact v.represents f⟩
  exact integral_congr_ae (Eventually.of_forall fun y =>
    congrArg (fun z : ℝ => z * ψ y) (wholeSpace_density_eq_of_same_operator v' p x y))

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
