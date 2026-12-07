/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceTerminalDirac
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceTransposeDensity
import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.WholeSpaceShiftDensity

/-! The Cauchy column trace at an arbitrary initial time, using one reflected clock. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Variational
open scoped Topology

variable {d : ℕ} (hd : 0 < d) {s lower upper : ℝ} (hs : 0 < s) (hs₁ : s < 1)
  (hlower : 0 < lower) (hupper : lower ≤ upper)
  {K : Kernel d} (hK : IsEllipticKernel s lower upper K)

/-- Reflecting the physical clock around zero simultaneously exchanges both
spatial arguments and sends the interval to its negative. -/
theorem wholeSpace_endpoint_density_physical_reflection
    {a b : ℝ} (hab : a < b)
    (p : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a b hab.le))
    (q : ContinuousL2OperatorDensity (wholeSpaceEndpointEvolution hd hs hs₁
      (IsEllipticKernel.reverse hK 0 0) hlower hupper (-b) (-a) (neg_le_neg hab.le)))
    (x y : Space d) : p.density (x,y) = q.density (y,x) := by
  let hRev := IsEllipticKernel.reverse hK a b
  let hGlobal := IsEllipticKernel.reverse hK 0 0
  have eqKernel : timeTranslateKernel (reverseKernel a b K) (a+b) = reverseKernel 0 0 K := by
    funext t z w
    change K (a+b-(a+b+t)) z w = K (0+0-t) z w
    rw [show a+b-(a+b+t) = 0+0-t by ring]
  have transfer (J : Kernel d) (hJ : IsEllipticKernel s lower upper J)
      (hJK : J = reverseKernel 0 0 K) :
      wholeSpaceEndpointEvolution hd hs hs₁ hJ hlower hupper (-b) (-a) (neg_le_neg hab.le) =
        wholeSpaceEndpointEvolution hd hs hs₁ hGlobal hlower hupper (-b) (-a)
          (neg_le_neg hab.le) := by
    subst J
    rfl
  have he : wholeSpaceEndpointEvolution hd hs hs₁ hRev hlower hupper a b hab.le =
      wholeSpaceEndpointEvolution hd hs hs₁ hGlobal hlower hupper (-b) (-a)
        (neg_le_neg hab.le) := by
    refine Eq.trans ?_ (transfer _ (IsEllipticKernel.timeTranslate hRev (a+b)) eqKernel)
    convert! wholeSpace_evolution_time_translate hd hs hs₁ hlower hupper hRev (-b) (-a)
      (a+b) (neg_lt_neg hab) using 2 <;> ring
  let q' : ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hRev hlower hupper a b hab.le) :=
    ⟨q.density, q.continuous_density, q.nonnegative, q.row_memLp, fun f => by
      rw [he]
      exact q.represents f⟩
  exact wholeSpace_endpoint_density_transpose hd hs hs₁ hlower hupper hK hab p q' x y

/-- For each initial time and source point the forward Cauchy column tends
to the Dirac mass against every bounded continuous spatial test. -/
theorem wholeSpace_cauchy_initial_dirac_trace (hds : 2 * s < (d : ℝ))
    (a : ℝ) (y : Space d) (p : ∀ t (ht : a < t), ContinuousL2OperatorDensity
      (wholeSpaceEndpointEvolution hd hs hs₁ hK hlower hupper a t ht.le))
    (ψ : Space d → ℝ) (hψ : Continuous ψ) (B : ℝ) (hB : 0 ≤ B)
    (hBound : ∀ x, ‖ψ x‖ ≤ B) :
    Tendsto (fun t => ∫ x, (if ht : a < t then (p t ht).density (x,y) else 0) * ψ x)
      (𝓝[>] a) (𝓝 (ψ y)) := by
  let hGlobal := IsEllipticKernel.reverse hK 0 0
  obtain ⟨_, _, hChoose⟩ := dirichlet_cauchy_pointwise_comparison_exists
    hd hs hs₁ hlower hupper
  let q (r : ℝ) (hr : r < -a) := Classical.choose (hChoose _ hGlobal r (-a) hr)
  have hLimit := wholeSpace_cauchy_terminal_dirac_trace hd hs hs₁ hds hlower hupper
    hGlobal (-a) y q ψ hψ B hB hBound
  have hClock : Tendsto (fun t : ℝ => -t) (𝓝[>] a) (𝓝[<] (-a)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (tendsto_id.mono_left nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a)] with t ht
      exact neg_lt_neg ht
  refine (hLimit.comp hClock).congr' ?_
  filter_upwards [self_mem_nhdsWithin (a := a) (s := Ioi a)] with t ht
  change a < t at ht
  change (∫ x, (if hr : -t < -a then (q (-t) hr).density (y,x) else 0) * ψ x) = _
  simp only [dite_eq_left (neg_lt_neg ht), dite_eq_left ht]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    congrArg (fun z : ℝ => z * ψ x) (wholeSpace_endpoint_density_physical_reflection
      hd hs hs₁ hlower hupper hK ht (p t ht) (q (-t) (neg_lt_neg ht)) x y).symm)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
