/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfHomogeneousReplacement
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.OrderedLevelData

/-! Almost everywhere bounds up to the closed face of a genuine L² trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set Elliptic Variational

/-- A uniform spatial upper bound in an open strip holds for its genuine
continuous L² trace at both faces. -/
theorem le_of_continuous_l2_trace_of_spacetime_le
    {d : ℕ} {a b : ℝ} (hab : a < b) (D : Set (Space d))
    (hBounded : Bornology.IsBounded D) (u : SpaceTime d → ℝ)
    (H : ℝ → Lp ℝ 2 (volume.restrict D)) (hH : ContinuousOn H (Icc a b))
    (hRep : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u (t, x))
    (M : ℝ) (hBound : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), u z ≤ M) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂volume.restrict D, H t x ≤ M := by
  let k := boundedDomainConstantL2 D hBounded M
  let H' (t : ℝ) := k - H t
  let u' (z : SpaceTime d) := M - u z
  have hk := boundedDomainConstantL2_ae D hBounded M
  have hH' : ContinuousOn H' (Icc a b) := continuousOn_const.sub hH
  have hRep' : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (H' t : Space d → ℝ) =ᵐ[volume.restrict D] fun x => u' (t, x) := by
    filter_upwards [hRep] with t ht
    filter_upwards [hk, ht, Lp.coeFn_sub k (H t)] with x hx hu hsub
    exact hsub.trans (by rw [Pi.sub_apply, hx, hu])
  have hNonneg : ∀ᵐ z ∂volume.restrict (Ioo a b ×ˢ D), 0 ≤ u' z :=
    hBound.mono fun _ hz => sub_nonneg.mpr hz
  have hClosed := nonnegative_l2_trace_of_nonnegative_spacetime hab D u' H' hH' hRep' hNonneg
  intro t ht
  filter_upwards [hClosed t ht, hk, Lp.coeFn_sub k (H t)] with x hx hkx hsub
  have h : H' t x = M - H t x := hsub.trans (by rw [Pi.sub_apply, hkx])
  exact sub_nonneg.mp (h ▸ hx)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
