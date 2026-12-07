/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicSubtraction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ShiftedPublicUniqueness

/-! Uniqueness for public solutions with a common source, exterior data and initial trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Common source, exterior data and the actual compact-set initial trace
uniquely determine a public solution. Subtraction produces the genuine
zero-exterior weak solution before the energy uniqueness theorem is applied.
This also proves independence of any admissible lifts used to construct the
solutions; no regularity or derivative of either individual solution is added. -/
theorem public_exterior_commonSource_unique {d : ℕ} (hd : 0 < d)
    {s lambda Lambda a b : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    {D : Set (Space d)} {K : Kernel d} (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {g : Space d → ℝ} {u v f : SpaceTime d → ℝ}
    (hu : IsWeakSolution s K (Ioo a b) D u f)
    (hv : IsWeakSolution s K (Ioo a b) D v f)
    (hout : u =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] v)
    (hui : ∀ E : Set (Space d), IsCompact E → E ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => u (t, x) - g x) 2
        (volume.restrict E)) (𝓝[>] a) (𝓝 0))
    (hvi : ∀ E : Set (Space d), IsCompact E → E ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => v (t, x) - g x) 2
        (volume.restrict E)) (𝓝[>] a) (𝓝 0)) :
    u =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] v := by
  let w : SpaceTime d → ℝ := fun z => u z - v z
  have hw : IsWeakSolution s K (Ioo a b) D w 0 :=
    publicWeakSolution_sub_sameSource hu hv
  have hwz : w =ᵐ[volume.restrict (Ioo a b ×ˢ Dᶜ)] 0 := by
    filter_upwards [hout] with z hz
    exact sub_eq_zero.mpr hz
  have hwi : ∀ E : Set (Space d), IsCompact E → E ⊆ D →
      Tendsto (fun t => eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2
        (volume.restrict E)) (𝓝[>] a) (𝓝 0) := by
    intro E hE hED
    have hlim := (hui E hE hED).add (hvi E hE hED)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_nhds (x := (0 : ℝ≥0∞)))
      (by simpa only [zero_add] using hlim) (fun _ => bot_le) ?_
    intro t
    have he : (fun x => w (t, x) - (0 : ℝ)) =
        (fun x => u (t, x) - g x) - (fun x => v (t, x) - g x) := by
      funext x
      simp only [w, Pi.sub_apply, sub_zero]
      ring
    change eLpNorm (fun x => w (t, x) - (0 : ℝ)) 2 (volume.restrict E) ≤
      eLpNorm (fun x => u (t, x) - g x) 2 (volume.restrict E) +
        eLpNorm (fun x => v (t, x) - g x) 2 (volume.restrict E)
    rw [he]
    exact eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hz : IsWeakSolution s K (Ioo a b) D (fun _ => 0) (fun _ => 0) := by
    simpa only [sub_self] using publicWeakSolution_sub_sameSource hw hw
  have hzi : ∀ E : Set (Space d), IsCompact E → E ⊆ D →
      Tendsto (fun t : ℝ => eLpNorm (fun _ : Space d => (0 : ℝ) - 0) 2
        (volume.restrict E)) (𝓝[>] a) (𝓝 0) := by
    intro E _ _
    simpa only [sub_zero, eLpNorm_fun_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞)) (𝓝[>] a) (𝓝 0))
  have he := public_commonSource_dirichlet_unique_shifted hd hs0 hs1 hab hK hlambda hLambda
    (g := (fun _ : Space d => (0 : ℝ)))
    (MemLp.zero' : MemLp (fun _ : Space d => (0 : ℝ)) 2 (volume.restrict D))
    hw hwz hwi hz (EventuallyEq.rfl) hzi
  filter_upwards [he] with z hz
  exact sub_eq_zero.mp hz.symm

end MathLeanDirichletHeatKernelBounds.Internal.Variational
