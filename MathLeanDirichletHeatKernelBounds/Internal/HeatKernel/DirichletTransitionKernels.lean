/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.ContinuousEndpointKernel
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletEndpointDensity

/-! A pointwise composition family of the actual Dirichlet kernels. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Variational
open scoped InnerProductSpace

/-- One canonical family composes at every three ordered physical times. -/
theorem dirichlet_transition_kernels_on_all_intervals_exist
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let S : Set (ℝ × ℝ) := {ab | ab.1 < ab.2}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.le
    ∃ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
      ∀ (a c b : ℝ) (hac : a < c) (hcb : c < b) (x y : Ω),
        let ac : S := ⟨(a, c), hac⟩
        let cb : S := ⟨(c, b), hcb⟩
        let ab : S := ⟨(a, b), hac.trans hcb⟩
        Integrable (fun z => (k cb).row x z * (k ac).column y z) (volume.restrict Ω) ∧
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z := by
  intro S P Q
  have hData (ab : S) : Nonempty (ContinuousEndpointKernel Ω (P ab) (Q ab)) := by
    obtain ⟨p, F, D, hp, hF, hD, hPos, hFSection, hDSection, hRow, hCol⟩ :=
      dirichlet_endpoint_density_on_interval_exists hd ab.property hs hs₁ hds
        hlower hupper Ω hΩ hBounded K hK
    exact ⟨⟨p, F, D, hp, hF, hD, hPos, hFSection, hDSection, hRow, hCol⟩⟩
  let k (ab : S) : ContinuousEndpointKernel Ω (P ab) (Q ab) := Classical.choice (hData ab)
  refine ⟨k, ?_⟩
  intro a c b hac hcb x y ac cb ab
  let H := Lp ℝ 2 (volume.restrict Ω)
  have hAdj (g f : H) : ⟪g, P ac f⟫_ℝ = ⟪Q ac g, f⟫_ℝ := by
    rw [← real_inner_comm g (P ac f), ← real_inner_comm (Q ac g) f]
    exact dirichlet_evolution_operator_adjoint hd hs hs₁ hac Ω hΩ hBounded
      hK hlower hupper f g
  have hComp (f : H) : P cb (P ac f) = P ab f :=
    evolution_compose (energyTriple hd s hs hs₁ Ω hΩ)
      (kernelEnergyForm hd hs hs₁ Ω hΩ hBounded hK hlower hupper) a c b hac.le hcb.le f
  exact continuous_endpoint_kernel_compose Ω hΩ (k ac) (k cb) (k ab) hAdj hComp x y

/-- A single family of pointwise composing kernels on every bounded open domain. -/
theorem dirichlet_transition_kernels_bounded_open_exist
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
    ∃ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
      ∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (x y : Ω),
        let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
        let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
        let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
        Integrable (fun z => (k cb).row x z * (k ac).column y z) (volume.restrict Ω) ∧
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z := by
  intro S P Q
  obtain ⟨k, h⟩ := dirichlet_transition_kernels_on_all_intervals_exist hd hs hs₁ hds
    hlower hupper Ω hΩ hBounded K hK
  exact ⟨fun ab => k ⟨ab.val, ab.property.2.1⟩, fun a c b _ hac hcb _ x y => h a c b hac hcb x y⟩

/-- There is one endpoint kernel for every ordered pair of times.
These kernels satisfy the pointwise Chapman–Kolmogorov identity. -/
theorem dirichlet_transition_kernels_exist
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (_hα : 0 < α) (_hαs : α < s) (_hσ : 0 < σ) (_hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω Ω' : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hBounded : Bornology.IsBounded Ω)
    (_hΩ' : IsOpen Ω') (_hSub : Ω ⊆ Ω')
    (K : Kernel d) (hK : IsEllipticKernel s lower upper K)
    (_hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ω') K) :
    let S : Set (ℝ × ℝ) := {ab | 0 ≤ ab.1 ∧ ab.1 < ab.2 ∧ ab.2 ≤ 1}
    let P (ab : S) := dirichlet_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
      ab.val.1 ab.val.2 ab.property.2.1.le
    let Q (ab : S) :=
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ.1 hBounded hK hlower hupper
        ab.val.1 ab.val.2 ab.property.2.1.le
    ∃ k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab),
      ∀ (a c b : ℝ) (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1) (x y : Ω),
        let ac : S := ⟨(a, c), ⟨ha, hac, hcb.le.trans hb⟩⟩
        let cb : S := ⟨(c, b), ⟨ha.trans hac.le, hcb, hb⟩⟩
        let ab : S := ⟨(a, b), ⟨ha, hac.trans hcb, hb⟩⟩
        Integrable (fun z => (k cb).row x z * (k ac).column y z) (volume.restrict Ω) ∧
          (k ab).density (x, y) = ∫ z in Ω, (k cb).row x z * (k ac).column y z := by
  exact dirichlet_transition_kernels_bounded_open_exist hd hs hs₁ hds hlower hupper Ω hΩ.1
    hBounded K hK

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
