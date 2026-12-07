/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletTransitionKernels
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletContinuousKernel
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! The public kernel is the continuous representative of the zero-start transitions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Set

/-- The zero-start endpoint densities represent the public kernel on any bounded open domain. -/
theorem dirichlet_endpoint_family_has_bounded_open_public_kernel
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
    ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
    ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
      ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
        (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) ∧
      (∀ t, ∀ ht : t ∈ Ioo (0 : ℝ) 1, ∀ x y : Ω, p t x y =
        (k ⟨(0, t), ⟨le_rfl, ht.1, ht.2.le⟩⟩).density (x, y)) ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ω,
        IsWeakSolution s K (Ioo τ 1) Ω (fun z => p z.1 z.2 y) 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω, p t x y ≤
        (dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper) ^ 2 *
          ((1 / 2 : ℝ) ^ (-(d : ℝ) / (4 * s))) ^ 2 * t ^ (-(d : ℝ) / (2 * s)) := by
  intro S P Q k
  let I := Ioo (0 : ℝ) 1
  let A := I ×ˢ Ω
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  obtain ⟨U, r, hU, hC, hMeas, hPos, _, hRows, hBound, hCol⟩ :=
    dirichlet_continuous_transition_density_on_interval_exists hd zero_lt_one
      hs hs₁ hds hlower hupper Ω hΩ hBounded K hK
  have hInit (g : H) : HasInitialTrace Ω (U g) g := fun D _ hD => (hU g).2.2.1 D hD
  obtain ⟨p, hp, hpEq⟩ := dirichlet_kernel_representation_and_density_eq_exists
    hd hs hs₁ Ω hΩ hK hlower hupper U r (fun g => (hU g).1)
    (fun g => (hU g).2.1) hInit hMeas hPos (fun z => (hRows z).2)
  refine ⟨p, hp, ?_, ?_, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    let D := I ×ˢ (Ω ×ˢ Ω)
    let F (z : D) : A × Ω := (⟨(z.val.1, z.val.2.1), ⟨z.property.1, z.property.2.1⟩⟩,
      ⟨z.val.2.2, z.property.2.2⟩)
    have hF : Continuous F := by
      have hv : Continuous (Subtype.val : D → ℝ × Space d × Space d) := continuous_subtypeVal
      exact ((hv.fst.prodMk hv.snd.fst).subtype_mk _).prodMk (hv.snd.snd.subtype_mk _)
    exact (hC.comp hF).congr (fun z => (hpEq (F z).1 (F z).2.val (F z).2.property).symm)
  · intro t ht x y
    let ab : S := ⟨(0, t), ⟨le_rfl, ht.1, ht.2.le⟩⟩
    let ι (w : Ω) : A := ⟨(t, w.val), ⟨ht, w.property⟩⟩
    let r_t (w : Ω) := r (ι w)
    let U_t (g : H) (w : Ω) := U g (t, w)
    have hUCont (g : H) : Continuous (U_t g) := by
      have hf : ContinuousOn (fun w => U g (t, w)) Ω :=
        (hU g).2.2.2.1.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hw => ⟨ht, hw⟩)
      exact continuousOn_iff_continuous_domRestrict.mp hf
    have hUSec (g : H) : ∀ᵐ w ∂μ, ∀ hw : w ∈ Ω, U_t g ⟨w, hw⟩ = (P ab g) w := by
      filter_upwards [(hU g).2.2.2.2 t ht] with w hw _
      exact hw
    have hr (w : Ω) : ContinuousOn (r_t w) Ω ∧ MemLp (r_t w) 2 μ ∧
        ∀ f : H, U_t f w = ∫ y, r_t w y * f y ∂μ :=
      ⟨continuousOn_iff_continuous_domRestrict.mpr
          (hC.comp (continuous_const.prodMk continuous_id)),
        (hRows (ι w)).1, fun f => ((hRows (ι w)).2 f).2⟩
    exact (hpEq (ι x) y.val y.property).trans
      ((k ab).density_eq_of_representative hΩ r_t U_t hUCont hUSec hr x y).symm
  · intro τ hτ y hy
    obtain ⟨v, hv, hvZero, hvEq⟩ := hCol τ hτ y hy
    refine IsWeakSolution.congr_ae s K _ Ω v _ 0 0 hv ?_ EventuallyEq.rfl
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ :
      MeasurableSet (Ioo τ (1 : ℝ) ×ˢ (univ : Set (Space d))))] with z hz
    have ht : z.1 ∈ I := ⟨hτ.1.trans hz.1.1, hz.1.2⟩
    by_cases hx : z.2 ∈ Ω
    · let w : A := ⟨z, ⟨ht, hx⟩⟩
      exact (hvEq w hz.1.1).trans (hpEq w y hy).symm
    · exact (hvZero z (fun h => hx h.2)).trans (hp.2.2.1 z.1 ht z.2 y (Or.inl hx)).symm
  · intro t ht x hx y hy
    let z : A := ⟨(t, x), ⟨ht, hx⟩⟩
    calc
      p t x y = r z y := hpEq z y hy
      _ ≤ _ := by simpa only [z, sub_zero] using hBound z ⟨y, hy⟩

/-- Every family of the exact continuous endpoint kernels agrees at start
zero with a single jointly continuous public kernel. The same kernel
inherits the positive-time column equation and the on-diagonal estimate. -/
theorem dirichlet_endpoint_family_has_public_kernel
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
    ∀ (k : (ab : S) → ContinuousEndpointKernel Ω (P ab) (Q ab)),
    ∃ p : ℝ → Space d → Space d → ℝ, IsDirichletHeatKernel s K Ω p ∧
      ContinuousOn (fun z : ℝ × Space d × Space d => p z.1 z.2.1 z.2.2)
        (Ioo 0 1 ×ˢ (Ω ×ˢ Ω)) ∧
      (∀ t, ∀ ht : t ∈ Ioo (0 : ℝ) 1, ∀ x y : Ω, p t x y =
        (k ⟨(0, t), ⟨le_rfl, ht.1, ht.2.le⟩⟩).density (x, y)) ∧
      (∀ τ ∈ Ioo (0 : ℝ) 1, ∀ y ∈ Ω,
        IsWeakSolution s K (Ioo τ 1) Ω (fun z => p z.1 z.2 y) 0) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω, ∀ y ∈ Ω, p t x y ≤
        (dirichletPointEvaluationConstant hd hs hs₁ hds hlower hupper) ^ 2 *
          ((1 / 2 : ℝ) ^ (-(d : ℝ) / (4 * s))) ^ 2 * t ^ (-(d : ℝ) / (2 * s)) := by
  exact dirichlet_endpoint_family_has_bounded_open_public_kernel hd hs hs₁ hds hlower hupper Ω
    hΩ.1 hBounded K hK

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
