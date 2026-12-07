/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletIntervalDensity
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletAdjointComposition

/-! Pointwise duality for independently chosen endpoint kernels on a bounded
open domain, and the associated time-constant L² pairing. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open MeasureTheory Set Variational
open scoped InnerProductSpace

/-- Time reflection on the same interval is an involution. -/
theorem reverseKernel_involutive {d : ℕ} (a b : ℝ) (K : Kernel d) :
    reverseKernel a b (reverseKernel a b K) = K := by
  funext t x y
  change K (a + b - (a + b - t)) x y = K t x y
  rw [show a + b - (a + b - t) = t by ring]

/-- Pairing a forward solution from `a` with the adjoint solution from `b`
is constant at every intermediate time. This follows from exact composition
and the L² adjoint identities, with no kernel symmetry assumption. -/
theorem dirichlet_interval_adjoint_pairing_const
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (f g : Lp ℝ 2 (volume.restrict Ω)) :
    ∀ (t : ℝ) (hat : a ≤ t) (htb : t ≤ b),
      ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a t hat f,
        dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          t b htb g⟫_ℝ =
      ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a b hab.le f, g⟫_ℝ := by
  intro t hat htb
  by_cases hat' : a < t
  · by_cases htb' : t < b
    · have hComp := dirichlet_adjoint_evolution_compose hd hs hs₁ hat' htb'
        Ω hΩ hBounded hK hlower hupper g
      calc
        _ = ⟪f, dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
              hK hlower hupper a t hat
              (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
                hK hlower hupper t b htb g)⟫_ℝ :=
          dirichlet_evolution_operator_adjoint hd hs hs₁ hat' Ω hΩ hBounded
            hK hlower hupper f
            (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
              hK hlower hupper t b htb g)
        _ = ⟪f, dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
              hK hlower hupper a b hab.le g⟫_ℝ := by rw [hComp]
        _ = ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
              a b hab.le f, g⟫_ℝ :=
          (dirichlet_evolution_operator_adjoint hd hs hs₁ hab Ω hΩ hBounded
            hK hlower hupper f g).symm
    · have htbEq : t = b := le_antisymm htb (le_of_not_gt htb')
      subst t
      have hSelf :
          dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
            hlower hupper b b le_rfl g = g := by
        simp [dirichlet_adjoint_evolution_operator, dirichlet_evolution_operator_apply]
      rw [hSelf]
  · have hatEq : t = a := le_antisymm (le_of_not_gt hat') hat
    subst t
    have hSelf :
        dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a a le_rfl f = f := by
      simp [dirichlet_evolution_operator_apply]
    rw [hSelf]
    exact (dirichlet_evolution_operator_adjoint hd hs hs₁ hab Ω hΩ hBounded
      hK hlower hupper f g).symm

/-- Two endpoint kernels transpose when their forward and backward
operators are the same L² map. The proof first identifies the continuous
spatial evaluations, then uses uniqueness of L² rows and of continuous
representatives on the open domain. -/
theorem continuous_endpoint_kernels_transpose_of_operator_eq
    {d : ℕ} {Ω : Set (Space d)} (hΩ : IsOpen Ω)
    {P Q P' Q' : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Lp ℝ 2 (volume.restrict Ω)}
    (k : ContinuousEndpointKernel Ω P Q)
    (k' : ContinuousEndpointKernel Ω P' Q')
    (hPQ' : P = Q') :
    ∀ x y : Ω, k.density (x, y) = k'.density (y, x) := by
  let μ := (volume : Measure (Space d)).restrict Ω
  let H := Lp ℝ 2 μ
  intro x y
  have hEval (f : H) : k.forward x f = k'.backward x f := by
    refine continuous_spatial_values_eq_of_ae hΩ
      (k.continuous_forward.clm_apply continuous_const)
      (k'.continuous_backward.clm_apply continuous_const) ?_ x
    filter_upwards [k.forward_ae f, k'.backward_ae f] with z hForward hBackward hz
    have hOperatorAt : (P f) z = (Q' f) z := by
      exact congrArg (fun u : H => u z)
        (congrArg (fun A : H →L[ℝ] H => A f) hPQ')
    exact (hForward hz).trans (hOperatorAt.trans (hBackward hz).symm)
  have hRows : k.row x =ᵐ[μ] k'.column x :=
    kernel_row_ae_eq_of_integrals_eq (k.row_data x).1 (k'.column_data x).1
      (fun f =>
        (((k.row_data x).2.2 f).2.symm.trans (hEval f)).trans
          ((k'.column_data x).2.2 f).2)
  have hColumnContinuous : ContinuousOn (k'.column x) Ω := by
    change ContinuousOn (kernelSectionZero (fun z : Ω => k'.density (z, x))) Ω
    exact continuousOn_kernelSectionZero
      (k'.continuous_density.comp (continuous_id.prodMk continuous_const))
  have hPoint := Measure.eqOn_open_of_ae_eq hRows hΩ
    (k.continuousOn_row x) hColumnContinuous
  simpa only [ContinuousEndpointKernel.row, ContinuousEndpointKernel.column,
    kernelSectionZero_of_mem _ y.property] using hPoint y.property

/-- The backward operator for the interval-reflected kernel is the original
forward evolution. The reflected forward operator is definitionally the
original adjoint. The second identity uses uniqueness of the actual L²
adjoint, so it does not appeal to an already-identified kernel density. -/
theorem dirichlet_interval_reverse_operator_identities
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K) :
    dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le =
      dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
        hK hlower hupper a b hab.le ∧
    dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le =
      dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a b hab.le := by
  constructor
  · rfl
  · let H := Lp ℝ 2 (volume.restrict Ω)
    apply ContinuousLinearMap.ext
    intro f
    apply (InnerProductSpace.toDual ℝ H).injective
    apply ContinuousLinearMap.ext
    intro g
    change ⟪dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
          (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le f, g⟫_ℝ =
      ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
          a b hab.le f, g⟫_ℝ
    have hForward :
        dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
            (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le =
          dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
            hK hlower hupper a b hab.le := rfl
    calc
      _ = ⟪g, dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
            (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le f⟫_ℝ :=
        real_inner_comm _ _
      _ = ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
            (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le g, f⟫_ℝ :=
        (dirichlet_evolution_operator_adjoint hd hs hs₁ hab Ω hΩ hBounded
          (IsEllipticKernel.reverse hK a b) hlower hupper g f).symm
      _ = ⟪dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
            hK hlower hupper a b hab.le g, f⟫_ℝ := by rw [hForward]
      _ = ⟪f, dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
            hK hlower hupper a b hab.le g⟫_ℝ := real_inner_comm _ _
      _ = ⟪dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
            a b hab.le f, g⟫_ℝ :=
        (dirichlet_evolution_operator_adjoint hd hs hs₁ hab Ω hΩ hBounded
          hK hlower hupper f g).symm

/-- Independently constructed continuous kernels of the forward and
interval-reflected evolutions are pointwise transposes at every pair of
interior spatial points. The reverse-reverse kernel is handled at the
operator level by the two actual L² adjoint identities above. -/
theorem dirichlet_interval_kernel_transpose
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (k : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a b hab.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper a b hab.le))
    (kᵣ : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le)) :
    ∀ x y : Ω, k.density (x, y) = kᵣ.density (y, x) := by
  have hOperators := dirichlet_interval_reverse_operator_identities hd hs hs₁ hab
    hlower hupper Ω hΩ hBounded hK
  exact continuous_endpoint_kernels_transpose_of_operator_eq hΩ k kᵣ
    hOperators.2.symm

/-- The independent forward and reflected densities agree after transposition on the entire ambient
space. -/
theorem dirichlet_interval_kernel_transpose_zero_extended
    {d : ℕ} (hd : 0 < d) {s lower upper a b : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hab : a < b)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω : Set (Space d)) (hΩ : IsOpen Ω) (hBounded : Bornology.IsBounded Ω)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (k : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded hK hlower hupper
        a b hab.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded hK
        hlower hupper a b hab.le))
    (kᵣ : ContinuousEndpointKernel Ω
      (dirichlet_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le)
      (dirichlet_adjoint_evolution_operator hd hs hs₁ Ω hΩ hBounded
        (IsEllipticKernel.reverse hK a b) hlower hupper a b hab.le)) :
    ∀ x y : Space d,
      k.ambientDensity x y = kᵣ.ambientDensity y x := by
  have hTranspose := dirichlet_interval_kernel_transpose hd hs hs₁ hab
    hlower hupper Ω hΩ hBounded hK k kᵣ
  intro x y
  classical
  by_cases hx : x ∈ Ω
  · by_cases hy : y ∈ Ω
    · rw [k.ambientDensity_of_mem hx hy, kᵣ.ambientDensity_of_mem hy hx]
      exact hTranspose ⟨x,hx⟩ ⟨y,hy⟩
    · rw [k.ambientDensity_eq_zero (Or.inr hy), kᵣ.ambientDensity_eq_zero (Or.inl hy)]
  · rw [k.ambientDensity_eq_zero (Or.inl hx), kᵣ.ambientDensity_eq_zero (Or.inr hx)]

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
