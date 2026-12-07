/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffinePublicSolutions
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorIndicatorSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConstantLift

/-! Physical affine applications of the actual elliptic exterior construction.
The generic application concerns represented L² spatial sources. The separated
indicator and constant applications prove that representation from their actual
forms; neither requires global Sobolev or L² membership of the exterior datum.
The indicator residual is computed here; comparison and Hopf bounds are separate.
-/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace

private theorem affineElliptic_pivot_integral {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    {D : Set (Space d)} (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D)) (v : V) :
    T.pivot (hf.toLp f) v = ∫ x in D, f x * (T.inclusion v) x := by
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem affineElliptic_pivot_zero {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) : T.pivot (0 : H) = 0 := by
  ext v
  simp only [HilbertTriple.pivot_apply, inner_zero_left, _root_.zero_apply]

/-- The actual elliptic solution with exterior datum `g₀` supplies the first
spatial equation internally. Only the independent lift `g` needs a supplied
L² representation of its spatial action. -/
theorem elliptic_exterior_affine_isWeakSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (χ β : FiniteIntervalC1ScalarPath a b)
    (fψ : Space d → ℝ) (hfψ : MemLp fψ 2 (volume.restrict D))
    (g₀ g : InteractionLift d s D)
    (fg : Space d → ℝ) (hfg : MemLp fg 2 (volume.restrict D))
    (hgform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 g (Hs.toL2 s (v : Hs d s)) =
        (energyTriple hd s hs hs1 D hD).pivot (hfg.toLp fg) v) :
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
      ((energyTriple hd s hs hs1 D hD).pivot (hfψ.toLp fψ)) g₀
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2)
      (fun z => χ.derivative z.1 * ψ z.2 + β.derivative z.1 * g z.2 +
        χ.value z.1 * fψ z.2 + β.value z.1 * fg z.2) := by
  let F := (energyTriple hd s hs hs1 D hD).pivot (hfψ.toLp fψ)
  let ψ := elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀
  have hψform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 ψ (Hs.toL2 s (v : Hs d s)) = F v := by
    intro v
    change energyForm (fun _ => K0) 0
      (elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀ :
        Space d → ℝ) (Hs.toL2 s (v : Hs d s)) = F v
    rw [elliptic_exterior_solution_lift_toFun]
    exact elliptic_exterior_solution_equation hd hs hs1 D hD hbD hK hlambda hΛ
      0 F g₀ v
  exact affine_isWeakSolution_of_spatial_actions hd hs hs1 hab D hD hbD K0 hK
    hlambda hΛ χ β ψ g fψ fg hfψ hfg hψform hgform

/-- The literal constructed elliptic affine function has its genuine right
initial trace on every subset of `D`. This is an all-time representative claim,
independent of any a.e. replacement used for the public equation. -/
theorem elliptic_exterior_affine_physical_trace
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (χ β : FiniteIntervalC1ScalarPath a b)
    (F : HsZero d s D →L[ℝ] ℝ)
    (g₀ g : InteractionLift d s D) (E : Set (Space d)) (hED : E ⊆ D) :
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀
    Tendsto (fun t => eLpNorm (fun x =>
      (χ.value t * ψ x + β.value t * g x) -
        (χ.value a * ψ x + β.value a * g x)) 2 (volume.restrict E))
      (𝓝[>] a) (𝓝 0) := by
  let ψ := elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ 0 F g₀
  exact finite_interval_affine_physical_trace hab D χ β ψ g
    ψ.localEnergy.2.1 g.localEnergy.2.1 E hED

/-- For a separated exterior indicator, the harmonic elliptic solution and
the indicator itself give the actual physical residual, with the negative
kernel-integral sign of the half-normalized form. -/
theorem elliptic_exterior_indicator_affine_isWeakSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (χ β : FiniteIntervalC1ScalarPath a b) :
    let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
      hD.measurableSet hB hbD hbB δ hδ hsep
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
      (0 : HsZero d s D →L[ℝ] ℝ) g
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => χ.value z.1 * ψ z.2 + β.value z.1 * B.indicator (fun _ => 1) z.2)
      (fun z => χ.derivative z.1 * ψ z.2 +
        β.derivative z.1 * B.indicator (fun _ => 1) z.2 +
        β.value z.1 * (-(∫ y in B, (K0 z.2 y).toReal))) := by
  let T := energyTriple hd s hs hs1 D hD
  let g := separatedIndicator_interactionLift hd ⟨hs, hs1⟩ D B
    hD.measurableSet hB hbD hbB δ hδ hsep
  let ψ := elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ 0
    (0 : HsZero d s D →L[ℝ] ℝ) g
  let fg : Space d → ℝ := fun x => -(∫ y in B, (K0 x y).toReal)
  have hfg : MemLp fg 2 (volume.restrict D) :=
    exteriorIndicator_signedKernelSource_memLp_two hd hs hD.measurableSet hB
      hbD hbB δ hδ hsep hK hlambda hΛ 0
  have hz : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
  have hzLp : hz.toLp (0 : Space d → ℝ) = 0 := hz.toLp_zero
  have hzPivot : T.pivot (hz.toLp (0 : Space d → ℝ)) = 0 :=
    (congrArg T.pivot hzLp).trans (affineElliptic_pivot_zero T)
  have hψform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 ψ (Hs.toL2 s (v : Hs d s)) =
        T.pivot (hz.toLp (0 : Space d → ℝ)) v := by
    intro v
    change energyForm (fun _ => K0) 0
      (elliptic_exterior_solution_lift hd hs hs1 D hD hbD hK hlambda hΛ 0
        (0 : HsZero d s D →L[ℝ] ℝ) g : Space d → ℝ)
      (Hs.toL2 s (v : Hs d s)) = T.pivot (hz.toLp (0 : Space d → ℝ)) v
    rw [elliptic_exterior_solution_lift_toFun]
    have heq := elliptic_exterior_solution_equation hd hs hs1 D hD hbD hK
      hlambda hΛ 0 (0 : HsZero d s D →L[ℝ] ℝ) g v
    have hp := congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F v) hzPivot
    exact heq.trans hp.symm
  have hgform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 g (Hs.toL2 s (v : Hs d s)) =
        T.pivot (hfg.toLp fg) v := by
    intro v
    have heq := exteriorIndicator_signedKernelSource_energyForm_identity hd
      ⟨hs, hs1⟩ D B hD.measurableSet hB hbD hbB δ hδ hsep hK hlambda hΛ 0 v
    have hdom : (T.inclusion v : Space d → ℝ) =ᵐ[volume.restrict D]
        (Hs.toL2 s (v : Hs d s) : Space d → ℝ) := by
      change (HsZero.toL2Domain s D v : Space d → ℝ) =ᵐ[volume.restrict D] _
      exact LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (v : Hs d s))
    have hp := affineElliptic_pivot_integral T fg hfg v
    have hi : (∫ x in D, fg x * (T.inclusion v) x) =
        ∫ x in D, fg x * (Hs.toL2 s (v : Hs d s) : Space d → ℝ) x := by
      apply integral_congr_ae
      filter_upwards [hdom] with x hx
      exact congrArg (fun q : ℝ => fg x * q) hx
    exact heq.trans (hp.trans hi).symm
  have hpublic := affine_isWeakSolution_of_spatial_actions hd hs hs1 hab
    D hD hbD K0 hK hlambda hΛ χ β ψ g (0 : Space d → ℝ) fg hz hfg hψform hgform
  let ψ₀ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
    (0 : HsZero d s D →L[ℝ] ℝ) g
  have hψfun : (ψ : Space d → ℝ) = ψ₀ :=
    elliptic_exterior_solution_lift_toFun hd hs hs1 D hD hbD hK hlambda hΛ 0
      (0 : HsZero d s D →L[ℝ] ℝ) g
  have hgfun : (g : Space d → ℝ) = B.indicator (fun _ => 1) :=
    separatedIndicator_interactionLift_apply hd ⟨hs, hs1⟩ D B hD.measurableSet
      hB hbD hbB δ hδ hsep
  have hu : (fun z : SpaceTime d => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2) =
      (fun z => χ.value z.1 * ψ₀ z.2 + β.value z.1 * B.indicator (fun _ => 1) z.2) := by
    funext z
    exact congrArg₂ (fun p q : ℝ => χ.value z.1 * p + β.value z.1 * q)
      (congrFun hψfun z.2) (congrFun hgfun z.2)
  have hf : (fun z : SpaceTime d => χ.derivative z.1 * ψ z.2 +
      β.derivative z.1 * g z.2 + χ.value z.1 * (0 : Space d → ℝ) z.2 +
      β.value z.1 * fg z.2) =
      (fun z => χ.derivative z.1 * ψ₀ z.2 +
        β.derivative z.1 * B.indicator (fun _ => 1) z.2 + β.value z.1 * fg z.2) := by
    funext z
    have he := congrArg₂ (fun p q : ℝ => χ.derivative z.1 * p +
      β.derivative z.1 * q + χ.value z.1 * 0 + β.value z.1 * fg z.2)
      (congrFun hψfun z.2) (congrFun hgfun z.2)
    exact he.trans (by simp only [mul_zero, add_zero])
  exact (congrArg₂ (fun u f : SpaceTime d → ℝ =>
    IsWeakSolution s (fun _ => K0) (Ioo a b) D u f) hu hf).mp hpublic

/-- A constant-one interaction lift contributes only the scalar time
derivative. The elliptic exterior datum `g₀` remains arbitrary, and its actual
spatial L² source is retained in the public residual. -/
theorem elliptic_exterior_constant_affine_isWeakSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (χ β : FiniteIntervalC1ScalarPath a b)
    (fψ : Space d → ℝ) (hfψ : MemLp fψ 2 (volume.restrict D))
    (g₀ : InteractionLift d s D) :
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
      ((energyTriple hd s hs hs1 D hD).pivot (hfψ.toLp fψ)) g₀
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => χ.value z.1 * ψ z.2 + β.value z.1)
      (fun z => χ.derivative z.1 * ψ z.2 + β.derivative z.1 +
        χ.value z.1 * fψ z.2) := by
  let T := energyTriple hd s hs hs1 D hD
  let g := constantInteractionLift hd hs D hD.measurableSet hbD
  have hz : MemLp (0 : Space d → ℝ) 2 (volume.restrict D) := MemLp.zero
  have hzLp : hz.toLp (0 : Space d → ℝ) = 0 := hz.toLp_zero
  have hzPivot : T.pivot (hz.toLp (0 : Space d → ℝ)) = 0 :=
    (congrArg T.pivot hzLp).trans (affineElliptic_pivot_zero T)
  have hgform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 g (Hs.toL2 s (v : Hs d s)) =
        T.pivot (hz.toLp (0 : Space d → ℝ)) v := by
    intro v
    have heq := constantInteractionLift_energyForm_eq_zero hd hs D hD.measurableSet
      hbD (fun _ => K0) 0 (Hs.toL2 s (v : Hs d s))
    have hp := congrArg (fun F : HsZero d s D →L[ℝ] ℝ => F v) hzPivot
    exact heq.trans hp.symm
  have hpublic := elliptic_exterior_affine_isWeakSolution hd hs hs1 hab D hD hbD
    K0 hK hlambda hΛ χ β fψ hfψ g₀ g (0 : Space d → ℝ) hz hgform
  let ψ := elliptic_exterior_solution hd hs hs1 D hD hbD hK hlambda hΛ 0
    (T.pivot (hfψ.toLp fψ)) g₀
  have hgfun : (g : Space d → ℝ) = fun _ => 1 := rfl
  have hu : (fun z : SpaceTime d => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2) =
      (fun z => χ.value z.1 * ψ z.2 + β.value z.1) := by
    funext z
    have he := congrArg (fun q : ℝ => χ.value z.1 * ψ z.2 + β.value z.1 * q)
      (congrFun hgfun z.2)
    exact he.trans (by rw [mul_one])
  have hf : (fun z : SpaceTime d => χ.derivative z.1 * ψ z.2 +
      β.derivative z.1 * g z.2 + χ.value z.1 * fψ z.2 +
      β.value z.1 * (0 : Space d → ℝ) z.2) =
      (fun z => χ.derivative z.1 * ψ z.2 + β.derivative z.1 +
        χ.value z.1 * fψ z.2) := by
    funext z
    have he := congrArg (fun q : ℝ => χ.derivative z.1 * ψ z.2 +
      β.derivative z.1 * q + χ.value z.1 * fψ z.2 + β.value z.1 * 0)
      (congrFun hgfun z.2)
    exact he.trans (by simp only [mul_one, mul_zero, add_zero])
  exact (congrArg₂ (fun u f : SpaceTime d → ℝ =>
    IsWeakSolution s (fun _ => K0) (Ioo a b) D u f) hu hf).mp hpublic

end MathLeanDirichletHeatKernelBounds.Internal.Variational
