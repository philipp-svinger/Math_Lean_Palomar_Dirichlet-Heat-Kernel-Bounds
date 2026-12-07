/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineTimeData
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineSpatialAction
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Time.AffinePivotPaths
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicSolutions
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ForcingCompatibility

/-! Literal affine public solutions with represented L² spatial actions. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace

private theorem affine_pivot_apply {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : HilbertTriple V H) (c e : ℝ) (f g : H) (v : V) :
    T.pivot (c • f + e • g) v = c * T.pivot f v + e * T.pivot g v := by
  change T.pivotCLM (c • f + e • g) v = _
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, HilbertTriple.pivotCLM_apply]

private theorem affine_pivot_physical {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    {D : Set (Space d)} (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (h : Lp ℝ 2 (volume.restrict D)) (f : Space d → ℝ)
    (he : (h : Space d → ℝ) =ᵐ[volume.restrict D] f) (v : V) :
    T.pivot h v = ∫ x in D, f x * (T.inclusion v) x := by
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem affine_residual_section {d : ℕ} {a b : ℝ} {D : Set (Space d)}
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g fψ fg : Space d → ℝ)
    (hψ : MemLp ψ 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D))
    (hfψ : MemLp fψ 2 (volume.restrict D)) (hfg : MemLp fg 2 (volume.restrict D))
    (t : ℝ) :
    ((finiteIntervalAffineDerivativePath χ β (hψ.toLp ψ) (hg.toLp g) t +
      finiteIntervalAffinePath χ β (hfψ.toLp fψ) (hfg.toLp fg) t :
        Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[volume.restrict D]
      (fun x => χ.derivative t * ψ x + β.derivative t * g x +
        χ.value t * fψ x + β.value t * fg x) := by
  have hm := (((hψ.const_smul (χ.derivative t)).add (hg.const_smul (β.derivative t))).add
    (hfψ.const_smul (χ.value t))).add (hfg.const_smul (β.value t))
  have he : hm.toLp (fun x => χ.derivative t * ψ x + β.derivative t * g x +
      χ.value t * fψ x + β.value t * fg x) =
      finiteIntervalAffineDerivativePath χ β (hψ.toLp ψ) (hg.toLp g) t +
        finiteIntervalAffinePath χ β (hfψ.toLp fψ) (hfg.toLp fg) t := by
    change (χ.derivative t • hψ.toLp ψ + β.derivative t • hg.toLp g) +
        χ.value t • hfψ.toLp fψ + β.value t • hfg.toLp fg =
      (χ.derivative t • hψ.toLp ψ + β.derivative t • hg.toLp g) +
        (χ.value t • hfψ.toLp fψ + β.value t • hfg.toLp fg)
    exact add_assoc _ _ _
  exact he ▸ hm.coeFn_toLp

/-- The literal affine function solves the public equation with its actual scalar
residual when both spatial actions have L² representatives. Generic interaction
lifts without such a representation retain only their dual-valued action. -/
theorem affine_isWeakSolution_of_spatial_actions
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (χ β : FiniteIntervalC1ScalarPath a b) (ψ g : InteractionLift d s D)
    (fψ fg : Space d → ℝ) (hfψ : MemLp fψ 2 (volume.restrict D))
    (hfg : MemLp fg 2 (volume.restrict D))
    (hψform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 ψ (Hs.toL2 s (v : Hs d s)) =
        (energyTriple hd s hs hs1 D hD).pivot (hfψ.toLp fψ) v)
    (hgform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 g (Hs.toL2 s (v : Hs d s)) =
        (energyTriple hd s hs hs1 D hD).pivot (hfg.toLp fg) v) :
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2)
      (fun z => χ.derivative z.1 * ψ z.2 + β.derivative z.1 * g z.2 +
        χ.value z.1 * fψ z.2 + β.value z.1 * fg z.2) := by
  let T := energyTriple hd s hs hs1 D hD
  let ψH := ψ.localEnergy.2.1.toLp ψ
  let gH := g.localEnergy.2.1.toLp g
  let fψH := hfψ.toLp fψ
  let fgH := hfg.toLp fg
  let u : SpaceTime d → ℝ := fun z => χ.value z.1 * ψ z.2 + β.value z.1 * g z.2
  let f : SpaceTime d → ℝ := fun z => χ.derivative z.1 * ψ z.2 +
    β.derivative z.1 * g z.2 + χ.value z.1 * fψ z.2 + β.value z.1 * fg z.2
  obtain ⟨U, B, F₀, hUae, hBae, hFae, heq⟩ :=
    finite_interval_affine_pivot_paths T hab χ β ψH gH fψH fgH
  have hdata := interactionLift_affine_time_data D χ β ψ g
  have hf : MemLp f 2 (volume.restrict (Ioo a b ×ˢ D)) :=
    finite_interval_affine_source_memLp_two hbD χ β ψ g fψ fg
      ψ.localEnergy.2.1 g.localEnergy.2.1 hfψ hfg
  have hU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => u (t, x)) := by
    filter_upwards [hUae] with t ht
    obtain ⟨hm, he⟩ := finite_interval_affine_sections χ β ψ g
      ψ.localEnergy.2.1 g.localEnergy.2.1 t
    have hsec := hm.coeFn_toLp
    rw [he] at hsec
    exact ht.symm ▸ hsec
  have hB : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      B t v = energyForm (fun _ => K0) t (fun x => u (t, x))
        (Hs.toL2 s (v : Hs d s)) := by
    filter_upwards [hBae] with t ht
    intro v
    have hp := affine_pivot_apply T (χ.value t) (β.value t) fψH fgH v
    have he := interactionLift_affine_energyForm hd hK hlambda hΛ t
      (χ.value t) (β.value t) ψ g v
    have hc : χ.value t * energyForm (fun _ => K0) t ψ (Hs.toL2 s (v : Hs d s)) +
        β.value t * energyForm (fun _ => K0) t g (Hs.toL2 s (v : Hs d s)) =
        χ.value t * T.pivot fψH v + β.value t * T.pivot fgH v :=
      congrArg₂ (fun r q : ℝ => χ.value t * r + β.value t * q) (hψform v) (hgform v)
    exact (congrArg (fun A : HsZero d s D →L[ℝ] ℝ => A v) ht).trans
      (hp.trans (he.trans hc).symm)
  have hFphysical : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      F₀ t v = ∫ x in D, f (t, x) * (T.inclusion v) x := by
    filter_upwards [hFae] with t ht
    intro v
    exact (congrArg (fun A : HsZero d s D →L[ℝ] ℝ => A v) ht).trans
      (affine_pivot_physical T _ _ (affine_residual_section χ β ψ g fψ fg
        ψ.localEnergy.2.1 g.localEnergy.2.1 hfψ hfg t) v)
  apply pivotTensor_isWeakSolution_of_represented_source hd hs hs1 hab D hD hbD
    T rfl (fun _ => K0) (le_trans hlambda.le hΛ) hK.1
    (fun t x y hxy => (hK.2.2 t x y hxy).2)
    U B F₀ (fun _ => 0) (integrable_zero _ _ _)
    (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ) u f
    hdata.1 hf.aestronglyMeasurable hdata.2.1 hdata.2.2.1
    hdata.2.2.2.1 hdata.2.2.2.2 hU hB
  · intro W φ hrep
    have hrepD : ∀ᵐ t ∂volume.restrict (Ioo a b),
        (T.inclusion (W.val.1 t) : Space d → ℝ) =ᵐ[volume.restrict D]
          (fun x => φ (t, x)) := by
      filter_upwards [hrep.2] with t ht
      have ht' : (Hs.toL2 s (W.val.1 t : Hs d s) : Space d → ℝ)
          =ᵐ[volume] (fun x => φ (t, x)) := by
        simpa only [parabolicEnergyInclusion, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, Hs.toL2CLM_apply] using ht
      exact (LpToLpRestrictCLM_coeFn ℝ D (Hs.toL2 s (W.val.1 t : Hs d s))).trans
        (ht'.filter_mono (ae_mono Measure.restrict_le_self))
    have hφ : AEStronglyMeasurable φ (volume.restrict (Ioo a b ×ˢ D)) :=
      hrep.1.mono_measure
        (Measure.restrict_mono (prod_mono_right (subset_univ D)) le_rfl)
    have hp := dualPairFunctional_spacetime_pairing T f φ hf hφ W.val.1 F₀ hFphysical hrepD
    refine ⟨hp.1, ?_⟩
    simpa only [HilbertTriple.pivot_apply, inner_zero_left, _root_.zero_apply,
      integral_zero, add_zero, dualPairFunctional_apply] using hp.2.1
  · intro η hη hc hηI v
    change -(∫ t in Ioo a b, deriv η t * T.pivot (U t) v) =
      (∫ t in Ioo a b, η t * (F₀ - B) t v) +
        (∫ t in Ioo a b, η t * T.pivot (0 : Lp ℝ 2 (volume.restrict D)) v) + (0 : ℝ)
    simpa only [HilbertTriple.pivot_apply, inner_zero_left, _root_.zero_apply,
      mul_zero, integral_zero, add_zero] using heq η hη hc hηI v

end MathLeanDirichletHeatKernelBounds.Internal.Variational
