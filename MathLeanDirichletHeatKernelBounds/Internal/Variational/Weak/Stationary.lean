/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.EllipticLift
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Local
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineTimeData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PivotPublicSolutions
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ForcingCompatibility
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! Stationary public and local weak solutions with a spatial L² source. The exterior datum is an
interaction lift and need not be globally L². -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal Topology InnerProductSpace

private def stationaryScalarPath (a b c : ℝ) : FiniteIntervalC1ScalarPath a b where
  value := fun _ => c
  derivative := fun _ => 0
  derivative_hasDerivAt := fun t _ => hasDerivAt_const t c
  derivative_continuousOn := continuousOn_const

private theorem stationary_pivot_integral {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {d : ℕ}
    (D : Set (Space d))
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D)))
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D))
    (v : V) :
    T.pivot (hf.toLp f) v = ∫ x in D, f x * (T.inclusion v) x := by
  rw [HilbertTriple.pivot_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]

private theorem stationary_scalar_time_pairing_zero {a b c : ℝ} (hab : a < b)
    (h : ℝ → ℝ) (he : h =ᵐ[volume.restrict (Ioo a b)] (fun _ => c))
    (η : ℝ → ℝ) (hη : ContDiff ℝ (↑(⊤ : ℕ∞)) η)
    (hc : HasCompactSupport η) (hηI : tsupport η ⊆ Ioo a b) :
    -(∫ t in Ioo a b, deriv η t * h t) = 0 := by
  have hp := finite_interval_scalar_product_rule hab (fun _ => c) (fun _ => 0) η
    (fun t _ => hasDerivAt_const t c) continuousOn_const hη hc hηI
  have hi : (∫ t in Ioo a b, deriv η t * h t) = ∫ t in Ioo a b, deriv η t * c := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    exact congrArg (fun r : ℝ => deriv η t * r) ht
  exact (congrArg Neg.neg hi).trans (by simpa only [mul_zero, integral_zero] using hp)

private theorem stationary_zero_dual_integral {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {a b : ℝ}
    (B : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) (η : ℝ → ℝ) (v : V) :
    (∫ t in Ioo a b, η t * (B - B) t v) = 0 := by
  rw [sub_self]
  apply integral_eq_zero_of_ae
  filter_upwards [Lp.coeFn_zero (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))] with t ht
  rw [ht]
  simp only [Pi.zero_apply, zero_apply, mul_zero]

private theorem stationary_add_two_zeros (x y z : ℝ)
    (hx : x = 0) (hy : y = 0) (hz : z = 0) : 0 = x + y + z := by
  rw [hx, hy, hz, add_zero, add_zero]

/-- Embedding lemma for a genuine interaction lift satisfying the spatial
energy equation. The concrete elliptic theorem below proves this premise
from the constructed elliptic solution. -/
theorem stationary_isWeakSolution_of_energyForm_eq
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D))
    (ψ : InteractionLift d s D)
    (hform : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 ψ (Hs.toL2 s (v : Hs d s)) =
        (energyTriple hd s hs hs1 D hD).pivot (hf.toLp f) v) :
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => ψ z.2) (fun z => f z.2) := by
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)) :=
    energyTriple hd s hs hs1 D hD
  let ψH : Lp ℝ 2 (volume.restrict D) := ψ.localEnergy.2.1.toLp ψ
  let source : HsZero d s D →L[ℝ] ℝ := T.pivot (hf.toLp f)
  have hUm : MemLp (fun _ : ℝ => ψH) 2 (volume.restrict (Ioo a b)) :=
    memLp_const ψH
  have hBm : MemLp (fun _ : ℝ => source) 2 (volume.restrict (Ioo a b)) :=
    memLp_const source
  let U : Lp (Lp ℝ 2 (volume.restrict D)) 2 (volume.restrict (Ioo a b)) :=
    hUm.toLp (fun _ => ψH)
  let B : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)) :=
    hBm.toLp (fun _ => source)
  have hUconst : ∀ᵐ t ∂volume.restrict (Ioo a b), U t = ψH := hUm.coeFn_toLp
  have hBconst : ∀ᵐ t ∂volume.restrict (Ioo a b), B t = source := hBm.coeFn_toLp
  have hdata :
      AEStronglyMeasurable (fun z : SpaceTime d => ψ z.2)
        (volume.restrict (Ioo a b ×ˢ univ)) ∧
      mixedLpNorm ∞ 2 (Ioo a b) D (fun z => ψ z.2) < ∞ ∧
      mixedLpNorm 2 2 (Ioo a b) D (fun z => ψ z.2) < ∞ ∧
      (∫⁻ t in Ioo a b, fractionalEnergy s D univ (fun x => ψ x)) < ∞ ∧
      (∫⁻ t in Ioo a b, weightedTailNorm s (fun x => ψ x)) < ∞ := by
    simpa only [stationaryScalarPath, one_mul, zero_mul, add_zero] using
      interactionLift_affine_time_data D (stationaryScalarPath a b 1)
        (stationaryScalarPath a b 0) ψ ψ
  have hfspace : MemLp (fun z : SpaceTime d => f z.2) 2
      (volume.restrict (Ioo a b ×ˢ D)) := by
    rw [spacetime_restrict_eq_prod]
    exact hf.comp_snd (volume.restrict (Ioo a b))
  have hU : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (U t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => ψ x) := by
    filter_upwards [hUconst] with t ht
    rw [ht]
    exact ψ.localEnergy.2.1.coeFn_toLp
  have hB : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      B t v = energyForm (fun _ => K0) t (fun x => ψ x)
        (Hs.toL2 s (v : Hs d s)) := by
    filter_upwards [hBconst] with t ht
    intro v
    rw [ht]
    exact (hform v).symm
  have hBphysical : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : HsZero d s D,
      B t v = ∫ x in D, f x * (T.inclusion v) x := by
    filter_upwards [hBconst] with t ht
    intro v
    exact (congrArg (fun L : HsZero d s D →L[ℝ] ℝ => L v) ht).trans
      (stationary_pivot_integral D T f hf v)
  apply pivotTensor_isWeakSolution_of_represented_source hd hs hs1 hab D hD hb
    T rfl (fun _ => K0) (le_trans hlambda.le hΛ) hK.1
    (fun t x y hxy => (hK.2.2 t x y hxy).2)
    U B B (fun _ => 0) (integrable_zero _ _ _)
    (0 : ParabolicEnergy d s D (Ioo a b) →L[ℝ] ℝ)
    (fun z => ψ z.2) (fun z => f z.2)
    hdata.1 hfspace.aestronglyMeasurable hdata.2.1 hdata.2.2.1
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
    have hp := dualPairFunctional_spacetime_pairing T (fun z => f z.2) φ
      hfspace hφ W.val.1 B hBphysical hrepD
    refine ⟨hp.1, ?_⟩
    simpa only [HilbertTriple.pivot_apply, inner_zero_left, zero_apply,
      integral_zero, add_zero, dualPairFunctional_apply] using hp.2.1
  · intro η hη hc hηI v
    have hconst : (fun t => T.pivot (U t) v) =ᵐ[volume.restrict (Ioo a b)]
        (fun _ => T.pivot ψH v) := by
      filter_upwards [hUconst] with t ht
      exact congrArg (fun h : Lp ℝ 2 (volume.restrict D) => T.pivot h v) ht
    have hleft := stationary_scalar_time_pairing_zero hab _ hconst η hη hc hηI
    have hright := stationary_zero_dual_integral B η v
    calc
      _ = 0 := hleft
      _ = _ := by
        apply stationary_add_two_zeros _ _ _ hright
        · simp only [HilbertTriple.pivot_apply, inner_zero_left, mul_zero, integral_zero]
        · rfl

/-- The actual elliptic exterior solution at time zero is a stationary public
weak solution, with canonical domain-L² source and half-normalized energy. -/
theorem elliptic_stationary_isWeakSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D))
    (g : InteractionLift d s D) :
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ 0
      ((energyTriple hd s hs hs1 D hD).pivot (hf.toLp f)) g
    IsWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => ψ z.2) (fun z => f z.2) := by
  let source := (energyTriple hd s hs hs1 D hD).pivot (hf.toLp f)
  let ψ := elliptic_exterior_solution_lift hd hs hs1 D hD hb hK hlambda hΛ 0 source g
  have heq : ∀ v : HsZero d s D,
      energyForm (fun _ => K0) 0 ψ (Hs.toL2 s (v : Hs d s)) = source v := by
    intro v
    change energyForm (fun _ => K0) 0
      (elliptic_exterior_solution_lift hd hs hs1 D hD hb hK hlambda hΛ 0 source g :
        Space d → ℝ) (Hs.toL2 s (v : Hs d s)) = source v
    rw [elliptic_exterior_solution_lift_toFun]
    exact elliptic_exterior_solution_equation hd hs hs1 D hD hb hK hlambda hΛ
      0 source g v
  exact stationary_isWeakSolution_of_energyForm_eq hd hs hs1 hab D hD hb K0
    hK hlambda hΛ f hf ψ heq

/-- The constructed stationary solution also satisfies every local public piece. -/
theorem elliptic_stationary_isLocalWeakSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ a b : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D : Set (Space d)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (K0 : Space d → Space d → ℝ≥0∞)
    (hK : IsEllipticKernel s «λ» Λ (fun _ => K0))
    (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : Space d → ℝ) (hf : MemLp f 2 (volume.restrict D))
    (g : InteractionLift d s D) :
    let ψ := elliptic_exterior_solution hd hs hs1 D hD hb hK hlambda hΛ 0
      ((energyTriple hd s hs hs1 D hD).pivot (hf.toLp f)) g
    IsLocalWeakSolution s (fun _ => K0) (Ioo a b) D
      (fun z => ψ z.2) (fun z => f z.2) := by
  exact localWeak_public_adapter s (fun _ => K0) (Ioo a b) D _ _
    (elliptic_stationary_isWeakSolution hd hs hs1 hab D hD hb K0 hK
      hlambda hΛ f hf g)

/-- A literal stationary function has its actual initial value as trace,
without changing its representative at any time. -/
theorem stationary_hasInitialTrace {d : ℕ} (D : Set (Space d))
    (ψ : Space d → ℝ) : HasInitialTrace D (fun z => ψ z.2) ψ := by
  intro E _ _
  simp only [sub_self]
  change Tendsto (fun _ : ℝ => eLpNorm (0 : Space d → ℝ) 2 (volume.restrict E)) _ _
  simpa only [eLpNorm_zero] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ≥0∞))
      (𝓝[>] (0 : ℝ)) (𝓝 0))

end MathLeanDirichletHeatKernelBounds.Internal.Variational
