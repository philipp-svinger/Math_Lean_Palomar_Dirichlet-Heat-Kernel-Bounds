/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Hilbert.Pairing
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.WeakDerivativeBasics
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Distributional time derivatives in a dense Hilbert triple. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory
open scoped ContDiff

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The distributional derivative of the pivot of an energy path, tested against
scalar smooth compactly supported time functions and every energy vector. -/
def HasEnergyTimeDerivative (T : HilbertTriple V H) (I : Set ℝ)
    (u : Lp V 2 ((volume : Measure ℝ).restrict I))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict I)) : Prop :=
  ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ I →
    ∀ v : V,
      -(∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) v) =
        ∫ t in I, η t * g t v

/-- The graph space of energy paths whose pivot has an L² dual-valued weak derivative. -/
def EnergyTimeClass (T : HilbertTriple V H) (I : Set ℝ) : Set
    (Lp V 2 ((volume : Measure ℝ).restrict I) ×
      Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict I)) :=
  {p | HasEnergyTimeDerivative T I p.1 p.2}

/-- The weak time derivative is invariant under changing either Bochner path on a null set. -/
theorem HasEnergyTimeDerivative.congr_ae (T : HilbertTriple V H) (I : Set ℝ)
    {u u' : Lp V 2 ((volume : Measure ℝ).restrict I)}
    {g g' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict I)}
    (hu : (u : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict I] u')
    (hg : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict I] g')
    (h : HasEnergyTimeDerivative T I u g) : HasEnergyTimeDerivative T I u' g' := by
  have heu : u = u' := Lp.ext hu
  have heg : g = g' := Lp.ext hg
  subst u'
  subst g'
  exact h

private theorem energyTest_integrable (T : HilbertTriple V H) (I : Set ℝ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (u : Lp V 2 ((volume : Measure ℝ).restrict I)) (v : V) :
    Integrable (fun t => η t * T.pivot (T.inclusion (u t)) v)
      ((volume : Measure ℝ).restrict I) := by
  let L : V →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ v).comp (T.pivotCLM.comp T.inclusion)
  have hL : MemLp (fun t => L (u t)) 2 ((volume : Measure ℝ).restrict I) := by
    change MemLp (L ∘ (u : ℝ → V)) 2 _
    exact L.comp_memLp' (Lp.memLp u)
  have hηLp : MemLp η 2 ((volume : Measure ℝ).restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure
      Measure.restrict_le_self
  change Integrable (η * fun t => L (u t)) _
  exact memLp_one_iff_integrable.mp (hηLp.mul hL)

private theorem dualTest_integrable (I : Set ℝ)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict I)) (v : V) :
    Integrable (fun t => η t * g t v) ((volume : Measure ℝ).restrict I) := by
  let L : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hL : MemLp (fun t => L (g t)) 2 ((volume : Measure ℝ).restrict I) := by
    change MemLp (L ∘ (g : ℝ → V →L[ℝ] ℝ)) 2 _
    exact L.comp_memLp' (Lp.memLp g)
  have hηLp : MemLp η 2 ((volume : Measure ℝ).restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hηc).mono_measure
      Measure.restrict_le_self
  change Integrable (η * fun t => L (g t)) _
  exact memLp_one_iff_integrable.mp (hηLp.mul hL)

/-- The graph of the distributional derivative is closed under addition. -/
theorem HasEnergyTimeDerivative.add (T : HilbertTriple V H) (I : Set ℝ)
    {u w : Lp V 2 ((volume : Measure ℝ).restrict I)}
    {g k : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict I)}
    (hu : HasEnergyTimeDerivative T I u g)
    (hw : HasEnergyTimeDerivative T I w k) :
    HasEnergyTimeDerivative T I (u + w) (g + k) := by
  intro η hη hηc hηI v
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hui := energyTest_integrable T I (deriv η) hη' hηc.deriv u v
  have hwi := energyTest_integrable T I (deriv η) hη' hηc.deriv w v
  have hgi := dualTest_integrable I η hη hηc g v
  have hki := dualTest_integrable I η hη hηc k v
  have hleft :
      (∫ t in I, deriv η t * T.pivot (T.inclusion ((u + w) t)) v) =
      (∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) v) +
        ∫ t in I, deriv η t * T.pivot (T.inclusion (w t)) v := by
    rw [← integral_add hui hwi]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u w] with t ht
    have ht' : (u + w) t = u t + w t := by simpa only [Pi.add_apply] using ht
    rw [ht']
    simp [HilbertTriple.pivot, map_add, mul_add]
  have hright : (∫ t in I, η t * (g + k) t v) =
      (∫ t in I, η t * g t v) + ∫ t in I, η t * k t v := by
    rw [← integral_add hgi hki]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add g k] with t ht
    have ht' : (g + k) t = g t + k t := by simpa only [Pi.add_apply] using ht
    rw [ht']
    simp [mul_add]
  calc
    -(∫ t in I, deriv η t * T.pivot (T.inclusion ((u + w) t)) v) =
        -((∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) v) +
          ∫ t in I, deriv η t * T.pivot (T.inclusion (w t)) v) := by rw [hleft]
    _ = (∫ t in I, η t * g t v) + ∫ t in I, η t * k t v := by
      rw [neg_add, hu η hη hηc hηI v, hw η hη hηc hηI v]
    _ = ∫ t in I, η t * (g + k) t v := hright.symm

/-- The distributional time derivative commutes with real scalar multiplication. -/
theorem HasEnergyTimeDerivative.smul (T : HilbertTriple V H) (I : Set ℝ)
    {u : Lp V 2 ((volume : Measure ℝ).restrict I)}
    {g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict I)}
    (hu : HasEnergyTimeDerivative T I u g) (c : ℝ) :
    HasEnergyTimeDerivative T I (c • u) (c • g) := by
  intro η hη hηc hηI v
  have hleft :
      (∫ t in I, deriv η t * T.pivot (T.inclusion ((c • u) t)) v) =
      c * (∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) v) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c u] with t ht
    have ht' : (c • u) t = c • u t := by simpa only [Pi.smul_apply] using ht
    rw [ht']
    simp [HilbertTriple.pivot, map_smul, smul_eq_mul]
    ring
  have hright : (∫ t in I, η t * (c • g) t v) =
      c * (∫ t in I, η t * g t v) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul c g] with t ht
    have ht' : (c • g) t = c • g t := by simpa only [Pi.smul_apply] using ht
    rw [ht']
    simp [smul_eq_mul]
    ring
  rw [hleft, hright]
  calc
    -(c * (∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) v)) =
        c * -(∫ t in I, deriv η t * T.pivot (T.inclusion (u t)) v) := by ring
    _ = c * (∫ t in I, η t * g t v) := by rw [hu η hη hηc hηI v]

/-- An L² dual-valued derivative represented by scalar energy tests is unique. -/
theorem energyDerivative_unique (T : HilbertTriple V H) (I : Set ℝ) (hI : IsOpen I)
    (u : Lp V 2 ((volume : Measure ℝ).restrict I))
    (g g' : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict I))
    (hg : HasEnergyTimeDerivative T I u g)
    (hg' : HasEnergyTimeDerivative T I u g') : g = g' := by
  let : CompleteSpace V := T.completeV
  have : CompleteSpace (V →L[ℝ] ℝ) := inferInstance
  apply Lp.ext
  apply MathLeanDirichletHeatKernelBounds.Internal.ae_eq_of_smoothTimeTest_integrals_eq
    I hI _ _ (Lp.memLp g) (Lp.memLp g')
  intro η hη hsupp htsupp
  have hηLp : MemLp η 2 ((volume : Measure ℝ).restrict I) :=
    (hη.continuous.memLp_of_hasCompactSupport hsupp).mono_measure
      Measure.restrict_le_self
  have hgi : Integrable (fun t => η t • (g t : V →L[ℝ] ℝ))
      ((volume : Measure ℝ).restrict I) :=
    memLp_one_iff_integrable.mp (hηLp.smul (Lp.memLp g))
  have hg'i : Integrable (fun t => η t • (g' t : V →L[ℝ] ℝ))
      ((volume : Measure ℝ).restrict I) :=
    memLp_one_iff_integrable.mp (hηLp.smul (Lp.memLp g'))
  apply ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.integral_apply hgi v, ContinuousLinearMap.integral_apply hg'i v]
  simp only [_root_.smul_apply, smul_eq_mul]
  exact (hg η hη hsupp htsupp v).symm.trans (hg' η hη hsupp htsupp v)

/-- Integration by parts for two compactly supported smooth scalar time paths. -/
theorem smoothTime_integral_mul_deriv (ρ η : ℝ → ℝ)
    (hρ : ContDiff ℝ ∞ ρ) (hη : ContDiff ℝ ∞ η)
    (hρc : HasCompactSupport ρ) (hηc : HasCompactSupport η) :
    (∫ t, ρ t * deriv η t) = -(∫ t, deriv ρ t * η t) := by
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2
  have hη' : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.mp hη).2
  have hρLp : MemLp ρ 2 (volume : Measure ℝ) :=
    hρ.continuous.memLp_of_hasCompactSupport hρc
  have hηLp : MemLp η 2 (volume : Measure ℝ) :=
    hη.continuous.memLp_of_hasCompactSupport hηc
  have hρ'Lp : MemLp (deriv ρ) 2 (volume : Measure ℝ) :=
    hρ'.continuous.memLp_of_hasCompactSupport hρc.deriv
  have hη'Lp : MemLp (deriv η) 2 (volume : Measure ℝ) :=
    hη'.continuous.memLp_of_hasCompactSupport hηc.deriv
  have hi₁ : Integrable (fun t => ρ t * deriv η t) (volume : Measure ℝ) := by
    change Integrable (ρ * deriv η) _
    exact memLp_one_iff_integrable.mp (hρLp.smul hη'Lp)
  have hi₂ : Integrable (fun t => deriv ρ t * η t) (volume : Measure ℝ) := by
    change Integrable (deriv ρ * η) _
    exact memLp_one_iff_integrable.mp (hρ'Lp.smul hηLp)
  have hi₃ : Integrable (fun t => ρ t * η t) (volume : Measure ℝ) := by
    change Integrable (ρ * η) _
    exact memLp_one_iff_integrable.mp (hρLp.smul hηLp)
  exact MeasureTheory.integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => (hρ.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => (hη.differentiable (by norm_num) x).hasDerivAt)
    hi₁ hi₂ hi₃

/-- A smooth scalar path times a fixed energy vector has the expected pivot derivative. -/
theorem smoothScalarPath_hasEnergyTimeDerivative (T : HilbertTriple V H)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (v : V)
    (u : Lp V 2 ((volume : Measure ℝ).restrict Set.univ))
    (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict Set.univ))
    (hu : (u : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict Set.univ]
      fun t => ρ t • v)
    (hg : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict Set.univ]
      fun t => deriv ρ t • T.pivot (T.inclusion v)) :
    HasEnergyTimeDerivative T Set.univ u g := by
  intro η hη hηc _ w
  let c := T.pivot (T.inclusion v) w
  have hu' : (u : ℝ → V) =ᵐ[(volume : Measure ℝ)] (fun t => ρ t • v) := by
    simpa only [Measure.restrict_univ] using hu
  have hg' : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ)]
      (fun t => deriv ρ t • T.pivot (T.inclusion v)) := by
    simpa only [Measure.restrict_univ] using hg
  have hleft : (∫ t in Set.univ, deriv η t * T.pivot (T.inclusion (u t)) w) =
      ∫ t, deriv η t * (ρ t * c) := by
    rw [setIntegral_univ]
    apply integral_congr_ae
    filter_upwards [hu'] with t ht
    simp [ht, HilbertTriple.pivot, c, smul_eq_mul]
  have hright : (∫ t in Set.univ, η t * g t w) =
      ∫ t, η t * (deriv ρ t * c) := by
    rw [setIntegral_univ]
    apply integral_congr_ae
    filter_upwards [hg'] with t ht
    simp [ht, c, smul_eq_mul]
  rw [hleft, hright]
  calc
    -(∫ t, deriv η t * (ρ t * c)) =
        -((∫ t, ρ t * deriv η t) * c) := by
          rw [← integral_mul_const]
          congr 1
          apply integral_congr_ae
          filter_upwards [] with t
          ring
    _ = (∫ t, deriv ρ t * η t) * c := by
      rw [smoothTime_integral_mul_deriv ρ η hρ hη hρc hηc]
      ring
    _ = ∫ t, η t * (deriv ρ t * c) := by
      rw [← integral_mul_const]
      apply integral_congr_ae
      filter_upwards [] with t
      ring

/-- A compactly supported smooth scalar path gives an element of the derivative
graph, and its dual derivative is the only L² representative of that derivative. -/
theorem smoothScalarPath_energyTimeClass (T : HilbertTriple V H)
    (ρ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (v : V) :
    ∃ (u : Lp V 2 ((volume : Measure ℝ).restrict Set.univ))
      (g : Lp (V →L[ℝ] ℝ) 2 ((volume : Measure ℝ).restrict Set.univ)),
      (u : ℝ → V) =ᵐ[(volume : Measure ℝ).restrict Set.univ]
        (fun t => ρ t • v) ∧
      (g : ℝ → V →L[ℝ] ℝ) =ᵐ[(volume : Measure ℝ).restrict Set.univ]
        (fun t => deriv ρ t • T.pivot (T.inclusion v)) ∧
      HasEnergyTimeDerivative T Set.univ u g ∧
      ∀ g', HasEnergyTimeDerivative T Set.univ u g' → g' = g := by
  let : CompleteSpace V := T.completeV
  have : CompleteSpace (V →L[ℝ] ℝ) := inferInstance
  let μ : Measure ℝ := (volume : Measure ℝ).restrict Set.univ
  have hρLp : MemLp ρ 2 μ :=
    (hρ.continuous.memLp_of_hasCompactSupport hρc).mono_measure
      Measure.restrict_le_self
  have hρ' : ContDiff ℝ ∞ (deriv ρ) := (contDiff_infty_iff_deriv.mp hρ).2
  have hρ'Lp : MemLp (deriv ρ) 2 μ :=
    (hρ'.continuous.memLp_of_hasCompactSupport hρc.deriv).mono_measure
      Measure.restrict_le_self
  have huLp : MemLp (fun t => ρ t • v) 2 μ :=
    hρLp.smul (memLp_top_const v)
  have hv'Lp : MemLp (fun t => deriv ρ t • v) 2 μ :=
    hρ'Lp.smul (memLp_top_const v)
  have hgLp : MemLp (fun t => deriv ρ t • T.pivot (T.inclusion v)) 2 μ := by
    have hx := (T.pivotCLM.comp T.inclusion).comp_memLp' hv'Lp
    change MemLp (fun t => T.pivotCLM (T.inclusion (deriv ρ t • v))) 2 μ at hx
    simpa only [map_smul, HilbertTriple.pivotCLM_apply] using hx
  let u := huLp.toLp (fun t => ρ t • v)
  let g := hgLp.toLp (fun t => deriv ρ t • T.pivot (T.inclusion v))
  have hu : (u : ℝ → V) =ᵐ[μ] (fun t => ρ t • v) := huLp.coeFn_toLp
  have hg : (g : ℝ → V →L[ℝ] ℝ) =ᵐ[μ]
      (fun t => deriv ρ t • T.pivot (T.inclusion v)) := hgLp.coeFn_toLp
  have hpath := smoothScalarPath_hasEnergyTimeDerivative T ρ hρ hρc v u g hu hg
  exact ⟨u, g, hu, hg, hpath,
    fun g' hg' => energyDerivative_unique T Set.univ isOpen_univ u g' g hg' hpath⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
