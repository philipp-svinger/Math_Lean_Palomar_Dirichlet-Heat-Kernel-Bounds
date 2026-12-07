/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConcreteSolutions
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives

/-! A continuous compatible trace selects a concrete representative of an
existing zero-exterior parabolic-energy path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- Identify a measurable spacetime function as a representative of an
existing parabolic-energy path from its first component and full-space
sections. -/
theorem ParabolicEnergy.represents_of_fst_eq
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I : Set ℝ}
    (U : ParabolicEnergy d s D I)
    (w : Lp (HsZero d s D) 2 (volume.restrict I))
    (hfst : U.val.1 = w)
    (φ : SpaceTime d → ℝ)
    (hφ : AEStronglyMeasurable φ (volume.restrict (I ×ˢ univ)))
    (hsections : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s (((w : ℝ → HsZero d s D) t) : Hs d s) : Space d → ℝ) =ᵐ[volume]
        (fun x => φ (t, x))) :
    ParabolicEnergy.Represents U φ := by
  have hfstFn :
      (U.val.1 : ℝ → HsZero d s D) = (w : ℝ → HsZero d s D) :=
    congrArg (fun v : Lp (HsZero d s D) 2 (volume.restrict I) =>
      (v : ℝ → HsZero d s D)) hfst
  have hspatial (t : ℝ) :
      parabolicEnergyInclusion d s D (((U.val.1 : ℝ → HsZero d s D) t)) =
        Hs.toL2 s (((w : ℝ → HsZero d s D) t) : Hs d s) := by
    exact congrArg (fun v : HsZero d s D => Hs.toL2 s (v : Hs d s))
      (congrFun hfstFn t)
  have hspatialFn (t : ℝ) :
      (parabolicEnergyInclusion d s D (((U.val.1 : ℝ → HsZero d s D) t)) : Space d → ℝ) =
        (Hs.toL2 s (((w : ℝ → HsZero d s D) t) : Hs d s) : Space d → ℝ) :=
    congrArg (fun v : Lp ℝ 2 (volume : Measure (Space d)) =>
      (v : Space d → ℝ)) (hspatial t)
  refine ⟨hφ, ?_⟩
  filter_upwards [hsections] with t ht
  exact (Filter.EventuallyEq.of_eq (hspatialFn t)).trans ht

/-- Given the actual energy path and a continuous compatible domain trace,
choose a concrete zero-exterior representative with that section at every
time. It has finite full-space fractional energy for almost every time and
agrees almost everywhere with every other representative of the same path. -/
theorem ParabolicEnergy.exists_trace_representative
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (hD : MeasurableSet D)
    (U : ParabolicEnergy d s D (Ioo a b))
    (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hh : ContinuousOn h (Icc a b))
    (hae : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D (((U.val.1 : ℝ → HsZero d s D) t)))) :
    ∃ φ : SpaceTime d → ℝ,
      ParabolicEnergy.Represents U φ ∧
      (∀ t x, x ∉ D → φ (t, x) = 0) ∧
      (∀ t, ∃ hm : MemLp (fun x => φ (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => φ (t, x)) = h t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        fractionalEnergy s univ univ (fun x => φ (t, x)) < ∞) ∧
      (∀ χ : SpaceTime d → ℝ, ParabolicEnergy.Represents U χ →
        φ =ᵐ[volume.restrict (Ioo a b ×ˢ univ)] χ) := by
  have hex := ConcreteSolutions.energy_path_spacetime_representative
      D hD (U.val.1 : ℝ → HsZero d s D) (Lp.memLp U.val.1) h hh hae
  let φ : SpaceTime d → ℝ := Classical.choose hex
  have hp := Classical.choose_spec hex
  have hφ := hp.1
  have hφzero := hp.2.1
  have hφsections := hp.2.2.1
  have hφenergy := hp.2.2.2
  have hφsectionsAE := energyRepresentative_ae_energySections D hD
    (U.val.1 : ℝ → HsZero d s D) φ h hae hφzero
    (fun t _ => hφsections t)
  have hφrep : ParabolicEnergy.Represents U φ := by
    apply ParabolicEnergy.represents_of_fst_eq U U.val.1 rfl φ hφ
    filter_upwards [hφsectionsAE] with t ht
    exact ht.symm
  refine ⟨φ, hφrep, hφzero, hφsections, hφenergy, ?_⟩
  intro χ hχ
  exact EnergyIntersection.representatives_ae_eq
    (Q := parabolicEnergyInclusion d s D) hφrep hχ

/-- Source integrability and its actual integral are invariant under changing
between representatives of the same energy path, on any smaller time set. -/
theorem ParabolicEnergy.source_pairing_congr
    {d : ℕ} {s : ℝ} {D : Set (Space d)} {I S : Set ℝ}
    {U : ParabolicEnergy d s D I} {φ ψ : SpaceTime d → ℝ}
    (hφ : ParabolicEnergy.Represents U φ) (hψ : ParabolicEnergy.Represents U ψ)
    (hSI : S ⊆ I) (f : SpaceTime d → ℝ)
    (hf : Integrable (fun z => f z * φ z) (volume.restrict (S ×ˢ D))) :
    Integrable (fun z => f z * ψ z) (volume.restrict (S ×ˢ D)) ∧
      (∫ z in S ×ˢ D, f z * φ z) = ∫ z in S ×ˢ D, f z * ψ z := by
  have heq := EnergyIntersection.representatives_ae_eq
    (Q := parabolicEnergyInclusion d s D) hφ hψ
  have hle : (volume : Measure (SpaceTime d)).restrict (S ×ˢ D) ≤
      volume.restrict (I ×ˢ univ) :=
    Measure.restrict_mono (prod_mono hSI (subset_univ D)) le_rfl
  have heqS := heq.filter_mono (ae_mono hle)
  have hprod : (fun z => f z * φ z) =ᵐ[volume.restrict (S ×ˢ D)]
      (fun z => f z * ψ z) := by
    filter_upwards [heqS] with z hz
    exact congrArg (fun x : ℝ => f z * x) hz
  exact ⟨hf.congr hprod, integral_congr_ae hprod⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
