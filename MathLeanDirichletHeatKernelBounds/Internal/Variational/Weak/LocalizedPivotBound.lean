/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.LocalizedMixedForcing
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Essential domain-L² bounds for represented energy paths. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- A full-space representative of an `L²(Hˢ₀)` path has the expected
essential domain-L² bound, controlled by its actual mixed `L∞(L²)` norm.
The domain representative is obtained by restricting the full-space `L²`
class, rather than assumed as a separate path. -/
theorem representedEnergy_domain_pivot_bound
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D : Set (Space d)}
    (W : Lp (HsZero d s D) 2 (volume.restrict I))
    (w : SpaceTime d → ℝ)
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W t : HsZero d s D) : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => w (t, x)))
    (hN : mixedLpNorm ∞ 2 I D w < ∞) :
    ∀ᵐ t ∂volume.restrict I,
      ‖HsZero.toL2Domain s D (W t)‖ ≤ (mixedLpNorm ∞ 2 I D w).toReal := by
  let exactNormedAddCommGroup : NormedAddCommGroup (HsZero d s D) := inferInstance
  let exactInnerProductSpaceHsZero : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  let path : ℝ → Lp ℝ 2 (volume.restrict D) :=
    fun t => HsZero.toL2Domain s D (W t)
  have hpathMeasurable : AEStronglyMeasurable path (volume.restrict I) := by
    simpa only [path, HsZero.toL2DomainCLM_apply] using
      (HsZero.toL2DomainCLM s D).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable W)
  have hpathRep : ∀ᵐ t ∂volume.restrict I,
      (path t : Space d → ℝ) =ᵐ[volume.restrict D] (fun x => w (t, x)) := by
    filter_upwards [hrep] with t ht
    have hrestrict :
        (HsZero.toL2Domain s D (W t) : Space d → ℝ) =ᵐ[volume.restrict D]
          (Hs.toL2 s ((W t : HsZero d s D) : Hs d s) : Space d → ℝ) :=
      LpToLpRestrictCLM_coeFn ℝ D
        (Hs.toL2 s ((W t : HsZero d s D) : Hs d s))
    exact hrestrict.trans (ht.filter_mono (ae_mono Measure.restrict_le_self))
  have hnormAe : ∀ᵐ t ∂volume.restrict I,
      ‖path t‖ₑ = eLpNorm (fun x => w (t, x)) 2 (volume.restrict D) := by
    filter_upwards [hpathRep] with t ht
    rw [Lp.eNorm_def]
    exact eLpNorm_congr_ae ht
  have hpathNorm :
      eLpNorm path ∞ (volume.restrict I) = mixedLpNorm ∞ 2 I D w := by
    unfold mixedLpNorm
    calc
      eLpNorm path ∞ (volume.restrict I) =
          eLpNorm (fun t => ‖path t‖ₑ) ∞ (volume.restrict I) :=
        (eLpNorm_eNorm path hpathMeasurable).symm
      _ = eLpNorm
          (fun t => eLpNorm (fun x => w (t, x)) 2 (volume.restrict D))
          ∞ (volume.restrict I) := eLpNorm_congr_ae hnormAe
  have hpathMem : MemLp path ∞ (volume.restrict I) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (p := ∞) (by norm_num), hpathNorm]
    exact hN
  have hpathLpNorm :
      lpNorm path ∞ (volume.restrict I) = (mixedLpNorm ∞ 2 I D w).toReal := by
    rw [← toReal_eLpNorm, hpathNorm]
  filter_upwards [ae_le_lpNorm_exponent_top hpathMem] with t ht
  rw [hpathLpNorm] at ht
  exact ht

/-- A ball-cutoff energy path inherits an essential domain-L² bound from the
original mixed norm on the larger domain. The cutoff and restriction are
applied to the actual scalar representative. -/
theorem ballCutoff_energy_pivot_bound
    {d : ℕ} {s : ℝ} {I : Set ℝ} {D E : Set (Space d)}
    (hD : MeasurableSet D) (hDE : D ⊆ E)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (W : Lp (HsZero d s D) 2 (volume.restrict I))
    (u : SpaceTime d → ℝ)
    (hrep : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W t : HsZero d s D) : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => ballCutoff x₀ R hR x * u (t, x)))
    (hu : AEStronglyMeasurable u (volume.restrict (I ×ˢ E)))
    (hN : mixedLpNorm ∞ 2 I E u < ∞) :
    ∀ᵐ t ∂volume.restrict I,
      ‖HsZero.toL2Domain s D (W t)‖ ≤ (mixedLpNorm ∞ 2 I E u).toReal := by
  let wcut : SpaceTime d → ℝ := fun z => ballCutoff x₀ R hR z.2 * u z
  have hcut := mixedLpNorm_ballCutoff_restrict_le ∞ 2 I hD hDE x₀ R hR u hu
  have hcutNorm : mixedLpNorm ∞ 2 I D wcut < ∞ := by
    apply lt_of_le_of_lt ?_ hN
    simpa only [wcut] using hcut.2
  have hrepCut : ∀ᵐ t ∂volume.restrict I,
      (Hs.toL2 s ((W t : HsZero d s D) : Hs d s) : Space d → ℝ)
        =ᵐ[volume] (fun x => wcut (t, x)) := by
    filter_upwards [hrep] with t ht
    simpa only [wcut] using ht
  have hlocal := representedEnergy_domain_pivot_bound W wcut hrepCut hcutNorm
  have hcutLe : mixedLpNorm ∞ 2 I D wcut ≤ mixedLpNorm ∞ 2 I E u := by
    simpa only [wcut] using hcut.2
  have hcutLeReal : (mixedLpNorm ∞ 2 I D wcut).toReal ≤
      (mixedLpNorm ∞ 2 I E u).toReal :=
    ENNReal.toReal_mono hN.ne hcutLe
  filter_upwards [hlocal] with t ht
  exact ht.trans hcutLeReal

end MathLeanDirichletHeatKernelBounds.Internal.Variational
