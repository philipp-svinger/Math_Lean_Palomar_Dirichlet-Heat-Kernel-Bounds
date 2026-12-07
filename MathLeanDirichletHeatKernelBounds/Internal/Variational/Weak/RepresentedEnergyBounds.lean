/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.PublicBridge
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.Representatives
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ParabolicEnergy

/-! Energy bounds for actual representatives of an `L²` energy path. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal InnerProductSpace

/-- The all-time `L²(D)` sections and zero exterior values identify an actual
spacetime representative with the full-space representative of its `HsZero`
path at almost every time. -/
theorem representedEnergy_fullSpace_sections {d : ℕ} {s a b : ℝ}
    (D : Set (Space d)) (hD : MeasurableSet D)
    (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcompat : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((w : ℝ → HsZero d s D) t)))
    (hu0 : ∀ t x, x ∉ D → u (t, x) = 0)
    (hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      (fun x => u (t, x)) =ᵐ[volume]
        ⇑(Hs.toL2 s ((w : ℝ → HsZero d s D) t : Hs d s)) := by
  have hcompat' : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => HsZero.toL2Domain s D ((w : ℝ → HsZero d s D) t)) := by
    filter_upwards [hcompat] with t ht
    simpa only [hT, HsZero.toL2DomainCLM_apply] using ht
  exact energyRepresentative_ae_energySections D hD
    (w : ℝ → HsZero d s D) u h hcompat' hu0 hsections

/-- The integrated full-space fractional energy of an actual representative
is bounded by the squared norm of its `L²_t(HsZero)` path. -/
theorem representedEnergy_fractionalEnergy_le {d : ℕ} {s a b : ℝ}
    (D : Set (Space d)) (hD : MeasurableSet D)
    (w : Lp (HsZero d s D) 2 (volume.restrict (Ioo a b)))
    (T : HilbertTriple (HsZero d s D) (Lp ℝ 2 (volume.restrict D)))
    (hT : T.inclusion = HsZero.toL2DomainCLM s D)
    (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D))
    (hcompat : h =ᵐ[volume.restrict (Ioo a b)]
      (fun t => T.inclusion ((w : ℝ → HsZero d s D) t)))
    (hu0 : ∀ t x, x ∉ D → u (t, x) = 0)
    (hsections : ∀ t ∈ Icc a b,
      ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) :
    (∫⁻ t in Ioo a b, fractionalEnergy s univ univ (fun x => u (t, x))) ≤
      ENNReal.ofReal (‖w‖ ^ 2) := by
  let : NormedAddCommGroup (HsZero d s D) := inferInstance
  let : InnerProductSpace ℝ (HsZero d s D) := inferInstance
  have hrep := representedEnergy_fullSpace_sections D hD w T hT u h hcompat hu0 hsections
  have henergy := energyPath_integratedEnergy_le (I := Ioo a b) (D := D)
    (fun t => (w : ℝ → HsZero d s D) t) (Lp.memLp w) u
    (hrep.mono fun _ ht => ht.symm)
  calc
    _ ≤ ENNReal.ofReal (∫ t in Ioo a b,
        ‖(w : ℝ → HsZero d s D) t‖ ^ 2) := henergy
    _ = ENNReal.ofReal (‖w‖ ^ 2) :=
      congrArg ENNReal.ofReal (energyLp_integral_norm_sq (V := HsZero d s D) w)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
