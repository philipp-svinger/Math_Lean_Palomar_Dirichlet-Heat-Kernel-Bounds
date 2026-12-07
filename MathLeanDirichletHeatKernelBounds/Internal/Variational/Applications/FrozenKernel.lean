/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ConcreteSolutions

/-! The literal symmetrized translation-invariant kernel frozen at a point. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

variable {d : ℕ}

open MeasureTheory Set
open MathLeanDirichletHeatKernelBounds
open MathLeanDirichletHeatKernelBounds.Internal.Variational.ConcreteSolutions
open scoped ENNReal

private def frozenHalf : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)

private theorem frozenHalf_add : frozenHalf + frozenHalf = 1 := by
  dsimp [frozenHalf]
  have hhalf : (1 / 2 : ℝ) + (1 / 2 : ℝ) = 1 := by norm_num
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), hhalf,
    ENNReal.ofReal_one]

private theorem le_frozenHalf_add {z a b : ℝ≥0∞} (hza : z ≤ a) (hzb : z ≤ b) :
    z ≤ frozenHalf * (a + b) := by
  calc
    z = (frozenHalf + frozenHalf) * z := by rw [frozenHalf_add]; simp
    _ = frozenHalf * z + frozenHalf * z := add_mul _ _ _
    _ ≤ frozenHalf * a + frozenHalf * b :=
      add_le_add (mul_le_mul_right hza frozenHalf) (mul_le_mul_right hzb frozenHalf)
    _ = frozenHalf * (a + b) := (mul_add _ _ _).symm

private theorem frozenHalf_add_le {a b z : ℝ≥0∞} (haz : a ≤ z) (hbz : b ≤ z) :
    frozenHalf * (a + b) ≤ z := by
  calc
    frozenHalf * (a + b) = frozenHalf * a + frozenHalf * b := mul_add _ _ _
    _ ≤ frozenHalf * z + frozenHalf * z :=
      add_le_add (mul_le_mul_right haz frozenHalf) (mul_le_mul_right hbz frozenHalf)
    _ = (frozenHalf + frozenHalf) * z := (add_mul _ _ _).symm
    _ = z := by rw [frozenHalf_add]; simp

/-- The symmetrized jump kernel at the frozen point `(t₀,x₀)`. -/
def frozenJumpKernel (K : Kernel d) (t₀ : ℝ) (x₀ h : Space d) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 2 : ℝ) *
    (K t₀ (x₀ + h) x₀ + K t₀ (x₀ - h) x₀)

/-- The spatially translation-invariant kernel obtained by evaluating the frozen
jump kernel at `x-y`. Its present-time argument is deliberately ignored. -/
def frozenKernel (K : Kernel d) (t₀ : ℝ) (x₀ : Space d) : Kernel d :=
  fun _ x y => frozenJumpKernel K t₀ x₀ (x - y)

/-- Full-carrier characterization of the frozen jump kernel. -/
theorem frozenJumpKernel_eq (K : Kernel d) (t₀ : ℝ) (x₀ h : Space d) :
    frozenJumpKernel K t₀ x₀ h =
      ENNReal.ofReal (1 / 2 : ℝ) *
        (K t₀ (x₀ + h) x₀ + K t₀ (x₀ - h) x₀) := rfl

/-- Full-carrier characterization of the frozen kernel, including diagonal values. -/
theorem frozenKernel_eq (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (t : ℝ) (x y : Space d) :
    frozenKernel K t₀ x₀ t x y = frozenJumpKernel K t₀ x₀ (x - y) := rfl

/-- The symmetrized frozen jump kernel is even, with no assumptions on `K`. -/
theorem frozenJumpKernel_even (K : Kernel d) (t₀ : ℝ) (x₀ h : Space d) :
    frozenJumpKernel K t₀ x₀ (-h) = frozenJumpKernel K t₀ x₀ h := by
  simp [frozenJumpKernel, sub_eq_add_neg, add_comm]

/-- Measurability of the frozen jump section follows from the original joint
measurability by the two affine pullbacks at fixed time `t₀`. -/
theorem frozenJumpKernel_measurable {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (t₀ : ℝ) (x₀ : Space d) :
    Measurable (fun h : Space d => frozenJumpKernel K t₀ x₀ h) := by
  have hplusMap : Continuous (fun h : Space d => (t₀, x₀ + h, x₀)) :=
    continuous_const.prodMk ((continuous_const.add continuous_id).prodMk continuous_const)
  have hminusMap : Continuous (fun h : Space d => (t₀, x₀ - h, x₀)) :=
    continuous_const.prodMk ((continuous_const.sub continuous_id).prodMk continuous_const)
  have hplus : Measurable (fun h : Space d => K t₀ (x₀ + h) x₀) :=
    hK.1.comp hplusMap.measurable
  have hminus : Measurable (fun h : Space d => K t₀ (x₀ - h) x₀) :=
    hK.1.comp hminusMap.measurable
  change Measurable (fun h : Space d =>
    ENNReal.ofReal (1 / 2 : ℝ) *
      (K t₀ (x₀ + h) x₀ + K t₀ (x₀ - h) x₀))
  exact measurable_const.mul (hplus.add hminus)

/-- The frozen kernel is measurable jointly in its present time and both
spatial variables. The proof pulls the original joint measurable function back
through the frozen-time affine maps and the difference map `x-y`. -/
theorem frozenKernel_measurable {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (t₀ : ℝ) (x₀ : Space d) :
    Measurable (fun z : ℝ × Space d × Space d =>
      frozenKernel K t₀ x₀ z.1 z.2.1 z.2.2) := by
  have hdiff : Continuous (fun z : ℝ × Space d × Space d => z.2.1 - z.2.2) :=
    (continuous_snd.fst).sub continuous_snd.snd
  change Measurable (fun z : ℝ × Space d × Space d =>
    frozenJumpKernel K t₀ x₀ (z.2.1 - z.2.2))
  exact (frozenJumpKernel_measurable hK t₀ x₀).comp hdiff.measurable

/-- The present-time argument of the frozen kernel has no effect. -/
theorem frozenKernel_time_independent (K : Kernel d) (t₀ : ℝ) (x₀ : Space d)
    (t t' : ℝ) (x y : Space d) :
    frozenKernel K t₀ x₀ t x y = frozenKernel K t₀ x₀ t' x y := rfl

/-- Simultaneously translating both spatial arguments leaves the frozen kernel
unchanged. -/
theorem frozenKernel_translation_invariant (K : Kernel d) (t₀ : ℝ)
    (x₀ : Space d) (t : ℝ) (a x y : Space d) :
    frozenKernel K t₀ x₀ t (x + a) (y + a) = frozenKernel K t₀ x₀ t x y := by
  change frozenJumpKernel K t₀ x₀ ((x + a) - (y + a)) =
    frozenJumpKernel K t₀ x₀ (x - y)
  exact congrArg (frozenJumpKernel K t₀ x₀) (by abel)

/-- The literal frozen kernel has the same ellipticity parameters as the source
kernel. No Hölder, exponent-range, or regularity assumptions are needed. -/
theorem frozenKernel_isElliptic {s «λ» Λ : ℝ} {K : Kernel d}
    (hK : IsEllipticKernel s «λ» Λ K) (t₀ : ℝ) (x₀ : Space d) :
    IsEllipticKernel s «λ» Λ (frozenKernel K t₀ x₀) := by
  refine ⟨frozenKernel_measurable hK t₀ x₀, ?_, ?_⟩
  · intro t x y
    change frozenJumpKernel K t₀ x₀ (x - y) =
      frozenJumpKernel K t₀ x₀ (y - x)
    have hyx : y - x = -(x - y) := by abel
    rw [hyx]
    exact (frozenJumpKernel_even K t₀ x₀ (x - y)).symm
  · intro t x y hxy
    have hplusNe : x₀ + (x - y) ≠ x₀ := by
      apply sub_ne_zero.mp
      rw [show (x₀ + (x - y)) - x₀ = x - y by abel]
      exact sub_ne_zero.mpr hxy
    have hminusNe : x₀ - (x - y) ≠ x₀ := by
      apply sub_ne_zero.mp
      rw [show (x₀ - (x - y)) - x₀ = -(x - y) by abel]
      exact neg_ne_zero.mpr (sub_ne_zero.mpr hxy)
    have hplusNorm : ‖(x₀ + (x - y)) - x₀‖ = ‖x - y‖ := by
      rw [show (x₀ + (x - y)) - x₀ = x - y by abel]
    have hminusNorm : ‖(x₀ - (x - y)) - x₀‖ = ‖x - y‖ := by
      rw [show (x₀ - (x - y)) - x₀ = -(x - y) by abel, norm_neg]
    have hplus := hK.2.2 t₀ (x₀ + (x - y)) x₀ hplusNe
    have hminus := hK.2.2 t₀ (x₀ - (x - y)) x₀ hminusNe
    rw [hplusNorm] at hplus
    rw [hminusNorm] at hminus
    refine ⟨?_, ?_⟩
    · change ENNReal.ofReal («λ» / ‖x - y‖ ^ ((d : ℝ) + 2 * s)) ≤
        ENNReal.ofReal (1 / 2 : ℝ) *
          (K t₀ (x₀ + (x - y)) x₀ + K t₀ (x₀ - (x - y)) x₀)
      exact le_frozenHalf_add hplus.1 hminus.1
    · change ENNReal.ofReal (1 / 2 : ℝ) *
        (K t₀ (x₀ + (x - y)) x₀ + K t₀ (x₀ - (x - y)) x₀) ≤
          ENNReal.ofReal (Λ / ‖x - y‖ ^ ((d : ℝ) + 2 * s))
      exact frozenHalf_add_le hplus.2 hminus.2

/-- Instantiate the bounded-open solver with the frozen kernel and an actual
spacetime `L²` source, retaining its zero-exterior and initial-trace outputs. -/
theorem frozenKernel_l2Source_publicSolution
    {d : ℕ} (hd : 0 < d) {s «λ» Λ b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hb : 0 < b)
    (D : Set (Space d)) (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    {K : Kernel d} (hK : IsEllipticKernel s «λ» Λ K)
    (t₀ : ℝ) (x₀ : Space d) (hlambda : 0 < «λ») (hΛ : «λ» ≤ Λ)
    (f : SpaceTime d → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Ioo 0 b ×ˢ D)))
    (g₀ : Space d → ℝ) (hg₀ : MemLp g₀ 2 (volume.restrict D)) :
    ∃ u : SpaceTime d → ℝ,
      IsWeakSolution s (frozenKernel K t₀ x₀) (Set.Ioo 0 b) D u f ∧
      (∀ t x, x ∉ D → u (t, x) = 0) ∧ HasInitialTrace D u g₀ := by
  exact boundedOpen_l2Source_publicSolution hd hs0 hs1 hb D hD hbD
    (K := frozenKernel K t₀ x₀) (frozenKernel_isElliptic hK t₀ x₀)
    hlambda hΛ f hf g₀ hg₀

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
