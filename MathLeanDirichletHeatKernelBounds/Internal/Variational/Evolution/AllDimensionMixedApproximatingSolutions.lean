/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Evolution.MixedSolver
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AllDimensionMixedSourceApproximation

/-! Bounded-source approximating solves in every positive dimension.
The Hilbert L¹-source solver is unchanged; the bounded-source sequence is
constructed by the all-dimension strict mixed approximation theorem. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Construct solutions of every bounded approximation with the same dual
source, integrable Hilbert source, and arbitrary Hilbert initial datum.
The spatial dual pairing holds simultaneously for all energy vectors.
The original mixed norm controls the sources, and finite admissible lower
exponents give convergence even when an original exponent is infinite.
This theorem does not assert convergence of the solutions themselves. -/
theorem all_dimension_mixedSource_approximating_solutions
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {d : ℕ} {s a b : ℝ} {D : Set (Space d)}
    (T : HilbertTriple V (Lp ℝ 2 (volume.restrict D))) (A : MeasurableEnergyForm T)
    (hab : a < b) (hD : MeasurableSet D) (hbD : Bornology.IsBounded D)
    (hs : 0 < s) (hdNat : 0 < d) (q r : ℝ≥0∞)
    (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (f : SpaceTime d → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ D)))
    (hN : mixedLpNorm q r (Ioo a b) D f < ∞)
    (F₀ : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
    (k : ℝ → Lp ℝ 2 (volume.restrict D))
    (hk : Integrable k (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (Q P : ℝ≥0∞)
      (G : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (u : ℕ → Lp V 2 (volume.restrict (Ioo a b)))
      (g : ℕ → Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℕ → ℝ → Lp ℝ 2 (volume.restrict D)),
      1 ≤ Q ∧ Q ≤ q ∧ Q < ∞ ∧ 1 ≤ P ∧ P ≤ r ∧ P < ∞ ∧
      2 * s * invExponent Q + (d : ℝ) * invExponent P < 2 * s ∧
      (∀ n, IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ (u n) (g n) (h n) ∧
        (∀ᵐ t ∂volume.restrict (Ioo a b), ∀ v : V,
          G n t v = ∫ x in D, boundedSourceApprox (hf.mk f) n (t, x) *
            (T.inclusion v) x) ∧
        mixedLpNorm q r (Ioo a b) D (boundedSourceApprox (hf.mk f) n) ≤
          mixedLpNorm q r (Ioo a b) D f) ∧
      Tendsto (fun n => mixedLpNorm Q P (Ioo a b) D
        (fun z => boundedSourceApprox (hf.mk f) n z - f z)) atTop (𝓝 0) ∧
      (q ≠ ∞ → r ≠ ∞ → Tendsto (fun n => mixedLpNorm q r (Ioo a b) D
        (fun z => boundedSourceApprox (hf.mk f) n z - f z)) atTop (𝓝 0)) ∧
      (∀ n m, IsParabolicSolutionL1H T A a b (G n - G m) 0 0
        (u n - u m) (g n - g m) (h n - h m)) := by
  obtain ⟨Q, P, hQ1, hQq, hQ, hP1, hPr, hP, hQP, ha, ht, htf⟩ :=
    all_dimension_mixedSource_ae_bounded_approximation hs hdNat q r hq hr hgap a b D hbD f hf hN
  have hex (n : ℕ) :
      ∃ F : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)),
        (∀ᵐ t ∂volume.restrict (Ioo a b),
          ‖F t‖ₑ ≤ ENNReal.ofReal ‖T.inclusion‖ *
            (volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal (n : ℝ)) ∧
          ∀ v : V, F t v = ∫ x in D,
            boundedSourceApprox (hf.mk f) n (t, x) * (T.inclusion v) x) ∧
        eLpNorm F 2 (volume.restrict (Ioo a b)) ≤
          (ENNReal.ofReal ‖T.inclusion‖ *
            (volume D ^ (1 / 2 : ℝ) * ENNReal.ofReal (n : ℝ))) *
            volume (Ioo a b) ^ (1 / 2 : ℝ) :=
    boundedSource_dual_memLp (a := a) (b := b) T hD hbD
      (boundedSourceApprox (hf.mk f) n) (ha n).1.aestronglyMeasurable n
        (Eventually.of_forall (ha n).2.1)
  choose G hG hGn using hex
  have hsolve (n : ℕ) : ∃ (u : Lp V 2 (volume.restrict (Ioo a b)))
      (g : Lp (V →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b)))
      (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsParabolicSolutionL1H T A a b (F₀ + G n) k h₀ u g h := by
    obtain ⟨u, ⟨g, h, hu⟩, _⟩ :=
      parabolic_exists_unique_l1H T A a b hab (F₀ + G n) k hk h₀
    exact ⟨u, g, h, hu⟩
  choose u g h hu using hsolve
  refine ⟨Q, P, G, u, g, h, hQ1, hQq, hQ, hP1, hPr, hP, hQP, ?_, ht, htf, ?_⟩
  · intro n
    exact ⟨hu n, (hG n).mono (fun _ ht => ht.2), (ha n).2.2.2⟩
  · intro n m
    simpa only [add_sub_add_left_eq_sub] using (hu n).sub_common_data (hu m)

end MathLeanDirichletHeatKernelBounds.Internal.Variational
