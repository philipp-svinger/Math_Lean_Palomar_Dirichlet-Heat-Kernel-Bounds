/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakExteriorCutoff

/-! Reusable mathematical consequences and concrete adapters. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.WeakExteriorCutoff

open MeasureTheory Set Metric
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal

/-- The actual ball localization inherits both public local size clauses from
the original weak solution on the containing equation domain. -/
theorem ball_exterior_cutoff_local_mixedLp {d : ℕ}
    {s : ℝ} {K : Kernel d} {I : Set ℝ} {D₀ : Set (Space d)}
    {u f : SpaceTime d → ℝ} (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (hD : ball x₀ (R / 4) ⊆ D₀) :
    mixedLpNorm ∞ 2 I (ball x₀ (R / 4))
        (fun z => ballCutoff x₀ R hR z.2 * u z) < ∞ ∧
      mixedLpNorm 2 2 I (ball x₀ (R / 4))
        (fun z => ballCutoff x₀ R hR z.2 * u z) < ∞ := by
  apply IsWeakSolution.exteriorCutoff_local_mixedLpNorm_finite hsol
    (ball x₀ (R / 4)) isOpen_ball.measurableSet hD (ballCutoff x₀ R hR)
  intro x hx
  apply ballCutoff_one x₀ R hR
  apply Metric.mem_closedBall.mpr
  have hx' : dist x x₀ < R / 4 := hx
  change dist x x₀ ≤ R / 2
  linarith

/-- The energy neighborhood of a public solution can be intersected with
the half ball; the quarter ball's closure is strictly inside that half ball. -/
theorem ball_exterior_cutoff_local_energy {d : ℕ}
    {s : ℝ} {K : Kernel d} {I : Set ℝ} {D₀ : Set (Space d)}
    {u f : SpaceTime d → ℝ} (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (hD : ball x₀ (R / 4) ⊆ D₀) :
    ∃ U : Set (Space d), IsOpen U ∧ closure (ball x₀ (R / 4)) ⊆ U ∧
      (∫⁻ t in I, fractionalEnergy s (ball x₀ (R / 4)) U
        (fun x => ballCutoff x₀ R hR x * u (t, x))) < ∞ := by
  apply IsWeakSolution.exteriorCutoff_local_energy hsol
    (ball x₀ (R / 4)) (ball x₀ (R / 2)) hD isOpen_ball
    (η := ballCutoff x₀ R hR)
  · intro x hx
    have hx' := Metric.closure_ball_subset_closedBall hx
    have hdist : dist x x₀ ≤ R / 4 := hx'
    change dist x x₀ < R / 2
    linarith
  · intro x hx
    exact ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hx)

/-- The ball cutoff applied to public weak-solution data has an absolutely
convergent exterior source at almost every time and every interior point. -/
theorem ball_exterior_source_integrable {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ ball x₀ (R / 4),
        IntegrableOn (fun y =>
          (1 - ballCutoff x₀ R hR y) * u (t, y) * (K t x y).toReal)
          (ball x₀ (R / 2))ᶜ volume := by
  have hsep : ∀ x ∈ ball x₀ (R / 4),
      ∀ y ∈ (ball x₀ (R / 2))ᶜ, R / 4 ≤ ‖x - y‖ := by
    intro x hx y hy
    have hx' : dist x x₀ < R / 4 := hx
    have hy' : R / 2 ≤ dist y x₀ := le_of_not_gt hy
    have htri := dist_triangle y x x₀
    simp only [dist_eq_norm, norm_sub_rev y x] at hx' hy' htri ⊢
    linarith
  have hηmeas : Measurable (ballCutoff x₀ R hR) :=
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
  have hη : ∀ y, ballCutoff x₀ R hR y ∈ Set.Icc (0 : ℝ) 1 :=
    ballCutoff_mem_Icc x₀ R hR
  exact IsWeakSolution.exteriorCutoffSource_integrable_ae hd hs hK hlambda
    hLambda I D₀ (ball x₀ (R / 4)) (ball x₀ (R / 2)) u f hsol
    (isBounded_ball) isOpen_ball.measurableSet (R / 4) (by positivity)
    hsep (ballCutoff x₀ R hR) hηmeas hη

/-- The source supplied by the public solution is the displayed full-space
cutoff integral, and its restriction to the exterior converges absolutely. -/
theorem ball_exterior_source_formula {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ ball x₀ (R / 4),
        IntegrableOn (fun y =>
          (1 - ballCutoff x₀ R hR y) * u (t, y) * (K t x y).toReal)
          (ball x₀ (R / 2))ᶜ volume ∧
        Integrable (fun y =>
          (1 - ballCutoff x₀ R hR y) * u (t, y) * (K t x y).toReal)
          volume ∧
        exteriorCutoffSource K (ball x₀ (R / 2))
            (ballCutoff x₀ R hR) u t x =
          ∫ y, (1 - ballCutoff x₀ R hR y) * u (t, y) *
            (K t x y).toReal := by
  filter_upwards [ball_exterior_source_integrable hd hs hK hlambda
    hLambda I D₀ u f hsol x₀ R hR] with t ht
  intro x hx
  have hηU : ∀ y ∈ ball x₀ (R / 2), ballCutoff x₀ R hR y = 1 := by
    intro y hy
    exact ballCutoff_one x₀ R hR (Metric.mem_closedBall.mpr hy.le)
  refine ⟨ht x hx, ?_, ?_⟩
  · exact exteriorCutoffSource_integrable_full K (ball x₀ (R / 2))
      (ballCutoff x₀ R hR) isOpen_ball.measurableSet hηU u t x (ht x hx)
  · exact exteriorCutoffSource_eq_integral K (ball x₀ (R / 2))
      (ballCutoff x₀ R hR) hηU u t x

/-- For a public test on the quarter ball, the exterior cross contribution is
the actual ball-cutoff source paired with that test at almost every time. -/
theorem ball_exterior_cross_source {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (I : Set ℝ) (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (φ φt : SpaceTime d → ℝ)
    (htest : IsWeakTestFunction s I (ball x₀ (R / 4)) φ φt) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ ball x₀ (R / 4),
        IntegrableOn (fun y =>
          (1 - ballCutoff x₀ R hR y) * u (t, y) * (K t x y).toReal)
          (ball x₀ (R / 2))ᶜ volume ∧
        (∫ y in (ball x₀ (R / 2))ᶜ,
          (energyIntegrand K t
              (fun z => ballCutoff x₀ R hR z * u (t, z))
              (fun z => φ (t, z)) (x, y) -
            energyIntegrand K t (fun z => u (t, z))
              (fun z => φ (t, z)) (x, y))) =
          exteriorCutoffSource K (ball x₀ (R / 2))
            (ballCutoff x₀ R hR) u t x * φ (t, x) := by
  have hDU : ball x₀ (R / 4) ⊆ ball x₀ (R / 2) := by
    intro x hx
    have hx' : dist x x₀ < R / 4 := hx
    change dist x x₀ < R / 2
    linarith
  have hUcomp : (ball x₀ (R / 2))ᶜ ⊆ (ball x₀ (R / 4))ᶜ := by
    intro y hy hyD
    exact hy (hDU hyD)
  have hφslice := ae_slices_of_ae_spacetime_restrict
    (I := I) (D := (ball x₀ (R / 4))ᶜ) htest.2.1
  filter_upwards [hφslice,
    ball_exterior_source_integrable hd hs hK hlambda hLambda
      I D₀ u f hsol x₀ R hR] with t hφt hint
  intro x hx
  have hφext : ∀ᵐ y ∂(volume : Measure (Space d)).restrict
      (ball x₀ (R / 2))ᶜ, φ (t, y) = 0 :=
    ae_restrict_of_ae_restrict_of_subset hUcomp hφt
  refine ⟨hint x hx, ?_⟩
  exact exteriorCutoff_cross_integral_eq_source K t
    (ball x₀ (R / 4)) (ball x₀ (R / 2))
    (ballCutoff x₀ R hR) (fun y => u (t, y)) (fun y => φ (t, y))
    isOpen_ball.measurableSet
    (fun y hy => ballCutoff_one x₀ R hR
      (Metric.ball_subset_closedBall (hDU hy))) hφext x hx

/-- An `Lᵖ` ordinary tail, rather than a uniform-in-time tail, makes the
localized source integrable against every public test on the quarter ball. -/
theorem ball_exterior_source_test_integrable {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d))
    (u f : SpaceTime d → ℝ) (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞)
    (φ φt : SpaceTime d → ℝ)
    (htest : IsWeakTestFunction s I (ball x₀ (R / 4)) φ φt) :
    Integrable (fun z : SpaceTime d =>
      exteriorCutoffSource K (ball x₀ (R / 2))
        (ballCutoff x₀ R hR) u z.1 z.2 * φ z)
      ((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ ball x₀ (R / 4))) := by
  let D := ball x₀ (R / 4)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (ball x₀ (R / 2))
      (ballCutoff x₀ R hR) u z.1 z.2
  have hFN : mixedLpNorm p ∞ I D F < ∞ :=
    IsWeakSolution.exteriorCutoffSource_mixedLpNorm_lt_top
      hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol x₀ R hR htail
  have humeas := hsol.2.2.2.1
  have hFmeas : AEMeasurable F
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    exteriorCutoffSource_aemeasurable hK I D (ball x₀ (R / 2))
      (ballCutoff x₀ R hR)
      (ballCutoff_contDiff x₀ R hR).continuous.measurable u
      humeas.aemeasurable
  have hφ : MemLp φ 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
    htest.1.1.mono_measure (Measure.restrict_mono_set volume (by
      intro z hz
      exact ⟨hz.1, Set.mem_univ _⟩))
  exact integrable_exteriorSource_test_of_mixedLpNorm p hp I hIfin D
    measure_ball_lt_top F φ hFmeas hFN hφ

/-- The absolute-value source controls the cross integrand under the actual
finite-interval `Lᵖ` tail and public-test hypotheses. -/
theorem ball_exterior_abs_source {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞)
    (φ φt : SpaceTime d → ℝ)
    (htest : IsWeakTestFunction s I (ball x₀ (R / 4)) φ φt) :
    (∀ᵐ t ∂(volume : Measure ℝ).restrict I,
      ∀ x ∈ ball x₀ (R / 4),
        IntegrableOn (fun y =>
          (1 - ballCutoff x₀ R hR y) * |u (t, y)| * (K t x y).toReal)
          (ball x₀ (R / 2))ᶜ volume) ∧
      mixedLpNorm p ∞ I (ball x₀ (R / 4))
        (fun z => exteriorCutoffSource K (ball x₀ (R / 2))
          (ballCutoff x₀ R hR) (fun z => |u z|) z.1 z.2) < ∞ ∧
      Integrable (fun z : SpaceTime d =>
        exteriorCutoffSource K (ball x₀ (R / 2))
          (ballCutoff x₀ R hR) (fun z => |u z|) z.1 z.2 * |φ z|)
        ((volume : Measure (SpaceTime d)).restrict
          (I ×ˢ ball x₀ (R / 4))) := by
  let D := ball x₀ (R / 4)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (ball x₀ (R / 2))
      (ballCutoff x₀ R hR) (fun z => |u z|) z.1 z.2
  have hsrc := IsWeakSolution.exteriorCutoffAbsSource_abs_le_tail_ae
    hd hs hK hlambda hLambda I D₀ u f hsol x₀ R hR
  have hFN : mixedLpNorm p ∞ I D F < ∞ :=
    IsWeakSolution.exteriorCutoffAbsSource_mixedLpNorm_lt_top
      hd hs hK hlambda hLambda p I D₀ u f hsol x₀ R hR htail
  have hFmeas : AEMeasurable F
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    apply exteriorCutoffSource_aemeasurable hK I D (ball x₀ (R / 2))
      (ballCutoff x₀ R hR)
      (ballCutoff_contDiff x₀ R hR).continuous.measurable
    simpa only [Real.norm_eq_abs] using hsol.2.2.2.1.norm.aemeasurable
  have hφ : MemLp (fun z => |φ z|) 2
      ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) := by
    have hφ' : MemLp φ 2
        ((volume : Measure (SpaceTime d)).restrict (I ×ˢ D)) :=
      htest.1.1.mono_measure (Measure.restrict_mono_set volume (by
        intro z hz
        exact ⟨hz.1, Set.mem_univ _⟩))
    simpa only [Real.norm_eq_abs] using hφ'.norm
  refine ⟨?_, hFN, ?_⟩
  · filter_upwards [hsrc] with t ht x hx
    exact (ht x hx).1
  · exact integrable_exteriorSource_test_of_mixedLpNorm p hp I hIfin D
      measure_ball_lt_top F (fun z => |φ z|) hFmeas hFN hφ

/-- The absolute cross-pair correction is integrable for an actual public
test and a merely `Lᵖ` time tail. -/
theorem ball_exterior_abs_cross_integrable {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞)
    (φ φt : SpaceTime d → ℝ)
    (htest : IsWeakTestFunction s I (ball x₀ (R / 4)) φ φt) :
    Integrable (fun z : SpaceTime d × Space d =>
      (1 - ballCutoff x₀ R hR z.2) * |u (z.1.1, z.2)| *
        (K z.1.1 z.1.2 z.2).toReal * |φ z.1|)
      (((volume : Measure (SpaceTime d)).restrict
        (I ×ˢ ball x₀ (R / 4))).prod
          ((volume : Measure (Space d)).restrict
            (ball x₀ (R / 2))ᶜ)) := by
  obtain ⟨hsrc, _, hpair⟩ := ball_exterior_abs_source
    hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol
    x₀ R hR htail φ φt htest
  exact IsWeakSolution.exteriorCutoff_abs_cross_integrable hK I D₀
    (ball x₀ (R / 4)) (ball x₀ (R / 2)) u f φ φt hsol
    isOpen_ball.measurableSet htest (ballCutoff x₀ R hR)
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
    (fun y => (ballCutoff_mem_Icc x₀ R hR y).2) hsrc hpair

/-- The actual `Lᵖ` tail also makes the signed exterior correction
integrable in the public weak equation's triple measure. -/
theorem ball_exterior_signed_cross_triple {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞)
    (φ φt : SpaceTime d → ℝ)
    (htest : IsWeakTestFunction s I (ball x₀ (R / 4)) φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (1 - ballCutoff x₀ R hR z.2.2) * u (z.1, z.2.2) *
        (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.1))
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ (ball x₀ (R / 4) ×ˢ (ball x₀ (R / 2))ᶜ))) := by
  apply exteriorCutoff_signed_cross_integrable_triple K I
    (ball x₀ (R / 4)) (ball x₀ (R / 2))
    (ballCutoff x₀ R hR) u φ
  apply IsWeakSolution.exteriorCutoff_signed_cross_integrable hK I D₀
    (ball x₀ (R / 4)) (ball x₀ (R / 2)) u f φ φt hsol htest
    (ballCutoff x₀ R hR)
    (ballCutoff_contDiff x₀ R hR).continuous.measurable
    (fun y => (ballCutoff_mem_Icc x₀ R hR y).2)
  exact ball_exterior_abs_cross_integrable
    hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol
    x₀ R hR htail φ φt htest

/-- Symmetry gives the reverse cross correction under the same actual
`Lᵖ` tail data and public test hypotheses. -/
theorem ball_exterior_signed_reverse_cross_triple {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞)
    (φ φt : SpaceTime d → ℝ)
    (htest : IsWeakTestFunction s I (ball x₀ (R / 4)) φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      (1 - ballCutoff x₀ R hR z.2.1) * u (z.1, z.2.1) *
        (K z.1 z.2.1 z.2.2).toReal * φ (z.1, z.2.2))
      ((volume : Measure (ℝ × Space d × Space d)).restrict
        (I ×ˢ ((ball x₀ (R / 2))ᶜ ×ˢ ball x₀ (R / 4)))) := by
  exact exteriorCutoff_signed_reverse_cross_integrable_triple hK I
    (ball x₀ (R / 4)) (ball x₀ (R / 2)) (ballCutoff x₀ R hR) u φ
    (ball_exterior_signed_cross_triple
      hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol
      x₀ R hR htail φ φt htest)

/-- The localized public triple integrand is absolutely integrable under an
actual finite-interval `Lᵖ` tail hypothesis. -/
theorem ball_exterior_triple_integrable {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (hD : ball x₀ (R / 4) ⊆ D₀)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞)
    (φ φt : SpaceTime d → ℝ)
    (htest : IsWeakTestFunction s I (ball x₀ (R / 4)) φ φt) :
    Integrable (fun z : ℝ × Space d × Space d =>
      energyIntegrand K z.1 (fun x => ballCutoff x₀ R hR x * u (z.1, x))
        (fun x => φ (z.1, x)) z.2) (volume.restrict (I ×ˢ Set.univ)) := by
  have hsmall := IsWeakSolution.restrict_space s K I D₀
    (ball x₀ (R / 4)) u f hsol isOpen_ball hD
  have hbase := (hsmall.2.2.2.2.2.2.2.2.2 φ φt htest).2.2.1
  have hDU : ball x₀ (R / 4) ⊆ ball x₀ (R / 2) := by
    intro x hx
    change dist x x₀ < R / 2
    have hx' : dist x x₀ < R / 4 := hx
    linarith
  apply exteriorCutoff_triple_integrable_of_cross K I
    (ball x₀ (R / 4)) (ball x₀ (R / 2))
    hsol.1.measurableSet isOpen_ball.measurableSet
    isOpen_ball.measurableSet hDU (ballCutoff x₀ R hR)
  · intro x hx
    exact ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hx)
  · exact htest.2.1
  · exact hbase
  · exact ball_exterior_signed_cross_triple
      hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol
      x₀ R hR htail φ φt htest
  · exact ball_exterior_signed_reverse_cross_triple
      hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol
      x₀ R hR htail φ φt htest

/-- A finite-interval `Lᵖ` tail gives the triple-integrand integrability needed to localize the
weak equation. -/
theorem ball_exterior_equation_of_triple_integrable {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (hD : ball x₀ (R / 4) ⊆ D₀)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞) :
    IsWeakSolution s K I (ball x₀ (R / 4))
      (fun z => ballCutoff x₀ R hR z.2 * u z)
      (fun z => f z + exteriorCutoffSource K (ball x₀ (R / 2))
        (ballCutoff x₀ R hR) u z.1 z.2) := by
  apply IsWeakSolution.exteriorCutoff_of_integrable hK hsol p hp hIfin
    (ball x₀ (R / 4)) (ball x₀ (R / 2)) isOpen_ball hD isOpen_ball
    (η := ballCutoff x₀ R hR)
  · intro x hx
    have hx' : dist x x₀ ≤ R / 4 := Metric.closure_ball_subset_closedBall hx
    change dist x x₀ < R / 2
    linarith
  · exact (ballCutoff_contDiff x₀ R hR).continuous.measurable
  · intro x hx
    exact ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hx)
  · exact ballCutoff_mem_Icc x₀ R hR
  · exact IsWeakSolution.exteriorCutoffSource_mixedLpNorm_lt_top
      hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol x₀ R hR htail
  · intro φ φt htest
    exact ball_exterior_triple_integrable
      hd hs hK hlambda hLambda p hp I hIfin D₀ u f hsol
      x₀ R hR hD htail φ φt htest

/-- Boundary-patch localization with the full-space scalar source and its
quantitative data norm. Only an `Lᵖ` time tail is assumed; the ball need not
lie inside the original equation domain. -/
theorem boundary_patch_exterior_equation_and_data {d : ℕ}
    {s «λ» Λ : ℝ} {K : Kernel d}
    (hd : 0 < d) (hs : 0 < s)
    (hK : IsEllipticKernel s «λ» Λ K)
    (hlambda : 0 < «λ») (hLambda : «λ» ≤ Λ)
    (p : ℝ≥0∞) (hp : 2 ≤ p)
    (I : Set ℝ) (hIfin : (volume : Measure ℝ) I < ∞)
    (D₀ : Set (Space d)) (u f : SpaceTime d → ℝ)
    (hsol : IsWeakSolution s K I D₀ u f)
    (x₀ : Space d) (R : ℝ) (hR : 0 < R)
    (htail : eLpNorm (tail s (R / 2) x₀ u) p
      ((volume : Measure ℝ).restrict I) < ∞) :
    let F : SpaceTime d → ℝ := fun z =>
      ∫ y, (1 - ballCutoff x₀ R hR y) * u (z.1, y) * (K z.1 z.2 y).toReal
    IsWeakSolution s K I (D₀ ∩ ball x₀ (R / 4))
      (fun z => ballCutoff x₀ R hR z.2 * u z) (fun z => f z + F z) ∧
    mixedLpNorm p ∞ I (ball x₀ (R / 4)) F ≤
      ENNReal.ofReal ((Λ * (2 : ℝ) ^ ((d : ℝ) + 2 * s) *
        (2 : ℝ) ^ (2 * s)) * R ^ (-(2 * s))) *
        eLpNorm (tail s (R / 2) x₀ u) p
          ((volume : Measure ℝ).restrict I) := by
  dsimp only
  have hη : ∀ y ∈ ball x₀ (R / 2), ballCutoff x₀ R hR y = 1 :=
    fun y hy => ballCutoff_one x₀ R hR (Metric.ball_subset_closedBall hy)
  have hformula := exteriorCutoffSource_eq_integral K (ball x₀ (R / 2))
    (ballCutoff x₀ R hR) hη u
  constructor
  · simpa only [hformula] using
      (IsWeakSolution.exteriorCutoff_subdomain hd hs hK hlambda hLambda p hp
        I hIfin D₀ u f hsol x₀ R hR (D₀ ∩ ball x₀ (R / 4))
        (hsol.2.1.inter isOpen_ball) inter_subset_left inter_subset_right htail)
  · simpa only [hformula] using
      (IsWeakSolution.exteriorCutoffSource_mixedLpNorm_le
        hd hs hK hlambda hLambda p I D₀ u f hsol x₀ R hR)

end MathLeanDirichletHeatKernelBounds.Internal.WeakExteriorCutoff
