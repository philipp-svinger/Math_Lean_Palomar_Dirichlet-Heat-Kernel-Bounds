/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.IndicatorCutoffSource
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.PatchedCutoffAuxiliary
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.UniformLpSourceEnergy

/-! Energy bounds for the two cutoff sources in the boundary reduction. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational
open scoped ENNReal Topology

/-- The sharp exterior-indicator source has an actual public solution with
trace and full energy controlled by the original tail, with dependencies fixed first. -/
theorem indicatorCutoffSource_uniform_energy_bound
    {d : ℕ} (hd : 0 < d) {s lambdaOrig LambdaOrig lambdaT : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambdaOrig : 0 < lambdaOrig) (hLambdaOrig : lambdaOrig ≤ LambdaOrig)
    (hlambdaT : 0 < lambdaT) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (a b : ℝ), a < b → b - a ≤ 1 →
            ∀ (K : Kernel d), IsEllipticKernel s lambdaOrig LambdaOrig K →
              ∀ (LambdaT : ℝ), lambdaT ≤ LambdaT →
                ∀ (Ktilde : Kernel d),
                  IsEllipticKernel s lambdaT LambdaT Ktilde →
                    ∀ (u f : SpaceTime d → ℝ),
                      IsWeakSolution s K (Ioo a b)
                        (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
                      tailTimeNorm p (Ioo a b) s (1 / 2 : ℝ) 0 u < ∞ →
                      let I : Set ℝ := Ioo a b
                      let E : Set (Space d) :=
                        Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
                      let F : SpaceTime d → ℝ := fun z =>
                        exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
                          (fun _ : Space d => (0 : ℝ)) u z.1 z.2
                      ∃ (w : SpaceTime d → ℝ)
                        (h : ℝ → Lp ℝ 2 (volume.restrict E)),
                        IsWeakSolution s Ktilde I E w F ∧
                        (∀ t x, x ∉ E → w (t, x) = 0) ∧
                        ContinuousOn h (Icc a b) ∧ h a = 0 ∧
                        (∀ t ∈ Icc a b,
                          ∃ hm : MemLp (fun x => w (t, x)) 2
                            (volume.restrict E),
                            hm.toLp (fun x => w (t, x)) = h t) ∧
                        (∀ A : Set (Space d), A ⊆ E →
                          Tendsto
                            (fun t => eLpNorm (fun x => w (t, x)) 2
                              (volume.restrict A))
                            (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
                        (∫⁻ t in I,
                          fractionalEnergy s univ univ (fun x => w (t, x)))
                          < ∞ ∧
                        ∀ t ∈ Icc a b,
                          ‖h t‖ ^ 2 +
                            (∫⁻ τ in I,
                              fractionalEnergy s univ univ
                                (fun x => w (τ, x))).toReal ≤
                            C * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2 := by
  have hLambdaOrig_nonneg : 0 ≤ LambdaOrig := hlambdaOrig.le.trans hLambdaOrig
  let A₁ : ℝ := LambdaOrig * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)
  have hA₁ : 0 ≤ A₁ := by
    dsimp [A₁]
    positivity
  obtain ⟨C₀, hC₀, huniform⟩ :=
    uniform_mixed_source_weak_solution_energy_bound hd hs0 hs1
      (by norm_num : (0 : ℝ) < 6 / 9) hlambdaT
  let C : ℝ := C₀ * (1 + A₁ ^ 2)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ a b hab hba K hK LambdaT hLambdaT Ktilde hKtilde u f hsol htail
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
      (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hΩ.inter Metric.isOpen_ball
  have hEball : E ⊆ Metric.ball (0 : Space d) (6 / 9 : ℝ) :=
    inter_subset_right
  have hnormBound : mixedLpNorm p ∞ I E F ≤
      ENNReal.ofReal A₁ * tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    simpa only [I, E, F, A₁] using
      indicatorCutoffSource_mixedLpNorm_le hd hs0 hK hlambdaOrig hLambdaOrig
        p I Ω hΩ u f hsol
  have hsourceFinite : mixedLpNorm p ∞ I E F < ∞ :=
    lt_of_le_of_lt hnormBound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail)
  have hFmeas : AEMeasurable F (volume.restrict (I ×ˢ E)) := by
    dsimp [F]
    exact exteriorCutoffSource_aemeasurable hK I E
      (Metric.ball 0 (7 / 9 : ℝ)) (fun _ : Space d => (0 : ℝ))
      measurable_const u hsol.2.2.2.1.aemeasurable
  have hFstrong : AEStronglyMeasurable F (volume.restrict (I ×ˢ E)) :=
    hFmeas.aestronglyMeasurable
  have hN : 0 ≤ (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal := by
    exact ENNReal.toReal_nonneg
  have hsourceToReal :
      (mixedLpNorm p ∞ I E F).toReal ≤
        A₁ * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal := by
    have hRHSfinite :
        ENNReal.ofReal A₁ * tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
    calc
      _ ≤ (ENNReal.ofReal A₁ *
          tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal :=
        ENNReal.toReal_mono hRHSfinite.ne hnormBound
      _ = A₁ * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA₁]
  have hsourceNormNonneg :
      0 ≤ (mixedLpNorm p ∞ I E F).toReal := ENNReal.toReal_nonneg
  have hsourceSq :=
    ((sq_le_sq₀ hsourceNormNonneg (mul_nonneg hA₁ hN)).2 hsourceToReal).trans_eq
      (mul_pow A₁ (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal 2)
  obtain ⟨w, h, hw, hwzero, hcont, hinit, hsections, htrace, henergyFinite,
      henergyBound, _hunique⟩ :=
    huniform p hp E hEopen hEball LambdaT Ktilde hLambdaT hKtilde
      a b hab hba F hFstrong hsourceFinite
  refine ⟨w, h, hw, hwzero, hcont, hinit, hsections, htrace, henergyFinite, ?_⟩
  intro t ht
  have hAcoeff : A₁ ^ 2 ≤ 1 + A₁ ^ 2 := by
    linarith [sq_nonneg A₁]
  have hAweighted :
      A₁ ^ 2 * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2 ≤
        (1 + A₁ ^ 2) * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2 :=
    mul_le_mul_of_nonneg_right hAcoeff (sq_nonneg _)
  calc
    _ ≤ C₀ *
        (mixedLpNorm p ∞ I E F).toReal ^ 2 := henergyBound t ht
    _ ≤ C₀ *
        (A₁ ^ 2 * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2) :=
      mul_le_mul_of_nonneg_left hsourceSq hC₀.le
    _ ≤ C₀ *
        ((1 + A₁ ^ 2) * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2) :=
      mul_le_mul_of_nonneg_left hAweighted hC₀.le
    _ = C * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2 := by
      dsimp [C]
      ring

/-- The literal patched-kernel exterior-difference source has a zero-data
public solution controlled by the original product supremum, with constant dependencies fixed
  first. -/
theorem patchedCutoff_f2_uniform_energy_bound
    {d : ℕ} (hd : 0 < d) {s lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℝ≥0∞), (2 : ℝ≥0∞) ≤ p →
        ∀ (Ω : Set (Space d)), IsOpen Ω →
          ∀ (a b : ℝ), a < b → b - a ≤ 1 →
            ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
              ∀ (u f : SpaceTime d → ℝ),
                IsWeakSolution s K (Ioo a b)
                  (Ω ∩ Metric.ball 0 (1 : ℝ)) u f →
                eLpNorm u ∞
                  (volume.restrict
                    (Ioo a b ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ)))) < ∞ →
                let I : Set ℝ := Ioo a b
                let E : Set (Space d) :=
                  Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
                let Kpatch : Kernel d :=
                  patchedKernel K s lambda Lambda hlambda hLambda
                let F : SpaceTime d → ℝ := fun z =>
                  u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
                    (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
                ∃ (w : SpaceTime d → ℝ)
                  (h : ℝ → Lp ℝ 2 (volume.restrict E)),
                  IsWeakSolution s Kpatch I E w F ∧
                  (∀ t x, x ∉ E → w (t, x) = 0) ∧
                  ContinuousOn h (Icc a b) ∧ h a = 0 ∧
                  (∀ t ∈ Icc a b,
                    ∃ hm : MemLp (fun x => w (t, x)) 2
                      (volume.restrict E),
                      hm.toLp (fun x => w (t, x)) = h t) ∧
                  (∀ A : Set (Space d), A ⊆ E →
                    Tendsto
                      (fun t => eLpNorm (fun x => w (t, x)) 2
                        (volume.restrict A))
                      (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
                  (∫⁻ t in I,
                    fractionalEnergy s univ univ (fun x => w (t, x))) < ∞ ∧
                  ∀ t ∈ Icc a b,
                    ‖h t‖ ^ 2 +
                      (∫⁻ τ in I,
                        fractionalEnergy s univ univ
                          (fun x => w (τ, x))).toReal ≤
                      C * (eLpNorm u ∞
                        (volume.restrict
                          (I ×ˢ (Ω ∩ Metric.ball 0 (7 / 9 : ℝ))))).toReal ^ 2 := by
  have hLambda_nonneg : 0 ≤ Lambda := hlambda.le.trans hLambda
  let A₂ : ℝ := 2 * Lambda *
    (((d : ℝ) * (volume : Measure (Space d)).real
      (Metric.ball 0 1) / (2 * s)) * (9 : ℝ) ^ (2 * s))
  have hA₂ : 0 ≤ A₂ := by
    dsimp [A₂]
    positivity
  obtain ⟨C₀, hC₀, huniform⟩ :=
    uniform_mixed_source_weak_solution_energy_bound hd hs0 hs1
      (by norm_num : (0 : ℝ) < 6 / 9) hlambda
  let C : ℝ := C₀ * (1 + A₂ ^ 2)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ a b hab hba K hK u f hsol hproductSup
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let D : Set (Space d) := Ω ∩ Metric.ball 0 (7 / 9 : ℝ)
  let Kpatch : Kernel d := patchedKernel K s lambda Lambda hlambda hLambda
  let F : SpaceTime d → ℝ := fun z =>
    u z * (∫ y in (Metric.ball 0 (7 / 9 : ℝ))ᶜ,
      (Kpatch z.1 z.2 y).toReal - (K z.1 z.2 y).toReal)
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hΩ.inter Metric.isOpen_ball
  have hEball : E ⊆ Metric.ball (0 : Space d) (6 / 9 : ℝ) :=
    inter_subset_right
  have hED : E ⊆ D := by
    intro x hx
    exact ⟨hx.1, Metric.ball_subset_ball (by norm_num) hx.2⟩
  have hIvolume : (volume : Measure ℝ) I ≤ 1 := by
    dsimp [I]
    rw [Real.volume_Ioo]
    calc
      ENNReal.ofReal (b - a) ≤ ENNReal.ofReal 1 :=
        ENNReal.ofReal_le_ofReal hba
      _ = 1 := ENNReal.ofReal_one
  have huGlobal : AEStronglyMeasurable u
      (volume.restrict (I ×ˢ (Set.univ : Set (Space d)))) :=
    hsol.2.2.2.1
  have huD : AEStronglyMeasurable u (volume.restrict (I ×ˢ D)) :=
    huGlobal.mono_measure (Measure.restrict_mono_set _
      (Set.prod_mono (subset_rfl) (subset_univ D)))
  have hsourceBound : mixedLpNorm p ∞ I E F ≤
      ENNReal.ofReal A₂ *
        eLpNorm u ∞ (volume.restrict (I ×ˢ D)) := by
    have hp1 : (1 : ℝ≥0∞) ≤ p :=
      le_trans (by norm_num : (1 : ℝ≥0∞) ≤ 2) hp
    simpa only [I, E, D, Kpatch, F, A₂] using
      patchedCutoff_f2_mixedLpNorm_le_productSup hd hs0 hK hlambda hLambda
        p hp1 I hIvolume Ω hΩ u huD
  have hsourceFinite : mixedLpNorm p ∞ I E F < ∞ :=
    lt_of_le_of_lt hsourceBound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hproductSup)
  have hproducer :=
    patchedCutoff_f2_dimensionSafe_publicSolution_exists hd hs0 hs1 hab hba
      Ω hΩ hp hK hlambda hLambda u f hsol hproductSup
  dsimp only at hproducer
  obtain ⟨_w₀, _h₀, hw₀, _hwzero₀, _hcont₀, _hinit₀, _hsections₀,
      _htrace₀, _henergyFinite₀, _hunique₀⟩ := hproducer
  have hFstrong : AEStronglyMeasurable F (volume.restrict (I ×ˢ E)) := by
    simpa only [I, E, Kpatch, F] using hw₀.2.2.2.2.1
  have hN : 0 ≤
      (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal := by
    exact ENNReal.toReal_nonneg
  have hsourceToReal :
      (mixedLpNorm p ∞ I E F).toReal ≤
        A₂ * (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal := by
    have hRHSfinite :
        ENNReal.ofReal A₂ * eLpNorm u ∞ (volume.restrict (I ×ˢ D)) < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hproductSup
    calc
      _ ≤ (ENNReal.ofReal A₂ *
          eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal :=
        ENNReal.toReal_mono hRHSfinite.ne hsourceBound
      _ = A₂ * (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA₂]
  have hsourceNormNonneg :
      0 ≤ (mixedLpNorm p ∞ I E F).toReal := ENNReal.toReal_nonneg
  have hsourceSq :=
    ((sq_le_sq₀ hsourceNormNonneg (mul_nonneg hA₂ hN)).2 hsourceToReal).trans_eq
      (mul_pow A₂ (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal 2)
  obtain ⟨w, h, hw, hwzero, hcont, hinit, hsections, htrace, henergyFinite,
      henergyBound, _hunique⟩ :=
    huniform p hp E hEopen hEball Lambda Kpatch
      hLambda (by
        dsimp [Kpatch]
        exact patchedKernel_isElliptic hs0 hlambda hLambda hK)
      a b hab hba F hFstrong hsourceFinite
  refine ⟨w, h, hw, hwzero, hcont, hinit, hsections, htrace, henergyFinite, ?_⟩
  intro t ht
  have hAcoeff : A₂ ^ 2 ≤ 1 + A₂ ^ 2 := by
    linarith [sq_nonneg A₂]
  have hAweighted :
      A₂ ^ 2 * (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal ^ 2 ≤
        (1 + A₂ ^ 2) *
          (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal ^ 2 :=
    mul_le_mul_of_nonneg_right hAcoeff (sq_nonneg _)
  calc
    _ ≤ C₀ * (mixedLpNorm p ∞ I E F).toReal ^ 2 := henergyBound t ht
    _ ≤ C₀ *
        (A₂ ^ 2 * (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal ^ 2) :=
      mul_le_mul_of_nonneg_left hsourceSq hC₀.le
    _ ≤ C₀ *
        ((1 + A₂ ^ 2) * (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal ^ 2) :=
      mul_le_mul_of_nonneg_left hAweighted hC₀.le
    _ = C *
        (eLpNorm u ∞ (volume.restrict (I ×ˢ D))).toReal ^ 2 := by
      dsimp [C]
      ring

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
