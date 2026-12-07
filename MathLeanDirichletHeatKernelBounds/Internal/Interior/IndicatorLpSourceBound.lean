/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.CutoffSourceEnergy
public import MathLeanDirichletHeatKernelBounds.Internal.Interior.LpZeroDataSourceBound

/-! The actual finite-`Lᵖ` tail bound for the zero-initial exterior-indicator
auxiliary solution. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Interior

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
open scoped ENNReal Topology

/-- The exterior-indicator source solution has a global `L∞` bound controlled
by the actual finite `Lᵖ` ordinary tail, while retaining the solver's full
energy and closed-section data. The energy constant is uniform before `p`,
the domain, the interval, and the original solution data. -/
theorem indicatorCutoffSource_zeroData_mixedLp_bound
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
                        (∀ᵐ t ∂volume.restrict I,
                          (h t : Space d → ℝ) =ᵐ[volume.restrict E]
                            (fun x => w (t, x))) ∧
                        (∀ A : Set (Space d), A ⊆ E →
                          Tendsto
                            (fun t => eLpNorm (fun x => w (t, x)) 2
                              (volume.restrict A))
                            (nhdsWithin a (Ioi a)) (𝓝 0)) ∧
                        (∫⁻ t in I,
                          fractionalEnergy s univ univ (fun x => w (t, x)))
                          < ∞ ∧
                        (∀ t ∈ Icc a b,
                          ‖h t‖ ^ 2 +
                            (∫⁻ τ in I,
                              fractionalEnergy s univ univ
                                (fun x => w (τ, x))).toReal ≤
                            C * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal ^ 2) ∧
                        AEStronglyMeasurable F
                          (volume.restrict (I ×ˢ E)) ∧
                        mixedLpNorm p ∞ I E F < ∞ ∧
                        eLpNorm w ∞
                          (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
                          ENNReal.ofReal
                            ((b - a) ^ (1 - invExponent p) *
                              (LambdaOrig * (7 : ℝ) ^ ((d : ℝ) + 2 * s) *
                                (2 : ℝ) ^ (2 * s)) *
                              (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal) := by
  obtain ⟨C, hC, hsolve⟩ :=
    indicatorCutoffSource_uniform_energy_bound hd hs0 hs1
      hlambdaOrig hLambdaOrig hlambdaT
  refine ⟨C, hC, ?_⟩
  intro p hp Ω hΩ a b hab hba K hK LambdaT hLambdaT Ktilde hKtilde
    u f hsol htail
  let I : Set ℝ := Ioo a b
  let E : Set (Space d) := Ω ∩ Metric.ball 0 (6 / 9 : ℝ)
  let F : SpaceTime d → ℝ := fun z =>
    exteriorCutoffSource K (Metric.ball 0 (7 / 9 : ℝ))
      (fun _ : Space d => (0 : ℝ)) u z.1 z.2
  obtain ⟨w, h, hweak, hwzero, hcont, hinitial, hsections,
      hnearInitial, henergyFinite, henergyBound⟩ :=
    hsolve p hp Ω hΩ a b hab hba K hK LambdaT hLambdaT Ktilde hKtilde
      u f hsol htail
  have hEopen : IsOpen E := by
    dsimp [E]
    exact hΩ.inter Metric.isOpen_ball
  have hEmeas : MeasurableSet E := hEopen.measurableSet
  have hEball : E ⊆ Metric.ball (0 : Space d) (1 : ℝ) := by
    intro x hx
    exact Metric.ball_subset_ball (by norm_num : (6 / 9 : ℝ) ≤ 1) hx.2
  have hB6bounded : Bornology.IsBounded
      (Metric.ball (0 : Space d) (6 / 9 : ℝ)) := Metric.isBounded_ball
  have hEbounded : Bornology.IsBounded E :=
    hB6bounded.subset (show E ⊆ Metric.ball (0 : Space d) (6 / 9 : ℝ) from
      inter_subset_right)
  let Ccut : ℝ :=
    LambdaOrig * (7 : ℝ) ^ ((d : ℝ) + 2 * s) * (2 : ℝ) ^ (2 * s)
  have hLambdaOrigNonneg : 0 ≤ LambdaOrig :=
    le_trans hlambdaOrig.le hLambdaOrig
  have hCcut : 0 ≤ Ccut := by
    dsimp [Ccut]
    positivity
  have hcutBound : mixedLpNorm p ∞ I E F ≤
      ENNReal.ofReal Ccut * tailTimeNorm p I s (1 / 2 : ℝ) 0 u := by
    simpa only [I, E, F, Ccut] using
      indicatorCutoffSource_mixedLpNorm_le hd hs0 hK
        hlambdaOrig hLambdaOrig p I Ω hΩ u f hsol
  have hFmeas : AEMeasurable F (volume.restrict (I ×ˢ E)) := by
    dsimp [F]
    exact exteriorCutoffSource_aemeasurable hK I E
      (Metric.ball 0 (7 / 9 : ℝ)) (fun _ : Space d => (0 : ℝ))
      measurable_const u hsol.2.2.2.1.aemeasurable
  have hFstrong : AEStronglyMeasurable F (volume.restrict (I ×ˢ E)) :=
    hFmeas.aestronglyMeasurable
  have hcutRHSFinite :
      ENNReal.ofReal Ccut * tailTimeNorm p I s (1 / 2 : ℝ) 0 u < ∞ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top htail
  have hFfinite : mixedLpNorm p ∞ I E F < ∞ :=
    lt_of_le_of_lt hcutBound hcutRHSFinite
  have hsourceToReal : (mixedLpNorm p ∞ I E F).toReal ≤
      Ccut * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal := by
    calc
      _ ≤ (ENNReal.ofReal Ccut *
          tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal :=
        ENNReal.toReal_mono hcutRHSFinite.ne hcutBound
      _ = Ccut * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCcut]
  have hzero : w =ᵐ[volume.restrict (I ×ˢ Eᶜ)] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hEmeas.compl)]
      with z hz
    exact hwzero z.1 z.2 hz.2
  have htrace : ∀ᵐ t ∂volume.restrict I,
      (h t : Space d → ℝ) =ᵐ[volume.restrict E] (fun x => w (t, x)) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo)] with t ht
    obtain ⟨hm, hsection⟩ := hsections t ⟨ht.1.le, ht.2.le⟩
    have hrep : (hm.toLp (fun x => w (t, x)) : Space d → ℝ) =ᵐ[
        volume.restrict E] (fun x => w (t, x)) := hm.coeFn_toLp
    have hLpEq : (hm.toLp (fun x => w (t, x)) : Space d → ℝ) =
        (h t : Space d → ℝ) := congrArg
          (fun z : Lp ℝ 2 (volume.restrict E) => (z : Space d → ℝ)) hsection
    exact (EventuallyEq.of_eq hLpEq.symm).trans hrep
  have hsourceLInfty :=
    publicWeak_zeroData_mixedLp_source_bound hd hs0 hs1 hab
      E hEopen hEbounded lambdaT LambdaT hlambdaT hLambdaT Ktilde hKtilde
      w F hweak hzero h hcont htrace hinitial p hp hFfinite
  have htimeNonneg : 0 ≤ (b - a) ^ (1 - invExponent p) :=
    Real.rpow_nonneg (sub_nonneg.mpr hab.le) _
  have hfinal : eLpNorm w ∞
      (volume.restrict (I ×ˢ (univ : Set (Space d)))) ≤
      ENNReal.ofReal
        ((b - a) ^ (1 - invExponent p) * Ccut *
          (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal) := by
    calc
      _ ≤ ENNReal.ofReal
          ((b - a) ^ (1 - invExponent p) *
            (mixedLpNorm p ∞ I E F).toReal) := hsourceLInfty
      _ ≤ ENNReal.ofReal
          ((b - a) ^ (1 - invExponent p) *
            (Ccut * (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal)) :=
        ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hsourceToReal htimeNonneg)
      _ = ENNReal.ofReal
          ((b - a) ^ (1 - invExponent p) * Ccut *
            (tailTimeNorm p I s (1 / 2 : ℝ) 0 u).toReal) := by
        congr 1
        ring
  refine ⟨w, h, hweak, hwzero, hcont, hinitial, hsections, htrace,
    hnearInitial, henergyFinite, henergyBound, hFstrong, hFfinite, ?_⟩
  simpa only [Ccut] using hfinal

end MathLeanDirichletHeatKernelBounds.Internal.Interior
