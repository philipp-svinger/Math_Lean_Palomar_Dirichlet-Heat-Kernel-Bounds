/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.KernelReferenceDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.KernelFromEvenDensity
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.EvenBoundedL2WeakCompactness
import Mathlib.Tactic.NormNum

/-! Weak compactness of actual comparable translation-invariant kernels for the
finite radial reference measure, in every positive dimension and fractional order.
The single extracted subsequence works for every real L² test simultaneously. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathLeanDirichletHeatKernelBounds.Internal

/-- Comparable translation-invariant static kernels admit a single subsequence
and an actual elliptic translation-invariant limit kernel whose normalized
densities converge against every real L² test for the literal finite radial
reference measure. Every displayed pairing is integrable, including pairings
with the entire original sequence. This is weak density compactness only. -/
theorem exists_ellipticKernel_weak_subsequence
    {d : ℕ} {s lower upper : ℝ}
    (hd : 0 < d) (hs0 : 0 < s) (hs1 : s < 1)
    (hlower : 0 < lower) (hlowerupper : lower ≤ upper)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d, Kn n (x + a) (y + a) = Kn n x y) :
    let ν : Measure (Space d) := (volume : Measure (Space d)).withDensity
      (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
    ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞),
      StrictMono σ ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a : Space d, Kinf (x + a) (y + a) = Kinf x y) ∧
      ∀ (g : Space d → ℝ), MemLp g 2 ν →
        (∀ n, Integrable (fun h =>
          g h * ((Kn n 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) ν) ∧
        Integrable (fun h =>
          g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) ν ∧
        Tendsto (fun n => ∫ h,
          g h * ((Kn (σ n) 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂ν)
          atTop (𝓝 (∫ h,
            g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂ν)) := by
  let ν : Measure (Space d) := (volume : Measure (Space d)).withDensity
    (fun h => ENNReal.ofReal (cutoffEnergyRadialMajorant (d := d) s 1 h))
  change ∃ (σ : ℕ → ℕ) (Kinf : Space d → Space d → ℝ≥0∞), _
  let : IsFiniteMeasure ν :=
    isFiniteMeasure_radialKernelReferenceMeasure hd hs0 hs1
  -- Anonymous theorem-local numeric instance; no named instance is redeclared.
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let ρn : ℕ → Space d → ℝ := fun n h =>
    (Kn n 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)
  have hMem (n : ℕ) : MemLp (ρn n) 2 ν :=
    normalizedKernelDensity_memLp hd hs0 hs1 (Kn n) (hK n) hlower hlowerupper
  let u : ℕ → Lp ℝ 2 ν := fun n => (hMem n).toLp (ρn n)
  have hu (n : ℕ) : (u n : Space d → ℝ) =ᵐ[ν] ρn n :=
    MemLp.coeFn_toLp (hMem n)
  have hneg : MeasurePreserving (fun h : Space d => -h) ν ν :=
    radialKernelReferenceMeasure_neg_measurePreserving s
  have hbound : ∀ n, ∀ᵐ h ∂ν, lower ≤ u n h ∧ u n h ≤ upper := by
    intro n
    have hb := normalizedKernelDensity_ae_bounds hd hs0 hs1
      (Kn n) (hK n) hlower hlowerupper
    filter_upwards [hu n, hb.1, hb.2] with h heq hlo hhi
    rw [heq]
    exact ⟨hlo, hhi⟩
  have heven : ∀ n, (fun h : Space d => u n (-h)) =ᵐ[ν] u n := by
    intro n
    have hureflected : (fun h : Space d => u n (-h)) =ᵐ[ν]
        (fun h => ρn n (-h)) := by
      simpa only [Function.comp_def] using
        hneg.quasiMeasurePreserving.ae_eq_comp (hu n)
    filter_upwards [hureflected, hu n] with h href heq
    calc
      u n (-h) = ρn n (-h) := href
      _ = ρn n h := normalizedKernelDensity_neg (Kn n) (hK n) (htrans n) h
      _ = u n h := heq.symm
  obtain ⟨v, σ, ρ, hσ, hρmeas, hρv, hρeven, hρbound, hweak⟩ :=
    exists_even_bounded_weak_subsequence ν hneg lower upper hlower.le
      hlowerupper u hbound heven
  let Kinf : Space d → Space d → ℝ≥0∞ := fun x y =>
    ENNReal.ofReal (ρ (y - x) / ‖y - x‖ ^ ((d : ℝ) + 2 * s))
  have hKinf : IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) :=
    isEllipticKernel_of_even_bounded_density s lower upper ρ hρmeas hρeven hρbound
  have hKinfTrans : ∀ x y a : Space d,
      Kinf (x + a) (y + a) = Kinf x y :=
    density_kernel_translation_invariant s ρ
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let : Nontrivial (Space d) := inferInstance
  have h0null : ∀ᵐ h ∂ν, h ≠ (0 : Space d) :=
    (radialKernelReferenceMeasure_ae_iff hd hs0 hs1).2
      (Measure.ae_ne (volume : Measure (Space d)) (0 : Space d))
  have hKinfρ : (fun h => (Kinf 0 h).toReal *
      ‖h‖ ^ ((d : ℝ) + 2 * s)) =ᵐ[ν] ρ := by
    filter_upwards [h0null] with h hh
    exact density_kernel_normalization s ρ
      (fun z => hlower.le.trans (hρbound z).1) h hh
  have hKinfv : (fun h => (Kinf 0 h).toReal *
      ‖h‖ ^ ((d : ℝ) + 2 * s)) =ᵐ[ν] v := hKinfρ.trans hρv
  refine ⟨σ, Kinf, hσ, hKinf, hKinfTrans, ?_⟩
  intro g hg
  have hpair (n : ℕ) : (fun h => g h * u n h) =ᵐ[ν]
      (fun h => g h * ((Kn n 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) := by
    filter_upwards [hu n] with h heq
    exact congrArg (fun z : ℝ => g h * z) heq
  have hpairInf : (fun h => g h * v h) =ᵐ[ν]
      (fun h => g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s))) := by
    filter_upwards [hKinfv] with h heq
    exact congrArg (fun z : ℝ => g h * z) heq.symm
  have hfullInt (n : ℕ) : Integrable (fun h => g h * u n h) ν := by
    have hgRep : (hg.toLp g : Space d → ℝ) =ᵐ[ν] g := MemLp.coeFn_toLp hg
    have hinnerInt : Integrable (fun h =>
        inner ℝ ((hg.toLp g : Space d → ℝ) h) (u n h)) ν :=
      MeasureTheory.L2.integrable_inner (hg.toLp g) (u n)
    have hinnerAE : (fun h => inner ℝ ((hg.toLp g : Space d → ℝ) h) (u n h))
        =ᵐ[ν] (fun h => g h * u n h) := by
      filter_upwards [hgRep] with h heq
      rw [heq, Real.inner_apply]
    exact hinnerInt.congr hinnerAE
  obtain ⟨_, hvInt, hconv⟩ :=
    weakL2_testIntegral_convergence ν hweak g hg
  simp only [Real.inner_apply] at hvInt hconv
  refine ⟨fun n => (hfullInt n).congr (hpair n), hvInt.congr hpairInf, ?_⟩
  have hlimitEq : (∫ h, g h * v h ∂ν) =
      ∫ h, g h * ((Kinf 0 h).toReal * ‖h‖ ^ ((d : ℝ) + 2 * s)) ∂ν :=
    integral_congr_ae hpairInf
  rw [hlimitEq] at hconv
  exact hconv.congr' (Filter.Eventually.of_forall fun n =>
    integral_congr_ae (hpair (σ n)))

end MathLeanDirichletHeatKernelBounds.Internal
