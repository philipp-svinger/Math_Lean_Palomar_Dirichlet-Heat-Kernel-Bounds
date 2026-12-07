/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.OnePhaseBoundedPhysicalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.BoundedOpenDomainHolderCompactness
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! Locally uniform compactness for actual bounded one-phase minima on one
fixed open bounded domain, obtained from their physical interior Hölder
estimate. -/

public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal

open Filter MeasureTheory Metric Set Variational
open scoped ENNReal Topology

/-- Actual bounded same-exterior minima on a fixed open bounded domain have a
locally uniformly convergent subsequence. The limit is measurable, retains
the pointwise range, and equals the prescribed exterior datum outside the
domain. -/
theorem onePhase_bounded_minimizer_fixed_domain_subsequence_exists
    {d : ℕ} (hd : 0 < d) {s lower upper : ℝ}
    (hs : 0 < s) (hs1 : s < 1) (hlower : 0 < lower) (hupper : lower ≤ upper)
    (D : Set (Space d)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (M : ℝ) (hM : 0 ≤ M)
    (Kn : ℕ → Space d → Space d → ℝ≥0∞)
    (hK : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => Kn n))
    (htrans : ∀ n, ∀ x y a : Space d,
      Kn n (x + a) (y + a) = Kn n x y)
    (u : ℕ → InteractionLift d s D)
    (hminimum : ∀ n, ∀ z : InteractionLift d s D,
      (z : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ]
        (u n : Space d → ℝ) →
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn n) 0 (u n) (u n) q) +
          M * (volume (D ∩ {x | 0 < u n x})).toReal ≤
      (∫ q in (Dᶜ ×ˢ Dᶜ)ᶜ,
        energyIntegrand (fun _ : ℝ => Kn n) 0 z z q) +
          M * (volume (D ∩ {x | 0 < z x})).toReal)
    (hrange : ∀ n x, 0 ≤ u n x ∧ u n x ≤ 1)
    (hcontinuous : ∀ n, ContinuousOn (u n : Space d → ℝ) D)
    (g : Space d → ℝ) (hgrange : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (huext : ∀ n,
      (u n : Space d → ℝ) =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] g) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ v : Space d → ℝ,
      AEMeasurable v (volume : Measure (Space d)) ∧
      ContinuousOn v D ∧
      (∀ x, 0 ≤ v x ∧ v x ≤ 1) ∧
      (∀ x, x ∉ D → v x = g x) ∧
      TendstoLocallyUniformlyOn (fun n x => u (σ n) x) v atTop D := by
  let un : ℕ → Space d → ℝ := fun n x => (u n : Space d → ℝ) x
  have humeas : ∀ n, AEMeasurable (un n) (volume : Measure (Space d)) := by
    intro n
    simpa only [un, Measure.restrict_univ] using (u n).localEnergy.1
  have hrangeUn : ∀ n x, 0 ≤ un n x ∧ un n x ≤ 1 := by
    intro n x
    simpa only [un] using hrange n x
  have huextUn : ∀ n,
      un n =ᵐ[(volume : Measure (Space d)).restrict Dᶜ] g := by
    intro n
    simpa only [un] using huext n
  have hholder : ∀ x ∈ D, ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ n, ∀ y ∈ D ∩ ball x r, ∀ z ∈ D ∩ ball x r,
        |un n y - un n z| ≤ C * ‖y - z‖ ^ s := by
    intro x hx
    have hxD : D ∈ 𝓝 x := IsOpen.mem_nhds hD hx
    obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hxD
    let R : ℝ := ε / 2
    have hR : 0 < R := by
      dsimp [R]
      linarith
    have hRε : R < ε := by
      dsimp [R]
      linarith
    have hclosed : closedBall x R ⊆ D := by
      intro y hy
      exact hεball (Metric.closedBall_subset_ball hRε hy)
    obtain ⟨C, hC, hphysical⟩ :=
      onePhase_bounded_minimizer_physical_cs_exists
        hd hs hs1 hlower hupper M hM R hR
    refine ⟨R / 2, C, half_pos hR, hC.le, ?_⟩
    intro n y hy z hz
    have hphysicaln := hphysical (Kn n) (hK n) (htrans n) x D hD hDb hclosed
      (u n) (hminimum n) (hrange n) (hcontinuous n)
    simpa only [un] using hphysicaln y hy.2 z hz.2
  have hextract := exists_bounded_open_domain_locally_uniform_subsequence
    hD hs un g humeas hrangeUn hgrange huextUn hholder
  simpa only [un] using hextract

end MathLeanDirichletHeatKernelBounds.Internal
