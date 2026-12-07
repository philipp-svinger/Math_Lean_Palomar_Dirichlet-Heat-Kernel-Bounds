/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Interior.NaturalForcedBaselineHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.HolderTools
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Extension of the actual forced baseline representative to the top time.
No value or regularity of the kernel at the top endpoint is assumed. -/

@[expose] public section
noncomputable section
namespace MathLeanDirichletHeatKernelBounds.Internal.Interior
open MeasureTheory Set Metric
open scoped ENNReal

private theorem naturalHolder_closedTop_extension
    {d : ℕ} {s beta a b : ℝ} (hs : 0 < s) (hbeta : 0 < beta)
    (hab : a < b) (B : Set (Space d)) (hB : MeasurableSet B)
    (u v : SpaceTime d → ℝ)
    (hv : IsContinuousRepresentativeOn (Ioo a b ×ˢ B) u v)
    (hfin : parabolicHolderNorm s beta (Ioo a b ×ˢ B) v ≠ ∞) :
    ∃ w : SpaceTime d → ℝ,
      IsContinuousRepresentativeOn (Ioc a b ×ˢ B) u w ∧
      parabolicHolderNorm s beta (Ioc a b ×ˢ B) w ≤
        parabolicHolderNorm s beta (Ioo a b ×ˢ B) v := by
  let A : Set (SpaceTime d) := Ioo a b ×ˢ B
  let E : Set (SpaceTime d) := Ioc a b ×ˢ B
  have hEc : E ⊆ closure A := by
    rw [show A = Ioo a b ×ˢ B from rfl, closure_prod_eq, closure_Ioo hab.ne]
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2⟩, subset_closure hz.2⟩
  obtain ⟨w, hwcont, hweq, _, _, hwnorm, _⟩ :=
    parabolicHolder_extend_closure s beta hs hbeta A v hfin
  have hAE : u =ᵐ[volume.restrict A] w := by
    filter_upwards [hv.2, ae_restrict_mem (measurableSet_Ioo.prod hB)] with z hz hAz
    exact hz.trans (hweq hAz).symm
  have hmeasure : (volume : Measure (SpaceTime d)).restrict A = volume.restrict E :=
    spacetime_volume_restrict_Ioo_eq_Ioc a b B
  rw [hmeasure] at hAE
  exact ⟨w, ⟨hwcont.mono hEc, hAE⟩,
    (parabolicHolderNorm_restrict s beta hEc w).trans hwnorm⟩

/-- The continuous representative of the actual forced solution extends to
its top time with the same quantitative full Hölder norm bound. -/
theorem publicWeak_natural_forced_baseline_holder_closedTop_exists
    {d : ℕ} (hd : 0 < d) {s alpha lambda Lambda : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hds : 2 * s < (d : ℝ))
    (halpha : 0 < alpha) (halpha2s : alpha < 2 * s)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (q r : ℝ≥0∞) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    (gamma : ℝ) (hgamma : 0 < gamma) (hgammaMax : gamma < min (2 * s) 1) :
    let D := (d : ℝ) + 2 * s
    let rho := 2 * s - (d : ℝ) * invExponent r - 2 * s * invExponent q
    let m := min alpha rho
    let a := (D + 2 * gamma) / (D + 2 * m + 2 * gamma)
    let beta0 := gamma * (1 - a)
    0 < beta0 ∧ beta0 < gamma ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (K : Kernel d), IsEllipticKernel s lambda Lambda K →
          IsHolderKernelOn s alpha Lambda (cylinder s univ 1) K →
        ∀ (u f : SpaceTime d → ℝ),
          IsWeakSolution s K (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) u f →
          mixedLpNorm q r (Ioo (-1 : ℝ) 0) (ball (0 : Space d) 1) f < ∞ →
        ∀ M : ℝ, 0 ≤ M →
          (∀ᵐ z ∂volume.restrict
            (Ioo (-1 : ℝ) 0 ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
          tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u < ∞ →
        ∃ v : SpaceTime d → ℝ,
          IsContinuousRepresentativeOn
            (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) u v ∧
          parabolicHolderNorm s beta0
            (Ioc (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) v ≤
              ENNReal.ofReal (C * (M +
                (tailTimeNorm ∞ (Ioo (-1 : ℝ) 0) s 1 (0 : Space d) u).toReal +
                (mixedLpNorm q r (Ioo (-1 : ℝ) 0)
                  (ball (0 : Space d) 1) f).toReal)) := by
  intro D rho m a beta0
  obtain ⟨hbeta, hbetaGamma, C, hC, hmain⟩ :=
    publicWeak_natural_forced_baseline_holder_exists hd hs0 hs1 hds
      halpha halpha2s hlambda hLambda q r hq hr hgap gamma hgamma hgammaMax
  refine ⟨hbeta, hbetaGamma, C, hC, ?_⟩
  intro K hK hHolder u f hu hf M hM hbound hTail
  obtain ⟨v, hv, hvnorm⟩ := hmain K hK hHolder u f hu hf M hM hbound hTail
  have hvfin : parabolicHolderNorm s beta0
      (Ioo (-(1 / 4 : ℝ)) 0 ×ˢ ball (0 : Space d) (1 / 8)) v ≠ ∞ :=
    (lt_of_le_of_lt hvnorm ENNReal.ofReal_lt_top).ne
  obtain ⟨w, hw, hwnorm⟩ := naturalHolder_closedTop_extension hs0 hbeta
    (by norm_num : (-(1 / 4 : ℝ)) < 0)
    (ball (0 : Space d) (1 / 8)) Metric.isOpen_ball.measurableSet u v hv hvfin
  exact ⟨w, hw, hwnorm.trans hvnorm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Interior
