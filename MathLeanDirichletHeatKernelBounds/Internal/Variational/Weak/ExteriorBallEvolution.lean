/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorEvolution
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.ExteriorTimeLift
public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Weak.AffineInteractionEnergy

/-! Actual parabolic solutions with a measurable time coefficient on a separated
exterior indicator. The construction retains full interaction energy and the
original every-time interior trace. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational

open MeasureTheory Set Filter
open MathLeanDirichletHeatKernelBounds.Internal
open scoped ENNReal ContDiff InnerProductSpace Topology

private theorem exteriorBall_zeroDual_integral {d : ℕ} (s : ℝ)
    (D : Set (Space d)) (a b : ℝ) (v : ℝ → HsZero d s D) (η : ℝ → ℝ) :
    (∫ t in Ioo a b, η t *
      ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2 (volume.restrict (Ioo a b))) t) (v t)) = 0 := by
  have hz := Lp.coeFn_zero (HsZero d s D →L[ℝ] ℝ) 2
    (volume.restrict (Ioo a b))
  calc
    _ = ∫ _t in Ioo a b, (0 : ℝ) := integral_congr_ae (by
      filter_upwards [hz] with t ht
      simp only [ht, Pi.zero_apply, _root_.zero_apply, mul_zero])
    _ = 0 := integral_zero _ _

/-- Construct the actual homogeneous solution for a merely L² time coefficient
on a separated bounded measurable exterior set. The original coefficient need
not have a derivative or a continuous exterior trace. -/
theorem exteriorBall_parabolic_solution_exists
    {d : ℕ} (hd : 0 < d) {s lambda Lambda a b : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hab : a < b)
    (D B : Set (Space d)) (hD : IsOpen D) (hB : MeasurableSet B)
    (hbD : Bornology.IsBounded D) (hbB : Bornology.IsBounded B)
    (δ : ℝ) (hδ : 0 < δ) (hsep : ∀ x ∈ D, ∀ y ∈ B, δ ≤ ‖x - y‖)
    (K : Kernel d) (hK : IsEllipticKernel s lambda Lambda K)
    (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    (c : ℝ → ℝ) (hc : MemLp c 2 (volume.restrict (Ioo a b)))
    (h₀ : Lp ℝ 2 (volume.restrict D)) :
    ∃ (u : SpaceTime d → ℝ) (h : ℝ → Lp ℝ 2 (volume.restrict D)),
      IsWeakSolution s K (Ioo a b) D u (fun _ => 0) ∧
      (∀ t x, x ∉ D → u (t, x) = c t * B.indicator (fun _ => 1) x) ∧
      ContinuousOn h (Icc a b) ∧ h a = h₀ ∧
      (∀ t, ∃ hm : MemLp (fun x => u (t, x)) 2 (volume.restrict D),
        hm.toLp (fun x => u (t, x)) = h t) ∧
      (∫⁻ t in Ioo a b,
        fractionalEnergy s D univ (fun x => u (t, x))) < (∞ : ℝ≥0∞) ∧
      (∀ g₀ : Space d → ℝ, ∀ hg₀ : MemLp g₀ 2 (volume.restrict D),
        hg₀.toLp g₀ = h₀ → ∀ E : Set (Space d), E ⊆ D →
        Tendsto (fun t => eLpNorm (fun x => u (t, x) - g₀ x) 2 (volume.restrict E))
          (𝓝[>] a) (𝓝 0)) := by
  let g : SpaceTime d → ℝ := fun z => c z.1 * B.indicator (fun _ => 1) z.2
  have hg := exteriorBall_timeLift hd ⟨hs0, hs1⟩ D B hD.measurableSet hB
    hbD hbB δ hδ hsep c hc
  have hgtrace : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((0 : Lp ℝ 2 (volume.restrict D)) : Space d → ℝ) =ᵐ[volume.restrict D]
        (fun x => g (t, x)) := by
    exact Eventually.of_forall fun t => by
      obtain ⟨hm, heq⟩ := hg.2.2.2.2.2 t
      rw [← heq]
      exact hm.coeFn_toLp
  have hgd : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
      HasCompactSupport η → tsupport η ⊆ Ioo a b → ∀ v : HsZero d s D,
      -(∫ t in Ioo a b, deriv η t *
        ⟪(0 : Lp ℝ 2 (volume.restrict D)), HsZero.toL2Domain s D v⟫_ℝ) =
        ∫ t in Ioo a b, η t *
          (((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
            (volume.restrict (Ioo a b))) t) v +
            ⟪(0 : Lp ℝ 2 (volume.restrict D)), HsZero.toL2Domain s D v⟫_ℝ) := by
    intro η _ _ _ v
    simpa only [inner_zero_left, mul_zero, integral_zero, neg_zero, add_zero] using
      (exteriorBall_zeroDual_integral s D a b (fun _ => v) η).symm
  have hsource : ∀ (Z : ParabolicEnergy d s D (Ioo a b)) (φ : SpaceTime d → ℝ),
      ParabolicEnergy.Represents Z φ →
      Integrable (fun z => (0 : ℝ) * φ z) (volume.restrict (Ioo a b ×ˢ D)) ∧
      (∫ t in Ioo a b, ((0 : Lp (HsZero d s D →L[ℝ] ℝ) 2
        (volume.restrict (Ioo a b))) t) (Z.val.1 t)) +
        (∫ t in Ioo a b, ⟪(0 : Lp ℝ 2 (volume.restrict D)),
          HsZero.toL2Domain s D (Z.val.1 t)⟫_ℝ) =
          ∫ z in Ioo a b ×ˢ D, (0 : ℝ) * φ z := by
    intro Z φ _
    constructor
    · simp only [zero_mul]
      exact integrable_zero _ _ _
    · simpa only [inner_zero_left, integral_zero, add_zero, zero_mul, one_mul] using
        exteriorBall_zeroDual_integral s D a b (fun t => Z.val.1 t) (fun _ => 1)
  obtain ⟨u, h, W, hu, hout, hcont, hinit, hsections, hrep, hinitial⟩ :=
    parabolic_exterior_represented_source_exists hd hs0 hs1 hab D hD hbD K hK
      hlambda hLambda g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2.1
      (fun _ => 0) continuousOn_const hgtrace 0 0 (fun _ => 0) (fun _ => 0)
      (integrable_zero _ _ _) (integrable_zero _ _ _) hgd h₀ (fun _ => 0)
      aestronglyMeasurable_const hsource
  have huE := affineCorrection_integratedInteractionEnergy D u g hu.2.2.2.1
    hg.1 hg.2.2.1 W (Lp.memLp W) hrep
  exact ⟨u, h, hu, hout, hcont, hinit, hsections, huE, hinitial⟩

end MathLeanDirichletHeatKernelBounds.Internal.Variational
