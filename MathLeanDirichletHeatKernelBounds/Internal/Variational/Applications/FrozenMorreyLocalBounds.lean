/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenWeightedReplacement
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicHomogeneousMorrey
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenMorreyTailData
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.DepthWeightedMassSubtraction
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds

/-! Apply physical homogeneous Morrey decay to the same frozen replacement. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The actual comparison and correction have the weighted section and
integral bounds on the same physical cylinders. The parent modified tail
is at one eighth of the comparison half-radius, as in the excess. -/
theorem frozen_morrey_local_bounds_exists
    {d : ℕ} (hd : 0 < d) {s α σ ε lambda Lambda : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : α ∈ Ioo 0 1) (hσ : 0 ≤ σ) (hσs : σ < 2 * s)
    (hε : 0 < ε) (hεs : ε < s) (hlambda : 0 < lambda) (hLambda : lambda ≤ Lambda)
    {q r : ℝ≥0∞} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hgap : 2 * s * invExponent q + (d : ℝ) * invExponent r < 2 * s)
    {Ω : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω) (hΩc : Ωᶜ.Nonempty) :
    ∃ C R₀ : ℝ, 0 < C ∧ 0 < R₀ ∧
      ∀ K : Kernel d, IsEllipticKernel s lambda Lambda K →
        IsHolderKernelOn s σ Lambda (cylinder s univ 1) K →
      ∀ (t₀ : ℝ) (x₀ : Space d), t₀ ∈ Ioo (-1 : ℝ) 0 → x₀ ∈ ball (0 : Space d) (1 / 2) →
      ∀ (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ (u f : SpaceTime d → ℝ) (M T : ℝ), 0 ≤ M → 0 ≤ T →
        let I := backwardInterval s t₀ R
        let J := backwardInterval s t₀ (8 * R)
        let B := ball x₀ R
        let P := ball x₀ (8 * R)
        let D := Ω ∩ B
        let E := Ω ∩ P
        let Q := Ioc (t₀ - (R / 16) ^ (2 * s)) t₀ ×ˢ (Ω ∩ ball x₀ (R / 16))
        let S := tailTimeNorm ∞ J s 1 (0 : Space d) u
        let F := (mixedLpNorm q r J E f).toReal
        let k := (d : ℝ) * invExponent r + 2 * s * invExponent q
        let p := (d : ℝ) + 2 * s
        let A := ∫ z in J ×ˢ E, |u z| / boundaryDistance Ω z.2 ^ s
        let L := max R (boundaryDistance Ω x₀)
        let L₈ := max (8 * R) (boundaryDistance Ω x₀)
        IsWeakSolution s K J E u f →
        u =ᵐ[volume.restrict (J ×ˢ (P \ Ω))] 0 →
        mixedLpNorm q r J E f < ∞ →
        (∀ᵐ z ∂volume.restrict (J ×ˢ ball (0 : Space d) 1), |u z| ≤ M) →
        S < ∞ →
        (∀ᵐ t ∂volume.restrict J,
          modifiedTail s σ (ball 0 1) (R / 16) x₀ u t ≤ ENNReal.ofReal T) →
        ∃ w v : SpaceTime d → ℝ,
          let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc (t₀ - R ^ (2 * s)) t₀),
            eLpNorm (fun x => w (t, x)) 2 (volume.restrict B)
          let W := ∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s
          let V := (volume : Measure (Space d)).real (ball 0 1)
          let T₁ := (8 : ℝ) ^ (2 * s - σ) * T +
            ((R / 2) ^ (2 * s) * (2 : ℝ) ^ p) * S.toReal +
            (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * N.toReal
          IsContinuousRepresentativeOn Q (fun z => u z - w z) v ∧
          (∀ t x, x ∉ D → w (t, x) = 0) ∧
          AEStronglyMeasurable w (volume.restrict (I ×ˢ univ)) ∧ N < ∞ ∧
          IntegrableOn (fun z => |u z| / boundaryDistance Ω z.2 ^ s) (J ×ˢ E) volume ∧
          IntegrableOn (fun z => |w z| / boundaryDistance Ω z.2 ^ s) (I ×ˢ D) volume ∧
          W + L ^ (-s) * R ^ (2 * s + (d : ℝ) / 2) * N.toReal ≤
            C * (R ^ σ * (A + R ^ p * L₈ ^ (-s) * ((64 : ℝ) ^ (2 * s - σ) * T)) +
              R ^ ((d : ℝ) + 3 * s) * (M + S.toReal + R ^ (-k) * F)) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → ∀ t ∈ Ioc (t₀ - ρ ^ (2 * s)) t₀,
            IntegrableOn (fun x => |v (t, x)| / boundaryDistance Ω x ^ s)
              (Ω ∩ ball x₀ ρ) volume ∧
            (∫ x in Ω ∩ ball x₀ ρ, |v (t, x)| / boundaryDistance Ω x ^ s) ≤
              C * ρ ^ (-2 * s) * (ρ / R) ^ (p - ε) * (A + W + L ^ (-s) * R ^ p * T₁) := by
  obtain ⟨C₀, R₀, hC₀, hR₀, hFrozen⟩ := frozen_weighted_replacement_with_integrability_exists
    hd hs hs₁ hds hα hσ hσs hlambda hLambda hq hr hgap hΩ hΩc
  obtain ⟨C₁, R₁, hC₁, hR₁, hMorrey⟩ :=
    Elliptic.parabolic_homogeneous_morrey_on_compact_patch_exists
    hd hs hs₁ hds hlambda hLambda hα hε hεs Ω hΩ hΩc
  let C := max C₀ C₁
  refine ⟨C, min R₀ R₁, hC₀.trans_le (le_max_left _ _), lt_min hR₀ hR₁, ?_⟩
  intro K hK hHold t₀ x₀ ht₀ hx₀ R hR hRmin u f M T hM hT
    I J B P D E Q S F k p A L L₈ hu huZero hNorm hLocal hS hTail
  let T₄ := (64 : ℝ) ^ (2 * s - σ) * T
  have hT₄ : 0 ≤ T₄ := by dsimp only [T₄]; positivity
  have hTail₄ : ∀ᵐ t ∂volume.restrict J,
      modifiedTail s σ (ball 0 1) (4 * R) x₀ u t ≤ ENNReal.ofReal T₄ := by
    filter_upwards [hTail] with t ht
    have he := modifiedTail_le_smaller_radius (s := s) (σ := σ)
      (show 0 < R / 16 by positivity) (show 0 < 4 * R by positivity)
      (by linarith only [hR]) (ball 0 1) x₀ u t
    rw [show 4 * R / (R / 16) = 64 by field_simp [hR.ne']; ring] at he
    rw [show T₄ = (64 : ℝ) ^ (2 * s - σ) * T from rfl, ENNReal.ofReal_mul (by positivity)]
    exact he.trans (mul_le_mul_of_nonneg_left ht bot_le)
  obtain ⟨w, hw, hSupport, _, hwM, hN, _, huInt, hwInt, hBudget⟩ :=
    hFrozen K hK hHold t₀ x₀ ht₀ hx₀ R hR (hRmin.trans (min_le_left _ _))
      u f M T₄ hM hT₄ hu huZero hNorm hLocal hS hTail₄
  let N := ⨆ t : ℝ, ⨆ (_ : t ∈ Ioc (t₀ - R ^ (2 * s)) t₀),
    eLpNorm (fun x => w (t, x)) 2 (volume.restrict B)
  let W := ∫ z in I ×ˢ D, |w z| / boundaryDistance Ω z.2 ^ s
  let V := (volume : Measure (Space d)).real (ball 0 1)
  let T₁ := (8 : ℝ) ^ (2 * s - σ) * T +
    ((R / 2) ^ (2 * s) * (2 : ℝ) ^ p) * S.toReal +
    (2 : ℝ) ^ d * V ^ (1 / 2 : ℝ) * R ^ (-(d : ℝ) / 2) * N.toReal
  have hI : I ⊆ J := by
    apply backwardInterval_subset _ le_rfl
    exact sub_le_sub_left (Real.rpow_le_rpow hR.le (by linarith) (by positivity)) _
  have hB : B ⊆ P := ball_subset_ball (by linarith)
  have hD : D ⊆ E := inter_subset_inter_right _ hB
  have hSub : I ×ˢ D ⊆ J ×ˢ E := prod_mono hI hD
  have hMu : AEStronglyMeasurable u (volume.restrict (J ×ˢ univ)) := hu.2.2.2.1
  have hMuI := hMu.mono_measure (Measure.restrict_mono_set _ (prod_mono_left hI))
  have hLp : ∀ᵐ t ∂volume.restrict I,
      eLpNorm (fun x => w (t, x)) 2 (volume.restrict B) ≤ ENNReal.ofReal N.toReal := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)] with t ht
    rw [ENNReal.ofReal_toReal hN.ne]
    exact le_iSup_of_le t (le_iSup_of_le (Ioo_subset_Ioc_self ht) le_rfl)
  have hFar := (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top J s 1 0 u hMu hS).2
  have hTail₁ := frozen_comparison_tail_from_parent_data_ae hd hs hσ hR
    (A := N.toReal) (F := S.toReal) ENNReal.toReal_nonneg hT ENNReal.toReal_nonneg
    x₀ hx₀ I u w hMuI hwM (fun t x hx => hSupport t x (fun hd' => hx hd'.2)) hLp
    (ae_restrict_of_ae_restrict_of_subset hI hTail) (ae_restrict_of_ae_restrict_of_subset hI hFar)
  have hT₁ : 0 ≤ T₁ := by dsimp only [T₁]; positivity
  let v₀ (z : SpaceTime d) := u z - w z
  have hZero₀ : v₀ =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Set.prod_mono hI (sdiff_subset_sdiff_left hB)) huZero,
      ae_restrict_mem (measurableSet_Ioo.prod (measurableSet_ball.diff hΩ.1.measurableSet) :
        MeasurableSet (I ×ˢ (B \ Ω)))] with z he hz
    change u z = 0 at he
    change u z - w z = 0
    rw [he, hSupport z.1 z.2 (fun hd' => hz.2.2 hd'.1), sub_zero]
  have hWSub := depthWeighted_abs_sub_integrable_and_le s Ω (I ×ˢ D) u w
    (huInt.mono_set hSub) hwInt
    (hMuI.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ D))))
    (hwM.mono_measure (Measure.restrict_mono_set _ (prod_mono_right (subset_univ D))))
  have hParentMass :
      (∫ z in I ×ˢ D, |v₀ z| / boundaryDistance Ω z.2 ^ s) ≤ A + W := by
    refine hWSub.2.trans (add_le_add ?_ (le_refl W))
    exact setIntegral_mono_set huInt (Eventually.of_forall fun z =>
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _))
      (Eventually.of_forall fun _ hz => hSub hz)
  let K₀ := frozenKernel K t₀ x₀ 0
  obtain ⟨v, hv, hSection⟩ := hMorrey t₀ x₀ R hx₀ hR
    (hRmin.trans (min_le_right _ _)) K₀ (frozenKernel_isElliptic hK t₀ x₀)
    (fun x y a => frozenKernel_translation_invariant K t₀ x₀ 0 a x y)
    v₀ T₁ hT₁ hw hZero₀ hWSub.1 hTail₁
  have hA₀ : 0 ≤ A := by
    apply integral_nonneg
    intro z
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  have hW₀ : 0 ≤ W := by
    apply integral_nonneg
    intro z
    exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (boundaryDistance_nonneg Ω z.2) _)
  refine ⟨w, v, hv, hSupport, hwM, hN, huInt, hwInt, ?_, ?_⟩
  · have hBase : 0 ≤ R ^ σ * (A + R ^ p * L₈ ^ (-s) * T₄) +
        R ^ ((d : ℝ) + 3 * s) * (M + S.toReal + R ^ (-k) * F) := by
      have hF : 0 ≤ F := ENNReal.toReal_nonneg
      positivity
    exact hBudget.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hBase)
  · intro ρ hρ hρR t ht
    obtain ⟨hi, he⟩ := hSection ρ hρ hρR t ht
    refine ⟨hi, he.trans ?_⟩
    have hMass := add_le_add hParentMass (le_refl (L ^ (-s) * R ^ p * T₁))
    have hA : 0 ≤ A + W + L ^ (-s) * R ^ p * T₁ := by
      exact add_nonneg (add_nonneg hA₀ hW₀) (by positivity)
    exact (mul_le_mul_of_nonneg_left hMass (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (by positivity)) hA)

end MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications
