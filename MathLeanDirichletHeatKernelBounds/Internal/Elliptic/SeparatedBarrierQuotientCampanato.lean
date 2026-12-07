/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedBarrierNearCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierInsideBallCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierSmallDepthCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierComparableDepthCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierClosedSections
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds

/-! The homogeneous quotient estimate at every depth with one stationary barrier. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The translation-invariant homogeneous quotient Campanato estimate using
the canonical barrier from the supplied stationary exterior problem.
Every spatial depth uses the same barrier and actual quotient means.
The measured section estimate extends to all times of the original
closed child interval on a single representative. -/
theorem separated_exterior_barrier_quotient_campanato_closed_exists
    {d : ℕ} {s α lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (hε : 0 < ε) (hεs : ε < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (a₀ b H C : ℝ), 0 < a₀ ∧ a₀ ≤ 1 / 4 ∧
      0 < b ∧ 0 < H ∧ 0 < C ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
      HasCompactSupport g ∧ tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x y, ‖x‖ = ‖y‖ → g x = g y) ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∃ ψ : Space d → ℝ, MemHs s ψ ∧ Continuous ψ ∧ (∀ x ∉ D, ψ x = g x) ∧
        (∀ x ∈ ball (0 : Space d) 3 \ D, ψ x = 0) ∧ (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 ψ (Hs.toL2 s (p : Hs d s)) = 0) ∧
        (∀ v : Space d → ℝ, MemHs s v → v =ᵐ[volume.restrict Dᶜ] g →
          (∀ p : HsZero d s D, energyForm (fun _ : ℝ => K) 0 v (Hs.toL2 s (p : Hs d s)) = 0) →
          v =ᵐ[volume] ψ) ∧
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) ∧
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) ∧
        HasPhysicalBoundaryExpansionOnPatch s ε a₀ H Ω (fun _ => K) ψ ∧
        ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ Ω ∩ ball (0 : Space d) (1 / 8) →
        ∀ R : ℝ, 0 < R → R ≤ 1 / 8 →
        let I := backwardInterval s t₀ R
        let B := ball x₀ R
        IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 ∧
        ∀ u : SpaceTime d → ℝ,
          let Q := I ×ˢ (Ω ∩ B)
          let q (z : SpaceTime d) := u z / ψ z.2
          let c := ⨍ z in Q, q z ∂volume
          let U (z : SpaceTime d) := u z - c * ψ z.2
          let p := (d : ℝ) + 2 * s
          let depth := boundaryDistance Ω x₀
          let T := tailTimeNorm ∞ I s (R / 4) x₀ U
          let X := (∫ z in Q, |q z - c|) + (max R depth) ^ (-s) * R ^ p * T.toReal
          IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          IntegrableOn q Q volume → T < ∞ →
          (∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
            ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
              (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
                C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X) ∧
          let A := centeredCylinder s Ω t₀ x₀ (R / 8)
          ∃ v : SpaceTime d → ℝ, ContinuousOn v (closure A) ∧ u =ᵐ[volume.restrict A] v ∧
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → ∀ t ∈ Icc (t₀ - ρ ^ (2 * s)) t₀,
              (∫ x in Ω ∩ ball x₀ ρ, |v (t, x) / ψ x - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
                C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hΩc : Ωᶜ.Nonempty := by
    refine ⟨0, ?_⟩
    have hF := h₀
    rw [hΩ.1.frontier_eq] at hF
    exact hF.2
  have hα₁ : α ∈ Ioo (0 : ℝ) 1 := ⟨hα, hαs.trans hs₁⟩
  obtain ⟨g, a₀, b, H, _, ha₀, ha₀₄, hb, hH, _, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ,
    hBarrier⟩ :=
    separated_exterior_barrier_near_campanato_exists
      hs hs₁ hds hlower hupper hα hαs hε hεs Ω D hΩ hD h₀ hIn hOut
  obtain ⟨C₀, hC₀, hDeep⟩ := homogeneous_barrier_inside_ball_campanato_exists (d := d)
    hs hs₁ hds hlower hupper hε hεs hb hH
  obtain ⟨κ, C₁, hκ, hκ₈, hC₁, hSmall⟩ := homogeneous_barrier_small_depth_campanato_exists
    hd hs hs₁ hds hlower hupper hα₁ hε hεs ha₀ hH hb hH Ω hΩ hΩc
  let θ := κ / 4
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  have hθ₄ : θ ≤ 1 / 4 := by dsimp only [θ]; linarith only [hκ₈]
  obtain ⟨C₂, hC₂, hComparable⟩ := homogeneous_barrier_comparable_depth_campanato_exists
    hd hs hs₁ hds hlower hupper hα₁ hε hεs hb hH hθ hθ₄ Ω hΩ hΩc
  let C := C₀ + C₁ + C₂
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨g, a₀, b, H, C, ha₀, ha₀₄, hb, hH, hC, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro K hK hTrans
  obtain ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, hExpand, hAll⟩ :=
    hBarrier K hK hTrans
  have hψZero (x : Space d) (hx : x ∈ ball (0 : Space d) (1 / 4) \ Ω) : ψ x = 0 :=
    hZero x ⟨ball_subset_ball (by norm_num) hx.1, fun hxD => hx.2 (hOut hxD).1⟩
  refine ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, hExpand, ?_⟩
  intro t₀ x₀ hx₀ R hR hR₈ I B
  have hψWeak := (hAll t₀ x₀ hx₀ R hR hR₈).1
  refine ⟨hψWeak, ?_⟩
  intro u Q q c U p depth T X hu huZero hq hT
  have hUmeas : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1.sub ((continuous_const.mul (hCont.comp continuous_snd)).aestronglyMeasurable)
  have hTail : ∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀ U t ≤ ENNReal.ofReal T.toReal :=
    (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top I s (R / 4) x₀ U hUmeas hT).2
  have hX : 0 ≤ X := add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by
    have hMax : 0 ≤ max R depth := hR.le.trans (le_max_left _ _)
    positivity)
  have hCost (ρ : ℝ) (hρ : 0 < ρ) (C' : ℝ) (hC' : C' ≤ C) :
      C' * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X ≤
        C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC' (by positivity)) (by positivity)) hX
  have hAE (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R / 16) :
      ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
        (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
          C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
    by_cases hLarge : R ≤ depth
    · have hInside : B ⊆ Ω := (ball_subset_ball hLarge).trans
        (ball_boundaryDistance_subset hx₀.1 hΩ.1 hΩc)
      have he : Ω ∩ B = B := inter_eq_right.mpr hInside
      have hu' : IsWeakSolution s (fun _ => K) I B u 0 := he ▸ hu
      have hψ' : IsWeakSolution s (fun _ => K) I B (fun z => ψ z.2) 0 := he ▸ hψWeak
      have hq' : IntegrableOn q (I ×ˢ B) volume := by simpa only [Q, he] using hq
      have hTail' : ∀ᵐ t ∂volume.restrict I, tail s (R / 4) x₀
          (fun z => u z - (⨍ w in I ×ˢ B, q w ∂volume) * ψ z.2) t ≤ ENNReal.ofReal T.toReal := by
        simpa only [U, c, Q, he] using hTail
      have hh := hDeep Ω hΩ.1 hΩc K hK hTrans ψ hHold hPowers t₀ x₀ hx₀
        R hR hR₈ hLarge u T.toReal ENNReal.toReal_nonneg hu' hψ' hq' hTail' ρ hρ hρR
      have hC' : C₀ ≤ C :=
        (le_add_of_nonneg_right hC₁.le).trans (le_add_of_nonneg_right hC₂.le)
      filter_upwards [hh] with t ht
      apply le_trans _ (hCost ρ hρ C₀ hC')
      simpa only [X, Q, c, he, max_eq_right hLarge] using ht
    · have hDepth : depth ≤ R := (lt_of_not_ge hLarge).le
      by_cases hSmallDepth : depth ≤ κ * R / 4
      · have hh := hSmall K hK hTrans ψ hCont hHold hPowers hψZero hExpand
          t₀ x₀ hx₀ R hR hR₈ u T.toReal ENNReal.toReal_nonneg hu hψWeak huZero hq hTail
          hSmallDepth ρ hρ hρR
        have hC' : C₁ ≤ C :=
          (le_add_of_nonneg_left hC₀.le).trans (le_add_of_nonneg_right hC₂.le)
        filter_upwards [hh] with t ht
        apply le_trans _ (hCost ρ hρ C₁ hC')
        simpa only [X, max_eq_left hDepth] using ht
      · have hθDepth : θ * R ≤ depth := by
          dsimp only [θ]
          linarith only [lt_of_not_ge hSmallDepth]
        have hh := hComparable K hK hTrans ψ hCont hHold hPowers hψZero t₀ x₀ hx₀
          R hR hR₈ u T.toReal ENNReal.toReal_nonneg hθDepth hDepth
          hu hψWeak huZero hq hTail ρ hρ hρR
        have hC' : C₂ ≤ C := le_add_of_nonneg_left (add_nonneg hC₀.le hC₁.le)
        filter_upwards [hh] with t ht
        apply le_trans _ (hCost ρ hρ C₂ hC')
        simpa only [X, max_eq_left hDepth] using ht
  have hBquarter : B ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀.2, hR₈]
  refine ⟨hAE, ?_⟩
  obtain ⟨v, hv, hvEq, hClosed⟩ := homogeneous_barrier_quotient_closed_sections_exists
    hd hs hs₁ hds hlower hupper hα₁ hb Ω hΩ hΩc K hK hTrans t₀ x₀ hx₀.2 R hR hR₈
    u ψ hCont T.toReal ENNReal.toReal_nonneg hu hψWeak huZero hq
    (fun x hx => ⟨(hPowers x ⟨hx.1, hBquarter hx.2⟩).1, (hRange x).2⟩)
    (fun x hx => hψZero x ⟨hBquarter hx.1, hx.2⟩) hTail
  refine ⟨v, hv, hvEq, fun ρ hρ hρR => ?_⟩
  exact hClosed ρ hρ (hρR.trans (by linarith only [hR])) _ (hAE ρ hρ hρR)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
