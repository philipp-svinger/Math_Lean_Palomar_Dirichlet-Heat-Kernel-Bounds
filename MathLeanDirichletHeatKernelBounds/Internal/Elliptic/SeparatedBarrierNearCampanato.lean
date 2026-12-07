/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierNearCampanato
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicMovingPatchPhysicalExpansion
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.TailDecomposition
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierClosedSections
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.AffineAuxiliaryCap
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds

/-! The actual same-kernel barrier in the near-boundary quotient estimate. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The canonical fixed-cap barrier satisfies the near-boundary part of
the quotient estimate with the actual shifted ordinary tail at `R/4`.
The same witness carries the physical expansion and stationary equations
for further consumers. -/
theorem separated_exterior_barrier_near_campanato_closed_exists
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
          let T := tailTimeNorm ∞ I s (R / 4) x₀ U
          let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T.toReal
          IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          IntegrableOn q Q volume → T < ∞ →
          (∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 4 → boundaryDistance Ω x₀ ≤ ρ →
            ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
              (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
                C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X) ∧
          let A := centeredCylinder s Ω t₀ x₀ (R / 8)
          ∃ v : SpaceTime d → ℝ, ContinuousOn v (closure A) ∧ u =ᵐ[volume.restrict A] v ∧
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 8 → boundaryDistance Ω x₀ ≤ ρ →
            ∀ t ∈ Icc (t₀ - ρ ^ (2 * s)) t₀,
              (∫ x in Ω ∩ ball x₀ ρ, |v (t, x) / ψ x - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
                C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  let E := frontier Ω ∩ closedBall (0 : Space d) (3 / 16)
  have hE : IsCompact E := (isCompact_closedBall (0 : Space d) (3 / 16)).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  have hEB : E ⊆ ball (0 : Space d) (1 / 4) :=
    inter_subset_right.trans (closedBall_subset_ball (by norm_num))
  have hΩc : Ωᶜ.Nonempty := by
    refine ⟨0, ?_⟩
    have hF := h₀
    rw [hΩ.1.frontier_eq] at hF
    exact hF.2
  obtain ⟨g, a₀, δ, b, H, ha₀, ha₀₄, _, _, hb, hH, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ,
    hPhysical⟩ := parabolic_compact_patch_fixed_barrier_expansion_exists
      hs hs₁ hds hlower hupper hα hαs hε hεs Ω D E hΩ hD h₀ hE inter_subset_left hEB hIn hOut
  have hα₁ : α ∈ Ioo (0 : ℝ) 1 := ⟨hα, hαs.trans hs₁⟩
  obtain ⟨C, hC, hNear⟩ := homogeneous_barrier_quotient_near_campanato_exists
    hd hs hs₁ hds hlower hupper hα₁ hε ha₀ hH hb hH Ω hΩ hΩc
  refine ⟨g, a₀, b, H, C, ha₀, ha₀₄, hb, hH, hC, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro K hK hTrans
  obtain ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHolder, hDepth, hExpansion⟩ :=
    hPhysical K hK hTrans
  have hDepthΩ (x : Space d) (hx : x ∈ Ω ∩ ball (0 : Space d) (1 / 4)) :
      b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s := by
    have hDmem := hIn ⟨hx.1, ball_subset_ball (by norm_num) hx.2⟩
    rw [DomainClosing.auxiliary_cap_boundaryDistance_eq hΩ h₀ hIn
      (hOut.trans inter_subset_left) _ (ball_subset_ball (by norm_num) hx.2)]
    exact hDepth x hDmem
  have hΨZero (x : Space d) (hx : x ∈ ball (0 : Space d) (1 / 4) \ Ω) : ψ x = 0 :=
    hZero x ⟨ball_subset_ball (by norm_num) hx.1, fun hxD => hx.2 (hOut hxD).1⟩
  have hExpand : HasPhysicalBoundaryExpansionOnPatch s ε a₀ H Ω (fun _ => K) ψ := by
    intro c hc a ha haCap t₀ w f I B hw hwZ μw μf N hwFin hfFin
    obtain ⟨V, q, hEq, _, _, _, hq, hRem⟩ :=
      hExpansion c hc a ha haCap t₀ w f hw hwZ hwFin hfFin
    exact ⟨V, q, hEq, hq, fun z hz => hRem z (Or.inl hz)⟩
  refine ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHolder, hDepthΩ, hExpand, ?_⟩
  intro t₀ x₀ hx₀ R hR hR₈ I B
  have hBquarter : B ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀.2, hR₈]
  have hBD : Ω ∩ B ⊆ D :=
    (inter_subset_inter_right Ω (hBquarter.trans (ball_subset_ball (by norm_num)))).trans hIn
  have hψWeak : IsWeakSolution s (fun _ => K) I (Ω ∩ B) (fun z => ψ z.2) 0 := by
    have hDb := isBounded_ball.subset (hOut.trans inter_subset_right)
    have he := stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper K hK
      D hD.1 hDb ψ hHs hForm (t₀ - R ^ (2 * s)) t₀ (sub_lt_self _ (Real.rpow_pos_of_pos hR _))
    exact IsWeakSolution.restrict_space s (fun _ => K) I D (Ω ∩ B) (fun z => ψ z.2) 0 he
      (hΩ.1.inter isOpen_ball) hBD
  refine ⟨hψWeak, ?_⟩
  intro u Q q c U p T X hu huZero hq hT
  have hUmeas : AEStronglyMeasurable U (volume.restrict (I ×ˢ univ)) :=
    hu.2.2.2.1.sub ((continuous_const.mul (hCont.comp continuous_snd)).aestronglyMeasurable)
  have hTail := (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
    I s (R / 4) x₀ U hUmeas hT).2
  have hAE (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R / 4)
      (hDepth : boundaryDistance Ω x₀ ≤ ρ) :=
    hNear K hK ψ hDepthΩ hΨZero hExpand t₀ x₀ hx₀ R hR hR₈ (hDepth.trans hρR)
      u T.toReal ENNReal.toReal_nonneg hu hψWeak huZero hq hTail ρ hρ hρR hDepth
  refine ⟨hAE, ?_⟩
  obtain ⟨v, hv, hvEq, hClosed⟩ := homogeneous_barrier_quotient_closed_sections_exists
    hd hs hs₁ hds hlower hupper hα₁ hb Ω hΩ hΩc K hK hTrans
      t₀ x₀ hx₀.2 R hR hR₈ u ψ hCont T.toReal ENNReal.toReal_nonneg
      hu hψWeak huZero hq
      (fun x hx => ⟨(hDepthΩ x ⟨hx.1, hBquarter hx.2⟩).1, (hRange x).2⟩)
      (fun x hx => hΨZero x ⟨hBquarter hx.1, hx.2⟩) hTail
  refine ⟨v, hv, hvEq, fun ρ hρ hρR hDepth => ?_⟩
  exact hClosed ρ hρ hρR _ (hAE ρ hρ (hρR.trans (by linarith only [hR])) hDepth)

/-- The almost-everywhere form of the near-boundary estimate. -/
theorem separated_exterior_barrier_near_campanato_exists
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
          let T := tailTimeNorm ∞ I s (R / 4) x₀ U
          let X := (∫ z in Q, |q z - c|) + R ^ (-s) * R ^ p * T.toReal
          IsWeakSolution s (fun _ => K) I (Ω ∩ B) u 0 →
          u =ᵐ[volume.restrict (I ×ˢ (B \ Ω))] 0 →
          IntegrableOn q Q volume → T < ∞ →
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 4 → boundaryDistance Ω x₀ ≤ ρ →
            ∀ᵐ t ∂volume.restrict (backwardInterval s t₀ ρ),
              (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
                C * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X := by
  obtain ⟨g, a₀, b, H, C, ha₀, ha₀₄, hb, hH, hC, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ,
    hBarrier⟩ := separated_exterior_barrier_near_campanato_closed_exists
      hs hs₁ hds hlower hupper hα hαs hε hεs Ω D hΩ hD h₀ hIn hOut
  refine ⟨g, a₀, b, H, C, ha₀, ha₀₄, hb, hH, hC, hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro K hK hTrans
  obtain ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHolder, hDepth, hExpand, hAll⟩ :=
    hBarrier K hK hTrans
  refine ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, hUnique, hHolder, hDepth, hExpand, ?_⟩
  intro t₀ x₀ hx₀ R hR hR₈ I B
  obtain ⟨hWeak, hNear⟩ := hAll t₀ x₀ hx₀ R hR hR₈
  refine ⟨hWeak, ?_⟩
  intro u Q q c U p T X hu huZero hq hT
  exact (hNear u hu huZero hq hT).1

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
