/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousQuotientFullDecay
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicMovingPatchPhysicalExpansion
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousBarrierNearCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedExteriorBoundaryContinuity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.AffineAuxiliaryCap
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds

/-! The actual stationary quotient barrier on a fixed normalized Hopf cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- A fixed auxiliary domain supplies the genuine smooth-exterior
stationary barrier and both homogeneous quotient estimates at every
boundary center in the patch. The same barrier is used at all radii. -/
theorem hopf_boundary_quotient_model_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (hε : 0 < ε) (hεs : ε < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω)
    (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (b H A C : ℝ),
      0 < b ∧ 0 < H ∧ 0 < A ∧ 0 < C ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
      HasCompactSupport g ∧ tsupport g ⊆ {x | 4 < ‖x‖ ∧ ‖x‖ < 5} ∧
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g ≠ 0 ∧
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∃ ψ : Space d → ℝ,
        MemHs s ψ ∧ Continuous ψ ∧ (∀ x ∉ D, ψ x = g x) ∧
        (∀ x ∈ ball (0 : Space d) (1 / 4) \ Ω, ψ x = 0) ∧
        (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
        (∀ w : HsZero d s D, energyForm (fun _ : ℝ => K) 0 ψ
          (Hs.toL2 s (w : Hs d s)) = 0) ∧
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) ∧
        (∀ x ∈ Ω ∩ ball (0 : Space d) (1 / 4),
          b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s) ∧
        ∀ (t₀ : ℝ) (x₀ : Space d), x₀ ∈ frontier Ω ∩ ball (0 : Space d) (1 / 8) →
        ∀ {R : ℝ}, 0 < R → R ≤ 1 / 8 →
        ∀ u : SpaceTime d → ℝ,
          let I (r : ℝ) := backwardInterval s t₀ r
          let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
          let q (z : SpaceTime d) := u z / ψ z.2
          let p := (d : ℝ) + 2 * s
          let X (r : ℝ) := barrierQuotientExcess s Ω t₀ x₀ ψ u r (r / 4)
          let T (r : ℝ) := barrierQuotientTailNorm s Ω t₀ x₀ ψ u r (r / 4)
          IsWeakSolution s (fun _ => K) (I R) (Ω ∩ ball x₀ R) u 0 →
          u =ᵐ[volume.restrict (I R ×ˢ (ball x₀ R \ Ω))] 0 →
          IntegrableOn q (Q R) volume → T R < ∞ →
          (∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
            ∀ᵐ t ∂volume.restrict (I ρ),
              (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
                A * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X R) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → T ρ < ∞ ∧
            X ρ ≤ C * (ρ / R) ^ (p + ε) * X R := by
  have hComp (x : Space d) (hx : x ∈ frontier Ω) : x ∈ Ωᶜ := by
    rw [hΩ.1.frontier_eq] at hx
    exact hx.2
  have hΩc : Ωᶜ.Nonempty := ⟨0, hComp 0 h₀⟩
  let E := frontier Ω ∩ closedBall (0 : Space d) (3 / 16)
  have hE : IsCompact E := (isCompact_closedBall (0 : Space d) (3 / 16)).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  have hEB : E ⊆ ball (0 : Space d) (1 / 4) :=
    inter_subset_right.trans (closedBall_subset_ball (by norm_num))
  obtain ⟨g, a₀, δ, b, H, ha₀, ha₀₄, _, _, hb, hH, hg, hgComp, hgSupp, _, hgRange, hgNZ,
    hPhysical⟩ := parabolic_compact_patch_fixed_barrier_expansion_exists
      hs hs₁ hds hlower hupper hα hαs hε hεs Ω D E hΩ hD h₀ hE inter_subset_left hEB hIn hOut
  have hα₁ : α ∈ Ioo (0 : ℝ) 1 := ⟨hα, hαs.trans hs₁⟩
  obtain ⟨A, hA, hNear⟩ := homogeneous_barrier_quotient_near_campanato_exists_of_mem_closure
    hd hs hs₁ hds hlower hupper hα₁ hε ha₀ hH hb hH Ω hΩ hΩc
  obtain ⟨C, hC, hFull⟩ := homogeneous_quotient_full_decay_of_sections_exists
    hd hs hs₁ hds hlower hupper hα hε hεs hb hH hA Ω hΩ hΩc
  refine ⟨g, b, H, A, C, hb, hH, hA, hC, hg, hgComp, hgSupp, hgRange, hgNZ, ?_⟩
  intro K hK hTrans
  obtain ⟨ψ, hHs, hCont, hExt, hZero, hRange, hForm, _, hHold, hDepth, hExpansion⟩ :=
    hPhysical K hK hTrans
  have hDepthΩ (x : Space d) (hx : x ∈ Ω ∩ ball (0 : Space d) (1 / 4)) :
      b * boundaryDistance Ω x ^ s ≤ ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s := by
    have hB1 : x ∈ ball (0 : Space d) 1 := ball_subset_ball (by norm_num) hx.2
    rw [DomainClosing.auxiliary_cap_boundaryDistance_eq hΩ h₀ hIn
      (hOut.trans inter_subset_left) _ (ball_subset_ball (by norm_num) hx.2)]
    exact hDepth x (hIn ⟨hx.1, hB1⟩)
  have hψZero (x : Space d) (hx : x ∈ ball (0 : Space d) (1 / 4) \ Ω) : ψ x = 0 :=
    hZero x ⟨ball_subset_ball (by norm_num) hx.1, fun hxD => hx.2 (hOut hxD).1⟩
  have hExpand : HasPhysicalBoundaryExpansionOnPatch s ε a₀ H Ω (fun _ => K) ψ := by
    intro c hc a ha hac t₀ w f I B hw hwZ μw μf N hwFin hfFin
    obtain ⟨V, q, hEq, _, _, _, hq, hRem⟩ :=
      hExpansion c hc a ha hac t₀ w f hw hwZ hwFin hfFin
    exact ⟨V, q, hEq, hq, fun z hz => hRem z (Or.inl hz)⟩
  refine ⟨ψ, hHs, hCont, hExt, hψZero, hRange, hForm, hHold, hDepthΩ, ?_⟩
  intro t₀ x₀ hx₀ R hR hR8 u I Q q p X T hu huZero hq hT
  have hxClosure : x₀ ∈ closure Ω ∩ ball (0 : Space d) (1 / 8) :=
    ⟨frontier_subset_closure hx₀.1, hx₀.2⟩
  have hDep : boundaryDistance Ω x₀ = 0 := infDist_zero_of_mem (hComp x₀ hx₀.1)
  have hBquarter : ball x₀ R ⊆ ball (0 : Space d) (1 / 4) := by
    apply ball_subset_of_center_distance
    rw [sub_zero]
    linarith only [mem_ball_zero_iff.mp hx₀.2, hR8]
  have hBD : Ω ∩ ball x₀ R ⊆ D :=
    (inter_subset_inter_right Ω (hBquarter.trans (ball_subset_ball (by norm_num)))).trans hIn
  have hψWeak : IsWeakSolution s (fun _ => K) (I R) (Ω ∩ ball x₀ R) (fun z => ψ z.2) 0 := by
    have hDb := isBounded_ball.subset (hOut.trans inter_subset_right)
    have he := stationary_isWeakSolution_of_homogeneous_memHs hd hs hs₁ hlower hupper K hK
      D hD.1 hDb ψ hHs hForm (t₀ - R ^ (2 * s)) t₀ (sub_lt_self _ (Real.rpow_pos_of_pos hR _))
    exact IsWeakSolution.restrict_space s (fun _ => K) (I R) D (Ω ∩ ball x₀ R)
      (fun z => ψ z.2) 0 he (hΩ.1.inter isOpen_ball) hBD
  let U := barrierQuotientShift s Ω t₀ x₀ ψ u R
  have hUM : AEStronglyMeasurable U (volume.restrict (I R ×ˢ univ)) :=
    hu.2.2.2.1.sub ((continuous_const.mul (hCont.comp continuous_snd)).aestronglyMeasurable)
  have hTail := (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top
    (I R) s (R / 4) x₀ U hUM hT).2
  have hSections (ρ : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R / 16) :
      ∀ᵐ t ∂volume.restrict (I ρ),
        (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - cylinderAverage s Ω t₀ x₀ ρ q|) ≤
          A * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X R := by
    have hNearDepth : boundaryDistance Ω x₀ ≤ R / 4 := by rw [hDep]; positivity
    have hNearChild : boundaryDistance Ω x₀ ≤ ρ := by rw [hDep]; exact hρ.le
    have hNearData := hNear K hK ψ hDepthΩ hψZero hExpand t₀ x₀ hxClosure R hR hR8 hNearDepth
      u (T R).toReal ENNReal.toReal_nonneg hu hψWeak huZero hq hTail
      ρ hρ (hρR.trans (by linarith only [hR])) hNearChild
    have hMax : max R (boundaryDistance Ω x₀) = R := by rw [hDep, max_eq_left hR.le]
    simpa only [I, q, p, X, barrierQuotientExcess, barrierQuotientMass, hMax,
      cylinderAverage, centeredCylinder] using hNearData
  exact ⟨hSections, hFull K hK ψ hCont hHold hDepthΩ hψZero t₀ x₀ hxClosure R hR hR8
    hψWeak u hu huZero hq hT hSections⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
