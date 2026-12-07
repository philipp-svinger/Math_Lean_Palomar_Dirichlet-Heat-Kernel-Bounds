/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfNormalizedCloseness
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfNearBoundaryFromCloseness
public import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.CompactTangentIntersectionCharts
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfExtendedBarrier
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfFrozenNormalBall
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HopfUniformBarrierHeight
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.HopfDonorGeometry
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.HopfPhysicalChartData
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.FrozenKernel

/-! The normalized fixed-domain adapter from the actual indicator barriers
to the near-boundary pointwise lower bound. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set DomainClosing Variational.Applications
open scoped ENNReal

/-- The variable and frozen indicator barriers give a pointwise Hopf lower bound on a fixed
normalized boundary domain. The chart gives a uniformly interior donor region on which the
original solution is compared with the variable barrier. -/
theorem hopf_normalized_near_boundary_lower_exists
    {d : ℕ} (hd : 0 < d) {s α σ lower upper : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hα : 0 < α) (hαs : α < s) (hσ : 0 < σ) (hσs : σ < s)
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D)
    (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ Cnear R₀ A Cchart : ℝ,
      0 < Cnear ∧ 0 < R₀ ∧ R₀ ≤ 1 / 64 ∧
      R₀ ^ (2 * s) ≤ (1 - (1 / 2 : ℝ) ^ (2 * s)) / 2 ∧
      0 < A ∧ 0 < Cchart ∧
      ∀ (K : Kernel d), IsEllipticKernel s lower upper K →
        IsHolderKernelOn s σ upper (cylinder s univ 1) K →
      ∀ τ ∈ Ico (-(1 / 2 : ℝ)) 0,
      ∀ z ∈ frontier Ω ∩ ball (0 : Space d) (1 / 8),
        ∃ chart : TangentIntersectionChart Ω z α A Cchart,
          (∀ x ∈ Ω, boundaryDistance Ω x = dist x z →
            x = z + boundaryDistance Ω x • chart.normal) ∧
          ∀ x ∈ Ω, ∀ {R m : ℝ}, 0 < R → R ≤ R₀ → 0 < m → m ≤ R / 4 →
            boundaryDistance Ω x = m → dist x z = m →
            let y := z + (4 * R) • chart.normal
            dist y z = 4 * R ∧
            closedBall y (5 * R / 2) ⊆ Ω ∧
            (∀ w ∈ closedBall y R, 3 * R / 2 ≤ boundaryDistance Ω w) ∧
            let a := τ - R ^ (2 * s)
            let b := τ + R ^ (2 * s)
            let I := backwardInterval s τ R
            let E := Ω ∩ ball z R
            let g := (ball y R).indicator (fun _ => (1 : ℝ))
            ∀ (u U : SpaceTime d → ℝ) (V : Set (SpaceTime d)) (c : ℝ), 0 < c →
              IsContinuousRepresentativeOn V u U →
              (τ, x) ∈ V → I ×ˢ E ⊆ V →
              (∀ (φ : SpaceTime d → ℝ)
                  (H : ℝ → Lp ℝ 2 (volume.restrict E)),
                IsWeakSolution s K (Ioo a b) E φ 0 →
                (∀ t q, q ∉ E → φ (t, q) = g q) →
                (∀ q, φ (a, q) = g q) →
                (∀ w, 0 ≤ φ w ∧ φ w ≤ 1) →
                ContinuousOn H (Icc a τ) → H a = 0 →
                (∀ t ∈ Icc a τ,
                  (H t : Space d → ℝ) =ᵐ[volume.restrict E] fun q => φ (t, q)) →
                (fun w => c * φ w) ≤ᵐ[volume.restrict (I ×ˢ univ)] u) →
              Cnear * c * R ^ (-s) * m ^ s ≤ U (τ, x) := by
  let F := frontier Ω ∩ closedBall (0 : Space d) 1
  have hF : IsCompact F := (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset
    (isClosed_frontier.inter isClosed_closedBall) inter_subset_right
  have hΩc : Ωᶜ.Nonempty := by
    rw [hΩ.1.frontier_eq] at h₀
    exact ⟨0, h₀.2⟩
  obtain ⟨A, Cchart, Rchart, hA, hCchart, hRchart, hRchart64, hCharts⟩ :=
    hopf_compact_patch_inward_donor_chart_exists hΩ hα hΩc hF inter_subset_left
  obtain ⟨CHeight, hCHeight, hHeight⟩ :=
    hopf_indicator_barrier_sharp_height_exists hs hs₁ hds hα hαs hσ hσs hlower hupper
  obtain ⟨CError, ε₀, hCError, hε₀, hε₀8, hCloseness⟩ :=
    hopf_indicator_barriers_cap_closeness_on_patch_exists hd hs hs₁ hds hα hαs hσ hσs
      hlower hupper hCHeight.le Ω D hΩ hD h₀ hIn hOut
  obtain ⟨cFrozen, η, hcFrozen, hη, hη8, hFrozen⟩ :=
    hopf_frozen_indicator_lower_on_normal_ball_exists hs hs₁ hds hlower hupper hα hαs
  obtain ⟨Cnear, cVol, hCnear, hcVol, hNear⟩ :=
    hopf_near_boundary_lower_of_actual_barrier_closeness_exists hd hs hs₁ hlower hupper
      hη hcFrozen
  let cErr := CError * (2 : ℝ) ^ ((d : ℝ) + 3 * s)
  have hcErr : 0 < cErr := by dsimp [cErr]; positivity
  let errorLimit := cFrozen * cVol / 2
  have hErrorLimit : 0 < errorLimit := by dsimp [errorLimit]; positivity
  have hRatio : 0 < errorLimit / cErr := div_pos hErrorLimit hcErr
  let δ := (errorLimit / cErr) ^ σ⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos hRatio _
  let b₀ := min Rchart (min ε₀ δ)
  have hb₀ : 0 < b₀ := by dsimp [b₀]; positivity
  obtain ⟨R₀, hR₀, hR₀b, hR₀8, hTime, _⟩ := hopf_affine_scale_exists hs hb₀
  have hR₀chart : R₀ ≤ Rchart := by
    exact hR₀b.trans (show b₀ ≤ Rchart from min_le_left _ _)
  have hR₀close : R₀ ≤ ε₀ := by
    exact hR₀b.trans ((show b₀ ≤ min ε₀ δ from min_le_right _ _).trans
      (min_le_left _ _))
  have hR₀δ : R₀ ≤ δ := by
    exact hR₀b.trans ((show b₀ ≤ min ε₀ δ from min_le_right _ _).trans
      (min_le_right _ _))
  have hR₀64 : R₀ ≤ 1 / 64 := hR₀chart.trans hRchart64
  have hErrorAt {R : ℝ} (hR : 0 < R) (hRR₀ : R ≤ R₀) :
      CError * (2 : ℝ) ^ ((d : ℝ) + 3 * s) * R ^ σ ≤ cFrozen * cVol / 2 := by
    change cErr * R ^ σ ≤ errorLimit
    calc
      cErr * R ^ σ ≤ cErr * δ ^ σ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hR.le (hRR₀.trans hR₀δ) hσ.le) hcErr.le
      _ = errorLimit := by
        dsimp only [δ]
        rw [Real.rpow_inv_rpow hRatio.le hσ.ne', mul_div_cancel₀ _ hcErr.ne']
  refine ⟨Cnear, R₀, A, Cchart, hCnear, hR₀, hR₀64, hTime, hA, hCchart, ?_⟩
  intro K hK hKH τ hτ z hz
  have hzF : z ∈ F := ⟨hz.1, mem_closedBall.mpr
    ((mem_ball.mp hz.2).le.trans (by norm_num))⟩
  obtain ⟨chart, hNearest, hChartR⟩ := hCharts z hzF
  refine ⟨chart, hNearest, ?_⟩
  intro x hx R m hR hRR₀ hm hmR hDepth hDist
  have hRRchart : R ≤ Rchart := hRR₀.trans hR₀chart
  obtain ⟨hRA, hCR, hYZ, hDonorBall, hDonorDepth, _, _⟩ := hChartR R hR hRRchart
  let y := z + (4 * R) • chart.normal
  refine ⟨hYZ, hDonorBall, hDonorDepth, ?_⟩
  intro a b I E g u U V c hc hU hTarget hV hOrder
  let J := backwardInterval s τ (R / 2)
  have hτ' : τ ∈ Ioo (-1 : ℝ) 0 := ⟨by linarith only [hτ.1], hτ.2⟩
  have hRclose : R ≤ ε₀ := hRR₀.trans hR₀close
  have hErr := hErrorAt hR hRR₀
  have hRpow₀ : R₀ ^ (2 * s) ≤ 1 / 2 := by
    have hHalfPow : 0 ≤ (1 / 2 : ℝ) ^ (2 * s) := Real.rpow_nonneg (by norm_num) _
    nlinarith only [hTime, hHalfPow]
  have hRpow : R ^ (2 * s) ≤ 1 / 2 :=
    (Real.rpow_le_rpow hR.le hRR₀ (by positivity : 0 ≤ 2 * s)).trans hRpow₀
  have hLeft : -1 ≤ τ - R ^ (2 * s) := by linarith only [hτ.1, hRpow]
  have hTimeFit : I ⊆ Ioo (-1 : ℝ) 0 := by
    intro t ht
    exact ⟨lt_of_le_of_lt hLeft ht.1, ht.2.trans hτ.2⟩
  have hSpaceFit : ball z R ⊆ ball (0 : Space d) 1 := by
    intro q hq
    have hTri := dist_triangle q z 0
    exact mem_ball.mpr (hTri.trans_lt (by
      linarith only [mem_ball.mp hq, mem_ball.mp hz.2, hRR₀, hR₀64]))
  have hFit : centeredCylinder s univ τ z R ⊆ cylinder s univ 1 := by
    simpa only [centeredCylinder, backwardInterval, cylinder, I, Real.one_rpow, univ_inter]
      using (prod_mono hTimeFit hSpaceFit)
  obtain ⟨φ, H, hφLong, hφ, hExt, hInit, hRange, _, hH, hH₀, hTrace, hEnergy⟩ :=
    hopf_extended_variable_barrier_exists hd hs hs₁ hlower hupper Ω hΩ.1 τ z y hR
      (by rw [hYZ]) K hK
  let Kspace : Space d → Space d → ℝ≥0∞ := fun q q' => frozenKernel K τ z 0 q q'
  have hKspaceEq : (fun _ : ℝ => Kspace) = frozenKernel K τ z := by
    funext t q q'
    exact frozenKernel_time_independent K τ z 0 t q q'
  have hKspace : IsEllipticKernel s lower upper (fun _ : ℝ => Kspace) := by
    rw [hKspaceEq]
    exact frozenKernel_isElliptic hK τ z
  have hKspaceTrans : ∀ q q' v, Kspace (q + v) (q' + v) = Kspace q q' := by
    intro q q' v
    change frozenKernel K τ z 0 (q + v) (q' + v) = frozenKernel K τ z 0 q q'
    exact frozenKernel_translation_invariant K τ z 0 v q q'
  obtain ⟨φ₀, J₀, hφ₀, hExt₀, hInit₀, hRange₀, _, hJ₀, hJ₀zero,
      hTrace₀, hEnergy₀, hFrozenLower⟩ :=
    hFrozen Ω hΩ.1 τ z hA hR hRA (hCR.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
      chart Kspace hKspace hKspaceTrans
  have hφ₀Frozen : IsWeakSolution s (frozenKernel K τ z) I E φ₀ 0 := by
    rw [← hKspaceEq]
    exact hφ₀
  have hTraceAE : ∀ᵐ t ∂volume.restrict I,
      (H t : Space d → ℝ) =ᵐ[volume.restrict E] fun q => φ (t, q) :=
    (ae_restrict_mem (measurableSet_Ioo : MeasurableSet I)).mono
      (fun t ht => hTrace t (Ioo_subset_Icc_self ht))
  have hHeightEstimate :=
    hHeight Ω hΩ.1 τ z hA hR (by linarith only [hRR₀, hR₀64]) hRA hCR chart hFit K hK hKH
      φ H hφ hExt (fun w => (hRange w).1) hH hH₀ hTraceAE
  have hClosenessData :=
    hCloseness K hK hKH τ z y hτ' hz hR hRclose (by rw [hYZ])
      φ φ₀ H J₀ hφ hφ₀Frozen hExt hExt₀ hRange hRange₀ hHeightEstimate hEnergy hEnergy₀
      hH hH₀ hJ₀ hJ₀zero hTrace hTrace₀
  have hRho : 0 < 2 * m := by positivity
  have hRhoR : 2 * m ≤ R := by linarith only [hmR, hR]
  obtain ⟨hDefectIntegrable, hDefect⟩ := hClosenessData (2 * m) hRho hRhoR
  have hDefect' : (∫ w in centeredCylinder s Ω τ z (2 * m), |φ w - φ₀ w|) ≤
      CError * R ^ (-s + σ) * (2 * m) ^ ((d : ℝ) + 3 * s) := by
    rwa [show -s + σ = σ - s by ring]
  have hxNormal : x = z + m • chart.normal := by
    have hNearestX := hNearest x hx (hDepth.trans hDist.symm)
    simpa only [hDepth] using hNearestX
  have hmHalf : m ≤ R / 2 := by linarith only [hmR, hR]
  obtain ⟨_, hFrozenLowerOnNormalBall⟩ := hFrozenLower m hm hmHalf
  have hFrozenLowerAtX :
      ∀ᵐ w ∂volume.restrict (J ×ˢ ball x (η * m)),
        cFrozen * R ^ (-s) * m ^ s ≤ φ₀ w := by
    simpa only [hxNormal] using hFrozenLowerOnNormalBall
  have hOrderBound := hOrder φ H hφLong hExt hInit hRange hH hH₀ hTrace
  exact hNear Ω hΩ.1 hΩc τ z x hx hR hm hmR hDepth hDist hErr K hK
    φ φ₀ u U V c hc hφLong hRange hFrozenLowerAtX hDefectIntegrable hDefect' hOrderBound
    hTarget hV hU

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
