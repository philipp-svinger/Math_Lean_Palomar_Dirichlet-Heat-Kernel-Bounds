/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.UniformBoundaryDonorComparison
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.DirichletBoundaryColumnWindows
public import MathLeanDirichletHeatKernelBounds.Internal.HeatKernel.BoundaryProfileFactors

/-! The boundary factor in the second variable from the actual reflected column. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

open Filter MeasureTheory Metric Set

/-- With the first endpoint at interior depth, an actual reflected column
gains the sharp power of the second endpoint's boundary distance.
At original time zero the estimate follows by continuity of the same
column up to the closed elapsed-time endpoint. -/
theorem reflected_kernel_boundary_lower_of_interior
    {d : ℕ} {s σ lower upper η C cI b : ℝ}
    (hs : 0 < s) (hη : 0 < η) (hη₁ : η ≤ 1) (hηtime : η ^ (2 * s) ≤ 1 / 2)
    (hC : 0 < C) (hcI : 0 < cI) (hb_pos : 0 < b) (hb : b ≤ 1)
    {Ω Ωbuf : Set (Space d)}
    (hCompare : UniformBoundaryDonorComparisonOn s σ lower upper η C Ω Ωbuf)
    {K : Kernel d} (hK : IsEllipticKernel s lower upper K)
    (hKH : IsHolderKernelOn s σ upper (Ioo (0 : ℝ) 1 ×ˢ Ωbuf) K)
    (x : Ω) (u : SpaceTime d → ℝ)
    (hu : ∀ ε ∈ Ioo (0 : ℝ) b,
      HasDirichletColumnTraceOn s (reverseKernel 0 b K) ε b Ω u)
    (hInterior : ∀ t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
      (η / 4) * t ^ (1 / (2 * s)) ≤ min (boundaryDistance Ω y.val) (boundaryDistance Ω x.val) →
      cI * wholeSpaceHeatKernelProfile s t y.val x.val ≤ u (t, y.val)) :
    let γ : ℝ := 1 / (2 * (7 : ℝ) ^ ((d : ℝ) + 2 * s))
    let c := min cI (C * (cI * γ))
    ∀ t ∈ Ioc (0 : ℝ) b, ∀ y : Ω,
      (η / 4) * t ^ (1 / (2 * s)) ≤ boundaryDistance Ω x.val →
      c * heatKernelBoundaryFactor s Ω t y.val *
        wholeSpaceHeatKernelProfile s t y.val x.val ≤ u (t, y.val) := by
  intro γ c
  have hγ : 0 < γ := by
    dsimp only [γ]
    positivity
  have hc : 0 < c := lt_min hcI (mul_pos hC (mul_pos hcI hγ))
  have hStrict (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) b) (y : Ω)
      (hx : (η / 4) * τ ^ (1 / (2 * s)) ≤ boundaryDistance Ω x.val) :
      c * heatKernelBoundaryFactor s Ω τ y.val *
        wholeSpaceHeatKernelProfile s τ y.val x.val ≤ u (τ, y.val) := by
    let L := τ ^ (1 / (2 * s))
    let r := η * L
    let a := τ - r ^ (2 * s)
    let F := heatKernelBoundaryFactor s Ω τ y.val
    let P := wholeSpaceHeatKernelProfile s τ y.val x.val
    have hL : 0 < L := Real.rpow_pos_of_pos hτ.1 _
    have hF : 0 ≤ F := heatKernelBoundaryFactor_nonneg s Ω τ hτ.1 y.val
    have hP : 0 < P := wholeSpaceHeatKernelProfile_pos hs hτ.1 _ _
    change c * F * P ≤ _
    by_cases hy : (η / 4) * L ≤ boundaryDistance Ω y.val
    · have hInterior' := hInterior τ (Ioo_subset_Ioc_self hτ) y (le_min hy hx)
      refine le_trans ?_ hInterior'
      gcongr
      calc
        c * F ≤ c * 1 :=
          mul_le_mul_of_nonneg_left (heatKernelBoundaryFactor_le_one hs hτ.1 Ω y.val) hc.le
        _ = c := mul_one _
        _ ≤ cI := min_le_left _ _
    · have hyNear : boundaryDistance Ω y.val ≤ r / 4 := by
        calc
          boundaryDistance Ω y.val ≤ (η / 4) * L := (lt_of_not_ge hy).le
          _ = r / 4 := by dsimp only [r]; ring
      have hTimeSize : r ^ (2 * s) ≤ τ / 2 :=
        boundary_donor_duration_le_half hs hη hηtime hτ.1
      have ha0 : 0 < a := by
        dsimp only [a]
        linarith only [hτ.1, hTimeSize]
      have haτ : a < τ := sub_lt_self _ (Real.rpow_pos_of_pos (mul_pos hη hL) _)
      have hWindow :
          Icc (b - τ) (b - a) ⊆ Ioo (0 : ℝ) 1 := by
        intro t ht
        exact ⟨(sub_pos.mpr hτ.2).trans_le ht.1, by linarith only [ht.2, hb, ha0]⟩
      have hHolder : IsHolderKernelOn s σ upper (Icc (b - τ) (b - a) ×ˢ Ωbuf) K := by
        intro t v w hv hw hvw
        exact hKH t v w ⟨hWindow hv.1, hv.2⟩ ⟨hWindow hw.1, hw.2⟩ hvw
      have hStrip := HasDirichletColumnTraceOn.restrict_top
        (hu a ⟨ha0, haτ.trans hτ.2⟩) hτ.2.le
      obtain ⟨hWeak, hCont, hNonneg, H, hH, hRep⟩ := hStrip
      have hDonor (t : ℝ) (ht : t ∈ Ioo a τ) (w : Space d) (hw : w ∈ Ω)
          (hDepth : 3 * r / 2 ≤ boundaryDistance Ω w) (hDist : dist w y.val ≤ 6 * r) :
          (cI * γ) * P ≤ u (t, w) := by
        have htComp := boundary_donor_elapsed_mem_Icc hs hη hηtime hτ.1 ht
        apply interior_kernel_lower_gives_boundary_donor hs hη hη₁ hτ.1 hcI
          htComp hx hDepth hDist
        intro hDepth'
        exact hInterior t ⟨ha0.trans ht.1, ht.2.le.trans hτ.2.le⟩ ⟨w, hw⟩ hDepth'
      have hHopf :=
        hCompare τ τ hτ.1 (hτ.2.le.trans hb) (reverseKernel 0 b K) y u ((cI * γ) * P)
          (mul_pos (mul_pos hcI hγ) hP)
          (Or.inr ⟨0, b, K, rfl, hK, by simpa only [zero_add] using hHolder⟩)
          hyNear hWeak hCont hNonneg hDonor H hH hRep
      have hFDepth := heatKernelBoundaryFactor_le_depth_ratio hs hτ.1 Ω y.val
      refine le_trans ?_ hHopf
      calc
        c * F * P ≤ (C * (cI * γ)) * (boundaryDistance Ω y.val / L) ^ s * P :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (min_le_right _ _) hFDepth hF
              (mul_nonneg hC.le (mul_nonneg hcI.le hγ.le))) hP.le
        _ = C * ((cI * γ) * P) * (boundaryDistance Ω y.val / L) ^ s := by ring
  intro t ht y hx
  by_cases ht' : t < b
  · exact hStrict t ⟨ht.1, ht'⟩ y hx
  · have htb : t = b := le_antisymm ht.2 (le_of_not_gt ht')
    subst t
    have hHalf : b / 2 < b := half_lt_self hb_pos
    have hε : b / 4 ∈ Ioo (0 : ℝ) b := ⟨by positivity, by linarith only [hb_pos]⟩
    have huCont := (hu (b / 4) hε).2.1
    have hClosed : closure (Ioo (b / 2) b) = Icc (b / 2) b := closure_Ioo hHalf.ne
    have hContR : ContinuousOn (fun t : ℝ => u (t, y.val)) (closure (Ioo (b / 2) b)) := by
      rw [hClosed]
      exact huCont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun t ht => ⟨⟨by linarith only [ht.1, hb_pos], ht.2⟩, y.property⟩)
    have hContL : ContinuousOn (fun t : ℝ => c * heatKernelBoundaryFactor s Ω t y.val *
        wholeSpaceHeatKernelProfile s t y.val x.val) (closure (Ioo (b / 2) b)) := by
      rw [hClosed]
      apply ((continuousOn_const.mul (heatKernelBoundaryFactor_continuousOn hs Ω y.val)).mul
        (wholeSpaceHeatKernelProfile_continuousOn hs y.val x.val)).mono
      exact fun t ht => (half_pos hb_pos).trans_le ht.1
    have hClosure : b ∈ closure (Ioo (b / 2) b) := by
      rw [hClosed]
      exact ⟨hHalf.le, le_rfl⟩
    refine le_on_closure ?_ hContL hContR hClosure
    intro t ht
    have ht0 : 0 < t := (half_pos hb_pos).trans ht.1
    exact hStrict t ⟨ht0, ht.2⟩ y
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht.2.le (by positivity))
        (by positivity)).trans hx)

end MathLeanDirichletHeatKernelBounds.Internal.HeatKernel

end
