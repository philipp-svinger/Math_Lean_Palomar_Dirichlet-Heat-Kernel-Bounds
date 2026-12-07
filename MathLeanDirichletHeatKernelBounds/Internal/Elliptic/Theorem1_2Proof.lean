/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.BoundaryHarnackPhysicalAssembly
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.QuantitativeHopfEnlargedLowerBound
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.Theorem1_1_iProof

/-! Boundary Harnack at the frozen statement of Theorem 1.2. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- The local quotient has the stated closed-cylinder Hölder norm, including
the endpoint where its exponent equals the kernel exponent. -/
theorem theorem_1_2_proof
    {d : ℕ}
    (s α σ «λ» Λ : ℝ) (p q r : ℝ≥0∞) (Ω : Set (Space d))
    (hs : 0 < s ∧ s < 1) (hd : 2 * s < (d : ℝ))
    (hα : 0 < α ∧ α < s) (hσ : 0 < σ ∧ σ < s)
    (hellipticity : 0 < «λ» ∧ «λ» ≤ Λ) (hp : 2 < p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal < 1 / 2)
    (hΩ : IsC1AlphaDomain α Ω) (hboundary : (0 : Space d) ∈ frontier Ω)
    (β c₀ δ : ℝ) (hβ : 0 < β ∧ β ≤ σ)
    (hβqrp : β ≤ min (s - 2 * s * (q⁻¹).toReal - (d : ℝ) * (r⁻¹).toReal)
      (s - 2 * s * (p⁻¹).toReal)) (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Kernel d,
      IsEllipticKernel s «λ» Λ K → IsHolderKernelOn s σ Λ (cylinder s univ 1) K →
      ∀ u₁ u₂ f₁ f₂ v₂ : SpaceTime d → ℝ,
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₁ f₁ →
        IsWeakSolution s K (Ioo (-1) 0) (Ω ∩ ball 0 1) u₂ f₂ →
        u₁ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        u₂ =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        eLpNorm u₁ 2 (volume.restrict (cylinder s Ω 1)) +
          eLpNorm (tail s (1 / 2) 0 u₁) p (volume.restrict (Ioo (-1) 0)) +
          mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₁ ≤ 1 →
        eLpNorm u₂ 2 (volume.restrict (cylinder s Ω 1)) +
          eLpNorm (tail s (1 / 2) 0 u₂) p (volume.restrict (Ioo (-1) 0)) +
          mixedLpNorm q r (Ioo (-1) 0) (Ω ∩ ball 0 1) f₂ ≤ 1 →
        (∀ᵐ z ∂volume.restrict (cylinder s Ω 1), 0 ≤ f₂ z) →
        (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), 0 ≤ u₂ z) →
        IsContinuousRepresentativeOn (cylinder s Ω 1) u₂ v₂ →
        ∀ x₀ ∈ Ω ∩ ball 0 (1 / 2), boundaryDistance Ω x₀ = δ →
          c₀ ≤ v₂ (-((3 / 4 : ℝ) ^ (2 * s)), x₀) →
          ∃ v : SpaceTime d → ℝ,
            IsContinuousRepresentativeOn (cylinder s Ω (1 / 2)) (fun z ↦ u₁ z / u₂ z) v ∧
            ContinuousOn v (closure (cylinder s Ω (1 / 2))) ∧
            parabolicHolderNorm s β (closure (cylinder s Ω (1 / 2))) v ≤ ENNReal.ofReal C := by
  have hs₂ : 0 < 2 * s := by positivity [hs.1]
  have hGap : (d : ℝ) * invExponent r + 2 * s * invExponent q < s := by
    have hScaled := mul_lt_mul_of_pos_left hqr hs₂
    have hEq : (2 * s) * ((q⁻¹).toReal + (d : ℝ) / (2 * s) * (r⁻¹).toReal) =
        (d : ℝ) * invExponent r + 2 * s * invExponent q := by
      dsimp only [invExponent]
      have hd' : (2 * s) * ((d : ℝ) / (2 * s)) = (d : ℝ) := by
        rw [mul_comm, div_mul_cancel₀ _ hs₂.ne']
      rw [mul_add, ← mul_assoc, hd']
      ring
    rw [hEq] at hScaled
    linarith only [hScaled]
  have hβqr : β ≤ s - ((d : ℝ) * invExponent r + 2 * s * invExponent q) := by
    have h := (le_min_iff.mp hβqrp).1
    dsimp only [invExponent]
    linarith only [h]
  have hβp : β ≤ s - 2 * s * invExponent p := (le_min_iff.mp hβqrp).2
  have hΩc : Ωᶜ.Nonempty := ⟨0, (hΩ.1.frontier_eq ▸ hboundary).2⟩
  obtain ⟨L, hL, hLower⟩ := quantitative_hopf_lower_bound_on_enlarged_patch_exists
    (η := 5 / 8) (by norm_num) le_rfl hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2
    hellipticity.1 hellipticity.2 hp hq hr hGap Ω hΩ hboundary hc₀ hδ
  have hCharts := boundary_harnack_boundary_charts_exists
    hs.1 hs.2 hd hα.1 hα.2 hβ.1 hβ.2 hσ.2 hellipticity.1 hellipticity.2 hL hp hq hr
    hGap hβqr hβp Ω hΩ
  obtain ⟨C, hC, hHalf⟩ := boundary_harnack_half_holder_of_boundary_charts_exists
    hs.1 hs.2 hd hα.1 hα.2 hσ.1 hσ.2 hβ.1 (hβ.2.trans hσ.2.le)
    hellipticity.1 hellipticity.2 hL hp hq hr hGap Ω hΩ hΩc hCharts
  obtain ⟨_, _, hRep⟩ := theorem_1_1_i_proof s α σ «λ» Λ p q r Ω
    hs hd hα hσ hellipticity hp hq hr hqr hΩ hboundary
  refine ⟨C, hC, ?_⟩
  intro K hK hKH u₁ u₂ f₁ f₂ v₂ hu₁ hu₂ hZero₁ hZero₂ hNorm₁ hNorm₂
    hf₂ hu₂Nonneg hv₂ x₀ hx₀ hDepth hPoint
  have hFin := ENNReal.add_lt_top.mp (hNorm₂.trans_lt ENNReal.one_lt_top)
  have hTail := (ENNReal.add_lt_top.mp hFin.1).2
  obtain ⟨U₂, hU₂, _, _⟩ := hRep K hK hKH u₂ f₂ hu₂ hZero₂ hFin.2 hTail
  have hQopen : IsOpen (cylinder s Ω 1) := isOpen_Ioo.prod (hΩ.1.inter isOpen_ball)
  have hQsub : cylinder s Ω 1 ⊆ cylinder s univ 1 :=
    Set.prod_mono Subset.rfl (inter_subset_inter (subset_univ Ω) Subset.rfl)
  have hAgree := continuousRepresentative_unique hQopen hv₂
    (continuousRepresentative_restrict hQsub hU₂)
  let z₀ : SpaceTime d := (-((3 / 4 : ℝ) ^ (2 * s)), x₀)
  have hz₀ : z₀ ∈ cylinder s Ω 1 := by
    have hpow := Real.rpow_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num) hs₂
    have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (2 * s)
    exact ⟨⟨by rw [Real.one_rpow]; linarith only [hpow],
      neg_lt_zero.mpr hpos⟩, hx₀.1, ball_subset_ball (by norm_num) hx₀.2⟩
  have hPointU : c₀ ≤ U₂ z₀ := hPoint.trans_eq (hAgree hz₀)
  have hf : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (Ω ∩ ball 0 1)), 0 ≤ f₂ z := by
    simpa only [cylinder, Real.one_rpow] using hf₂
  have hBound := hLower K hK hKH u₂ f₂ U₂ hu₂ hZero₂ hNorm₂ hf hu₂Nonneg
    hU₂ x₀ hx₀ hDepth hPointU
  exact hHalf {
    K := K
    elliptic := hK
    holder := hKH
    u₁ := u₁
    u₂ := u₂
    f₁ := f₁
    f₂ := f₂
    U₂ := U₂
    weak₁ := hu₁
    weak₂ := hu₂
    zero₁ := hZero₁
    zero₂ := hZero₂
    norm₁ := hNorm₁
    norm₂ := hNorm₂
    representative := hU₂
    lower := hBound
  }

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
