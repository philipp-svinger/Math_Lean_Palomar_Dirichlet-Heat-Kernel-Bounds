/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.SeparatedBarrierQuotientCampanato
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousQuotientMeans
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousQuotientAnnularMass
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousQuotientOuterTail
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.HomogeneousQuotientTailDecay
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Regularity.BoundedPatchCylinderDensity
import MathLeanDirichletHeatKernelBounds.Internal.Interior.InitialOscillationTailBounds
import MathLeanDirichletHeatKernelBounds.Internal.Variational.Applications.InteriorShiftedData

/-! The full translation-invariant quotient excess with its ordinary tail. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal

/-- Decay of the full quotient excess for the canonical separated stationary barrier. The tail of
the child-mean shift remains finite in the time essential-supremum norm. -/
theorem separated_exterior_barrier_quotient_excess_decay_exists
    {d : ℕ} {s α lower upper ε : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α) (hαs : α < s)
    (hε : 0 < ε) (hεs : ε < s)
    (Ω D : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hD : IsC1AlphaDomain α D)
    (h₀ : (0 : Space d) ∈ frontier Ω) (hIn : Ω ∩ ball 0 1 ⊆ D) (hOut : D ⊆ Ω ∩ ball 0 2) :
    ∃ (g : Space d → ℝ) (a₀ b H A C : ℝ), 0 < a₀ ∧ a₀ ≤ 1 / 4 ∧
      0 < b ∧ 0 < H ∧ 0 < A ∧ 0 < C ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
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
        let I (r : ℝ) := backwardInterval s t₀ r
        let Q (r : ℝ) := centeredCylinder s Ω t₀ x₀ r
        IsWeakSolution s (fun _ => K) (I R) (Ω ∩ ball x₀ R) (fun z => ψ z.2) 0 ∧
        ∀ u : SpaceTime d → ℝ,
          let q (z : SpaceTime d) := u z / ψ z.2
          let m (r : ℝ) := cylinderAverage s Ω t₀ x₀ r q
          let U (r : ℝ) (z : SpaceTime d) := u z - m r * ψ z.2
          let p := (d : ℝ) + 2 * s
          let ℓ (r : ℝ) := max r (boundaryDistance Ω x₀)
          let T (r : ℝ) := tailTimeNorm ∞ (I r) s (r / 4) x₀ (U r)
          let X (r : ℝ) := (∫ z in Q r, |q z - m r|) + (ℓ r) ^ (-s) * r ^ p * (T r).toReal
          IsWeakSolution s (fun _ => K) (I R) (Ω ∩ ball x₀ R) u 0 →
          u =ᵐ[volume.restrict (I R ×ˢ (ball x₀ R \ Ω))] 0 →
          IntegrableOn q (Q R) volume → T R < ∞ →
          (∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 →
            ∀ᵐ t ∂volume.restrict (I ρ),
              (∫ x in Ω ∩ ball x₀ ρ, |q (t, x) - m ρ|) ≤
                A * ρ ^ (-(2 * s)) * (ρ / R) ^ (p + ε) * X R) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ R / 16 → T ρ < ∞ ∧
            X ρ ≤ C * (ρ / R) ^ (p + ε) * X R := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (show 0 < 2 * s by positivity) hds)
  have hΩc : Ωᶜ.Nonempty := by
    rw [hΩ.1.frontier_eq] at h₀
    exact ⟨0, h₀.2⟩
  obtain ⟨g, a₀, b, H, A, ha₀, ha₀₄, hb, hH, hA,
    hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, hBarrier⟩ :=
    separated_exterior_barrier_quotient_campanato_closed_exists hs hs₁ hds hlower hupper
      hα hαs hε hεs Ω D hΩ hD h₀ hIn hOut
  obtain ⟨b₀, hb₀, hDensity⟩ := bounded_patch_cylinder_real_volume_lower_exists
    hd hΩ hα hΩc hs 0 (1 / 8) (1 / 8) (by norm_num) (by norm_num)
  obtain ⟨M, hM, hMean⟩ := homogeneous_quotient_mean_control_exists hd hs hε hb₀ hA
  obtain ⟨B, hB, hMass⟩ := homogeneous_quotient_annular_mass_exists hd hs hε hA hM hH
  obtain ⟨P, hP, hOuter⟩ :=
    homogeneous_quotient_outer_tail_exists hd hs hs₁ hds hlower hupper hb hH hM
  obtain ⟨E, hE, hDecay⟩ := homogeneous_quotient_tail_decay_exists (d := d) hs hε hεs hB hP
  refine ⟨g, a₀, b, H, A, A + E, ha₀, ha₀₄, hb, hH, hA, add_pos hA hE,
    hg, hgComp, hgSupp, hgRad, hgRange, hgNZ, ?_⟩
  intro K hK hTrans
  obtain ⟨ψ, hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, hExpand, hAll⟩ :=
    hBarrier K hK hTrans
  have hψZero (x : Space d) (hx : x ∈ ball (0 : Space d) (1 / 4) \ Ω) : ψ x = 0 :=
    hZero x ⟨ball_subset_ball (by norm_num) hx.1, fun hxD => hx.2 (hOut hxD).1⟩
  refine ⟨ψ, hHs, hψ, hExt, hZero, hRange, hForm, hUnique, hHold, hPowers, hExpand, ?_⟩
  intro t₀ x₀ hx₀ R hR hR8 I Q
  obtain ⟨hψWeak, hSection⟩ := hAll t₀ x₀ hx₀ R hR hR8
  refine ⟨hψWeak, ?_⟩
  intro u q m U p ℓ T X hu huZero hq hT
  have hℓ (r : ℝ) (hr : 0 < r) : 0 < ℓ r := hr.trans_le (le_max_left _ _)
  have hX : 0 ≤ X R :=
    add_nonneg (integral_nonneg fun _ => abs_nonneg _) (by have := hℓ R hR; positivity)
  have hParentMass : (∫ z in Q R, |q z - m R|) ≤ X R :=
    le_add_of_nonneg_right (by have := hℓ R hR; positivity)
  have hSections := (hSection u hu huZero hq hT).1
  refine ⟨hSections, ?_⟩
  obtain ⟨hLocal, hParentMean, hSmallMean⟩ := hMean Ω t₀ x₀ R hR q (X R) hX hq
    (fun r hr hrR => hDensity x₀ (subset_closure hx₀.1) hx₀.2 t₀ r hr (hrR.trans hR8))
    hParentMass hSections
  have hUMeas (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      AEStronglyMeasurable (U r) (volume.restrict (I r ×ˢ univ)) := by
    have hSub : I r ⊆ I R :=
      backwardInterval_subset (sub_le_sub_left (radius_two_mul_s_mono hs hr hrR) _) le_rfl
    exact (hu.2.2.2.1.mono_measure (Measure.restrict_mono (prod_mono hSub le_rfl) le_rfl)).sub
      ((continuous_const.mul (hψ.comp continuous_snd)).aestronglyMeasurable)
  have hTailParent : ∀ᵐ t ∂volume.restrict (I R),
      tail s (R / 4) x₀ (U R) t ≤ ENNReal.ofReal (T R).toReal :=
    (Interior.ordinaryTail_ae_le_of_tailTimeNorm_top_lt_top (I R) s (R / 4) x₀ (U R)
      (hUMeas R hR le_rfl) hT).2
  have hSpace : ball x₀ R ⊆ ball (0 : Space d) (1 / 4) := by
    intro x hx
    apply mem_ball.mpr
    have h₁ := mem_ball.mp hx
    have h₂ := mem_ball.mp hx₀.2
    exact (dist_triangle x x₀ 0).trans_lt (by linarith only [h₁, h₂, hR8])
  have hPos (x : Space d) (hx : x ∈ Ω ∩ ball x₀ R) :
      0 < ψ x ∧ ψ x ≤ H * boundaryDistance Ω x ^ s := by
    obtain ⟨hl, hu⟩ := hPowers x ⟨hx.1, hSpace hx.2⟩
    have hDepth := boundaryDistance_pos hΩ.1 hΩc hx.1
    exact ⟨(mul_pos hb (Real.rpow_pos_of_pos hDepth _)).trans_le hl, hu⟩
  intro ρ hρ hρR
  have hρR' : ρ ≤ R := hρR.trans (by linarith only [hR])
  have hMass' := hMass Ω hΩ.1 t₀ x₀ R hR u ψ (X R) hX hq huZero
    (fun x hx => hψZero x ⟨hSpace hx.1, hx.2⟩) hPos hSections hSmallMean ρ hρ hρR
  have hOuter' := hOuter Ω hΩ.1 hΩc K hK ψ hψ hHold hPowers hψZero t₀ x₀ hx₀ R hR hR8
    u (T R).toReal ENNReal.toReal_nonneg hu hψWeak huZero hq hTailParent hParentMean ρ hρ hρR
  have hTail := hDecay (U ρ) x₀ t₀ R ρ (boundaryDistance Ω x₀) (X R)
    hR hρ hρR hX hMass'
    (fun a ha haR =>
      hOuter' a (lt_of_lt_of_le (by positivity) ha) (haR.trans (by linarith only [hR])))
  let F := E * (ℓ ρ) ^ s * R ^ (-p) * (ρ / R) ^ ε * X R
  have hF : 0 ≤ F := by have := hℓ ρ hρ; dsimp only [F]; positivity
  have hNorm : T ρ ≤ ENNReal.ofReal F :=
    Variational.Applications.ordinaryTailTimeNorm_top_le_of_ae s (ρ / 4) (I ρ) x₀ (U ρ)
      (hUMeas ρ hρ hρR') _ hTail
  refine ⟨hNorm.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hReal : (T ρ).toReal ≤ F :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq (ENNReal.toReal_ofReal hF)
  have hWeighted : (ℓ ρ) ^ (-s) * ρ ^ p * F = E * (ρ / R) ^ (p + ε) * X R := by
    have hCancel : (ℓ ρ) ^ (-s) * (ℓ ρ) ^ s = 1 := by
      rw [← Real.rpow_add (hℓ ρ hρ), neg_add_cancel, Real.rpow_zero]
    dsimp only [F]
    rw [Real.rpow_add (div_pos hρ hR), Real.div_rpow hρ.le hR.le p,
      div_eq_mul_inv (ρ ^ p) (R ^ p),
      ← Real.rpow_neg hR.le p]
    calc
      _ = ((ℓ ρ) ^ (-s) * (ℓ ρ) ^ s) * (E * (ρ ^ p * R ^ (-p)) * (ρ / R) ^ ε * X R) := by ring
      _ = _ := by rw [hCancel, one_mul]; ring
  exact (add_le_add (hLocal ρ hρ hρR)
    (mul_le_mul_of_nonneg_left hReal (by have := hℓ ρ hρ; positivity))).trans_eq
    (by rw [hWeighted]; ring)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
