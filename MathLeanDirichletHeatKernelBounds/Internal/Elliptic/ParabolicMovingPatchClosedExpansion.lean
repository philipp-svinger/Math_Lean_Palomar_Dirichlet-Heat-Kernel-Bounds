/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicMovingPatchProjection
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicClosedTopExpansion
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicClosedTopRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Scaling.WeakSolutionTransport

/-! One expansion coefficient for the original closed-top representative
on every normalized compact-patch cap. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private structure ScaledParabolicProjectionProblem {d : ℕ}
    (s lower upper δ H m b : ℝ) (D : Set (Space d)) where
  kernel : Space d → Space d → ℝ≥0∞
  value : SpaceTime d → ℝ
  source : SpaceTime d → ℝ
  barrier : Space d → ℝ
  elliptic : IsEllipticKernel s lower upper (fun _ => kernel)
  translation : ∀ x y a, kernel (x + a) (y + a) = kernel x y
  continuousOn_cap : ContinuousOn value (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball 0 δ)
  weak : IsWeakSolution s (fun _ => kernel) (Ioo (-1 : ℝ) 0) (D ∩ ball 0 1) value source
  zero : value =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D))] 0
  bounded : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), |value z| ≤ 1
  source_bound : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (D ∩ ball 0 1)), |source z| ≤ 1
  barrier_continuous : Continuous barrier
  barrier_holder : ∀ x y, |barrier x - barrier y| ≤ H * ‖x - y‖ ^ s
  barrier_memLp : MemLp barrier 2 (volume.restrict (ball (0 : Space d) 1))
  barrier_weak : IsWeakSolution s (fun _ => kernel) (Ioo (-1 : ℝ) 0)
    (D ∩ ball 0 1) (fun z => barrier z.2) 0
  barrier_zero : ∀ x ∈ ball (0 : Space d) 1 \ D, barrier x = 0
  barrier_mass : ∀ r : ℝ, 0 < r → r < 1 →
    (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
      |barrier x| ≤ H * r ^ s) ∧
    ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball 0 r ∧
      b * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
      ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ barrier x

/-- Uniform bounded-data expansion on all small dilations of a compact
physical boundary patch, with the same stationary profile and the actual
closed-top representative. -/
theorem parabolic_scaled_patch_boundary_expansion_unit_exists
    {d : ℕ} (hd : 0 < d) {s α lower upper ε H m b a₀ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (hε : 0 < ε) (hεs : ε < s) (hH : 0 < H) (hm : 0 < m) (hb : 0 < b)
    (ha₀₁ : a₀ ≤ 1) {Ω E : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hE : IsCompact E) (hEF : E ⊆ frontier Ω) :
    ∃ δ C : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < C ∧
      ∀ c ∈ E, ∀ a : ℝ, 0 < a → a ≤ a₀ →
      let D := {x : Space d | c + a • x ∈ Ω}
      let J := Ioo (-1 : ℝ) 0
      let B := ball (0 : Space d) 1
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u f : SpaceTime d → ℝ) (ψ : Space d → ℝ),
        IsWeakSolution s (fun _ => K) J (D ∩ B) u f →
        u =ᵐ[volume.restrict (J ×ˢ (B \ D))] 0 →
        (∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u z| ≤ 1) →
        (∀ᵐ z ∂volume.restrict (J ×ˢ (D ∩ B)), |f z| ≤ 1) →
        Continuous ψ →
        (∀ x y, |ψ x - ψ y| ≤ H * ‖x - y‖ ^ s) →
        MemLp ψ 2 (volume.restrict B) →
        IsWeakSolution s (fun _ => K) J (D ∩ B) (fun z => ψ z.2) 0 →
        (∀ x ∈ B \ D, ψ x = 0) →
        (∀ r : ℝ, 0 < r → r < 1 →
          (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) r)),
            |ψ x| ≤ H * r ^ s) ∧
          ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball 0 r ∧
            b * r ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
            ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * r ^ s ≤ ψ x) →
        let S := Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ
        ∃ (U : SpaceTime d → ℝ) (q : ℝ), u =ᵐ[volume.restrict (J ×ˢ univ)] U ∧
          IsWeakSolution s (fun _ => K) J (D ∩ B) U f ∧
          ContinuousOn U S ∧ (∀ z ∈ S, z.2 ∉ D → U z = 0) ∧ |q| ≤ C ∧
          ∀ z ∈ cylinder s univ 1 ∪ S,
            |U z - q * ψ z.2| ≤ C * (‖z.2‖ ^ (s + ε) + |z.1| ^ ((s + ε) / (2 * s))) := by
  let D (c : Space d) (a : ℝ) := {x : Space d | c + a • x ∈ Ω}
  have hOpen (c : Space d) (a : ℝ) : IsOpen (D c a) :=
    hΩ.1.preimage (continuous_const.add (continuous_id.const_smul a))
  have hFront (c : Space d) (hc : c ∈ E) (a : ℝ) (ha : 0 < a) :
      (0 : Space d) ∈ frontier (D c a) := by
    let A := (Homeomorph.smulOfNeZero a ha.ne').trans (Homeomorph.addLeft c)
    change (0 : Space d) ∈ frontier (A ⁻¹' Ω)
    rw [← A.preimage_frontier]
    simpa [A] using hEF hc
  obtain ⟨R₀, hR₀, hR₁, hCharts⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation hΩ hα hE hEF
  obtain ⟨δ, hδ, hδ₂, hRep⟩ := parabolic_bounded_closed_top_representative_of_chart_exists
    hd hs hs₁ hds hlower hupper hR₀ hR₁
  let P := Σ c : ↥E, Σ a : ↥(Ioc (0 : ℝ) a₀), ScaledParabolicProjectionProblem
    s lower upper δ H m b (D c a)
  let pData (p : P) := p.2.2
  obtain ⟨M, hM, hUniform⟩ := parabolic_scaled_patch_projection_residual_exists (ι := P)
    hd hs hs₁ hds hlower hupper hα hε hεs hH.le hH hm hb hδ hΩ hE hEF
    (fun p => p.1.val) (fun p => p.1.property) (fun p => p.2.1.val)
    (fun p => p.2.1.property.1) (fun p => p.2.1.property.2.trans ha₀₁)
    (fun p => (pData p).kernel) (fun p => (pData p).elliptic) (fun p => (pData p).translation)
    (fun p => (pData p).value) (fun p => (pData p).source) (fun p => (pData p).barrier)
    (fun p => (pData p).barrier_continuous) (fun p => (pData p).barrier_holder)
    (fun p => (pData p).barrier_memLp) (fun p => (pData p).barrier_mass)
    (fun p => (pData p).weak) (fun p => (pData p).zero) (fun p => (pData p).bounded)
    (fun p => (pData p).source_bound) (fun p => (pData p).barrier_weak)
    (fun p => (pData p).barrier_zero) (fun p => (pData p).continuousOn_cap)
  obtain ⟨A, hA, hClose⟩ :=
    parabolic_closed_top_expansion_of_projection_mass_exists hd hs hε hδ hδ₂ hH hm hb
  let L := A * (1 + M)
  let C := L + (1 + L * H) / δ ^ (s + ε)
  have hL : 0 < L := mul_pos hA (add_pos zero_lt_one hM)
  have hLC : L ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨δ, C, hδ, hδ₂, hL.trans_le hLC, ?_⟩
  intro c hc a ha haa D₁ J B K hK hTrans u f ψ hu huZero hU hF
    hψC hψH hψLp hψWeak hψZero hGeom S
  obtain ⟨_, _, ν, hν, g, hg₀, hgLip, hGraph⟩ :=
    hCharts c hc (a * R₀) (mul_pos ha hR₀)
      (mul_le_of_le_one_left hR₀.le (haa.trans ha₀₁))
  have hGraph' (x : Space d) (hx : x ∈ ball 0 1) :
      (0 : Space d) + R₀ • x ∈ D₁ ↔ g x < inner ℝ x ν := by
    change c + a • ((0 : Space d) + R₀ • x) ∈ Ω ↔ _
    simpa only [zero_add, smul_smul, mem_preimage] using hGraph x hx
  obtain ⟨v, hvEq, hvCont, hvZero, hvWeak⟩ := hRep D₁ (hOpen c a) (hFront c hc a ha)
    ν hν g hg₀ hgLip hGraph' K hK hTrans u f hu huZero hU hF
  have hvExterior : v =ᵐ[volume.restrict (J ×ˢ (B \ D₁))] 0 := by
    have hEq : u =ᵐ[volume.restrict (J ×ˢ (B \ D₁))] v :=
      ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ _)) hvEq
    exact hEq.symm.trans huZero
  have hvBound : ∀ᵐ z ∂volume.restrict (J ×ˢ univ), |v z| ≤ 1 := by
    filter_upwards [hvEq, hU] with z hz hbz
    rwa [← hz]
  let p : P := ⟨⟨c, hc⟩, ⟨a, ha, haa⟩,
    K, v, f, ψ, hK, hTrans, hvCont, hvWeak, hvExterior, hvBound, hF,
    hψC, hψH, hψLp, hψWeak, hψZero, hGeom⟩
  have hδ₁ : δ < 1 := hδ₂.trans_lt (by norm_num)
  have hΨLp : MemLp ψ 2 (volume.restrict (ball (0 : Space d) δ)) :=
    hψLp.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hδ₁.le))
  have hvUnit : ∀ᵐ z ∂volume.restrict (cylinder s (univ : Set (Space d)) 1), |v z| ≤ 1 := by
    simp only [cylinder, Real.one_rpow, univ_inter]
    exact ae_restrict_of_ae_restrict_of_subset (prod_mono_right (subset_univ B)) hvBound
  obtain ⟨q, hq, hRem⟩ := hClose ψ hψC hΨLp (fun r hr hrδ => hGeom r hr (hrδ.trans_lt hδ₁))
    v hvCont 1 M zero_le_one hM.le hvUnit (hUniform p)
  have hOrigin : (0 : Space d) ∉ D₁ := by
    have h := hFront c hc a ha
    rw [(hOpen c a).frontier_eq] at h
    exact h.2
  have hψ0 : ψ 0 = 0 := hψZero 0 ⟨mem_ball_self one_pos, hOrigin⟩
  have hψUnit (x : Space d) (hx : x ∈ B) : |ψ x| ≤ H := by
    have hx' : |ψ x| ≤ H * ‖x‖ ^ s := by simpa only [hψ0, sub_zero] using hψH x 0
    exact hx'.trans (mul_le_of_le_one_right hH.le
      (Real.rpow_le_one (norm_nonneg _) (mem_ball_zero_iff.mp hx).le hs.le))
  have hSmall (z : SpaceTime d) (hz : z ∈ S) :
      |v z - q * ψ z.2| ≤ L * (‖z.2‖ ^ (s + ε) + |z.1| ^ ((s + ε) / (2 * s))) :=
    (hRem z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hA.le) (by positivity))
  obtain ⟨U, hUEq, hKeep, hBig⟩ := extend_closed_top_boundary_expansion_of_unit_bound
    hs (add_pos hs hε) hδ hδ₁.le hL.le hH.le v ψ q hψUnit hq hvCont hvBound hSmall
  have huEq := hvEq.trans hUEq
  refine ⟨U, q, huEq, IsWeakSolution.congr_ae s (fun _ => K) J (D₁ ∩ B) u U f f
    hu huEq EventuallyEq.rfl, hvCont.congr hKeep, ?_, hq.trans hLC, ?_⟩
  · intro z hz hNot
    rw [hKeep hz]
    exact hvZero z hz hNot
  · intro z hz
    rcases hz with hz | hz
    · exact hBig z hz
    · rw [hKeep hz]
      exact (hSmall z hz).trans (mul_le_mul_of_nonneg_right hLC (by positivity))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
