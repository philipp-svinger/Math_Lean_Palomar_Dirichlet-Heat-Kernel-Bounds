/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionPhysicalSequence
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FixedDomainTangentCaps
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart

/-! The projected residual on every unit-scale dilation of a compact patch. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private theorem continuousOn_normalized_projection_of_fit
    {d : ℕ} {s ε r R δ T : ℝ} (hs : 0 < s) (hr : 0 < r) (hR : 0 < R) (hFit : r * R ≤ δ)
    (u : SpaceTime d → ℝ) (ψ : Space d → ℝ) (hψ : Continuous ψ)
    (hu : ContinuousOn u (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ)) :
    ContinuousOn (parabolicNormalizedProjection s ε r T u ψ)
      (Ioc (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R) := by
  let A (z : SpaceTime d) := (r ^ (2 * s) * z.1, r • z.2)
  have hA : Continuous A := (continuous_const.mul continuous_fst).prodMk
    (continuous_snd.const_smul r)
  have hAt : MapsTo A (Ioc (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R)
      (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ) := by
    intro z hz
    have hsp : ‖r • z.2‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.2) hr).trans_le hFit
    have htime := mul_lt_mul_of_pos_left hz.1.1 (Real.rpow_pos_of_pos hr (2 * s))
    rw [mul_neg, ← Real.mul_rpow hr.le hR.le] at htime
    have hLower : -(δ ^ (2 * s)) < r ^ (2 * s) * z.1 :=
      (neg_le_neg (Real.rpow_le_rpow (mul_nonneg hr.le hR.le) hFit (by positivity))).trans_lt htime
    exact ⟨⟨hLower, mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hr.le _) hz.1.2⟩,
      mem_ball_zero_iff.mpr hsp⟩
  unfold parabolicNormalizedProjection parabolicProjectionResidual
  exact ((hu.comp hA.continuousOn hAt).sub (continuous_const.mul
    (hψ.comp (continuous_snd.const_smul r))).continuousOn).div_const _

/-- For each family on the moving dilation of one compact physical patch,
the exact projected residual decays uniformly at order `s + ε`. Geometry
is derived at the effective physical scale of the selected sequence. -/
theorem parabolic_scaled_patch_projection_residual_exists
    {d : ℕ} {ι : Type*} (hd : 0 < d) {s α lower upper ε H P m b δ : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper) (hα : 0 < α)
    (hε : 0 < ε) (hεs : ε < s) (hH : 0 ≤ H) (hP : 0 < P) (hm : 0 < m) (hb : 0 < b)
    (hδ : 0 < δ) {Ω E : Set (Space d)} (hΩ : IsC1AlphaDomain α Ω)
    (hE : IsCompact E) (hEF : E ⊆ frontier Ω)
    (c : ι → Space d) (hc : ∀ i, c i ∈ E) (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    (ha₁ : ∀ i, a i ≤ 1)
    (K : ι → Space d → Space d → ℝ≥0∞)
    (hK : ∀ i, IsEllipticKernel s lower upper (fun _ : ℝ => K i))
    (hTrans : ∀ i x y z, K i (x + z) (y + z) = K i x y)
    (u f : ι → SpaceTime d → ℝ) (ψ : ι → Space d → ℝ)
    (hψC : ∀ i, Continuous (ψ i))
    (hψ : ∀ i x y, |ψ i x - ψ i y| ≤ H * ‖x - y‖ ^ s)
    (hψLp : ∀ i, MemLp (ψ i) 2 (volume.restrict (ball (0 : Space d) 1)))
    (hGeom : ∀ i ρ, 0 < ρ → ρ < 1 →
      (∀ᵐ x ∂((volume : Measure (Space d)).restrict (ball (0 : Space d) ρ)),
        |ψ i x| ≤ P * ρ ^ s) ∧
      ∃ A : Set (Space d), MeasurableSet A ∧ A ⊆ ball (0 : Space d) ρ ∧
        b * ρ ^ (d : ℝ) ≤ (volume : Measure (Space d)).real A ∧
        ∀ᵐ x ∂((volume : Measure (Space d)).restrict A), m * ρ ^ s ≤ ψ i x) :
    let D (i : ι) : Set (Space d) := {x | c i + a i • x ∈ Ω}
    let J := Ioo (-1 : ℝ) 0
    let B := ball (0 : Space d) 1
    (∀ i, IsWeakSolution s (fun _ => K i) J (D i ∩ B) (u i) (f i)) →
    (∀ i, u i =ᵐ[volume.restrict (J ×ˢ (B \ D i))] 0) →
    (∀ i, ∀ᵐ z ∂volume.restrict (J ×ˢ univ), |u i z| ≤ 1) →
    (∀ i, ∀ᵐ z ∂volume.restrict (J ×ˢ (D i ∩ B)), |f i z| ≤ 1) →
    (∀ i, IsWeakSolution s (fun _ => K i) J (D i ∩ B) (fun z => ψ i z.2) 0) →
    (∀ i x, x ∈ B \ D i → ψ i x = 0) →
    (∀ i, ContinuousOn (u i) (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball (0 : Space d) δ)) →
    ∃ M : ℝ, 0 < M ∧ ∀ i ρ, 0 < ρ → ρ < 1 →
      ∀ᵐ z ∂(volume.restrict (cylinder s (univ : Set (Space d)) ρ)),
        |parabolicProjectionResidual s ρ (u i) (ψ i) z| ≤ M * ρ ^ (s + ε) := by
  intro D J B hu huZero hU hF hψWeak hψZero hCont
  have hDOpen (i : ι) : IsOpen (D i) :=
    hΩ.1.preimage (continuous_const.add (continuous_id.const_smul (a i)))
  have hDFront (i : ι) : (0 : Space d) ∈ frontier (D i) := by
    let A := (Homeomorph.smulOfNeZero (a i) (ha i).ne').trans (Homeomorph.addLeft (c i))
    change (0 : Space d) ∈ frontier (A ⁻¹' Ω)
    rw [← A.preimage_frontier]
    simpa [A] using hEF (hc i)
  obtain ⟨R₀, hR₀, _, hCharts⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation hΩ hα hE hEF
  apply parabolic_projection_residual_bound_of_sequence_contradiction hd hs hε hP hm hb
    u ψ hψC hψLp hGeom (fun i => (hu i).2.2.2.1) hU
  intro k r T hr hr₈ hrLim hT hUpper hLower
  obtain ⟨c₀, hc₀, τ, hτ, hCenterLim⟩ := hE.tendsto_subseq (fun n => hc (k n))
  let i := k ∘ τ
  let r₁ := r ∘ τ
  let T₁ := T ∘ τ
  let R₁ (n : ℕ) := a (i n) * r₁ n
  let D₁ (n : ℕ) := {x : Space d | r₁ n • x ∈ D (i n)}
  have hr₁ (n : ℕ) : 0 < r₁ n := hr (τ n)
  have hr₁Lim : Tendsto r₁ atTop (𝓝 0) := hrLim.comp hτ.tendsto_atTop
  have hR₁ (n : ℕ) : 0 < R₁ n := mul_pos (ha (i n)) (hr₁ n)
  have hR₁Lim : Tendsto R₁ atTop (𝓝 0) := squeeze_zero (fun n => (hR₁ n).le)
    (fun n => mul_le_of_le_one_left (hr₁ n).le (ha₁ (i n))) hr₁Lim
  have hD₁ (n : ℕ) (x : Space d) : x ∈ D₁ n ↔ c (i n) + R₁ n • x ∈ Ω := by
    change c (i n) + a (i n) • (r₁ n • x) ∈ Ω ↔ _
    rw [smul_smul]
  obtain ⟨ν, hν, hTangent⟩ := exists_moving_boundary_tangent_compact_capture hΩ (hEF hc₀)
  obtain ⟨hCapture, hExclude⟩ :=
    hTangent (c ∘ i) (fun n => hEF (hc (i n))) hCenterLim R₁ hR₁ hR₁Lim
  have hTangent' :
      (∀ A : Set (Space d), IsCompact A → A ⊆ {x | 0 < inner ℝ x ν} →
        ∀ᶠ n in atTop, A ⊆ D₁ n) ∧
      (∀ A : Set (Space d), IsCompact A → A ⊆ {x | inner ℝ x ν < 0} →
        ∀ᶠ n in atTop, A ⊆ (D₁ n)ᶜ) := by
    exact ⟨fun A hA hH => (hCapture A hA hH).mono fun n hn _ hx => (hD₁ n _).mpr (hn hx),
      fun A hA hH => (hExclude A hA hH).mono
        fun n hn _ hx hxD => hn hx ((hD₁ n _).mp hxD)⟩
  have hCharts' (S : ℝ) (hS : 1 ≤ S) : ∀ᶠ n in atTop,
      ∃ (ν' : Space d) (g : Space d → ℝ), ‖ν'‖ = 1 ∧ g 0 = 0 ∧
        LipschitzOnWith (1 / 32) g (ball 0 1) ∧
        ∀ x ∈ ball (0 : Space d) 1, (0 : Space d) + S • x ∈ D₁ n ↔ g x < inner ℝ x ν' := by
    have hSpos := zero_lt_one.trans_le hS
    have hFit : ∀ᶠ n in atTop, R₁ n * S ≤ R₀ :=
      (hR₁Lim.eventually_lt_const (div_pos hR₀ hSpos)).mono fun n hn =>
        ((lt_div_iff₀ hSpos).mp hn).le
    filter_upwards [hFit] with n hn
    obtain ⟨_, _, ν', hν', g, hg₀, hgLip, hGraph⟩ :=
      hCharts (c (i n)) (hc (i n)) (R₁ n * S) (mul_pos (hR₁ n) hSpos) hn
    refine ⟨ν', g, hν', hg₀, hgLip, ?_⟩
    intro x hx
    rw [hD₁, zero_add, smul_smul]
    exact hGraph x hx
  have hContinuous (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ContinuousOn (parabolicNormalizedProjection s ε (r₁ n) (T₁ n) (u (i n)) (ψ (i n)))
        (Ioc (-(R ^ (2 * s))) 0 ×ˢ ball (0 : Space d) R) := by
    have hRpos := zero_lt_one.trans_le hR
    have hFit : ∀ᶠ n in atTop, r₁ n * R ≤ δ :=
      (hr₁Lim.eventually_lt_const (div_pos hδ hRpos)).mono fun n hn =>
        ((lt_div_iff₀ hRpos).mp hn).le
    exact hFit.mono fun n hn => continuousOn_normalized_projection_of_fit
      hs (hr₁ n) hRpos hn (u (i n)) (ψ (i n)) (hψC (i n)) (hCont (i n))
  exact parabolic_expansion_moving_projection_sequence_false_of_local_regularity
    hd hs hs₁ hds hlower hupper hε hεs hP hm hb hH (D ∘ i)
    (fun n => hDOpen (i n)) (fun n => hDFront (i n)) (K ∘ i)
    (fun n => hK (i n)) (fun n => hTrans (i n)) (u ∘ i) (f ∘ i) (ψ ∘ i)
    (fun n => hψC (i n)) (fun n => hψ (i n)) (fun n => hGeom (i n))
    r₁ T₁ hr₁ (fun n => hr₈ (τ n)) hr₁Lim (fun n => hT (τ n))
    (fun n => hu (i n)) (fun n => huZero (i n)) (fun n => hU (i n)) (fun n => hF (i n))
    (fun n => hψWeak (i n)) (fun n => hψZero (i n))
    (fun n => hUpper (τ n)) (fun n => hLower (τ n))
    ⟨ν, hν, hTangent'.1, hTangent'.2⟩ (fun _ => hCharts') (Or.inr ⟨hα, hContinuous⟩)

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic

end
