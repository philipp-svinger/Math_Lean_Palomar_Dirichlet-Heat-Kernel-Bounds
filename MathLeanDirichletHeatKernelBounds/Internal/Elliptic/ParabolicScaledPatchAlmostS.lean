/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicSubcriticalProfileContradiction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicClosedTopRepresentative
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicDilatedResidualHolder
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionRescale
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.ParabolicSubcriticalHeightSelection
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FixedDomainTangentCaps
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.ParabolicOriginalTimeValidity
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart

/-! Uniform parabolic growth of order below (s) at a compact physical
boundary patch, with the actual weak solution and actual cap geometry. -/

@[expose] public section
noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private structure ScaledUnitParabolicBoundaryProblem {d : ℕ}
    (s lower upper δ : ℝ) (D : Set (Space d)) where
  kernel : Space d → Space d → ℝ≥0∞
  value : SpaceTime d → ℝ
  source : SpaceTime d → ℝ
  elliptic : IsEllipticKernel s lower upper (fun _ => kernel)
  translation : ∀ x y a, kernel (x + a) (y + a) = kernel x y
  continuousOn_cap : ContinuousOn value (Ioc (-(δ ^ (2 * s))) 0 ×ˢ ball 0 δ)
  weak : IsWeakSolution s (fun _ => kernel) (Ioo (-1 : ℝ) 0) (D ∩ ball 0 1) value source
  exterior : value =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D))] 0
  bounded : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), |value z| ≤ 1
  source_bound : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (D ∩ ball 0 1)), |source z| ≤ 1

/-- The boundary height of the original bounded weak solution is at most
(C r^eta) for every (eta<s), uniformly over a compact physical
patch and all positive first normalization scales at most one. -/
theorem parabolic_scaled_patch_boundary_height_almost_s_exists
    {d : ℕ} (hd : 0 < d) {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ c ∈ E, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      let D := {x : Space d | c + ρ • x ∈ Ω}
      ∀ (K : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K) →
        (∀ x y a, K (x + a) (y + a) = K x y) →
      ∀ (u f : SpaceTime d → ℝ),
        IsWeakSolution s (fun _ => K) (Ioo (-1 : ℝ) 0) (D ∩ ball 0 1) u f →
        u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D))] 0 →
        (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), |u z| ≤ 1) →
        (∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (D ∩ ball 0 1)), |f z| ≤ 1) →
      ∀ r : ℝ, 0 < r → r < 1 →
        eLpNorm u ∞ (volume.restrict (cylinder s (univ : Set (Space d)) r)) ≤
          ENNReal.ofReal (C * r ^ β) := by
  let D (c : Space d) (ρ : ℝ) := {x : Space d | c + ρ • x ∈ Ω}
  have hOpen (c : Space d) (ρ : ℝ) : IsOpen (D c ρ) :=
    hΩ.1.preimage (continuous_const.add (continuous_id.const_smul ρ))
  have hFront (c : Space d) (hc : c ∈ E) (ρ : ℝ) (hρ : 0 < ρ) :
      (0 : Space d) ∈ frontier (D c ρ) := by
    let A := (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft c)
    change (0 : Space d) ∈ frontier (A ⁻¹' Ω)
    rw [← A.preimage_frontier]
    simpa [A] using hEfront hc
  obtain ⟨R₀, hR₀, hR₁, hCharts⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation hΩ hα hE hEfront
  obtain ⟨δ, hδ, _, hRep⟩ := parabolic_bounded_closed_top_representative_of_chart_exists
    hd hs hs₁ hds hlower hupper hR₀ hR₁
  let P := Σ c : ↥E, Σ ρ : ↥(Ioc (0 : ℝ) 1),
    ScaledUnitParabolicBoundaryProblem s lower upper δ (D c ρ)
  let U (p : P) := p.2.2.value
  suffices hScore : ∃ C : ℝ, 0 < C ∧ ∀ (p : P) (r : ℝ), 0 < r → r < 1 →
      parabolicCylinderHeight s (U p) r / r ^ β ≤ C by
    obtain ⟨C, hC, hScore⟩ := hScore
    refine ⟨C, hC, ?_⟩
    intro c hc ρ hρ hρ₁ D₀ K hK hTrans u f hWeak hZero hBound hSource r hr hr₁
    obtain ⟨_, _, ν, hν, g, hg₀, hgLip, hGraph⟩ :=
      hCharts c hc (ρ * R₀) (mul_pos hρ hR₀) (mul_le_of_le_one_left hR₀.le hρ₁)
    have hGraph' (x : Space d) (hx : x ∈ ball 0 1) :
        (0 : Space d) + R₀ • x ∈ D₀ ↔ g x < inner ℝ x ν := by
      change c + ρ • ((0 : Space d) + R₀ • x) ∈ Ω ↔ _
      simpa only [zero_add, smul_smul, mem_preimage] using hGraph x hx
    obtain ⟨v, hEq, hCont, _, hWeakV⟩ := hRep D₀ (hOpen c ρ) (hFront c hc ρ hρ)
      ν hν g hg₀ hgLip hGraph' K hK hTrans u f hWeak hZero hBound hSource
    have hEqD : u =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D₀))] v :=
      ae_restrict_of_ae_restrict_of_subset
        (prod_mono_right (subset_univ (ball (0 : Space d) 1 \ D₀))) hEq
    have hZeroV : v =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D₀))] 0 :=
      hEqD.symm.trans hZero
    have hBoundV : ∀ᵐ z ∂volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ univ), |v z| ≤ 1 := by
      filter_upwards [hEq, hBound] with z hz hb
      rwa [← hz]
    let p : P := ⟨⟨c, hc⟩, ⟨ρ, hρ, hρ₁⟩, K, v, f, hK, hTrans, hCont,
      hWeakV, hZeroV, hBoundV, hSource⟩
    have hsco := (div_le_iff₀ (Real.rpow_pos_of_pos hr β)).mp (hScore p r hr hr₁)
    have hSub : cylinder s (univ : Set (Space d)) r ⊆ Ioo (-1 : ℝ) 0 ×ˢ univ := by
      change Ioo (-(r ^ (2 * s))) 0 ×ˢ (univ ∩ ball (0 : Space d) r) ⊆ _
      exact prod_mono (Ioo_subset_Ioo_left (neg_le_neg
        (Real.rpow_le_one hr.le hr₁.le (by positivity)))) (subset_univ _)
    have hMeas := hWeakV.2.2.2.1.mono_measure (Measure.restrict_mono_set _ hSub)
    have hFin : eLpNorm v ∞ (volume.restrict (cylinder s (univ : Set (Space d)) r)) < ∞ := by
      rw [eLpNorm_exponent_top hMeas]
      apply eLpNormEssSup_lt_top_of_ae_bound
      simpa only [Real.norm_eq_abs] using
        ae_restrict_of_ae_restrict_of_subset hSub hBoundV
    rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset hSub hEq)]
    exact (ENNReal.le_ofReal_iff_toReal_le hFin.ne (by positivity)).2 hsco
  by_contra! hunbounded
  have hBad (L : ℝ) : ∃ p : P, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      L < parabolicCylinderHeight s (U p) r / r ^ β := by
    obtain ⟨p, r, hr, hr₁, hc⟩ := hunbounded (max L 1) (zero_lt_one.trans_le (le_max_right _ _))
    exact ⟨p, r, hr, hr₁, (le_max_left _ _).trans_lt hc⟩
  have hβ₂ : β < 2 * s := by linarith only [hs, hβ]
  obtain ⟨j, r₀, hr₀, _, hr₀Lim, ha₀, hAt₀, hSharp₀, hFull₀, he₀Lim⟩ :=
    exists_parabolic_subcritical_height_blowup hs hβ₀.le hβ₂ U
      (fun p => p.2.2.weak.2.2.2.1) (fun p => p.2.2.bounded) hBad
  obtain ⟨z, hz, τ, hτ, hzLim⟩ := hE.tendsto_subseq (fun n => (j n).1.property)
  let p (n : ℕ) := j (τ n)
  let c (n : ℕ) := (p n).1.val
  let ρ (n : ℕ) := (p n).2.1.val
  let r := r₀ ∘ τ
  let a (n : ℕ) := parabolicCylinderHeight s (U (p n)) (r n)
  let V (n : ℕ) (z : SpaceTime d) := U (p n) (r n ^ (2 * s) * z.1, r n • z.2) / a n
  let f (n : ℕ) (z : SpaceTime d) :=
    (r n ^ (2 * s) / a n) * (p n).2.2.source (r n ^ (2 * s) * z.1, r n • z.2)
  let e (n : ℕ) := r n ^ (2 * s) / a n
  let J (n : ℕ) := Ioo (-((r n ^ (2 * s))⁻¹)) 0
  let I (R : ℝ) := Ioo (-(R ^ (2 * s))) 0
  let B (R : ℝ) := ball (0 : Space d) R
  let pR (n : ℕ) := ρ n * r n
  let H (n : ℕ) := D (c n) (pR n)
  let K (n : ℕ) (x y : Space d) :=
    ENNReal.ofReal (r n ^ ((d : ℝ) + 2 * s)) * (p n).2.2.kernel (r n • x) (r n • y)
  have hc (n : ℕ) : c n ∈ E := (p n).1.property
  have hρ (n : ℕ) : 0 < ρ n := (p n).2.1.property.1
  have hr (n : ℕ) : 0 < r n := hr₀ (τ n)
  have ha (n : ℕ) : 0 < a n := ha₀ (τ n)
  have he (n : ℕ) : 0 ≤ e n := div_nonneg (Real.rpow_nonneg (hr n).le _) (ha n).le
  have hrLim : Tendsto r atTop (𝓝 0) := hr₀Lim.comp hτ.tendsto_atTop
  have heLim : Tendsto e atTop (𝓝 0) := he₀Lim.comp hτ.tendsto_atTop
  have hpR (n : ℕ) : 0 < pR n := mul_pos (hρ n) (hr n)
  have hpRLim : Tendsto pR atTop (𝓝 0) := squeeze_zero (fun n => (hpR n).le)
    (fun n => mul_le_of_le_one_left (hr n).le (p n).2.1.property.2) hrLim
  obtain ⟨ν, hν, hTangent⟩ := exists_moving_boundary_tangent_compact_capture hΩ (hEfront hz)
  obtain ⟨hCapture, hExcl⟩ := hTangent c (fun n => hEfront (hc n)) hzLim pR hpR hpRLim
  have hGraph (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ∃ (ν' : Space d) (g : Space d → ℝ), ‖ν'‖ = 1 ∧ g 0 = 0 ∧
        LipschitzOnWith (1 / 32) g (ball 0 1) ∧
        ∀ x ∈ ball (0 : Space d) 1, (0 : Space d) + R • x ∈ H n ↔ g x < inner ℝ x ν' := by
    have hRpos := zero_lt_one.trans_le hR
    have hFit : ∀ᶠ n in atTop, pR n * R ≤ R₀ :=
      (hpRLim.eventually_lt_const (div_pos hR₀ hRpos)).mono fun n hn =>
        ((lt_div_iff₀ hRpos).mp hn).le
    filter_upwards [hFit] with n hn
    obtain ⟨_, _, ν', hν', g, hg₀, hgLip, hg⟩ :=
      hCharts (c n) (hc n) (pR n * R) (mul_pos (hpR n) hRpos) hn
    refine ⟨ν', g, hν', hg₀, hgLip, ?_⟩
    intro x hx
    change c n + pR n • ((0 : Space d) + R • x) ∈ Ω ↔ _
    simpa only [zero_add, smul_smul, mem_preimage] using hg x hx
  have hK (n : ℕ) : IsEllipticKernel s lower upper (fun _ : ℝ => K n) ∧
      ∀ x y a, K n (x + a) (y + a) = K n x y :=
    centered_scaled_density_elliptic (hr n) (p n).2.2.kernel
      (p n).2.2.elliptic (p n).2.2.translation
  have hFit (R : ℝ) (hR : 1 ≤ R) := eventually_old_time_horizon_contains hs r
    (Eventually.of_forall hr) hrLim R (zero_lt_one.trans_le hR)
  have hCaps (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      IsWeakSolution s (fun _ => K n) (I R) (H n ∩ B R) (V n) (f n) ∧
      V n =ᵐ[volume.restrict (I R ×ˢ (B R \ H n))] 0 ∧
      (∀ᵐ z ∂volume.restrict (I R ×ˢ (H n ∩ B R)), |f n z| ≤ e n) := by
    filter_upwards [hFit R hR] with n hn
    have h := centered_parabolic_rescale_on_cap hd hs (hr n) (ha n) (zero_lt_one.trans_le hR)
      hn.2.1 (D (c n) (ρ n)) (hOpen (c n) (ρ n)) (p n).2.2.kernel (U (p n))
      (p n).2.2.source (p n).2.2.weak (p n).2.2.exterior (p n).2.2.source_bound
    simpa only [D, H, I, B, K, V, f, e, pR, mem_ofPred_eq, smul_smul, Function.comp_apply,
      mul_one] using h
  have hContinuous (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ContinuousOn (V n) (Ioc (-(R ^ (2 * s))) 0 ×ˢ B R) := by
    have hRpos := zero_lt_one.trans_le hR
    have hBound : ∀ᶠ n in atTop, r n * R ≤ δ :=
      (hrLim.eventually_lt_const (div_pos hδ hRpos)).mono fun n hn =>
        ((lt_div_iff₀ hRpos).mp hn).le
    filter_upwards [hBound] with n hsmall
    let Pₙ (z : SpaceTime d) := (r n ^ (2 * s) * z.1, r n • z.2)
    have hSpatial : Continuous (fun z : SpaceTime d => r n • z.2) :=
      (continuous_const : Continuous fun _ : SpaceTime d => r n).smul continuous_snd
    have hCont : Continuous Pₙ := (continuous_const.mul continuous_fst).prodMk hSpatial
    apply ((p n).2.2.continuousOn_cap.comp hCont.continuousOn ?_).div_const
    intro z hz
    have hsp : ‖r n • z.2‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr n)]
      exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hz.2) (hr n)).trans_le hsmall
    have hTime₁ : -(δ ^ (2 * s)) < r n ^ (2 * s) * z.1 := by
      have htime := mul_lt_mul_of_pos_left hz.1.1 (Real.rpow_pos_of_pos (hr n) (2 * s))
      rw [mul_neg, ← Real.mul_rpow (hr n).le hRpos.le] at htime
      exact (neg_le_neg (Real.rpow_le_rpow (mul_nonneg (hr n).le hRpos.le)
        hsmall (by positivity))).trans_lt htime
    exact ⟨⟨hTime₁, mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (hr n).le _) hz.1.2⟩,
      mem_ball_zero_iff.mpr hsp⟩
  let C := 2 * (2 : ℝ) ^ β
  let M (R : ℝ) := C * R ^ β
  let G (R : ℝ) := C * (2 * R) ^ β
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hM (R : ℝ) (_ : 1 ≤ R) : 0 ≤ M R := by dsimp only [M]; positivity
  have hG (R : ℝ) (_ : 1 ≤ R) : 0 ≤ G R := by dsimp only [G]; positivity
  have hSharp (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ∀ᵐ z ∂volume.restrict (I R ×ˢ B R), |V n z| ≤ C * R ^ β := by
    filter_upwards [hFit R hR] with n hn
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono_left (subset_inter Subset.rfl hn.2.2)) (hSharp₀ (τ n) R hR)
  have hFull (R : ℝ) (hR : 1 ≤ R) : ∀ᶠ n in atTop,
      ∀ᵐ z ∂volume.restrict (I R ×ˢ univ), |V n z| ≤ G R * (1 + ‖z.2‖ ^ β) := by
    filter_upwards [hFit R hR] with n hn
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono_left (subset_inter Subset.rfl hn.2.2)) (hFull₀ (τ n) R hR)
  obtain ⟨κ, hκ, hMod⟩ := exists_parabolic_dilated_profile_holder_of_charts
    hd hs hs₁ hds hlower hupper hβ₀.le hβ₂
  have hCapMod := hMod H (fun n => hOpen (c n) (pR n)) (fun n => hFront (c n) (hc n) (pR n) (hpR n))
    hGraph K (fun n => (hK n).1) (fun n => (hK n).2) V f M G hM hG e heLim
    hContinuous hCaps hSharp hFull
  exact parabolic_subcritical_profile_sequence_false hd hs hs₁ hds hlower hupper hβ₀.le hβ
    hκ (div_pos hκ (by positivity)) ν hν H (fun n => hOpen (c n) (pR n)) hCapture hExcl
    K (fun n => (hK n).1) (fun n => (hK n).2) V f hC (by norm_num : (0 : ℝ) < 1) hCapMod
    (fun R hR => (hCaps R hR).mono fun _ hn => hn.1)
    (fun R hR => (hCaps R hR).mono fun _ hn => hn.2.1) G hG hFull hSharp
    e he heLim (fun R hR => (hCaps R hR).mono fun _ hn => hn.2.2)
    (Eventually.of_forall fun n => by
      simpa only [cylinder, B, V, r, a, p, Function.comp_apply, univ_inter, Real.one_rpow,
        ENNReal.ofReal_one] using hAt₀ (τ n))

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
