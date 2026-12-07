/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryRadialEnvelope
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCurvedPhysicalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySubcriticalMovingContradiction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.FixedDomainStationaryAlmostS
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionRescale
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHalfspaceSmallScaleLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FixedDomainTangentCaps
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail

/-! Blow-up limits for boundary problems normalized at varying physical scales. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private theorem stationaryScaledPatch_growth_majorant_tail
    {d : ℕ} (hd : 0 < d) {s β G : ℝ} (hs : 0 < s)
    (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s) (hG : 0 ≤ G) :
    weightedTailNorm s (fun x : Space d => G * (1 + ‖x‖ ^ β)) < ⊤ := by
  let q (x : Space d) := G * (1 + ‖x‖ ^ β)
  have hq (x : Space d) : 0 ≤ q x := mul_nonneg hG
    (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
  have hqMeas : Measurable q :=
    ((continuous_const : Continuous fun _ : Space d => G).mul
      (continuous_const.add (continuous_norm.rpow_const (fun _ => Or.inr hβ₀)))).measurable
  change weightedTailNorm s q < ⊤
  apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s β (2 * G) hs hβ₀ hβ₂ (by positivity)
    hqMeas.aemeasurable
  filter_upwards [] with x
  have hx₁ : 1 ≤ (1 + ‖x‖) ^ β :=
    Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hβ₀
  have hxp : ‖x‖ ^ β ≤ (1 + ‖x‖) ^ β :=
    Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) hβ₀
  rw [abs_of_nonneg (hq x)]
  dsimp only [q]
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hx₁ hxp) hG]

/-- The same moving half-space limit for problems already normalized at
positive physical scales at most one. The extra dilation need not have a
positive lower bound. -/
theorem exists_scaled_patch_stationary_radial_halfspace_limit
    {d : ℕ} {s lower upper α β G : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s) (hG : 0 ≤ G)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω)
    (c₀ : ℕ → Space d) (hc₀ : ∀ n, c₀ n ∈ E)
    (ρ₀ : ℕ → ℝ) (hρ₀ : ∀ n, 0 < ρ₀ n) (hρ₀₁ : ∀ n, ρ₀ n ≤ 1)
    (K₀ : ℕ → Space d → Space d → ℝ≥0∞)
    (hK₀ : ∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K₀ n))
    (hTrans₀ : ∀ n x y a, K₀ n (x + a) (y + a) = K₀ n x y)
    (u₀ f₀ : ℕ → Space d → ℝ)
    (hu₀ : ∀ n, ContinuousOn (u₀ n) (ball (0 : Space d) 1))
    (r₀ : ℕ → ℝ) (hr₀ : ∀ n, 0 < r₀ n) (hr₀Lim : Tendsto r₀ atTop (𝓝 0)) :
    let D₀ (n : ℕ) : Set (Space d) := {x | c₀ n + ρ₀ n • x ∈ Ω}
    (∀ n, IsWeakSolution s (fun _ => K₀ n) (Ioo (-1 : ℝ) 0) (D₀ n ∩ ball 0 1)
      (fun z => u₀ n z.2) (fun z => f₀ n z.2)) →
    (∀ n, (fun z : SpaceTime d => u₀ n z.2) =ᵐ[
      volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D₀ n))] 0) →
    (∀ n, ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
      (Ioo (-1 : ℝ) 0 ×ˢ (D₀ n ∩ ball 0 1)), |f₀ n z.2| ≤ 1) →
    let a₀ (n : ℕ) := stationaryRadialHeight (u₀ n) (r₀ n)
    let w₀ (n : ℕ) (x : Space d) := u₀ n (r₀ n • x) / a₀ n
    (∀ n, 0 < a₀ n) →
    (∀ n, ∃ x ∈ closedBall (0 : Space d) 1, |w₀ n x| = 1) →
    (∀ n x, |w₀ n x| ≤ G * (1 + ‖x‖ ^ β)) →
    Tendsto (fun n => r₀ n ^ (2 * s) / a₀ n) atTop (𝓝 0) →
    ∃ (ν : Space d) (Kinf : Space d → Space d → ℝ≥0∞) (v : Space d → ℝ),
      ‖ν‖ = 1 ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a, Kinf (x + a) (y + a) = Kinf x y) ∧
      Continuous v ∧ v ≠ 0 ∧
      (∀ x, |v x| ≤ G * (1 + ‖x‖ ^ β)) ∧
      (∀ x, inner ℝ x ν ≤ 0 → v x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      ∀ R : ℝ, 0 < R → ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro D₀ hWeak₀ hZero₀ hSource₀ a₀ w₀ ha₀ hAt₀ hGrowth₀ he₀Lim
  obtain ⟨z, hz, σ, hσ, hzLim⟩ := hE.tendsto_subseq hc₀
  let c := c₀ ∘ σ
  let ρ := ρ₀ ∘ σ
  let r := r₀ ∘ σ
  let D := D₀ ∘ σ
  have hc (n : ℕ) : c n ∈ E := hc₀ (σ n)
  have hρ (n : ℕ) : 0 < ρ n := hρ₀ (σ n)
  have hr (n : ℕ) : 0 < r n := hr₀ (σ n)
  have hrLim : Tendsto r atTop (𝓝 0) := hr₀Lim.comp hσ.tendsto_atTop
  let pR (n : ℕ) := ρ n * r n
  have hpR (n : ℕ) : 0 < pR n := mul_pos (hρ n) (hr n)
  have hpRLim : Tendsto pR atTop (𝓝 0) := squeeze_zero (fun n => (hpR n).le)
    (fun n => mul_le_of_le_one_left (hr n).le (hρ₀₁ (σ n))) hrLim
  let a (n : ℕ) := stationaryRadialHeight (u₀ (σ n)) (r n)
  let e (n : ℕ) := r n ^ (2 * s) / a n
  let w (n : ℕ) (x : Space d) := u₀ (σ n) (r n • x) / a n
  let f (n : ℕ) (x : Space d) := e n * f₀ (σ n) (r n • x)
  let H (n : ℕ) : Set (Space d) := {x | c n + pR n • x ∈ Ω}
  let K (n : ℕ) (x y : Space d) :=
    ENNReal.ofReal (r n ^ ((d : ℝ) + 2 * s)) * K₀ (σ n) (r n • x) (r n • y)
  let I (R : ℝ) := Ioo (-(R ^ (2 * s))) (0 : ℝ)
  let B (R : ℝ) := ball (0 : Space d) R
  have hContinuous (n : ℕ) : Continuous (fun x : Space d => r n • x) :=
    continuous_id.const_smul (r n)
  have ha (n : ℕ) : 0 < a n := ha₀ (σ n)
  have he (n : ℕ) : 0 ≤ e n := div_nonneg (Real.rpow_nonneg (hr n).le _) (ha n).le
  have heLim : Tendsto e atTop (𝓝 0) := he₀Lim.comp hσ.tendsto_atTop
  have hGrowth (n : ℕ) (x : Space d) : |w n x| ≤ G * (1 + ‖x‖ ^ β) := hGrowth₀ (σ n) x
  have hOpen (n : ℕ) : IsOpen (D n) :=
    hΩ.1.preimage (continuous_const.add (continuous_id.const_smul (ρ n)))
  have hH (n : ℕ) : IsOpen (H n) :=
    hΩ.1.preimage (continuous_const.add (continuous_id.const_smul (pR n)))
  have hFront (n : ℕ) : (0 : Space d) ∈ frontier (H n) := by
    let A := (Homeomorph.smulOfNeZero (pR n) (hpR n).ne').trans (Homeomorph.addLeft (c n))
    change (0 : Space d) ∈ frontier (A ⁻¹' Ω)
    rw [← A.preimage_frontier]
    simpa [A] using hEfront (hc n)
  obtain ⟨ν, hν, hCaps⟩ := exists_moving_boundary_tangent_compact_capture hΩ (hEfront hz)
  obtain ⟨hCapture, hExcl⟩ := hCaps c (fun n => hEfront (hc n)) hzLim pR hpR hpRLim
  obtain ⟨R₀, hR₀, _, hChart⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation hΩ hα hE hEfront
  have hKernel (n : ℕ) : IsEllipticKernel s lower upper (fun _ : ℝ => K n) ∧
      ∀ x y z, K n (x + z) (y + z) = K n x y :=
    centered_scaled_density_elliptic (hr n) (K₀ (σ n)) (hK₀ (σ n)) (hTrans₀ (σ n))
  have hFit (R C : ℝ) (hR : 0 < R) (hC : 0 < C) :
      ∀ᶠ n in atTop, r n * R ≤ C :=
    (hrLim.eventually_lt_const (div_pos hC hR)).mono fun n hn =>
      ((lt_div_iff₀ hR).mp hn).le
  have hProblem (R : ℝ) (hR : 1 ≤ R) :
      ∀ᶠ n in atTop,
        IsWeakSolution s (fun _ => K n) (I R) (H n ∩ B R) (fun z => w n z.2) (fun z => f n z.2) ∧
        ((fun z : SpaceTime d => w n z.2) =ᵐ[volume.restrict (I R ×ˢ (B R \ H n))] 0) ∧
        ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (I R ×ˢ (H n ∩ B R)),
          |f n z.2| ≤ e n := by
    have hRpos := zero_lt_one.trans_le hR
    filter_upwards [hFit R 1 hRpos one_pos] with n hn
    have h := centered_parabolic_rescale_on_cap hd hs (hr n) (ha n) hRpos hn
      (D n) (hOpen n) (K₀ (σ n))
      (fun z => u₀ (σ n) z.2) (fun z => f₀ (σ n) z.2)
      (hWeak₀ (σ n)) (hZero₀ (σ n)) (hSource₀ (σ n))
    dsimp only at h
    simpa only [D, D₀, H, c, ρ, pR, Function.comp_apply, mem_ofPred_eq, smul_smul, mul_one] using h
  let q (x : Space d) := G * (1 + ‖x‖ ^ β)
  have hq (x : Space d) : 0 ≤ q x := mul_nonneg hG
    (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
  have hqTail : weightedTailNorm s q < ⊤ :=
    stationaryScaledPatch_growth_majorant_tail hd hs hβ₀ hβ₂ hG
  let T := (weightedTailNorm s q).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  have hTail (n : ℕ) : weightedTailNorm s (w n) ≤ ENNReal.ofReal T := by
    rw [show ENNReal.ofReal T = weightedTailNorm s q from ENNReal.ofReal_toReal hqTail.ne]
    unfold weightedTailNorm
    apply lintegral_mono
    intro x
    dsimp only
    rw [abs_of_nonneg (hq x)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hGrowth n x) (by positivity))
  obtain ⟨κ, C₀, hκ, _, hC₀, hHolder⟩ :=
    stationary_boundary_holder_on_physical_graph_exists (d := d) hs hs₁ hds hlower hupper
  have hMod (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ x ∈ closedBall (0 : Space d) R, ∀ y ∈ closedBall (0 : Space d) R,
        |w n x - w n y| ≤ C * ‖x - y‖ ^ κ := by
    let S := max 1 (64 * R)
    have hS : 1 ≤ S := le_max_left _ _
    have hSpos := zero_lt_one.trans_le hS
    let M := G * (1 + S ^ β)
    let A := C₀ * (M + (S ^ d)⁻¹ * (1 + ‖(0 : Space d)‖ + S) ^ ((d : ℝ) + 2 * s) * T
      + S ^ (2 * s) * 1)
    have hM : 0 ≤ M := mul_nonneg hG
      (add_nonneg zero_le_one (Real.rpow_nonneg hSpos.le _))
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    refine ⟨A / S ^ κ, div_nonneg hA (Real.rpow_nonneg hSpos.le _), ?_⟩
    have hFitPhysical : ∀ᶠ n in atTop, pR n * S ≤ R₀ :=
      (hpRLim.eventually_lt_const (div_pos hR₀ hSpos)).mono fun n hn =>
        ((lt_div_iff₀ hSpos).mp hn).le
    filter_upwards [hFitPhysical, hFit S 1 hSpos one_pos, hProblem S hS,
      heLim.eventually_lt_const one_pos] with n hn hnUnit hpn hen
    have hrS : 0 < pR n * S := mul_pos (hpR n) hSpos
    obtain ⟨_, _, ζ, hζ, g, hg₀, hgLip, hg⟩ :=
      hChart (c n) (hc n) (pR n * S) hrS hn
    have hg' (x : Space d) (hx : x ∈ ball 0 1) :
        (0 : Space d) + S • x ∈ H n ↔ g x < inner ℝ x ζ := by
      change c n + pR n • ((0 : Space d) + S • x) ∈ Ω ↔ _
      simpa only [zero_add, smul_smul, mem_preimage] using hg x hx
    have hLocal : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (ball 0 (S * (3 / 4))),
        |w n x| ≤ M := by
      filter_upwards [ae_restrict_mem (measurableSet_ball (α := Space d))] with x hx
      have hx' : ‖x‖ ≤ S := (mem_ball_zero_iff.mp hx).le.trans
        (mul_le_of_le_one_right hSpos.le (by norm_num))
      exact (hGrowth n x).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.rpow_le_rpow (norm_nonneg _) hx' hβ₀)) hG)
    have hIR : -(S ^ (2 * s)) < 0 := neg_lt_zero.mpr (Real.rpow_pos_of_pos hSpos _)
    have hZeroS : w n =ᵐ[(volume : Measure (Space d)).restrict (B S \ H n)] 0 :=
      ae_spatial_of_stationary_ae_on_cylinder hIR _ (p := fun x => w n x = 0) hpn.2.1
    have hfS : ∀ᵐ x ∂(volume : Measure (Space d)).restrict (H n ∩ B S), |f n x| ≤ 1 :=
      ae_spatial_of_stationary_ae_on_cylinder hIR _
        (hpn.2.2.mono fun _ hx => hx.trans hen.le)
    obtain ⟨v, hv, hRep, _, _, hvMod⟩ := hHolder (K n) (hKernel n).1 (hKernel n).2
      (H n) (hH n) 0 (hFront n) S hSpos ζ hζ g hg₀ hgLip hg' (w n) (f n) hpn.1 hZeroS
      M T 1 hM hT zero_le_one hLocal (hTail n) hfS
    have hCont : ContinuousOn (w n) (ball 0 (S / 32)) := by
      apply ((hu₀ (σ n)).comp (hContinuous n).continuousOn ?_).div_const
      intro x hx
      have hx' : ‖x‖ < S :=
        (mem_ball_zero_iff.mp hx).trans_le (div_le_self hSpos.le (by norm_num))
      have hNorm : ‖r n • x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hr n).le]
        exact (mul_lt_mul_of_pos_left hx' (hr n)).trans_le hnUnit
      exact mem_ball_zero_iff.mpr hNorm
    have hEq := Measure.eqOn_open_of_ae_eq hRep isOpen_ball hCont hv
    have hSub : closedBall (0 : Space d) R ⊆ ball 0 (S / 32) := by
      apply closedBall_subset_ball
      have h := le_max_right 1 (64 * R)
      linarith only [hR, h]
    intro x hx y hy
    rw [hEq (hSub hx), hEq (hSub hy)]
    have h := hvMod x (hSub hx) y (hSub hy)
    change |v x - v y| ≤ A * (‖x - y‖ / S) ^ κ at h
    calc
      _ ≤ A * (‖x - y‖ / S) ^ κ := h
      _ = (A / S ^ κ) * ‖x - y‖ ^ κ := by
        rw [Real.div_rpow (norm_nonneg _) hSpos.le]
        ring
  obtain ⟨_, Kinf, v, _, hKinf, hTransInf, hv, hNonzero, _, hVGrowth,
      hVZero, hVEnergy, hVForm⟩ :=
    exists_stationary_moving_halfspace_limit hd hs hs₁ hds hlower hupper
      hβ₀ hβ₂ hκ ν hν H hH hCapture hExcl K (fun n => (hKernel n).1)
      (fun n => (hKernel n).2) w f hG (by norm_num : 0 < (1 : ℝ))
      hGrowth hMod (Eventually.of_forall fun n => by
        obtain ⟨x, hx, h⟩ := hAt₀ (σ n)
        exact ⟨x, hx, h.ge⟩) e he heLim
      (fun R hR => (hProblem R hR).mono fun _ h => h.1)
      (fun R hR => (hProblem R hR).mono fun _ h => h.2.1)
      (fun R hR => (hProblem R hR).mono fun _ h => h.2.2)
  exact ⟨ν, Kinf, v, hν, hKinf, hTransInf, hv, hNonzero, hVGrowth,
    hVZero, hVEnergy, hVForm⟩

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
