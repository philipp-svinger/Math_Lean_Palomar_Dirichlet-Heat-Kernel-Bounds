/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryBoundaryRadialEnvelope
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryCurvedPhysicalHolder
public import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationarySubcriticalMovingContradiction
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.ParabolicExpansionRescale
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.StationaryHalfspaceSmallScaleLiouville
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.FixedDomainTangentCaps
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail

/-! The stationary almost-order-(s) boundary height on a fixed curved cap. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

private structure NormalizedStationaryBoundaryProblem
    {d : ℕ} (s lower upper : ℝ) (Ω : Set (Space d)) where
  kernel : Space d → Space d → ℝ≥0∞
  value : Space d → ℝ
  source : Space d → ℝ
  elliptic : IsEllipticKernel s lower upper (fun _ : ℝ => kernel)
  translation : ∀ x y a, kernel (x + a) (y + a) = kernel x y
  continuousOn_ball : ContinuousOn value (ball 0 1)
  bounded : ∀ x, |value x| ≤ 1
  weak : IsWeakSolution s (fun _ => kernel) (Ioo (-1 : ℝ) 0) (Ω ∩ ball 0 1)
    (fun z => value z.2) (fun z => source z.2)
  exterior : (fun z : SpaceTime d => value z.2) =ᵐ[
    volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0
  source_bound : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
    (Ioo (-1 : ℝ) 0 ×ˢ (Ω ∩ ball 0 1)), |source z.2| ≤ 1

/-- A stationary almost-everywhere assertion on a nonempty time cylinder
gives its actual spatial almost-everywhere assertion. -/
theorem ae_spatial_of_stationary_ae_on_cylinder
    {d : ℕ} {a b : ℝ} (hab : a < b) (D : Set (Space d)) {p : Space d → Prop}
    (hp : ∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict (Ioo a b ×ˢ D), p z.2) :
    ∀ᵐ x ∂(volume : Measure (Space d)).restrict D, p x := by
  have hNe : (volume : Measure ℝ).restrict (Ioo a b) ≠ 0 := by
    rw [ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero]
    exact not_le.mpr (sub_pos.mpr hab)
  let : NeZero ((volume : Measure ℝ).restrict (Ioo a b)) := ⟨hNe⟩
  obtain ⟨_, ht⟩ := (ae_slices_of_ae_spacetime_restrict hp).exists
  exact ht

private theorem exists_curved_stationary_radial_halfspace_limit
    {d : ℕ} {s lower upper α β G : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s) (hG : 0 ≤ G)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω)
    (k₀ : ℕ → Σ z : ↥E, NormalizedStationaryBoundaryProblem s lower upper
      {x : Space d | z.val + x ∈ Ω})
    (r₀ : ℕ → ℝ) (hr₀ : ∀ n, 0 < r₀ n) (hr₀Lim : Tendsto r₀ atTop (𝓝 0))
    (S₀ : Set (Space d)) (Q : Space d → ℝ) :
    let a₀ (n : ℕ) := stationaryRadialHeight (k₀ n).2.value (r₀ n)
    let w₀ (n : ℕ) (x : Space d) := (k₀ n).2.value (r₀ n • x) / a₀ n
    (∀ n, 0 < a₀ n) →
    (∀ n, ∃ x ∈ closedBall (0 : Space d) 1, |w₀ n x| = 1) →
    (∀ n x, |w₀ n x| ≤ G * (1 + ‖x‖ ^ β)) →
    (∀ n x, x ∈ S₀ → |w₀ n x| ≤ Q x) →
    Tendsto (fun n => r₀ n ^ (2 * s) / a₀ n) atTop (𝓝 0) →
    ∃ (ν : Space d) (Kinf : Space d → Space d → ℝ≥0∞) (v : Space d → ℝ),
      ‖ν‖ = 1 ∧ IsEllipticKernel s lower upper (fun _ : ℝ => Kinf) ∧
      (∀ x y a, Kinf (x + a) (y + a) = Kinf x y) ∧
      Continuous v ∧ v ≠ 0 ∧
      (∀ x, |v x| ≤ G * (1 + ‖x‖ ^ β)) ∧
      (∀ x ∈ S₀, |v x| ≤ Q x) ∧
      (∀ x, inner ℝ x ν ≤ 0 → v x = 0) ∧
      (∀ R : ℝ, 0 < R → MemLocalEnergy s (ball (0 : Space d) R) (ball 0 R) v) ∧
      ∀ R : ℝ, 0 < R → ∀ p : HsZero d s ({x | 0 < inner ℝ x ν} ∩ ball (0 : Space d) R),
        energyForm (fun _ : ℝ => Kinf) 0 v (Hs.toL2 s (p : Hs d s)) = 0 := by
  intro a₀ w₀ ha₀ hAt₀ hGrowth₀ hSmall₀ he₀Lim
  let D (z : Space d) := {x : Space d | z + x ∈ Ω}
  obtain ⟨z, hz, σ, hσ, hzLim⟩ := hE.tendsto_subseq (fun n => (k₀ n).1.property)
  let k := k₀ ∘ σ
  let c (n : ℕ) : Space d := (k n).1
  let r := r₀ ∘ σ
  have hc (n : ℕ) : c n ∈ E := (k n).1.property
  have hr (n : ℕ) : 0 < r n := hr₀ (σ n)
  have hrLim : Tendsto r atTop (𝓝 0) := hr₀Lim.comp hσ.tendsto_atTop
  let a (n : ℕ) := stationaryRadialHeight (k n).2.value (r n)
  let e (n : ℕ) := r n ^ (2 * s) / a n
  let w (n : ℕ) (x : Space d) := (k n).2.value (r n • x) / a n
  let f (n : ℕ) (x : Space d) := e n * (k n).2.source (r n • x)
  let H (n : ℕ) : Set (Space d) := {x | c n + r n • x ∈ Ω}
  let K (n : ℕ) (x y : Space d) :=
    ENNReal.ofReal (r n ^ ((d : ℝ) + 2 * s)) * (k n).2.kernel (r n • x) (r n • y)
  let I (R : ℝ) := Ioo (-(R ^ (2 * s))) (0 : ℝ)
  let B (R : ℝ) := ball (0 : Space d) R
  have hContinuous (n : ℕ) : Continuous (fun x : Space d => r n • x) :=
    continuous_id.const_smul (r n)
  have ha (n : ℕ) : 0 < a n := ha₀ (σ n)
  have he (n : ℕ) : 0 ≤ e n := div_nonneg (Real.rpow_nonneg (hr n).le _) (ha n).le
  have heLim : Tendsto e atTop (𝓝 0) := he₀Lim.comp hσ.tendsto_atTop
  have hGrowth (n : ℕ) (x : Space d) : |w n x| ≤ G * (1 + ‖x‖ ^ β) := hGrowth₀ (σ n) x
  have hOpen (n : ℕ) : IsOpen (D (c n)) :=
    hΩ.1.preimage (continuous_const.add continuous_id)
  have hH (n : ℕ) : IsOpen (H n) := (hOpen n).preimage (hContinuous n)
  have hFront (n : ℕ) : (0 : Space d) ∈ frontier (H n) := by
    let A := (Homeomorph.smulOfNeZero (r n) (hr n).ne').trans (Homeomorph.addLeft (c n))
    change (0 : Space d) ∈ frontier (A ⁻¹' Ω)
    rw [← A.preimage_frontier]
    simpa [A] using hEfront (hc n)
  obtain ⟨ν, hν, hCaps⟩ := exists_moving_boundary_tangent_compact_capture hΩ (hEfront hz)
  obtain ⟨hCapture, hExcl⟩ := hCaps c (fun n => hEfront (hc n)) hzLim r hr hrLim
  obtain ⟨R₀, hR₀, hR₀₁, hChart⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation hΩ hα hE hEfront
  have hKernel (n : ℕ) : IsEllipticKernel s lower upper (fun _ : ℝ => K n) ∧
      ∀ x y z, K n (x + z) (y + z) = K n x y :=
    centered_scaled_density_elliptic (hr n) (k n).2.kernel (k n).2.elliptic (k n).2.translation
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
      (D (c n)) (hOpen n) (k n).2.kernel
      (fun z => (k n).2.value z.2) (fun z => (k n).2.source z.2)
      (k n).2.weak (k n).2.exterior (k n).2.source_bound
    dsimp only at h
    simpa only [D, H, mem_ofPred_eq, mul_one] using h
  let q (x : Space d) := G * (1 + ‖x‖ ^ β)
  have hq (x : Space d) : 0 ≤ q x := mul_nonneg hG
    (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
  have hqMeas : Measurable q :=
    ((continuous_const : Continuous fun _ : Space d => G).mul
      (continuous_const.add (continuous_norm.rpow_const (fun _ => Or.inr hβ₀)))).measurable
  have hqTail : weightedTailNorm s q < ⊤ := by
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
    filter_upwards [hFit S R₀ hSpos hR₀, hProblem S hS,
      heLim.eventually_lt_const one_pos] with n hn hpn hen
    have hrS : 0 < r n * S := mul_pos (hr n) hSpos
    obtain ⟨_, _, ζ, hζ, g, hg₀, hgLip, hg⟩ :=
      hChart (c n) (hc n) (r n * S) hrS hn
    have hg' (x : Space d) (hx : x ∈ ball 0 1) :
        (0 : Space d) + S • x ∈ H n ↔ g x < inner ℝ x ζ := by
      change c n + r n • ((0 : Space d) + S • x) ∈ Ω ↔ _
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
      apply ((k n).2.continuousOn_ball.comp (hContinuous n).continuousOn ?_).div_const
      intro x hx
      have hx' : ‖x‖ < S :=
        (mem_ball_zero_iff.mp hx).trans_le (div_le_self hSpos.le (by norm_num))
      have hNorm : ‖r n • x‖ < 1 := by
        rw [norm_smul, Real.norm_of_nonneg (hr n).le]
        exact (mul_lt_mul_of_pos_left hx' (hr n)).trans_le (hn.trans hR₀₁)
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
  obtain ⟨j, Kinf, v, _, hKinf, hTransInf, hv, hNonzero, hUniform, hVGrowth,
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
  refine ⟨ν, Kinf, v, hν, hKinf, hTransInf, hv, hNonzero, hVGrowth, ?_,
    hVZero, hVEnergy, hVForm⟩
  intro x hx
  have hPoint : Tendsto (fun n => w (j n) x) atTop (𝓝 (v x)) :=
    (hUniform {x} isCompact_singleton).tendsto_at (mem_singleton x)
  exact le_of_tendsto hPoint.abs (Eventually.of_forall fun n => hSmall₀ (σ (j n)) x hx)

/-- One constant controls stationary subcritical height at every center
in a compact patch of the same curved boundary. Each normalized problem
uses coordinates translated to its physical center. -/
theorem stationary_compact_patch_boundary_height_almost_s_exists
    {d : ℕ} {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ E,
      let D := {x : Space d | z + x ∈ Ω}
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ), ContinuousOn u (ball (0 : Space d) 1) →
        (∀ x, |u x| ≤ 1) →
        IsWeakSolution s (fun _ => K₀) (Ioo (-1 : ℝ) 0) (D ∩ ball 0 1)
          (fun z => u z.2) (fun z => f z.2) →
        (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D))] 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ (D ∩ ball 0 1)), |f z.2| ≤ 1) →
        ∀ x ∈ ball (0 : Space d) 1, |u x| ≤ C * ‖x‖ ^ β := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  let D (z : Space d) := {x : Space d | z + x ∈ Ω}
  let P := Σ z : ↥E, NormalizedStationaryBoundaryProblem s lower upper (D z)
  let u (p : P) := p.2.value
  suffices hScore : ∃ C : ℝ, 0 < C ∧ ∀ (p : P) (r : ℝ), 0 < r → r < 1 →
      stationaryRadialHeight (u p) r / r ^ β ≤ C by
    obtain ⟨C, hC, hScore⟩ := hScore
    refine ⟨C, hC, ?_⟩
    intro z hz D₀ K₀ hK hTrans v f hv hBound hWeak hZero hSource x hx
    let p : P := ⟨⟨z, hz⟩, K₀, v, f, hK, hTrans, hv, hBound, hWeak, hZero, hSource⟩
    have hAt (r : ℝ) (hr : 0 < r) (hr₁ : r < 1) (hxr : x ∈ closedBall 0 r) :
        |v x| ≤ C * r ^ β :=
      (abs_le_stationaryRadialHeight (u p) hBound hxr).trans
        ((div_le_iff₀ (Real.rpow_pos_of_pos hr β)).mp (hScore p r hr hr₁))
    by_cases hNorm : ‖x‖ = 0
    · let r (n : ℕ) : ℝ := (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))
      have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
      have hr₁ (n : ℕ) : r n < 1 := by
        have h : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr
          (le_add_of_nonneg_left (Nat.cast_nonneg n))
        exact (mul_le_of_le_one_right (by norm_num) h).trans_lt (by norm_num)
      have hrLim : Tendsto r atTop (𝓝 0) := by
        simpa only [r, mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 2 : ℝ)
      have hCLim : Tendsto (fun n => C * r n ^ β) atTop (𝓝 0) := by
        simpa only [mul_zero] using (hrLim.rpow_const_nhds_zero hβ₀).const_mul C
      rw [hNorm, Real.zero_rpow hβ₀.ne', mul_zero]
      exact ge_of_tendsto hCLim (Eventually.of_forall fun n => hAt (r n) (hr n) (hr₁ n)
        (mem_closedBall_zero_iff.mpr (by rw [hNorm]; exact (hr n).le)))
    · exact hAt ‖x‖ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNorm))
        (mem_ball_zero_iff.mp hx) (mem_closedBall_zero_iff.mpr le_rfl)
  by_contra! hUnbounded
  have hBad (L : ℝ) : ∃ p : P, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      L < stationaryRadialHeight (u p) r / r ^ β := by
    obtain ⟨p, r, hr, hr₁, h⟩ := hUnbounded (max L 1) (zero_lt_one.trans_le (le_max_right _ _))
    exact ⟨p, r, hr, hr₁, (le_max_left _ _).trans_lt h⟩
  have hβ₂ : β < 2 * s := hβ.trans (by linarith only [hs])
  obtain ⟨k₀, r₀, hr₀, _, hr₀Lim, ha₀, hAt₀, hGrowth₀, he₀Lim⟩ :=
    exists_stationary_subcritical_radial_blowup hβ₀.le hβ₂ u
      (fun p => p.2.bounded) (fun p => p.2.continuousOn_ball) hBad
  obtain ⟨ν, Kinf, v, hν, hKinf, hTransInf, hv, hNZ, hGrowth, _, hZero, hEnergy, hForm⟩ :=
    exists_curved_stationary_radial_halfspace_limit hd hs hs₁ hds hlower hupper
      hα hβ₀.le hβ₂ (by norm_num : 0 ≤ (2 : ℝ)) Ω hΩ E hE hEfront
      k₀ r₀ hr₀ hr₀Lim ∅ 0 ha₀ hAt₀ hGrowth₀ (by simp) he₀Lim
  exact hNZ (flat_halfspace_subcritical_liouville hd hs hs₁ hlower hupper
    hβ₀.le hβ Kinf hKinf hTransInf ν hν v hv hEnergy hZero hForm 2 (by norm_num) hGrowth)

/-- On a fixed curved cap, a normalized solution with vanishing leading
coefficient already has an order above `s` near its center. Its bound
then improves uniformly to every order between `s` and `2s`. -/
theorem stationary_compact_patch_boundary_height_improves_above_s_exists
    {d : ℕ} {s lower upper α β μ M : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ : s < β) (hβ₂ : β < 2 * s)
    (hμ : s < μ) (hM : 0 ≤ M)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω)
    (E : Set (Space d)) (hE : IsCompact E) (hEfront : E ⊆ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ E,
      let D := {x : Space d | z + x ∈ Ω}
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ), ContinuousOn u (ball (0 : Space d) 1) →
        (∀ x, |u x| ≤ 1) →
        IsWeakSolution s (fun _ => K₀) (Ioo (-1 : ℝ) 0) (D ∩ ball 0 1)
          (fun z => u z.2) (fun z => f z.2) →
        (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ D))] 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ (D ∩ ball 0 1)), |f z.2| ≤ 1) →
        (∀ x ∈ ball (0 : Space d) (1 / 2), |u x| ≤ M * ‖x‖ ^ μ) →
        ∀ x ∈ ball (0 : Space d) 1, |u x| ≤ C * ‖x‖ ^ β := by
  have hd : 0 < d := by
    exact_mod_cast (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 2) hs) hds)
  have hβ₀ : 0 < β := hs.trans hβ
  let D (z : Space d) := {x : Space d | z + x ∈ Ω}
  let P := {p : Σ z : ↥E, NormalizedStationaryBoundaryProblem s lower upper (D z) //
    ∀ x ∈ ball (0 : Space d) (1 / 2), |p.2.value x| ≤ M * ‖x‖ ^ μ}
  let u (p : P) := p.val.2.value
  suffices hScore : ∃ C : ℝ, 0 < C ∧ ∀ (p : P) (r : ℝ), 0 < r → r < 1 →
      stationaryRadialHeight (u p) r / r ^ β ≤ C by
    obtain ⟨C, hC, hScore⟩ := hScore
    refine ⟨C, hC, ?_⟩
    intro z hz D₀ K₀ hK hTrans v f hv hBound hWeak hZero hSource hHeight x hx
    let p : P := ⟨⟨⟨z, hz⟩, K₀, v, f, hK, hTrans, hv, hBound, hWeak, hZero, hSource⟩,
      hHeight⟩
    by_cases hNorm : ‖x‖ = 0
    · have hx₀ : x = 0 := norm_eq_zero.mp hNorm
      subst x
      have h := hHeight 0 (mem_ball_self (by norm_num))
      simpa only [norm_zero, Real.zero_rpow (hs.trans hμ).ne', Real.zero_rpow hβ₀.ne',
        mul_zero] using h
    · have hPos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNorm)
      exact (abs_le_stationaryRadialHeight (u p) hBound (mem_closedBall_zero_iff.mpr le_rfl)).trans
        ((div_le_iff₀ (Real.rpow_pos_of_pos hPos β)).mp
          (hScore p ‖x‖ hPos (mem_ball_zero_iff.mp hx)))
  by_contra! hUnbounded
  have hBad (L : ℝ) : ∃ p : P, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      L < stationaryRadialHeight (u p) r / r ^ β := by
    obtain ⟨p, r, hr, hr₁, h⟩ := hUnbounded (max L 1) (zero_lt_one.trans_le (le_max_right _ _))
    exact ⟨p, r, hr, hr₁, (le_max_left _ _).trans_lt h⟩
  let q := min β μ
  have hq : s < q := lt_min hβ hμ
  obtain ⟨k, r, hr, _, hrLim, ha, hAt, hGrowth, hSmall, heLim⟩ :=
    exists_stationary_two_scale_radial_blowup hβ₂ (hs.trans hq) (min_le_left _ _)
      (min_le_right _ _) hM u (fun p => p.val.2.bounded) (fun p => p.val.2.continuousOn_ball)
      (fun p => p.property) hBad
  obtain ⟨ν, Kinf, v, hν, hKinf, hTransInf, hv, hNZ, hGrowthV, hSmallV, hZeroV,
      hEnergyV, hFormV⟩ :=
    exists_curved_stationary_radial_halfspace_limit hd hs hs₁ hds hlower hupper
      hα hβ₀.le hβ₂ (by norm_num : 0 ≤ (8 : ℝ)) Ω hΩ E hE hEfront
      (fun n => (k n).val) r hr hrLim (closedBall 0 1) (fun x => 2 * ‖x‖ ^ q)
      ha hAt hGrowth hSmall heLim
  exact hNZ (flat_halfspace_liouville_of_higher_local_order hd hs hs₁ hlower hupper
    hβ.le hβ₂ hq Kinf hKinf hTransInf ν hν v hv hEnergyV hZeroV hFormV 8
    (by norm_num) hGrowthV 2 hSmallV)

/-- Stationary subcritical height at the origin of a fixed curved cap. -/
theorem stationary_fixed_domain_boundary_height_almost_s_exists
    {d : ℕ} {s lower upper α β : ℝ}
    (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ : β < s)
    (Ω : Set (Space d)) (hΩ : IsC1AlphaDomain α Ω) (hOrigin : (0 : Space d) ∈ frontier Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K₀ : Space d → Space d → ℝ≥0∞),
        IsEllipticKernel s lower upper (fun _ : ℝ => K₀) →
        (∀ x y a, K₀ (x + a) (y + a) = K₀ x y) →
      ∀ (u f : Space d → ℝ), ContinuousOn u (ball (0 : Space d) 1) →
        (∀ x, |u x| ≤ 1) →
        IsWeakSolution s (fun _ => K₀) (Ioo (-1 : ℝ) 0) (Ω ∩ ball 0 1)
          (fun z => u z.2) (fun z => f z.2) →
        (fun z : SpaceTime d => u z.2) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 0 ×ˢ (ball 0 1 \ Ω))] 0 →
        (∀ᵐ z ∂(volume : Measure (SpaceTime d)).restrict
          (Ioo (-1 : ℝ) 0 ×ˢ (Ω ∩ ball 0 1)), |f z.2| ≤ 1) →
        ∀ x ∈ ball (0 : Space d) 1, |u x| ≤ C * ‖x‖ ^ β := by
  obtain ⟨C, hC, hBound⟩ := stationary_compact_patch_boundary_height_almost_s_exists
    hs hs₁ hds hlower hupper hα hβ₀ hβ Ω hΩ {0} isCompact_singleton
    (singleton_subset_iff.mpr hOrigin)
  have hBase := hBound 0 (mem_singleton _)
  have hD0 : {q : Space d | (0 : Space d) + q ∈ Ω} = Ω := by simp
  dsimp only at hBase
  rw [hD0] at hBase
  exact ⟨C, hC, hBase⟩


end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
