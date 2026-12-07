/-
Copyright (c) 2026 Philipp Svinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Philipp Svinger
-/

module

public import MathLeanDirichletHeatKernelBounds.Interface.Definitions
import MathLeanDirichletHeatKernelBounds.Internal.Elliptic.CurvedParabolicPhysicalHolder
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Geometry.UniformSmallSlopeBoundaryChart
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.SubcriticalGrowthWeightedTail
import MathLeanDirichletHeatKernelBounds.Internal.Foundations.Analysis.MeasureBasics

/-! Local compactness of the literal parabolic residuals on their
growing dilated boundary caps. -/

@[expose] public section

noncomputable section

namespace MathLeanDirichletHeatKernelBounds.Internal.Elliptic

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Topology

/-- Equality of continuous representatives persists at the terminal face
of the right-closed cap. -/
theorem eqOn_closed_top_cap_of_ae_eq_on_open
    {d : ℕ} {a b : ℝ} (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {u v : SpaceTime d → ℝ}
    (hu : ContinuousOn u (Ioc a b ×ˢ D)) (hv : ContinuousOn v (Ioc a b ×ˢ D))
    (h : u =ᵐ[volume.restrict (Ioo a b ×ˢ D)] v) :
    EqOn u v (Ioc a b ×ˢ D) := by
  let U := Ioo a b ×ˢ D
  let S := Ioc a b ×ˢ D
  have hUS : U ⊆ S := prod_mono_left Ioo_subset_Ioc_self
  have hOpen : IsOpen U := isOpen_Ioo.prod hD
  have hEq : EqOn u v U := Measure.eqOn_open_of_ae_eq
    h hOpen (hu.mono hUS) (hv.mono hUS)
  intro z hz
  have hCl : z ∈ closure U := by
    change z ∈ closure (Ioo a b ×ˢ D)
    rw [closure_prod_eq, closure_Ioo hab.ne]
    exact ⟨⟨hz.1.1.le, hz.1.2⟩, subset_closure hz.2⟩
  let : NeBot (𝓝[U] z) := mem_closure_iff_nhdsWithin_neBot.mp hCl
  have hEvent : u =ᶠ[𝓝[U] z] v := mem_of_superset self_mem_nhdsWithin hEq
  exact tendsto_nhds_unique_of_eventuallyEq ((hu z hz).mono hUS) ((hv z hz).mono hUS) hEvent

/-- A closed-top almost-everywhere equality identifies the continuous
representatives throughout the same cap. -/
theorem eqOn_closed_top_cap_of_ae_eq
    {d : ℕ} {a b : ℝ} (hab : a < b) {D : Set (Space d)} (hD : IsOpen D)
    {u v : SpaceTime d → ℝ}
    (hu : ContinuousOn u (Ioc a b ×ˢ D)) (hv : ContinuousOn v (Ioc a b ×ˢ D))
    (h : u =ᵐ[volume.restrict (Ioc a b ×ˢ D)] v) :
    EqOn u v (Ioc a b ×ˢ D) := by
  exact eqOn_closed_top_cap_of_ae_eq_on_open hab hD hu hv
    (ae_restrict_of_ae_restrict_of_subset (prod_mono_left Ioo_subset_Ioc_self) h)

/-- On each fixed cap the actual normalized residual has a uniform
joint modulus of positive orders. The size and whole-space growth
are evaluated on the original weak solution's time strips. -/
theorem exists_parabolic_dilated_profile_holder_of_charts
    {d : ℕ} {s lower upper β : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (Ωr : ℕ → Set (Space d)), (∀ n, IsOpen (Ωr n)) →
        (∀ n, (0 : Space d) ∈ frontier (Ωr n)) →
        (∀ S : ℝ, 1 ≤ S → ∀ᶠ n in atTop,
          ∃ (ν : Space d) (g : Space d → ℝ), ‖ν‖ = 1 ∧ g 0 = 0 ∧
            LipschitzOnWith (1 / 32) g (ball 0 1) ∧
            ∀ x ∈ ball (0 : Space d) 1, (0 : Space d) + S • x ∈ Ωr n ↔ g x < inner ℝ x ν) →
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
      ∀ (v f : ℕ → SpaceTime d → ℝ),
      ∀ (M G : ℝ → ℝ), (∀ R, 1 ≤ R → 0 ≤ M R) → (∀ R, 1 ≤ R → 0 ≤ G R) →
      ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
      let I (R : ℝ) := Ioo (-(R ^ (2 * s))) (0 : ℝ)
      let B (R : ℝ) := ball (0 : Space d) R
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        ContinuousOn (v n) (Ioc (-(R ^ (2 * s))) 0 ×ˢ B R)) →
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        IsWeakSolution s (fun _ => K n) (I R) (Ωr n ∩ B R) (v n) (f n) ∧
        v n =ᵐ[volume.restrict (I R ×ˢ (B R \ Ωr n))] 0 ∧
        (∀ᵐ z ∂(volume.restrict (I R ×ˢ (Ωr n ∩ B R))), |f n z| ≤ e n)) →
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        ∀ᵐ z ∂(volume.restrict (I R ×ˢ B R)), |v n z| ≤ M R) →
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        ∀ᵐ z ∂(volume.restrict (I R ×ˢ univ)), |v n z| ≤ G R * (1 + ‖z.2‖ ^ β)) →
      ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
        let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
        ∀ᶠ n in atTop,
          (∀ z ∈ Q, |v n z| ≤ C) ∧
          ∀ z ∈ Q, ∀ w ∈ Q, |v n z - v n w| ≤
            C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  obtain ⟨κ, P, hκ, _, hP, hHolder⟩ :=
    parabolic_boundary_holder_on_physical_graph_exists (d := d) hs hs₁ hds hlower hupper
  refine ⟨κ, hκ, ?_⟩
  intro Ωr hROpen hRFront hCharts K hK hTrans v f M G hM hG e heLim
    I B hContinuous hCaps hSharp hFull R hR
  have h2s : 0 < 2 * s := by positivity
  let μ := κ / (2 * s)
  have hμ : 0 < μ := div_pos hκ h2s
  have hPowEvent : ∀ᶠ S : ℝ in atTop, 4 * R ^ (2 * s) < S ^ (2 * s) :=
    (tendsto_rpow_atTop h2s).eventually (eventually_gt_atTop _)
  obtain ⟨S, hS, hSbig⟩ := ((eventually_ge_atTop (64 * R)).and hPowEvent).exists
  have hS₁ : 1 ≤ S := by linarith only [hR, hS]
  have hS₀ : 0 < S := zero_lt_one.trans_le hS₁
  have hSPos : 0 < S ^ (2 * s) := Real.rpow_pos_of_pos hS₀ _
  let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
  let V := Ioc (0 - (1 / 4 : ℝ) * S ^ (2 * s)) 0 ×ˢ ball (0 : Space d) (S / 32)
  have hQ (z : SpaceTime d) (hz : z ∈ Q) : z ∈ V := by
    refine ⟨⟨?_, hz.1.2⟩, ?_⟩
    · have h := hz.1.1
      change -(R ^ (2 * s)) ≤ z.1 at h
      linarith only [h, hSbig]
    · exact closedBall_subset_ball (by linarith only [hS, hR]) hz.2
  let g₀ (x : Space d) := G S * (1 + ‖x‖ ^ β)
  have hg₀ (x : Space d) : 0 ≤ g₀ x :=
    mul_nonneg (hG S hS₁) (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg _) _))
  have hGMeas : Measurable g₀ :=
    (continuous_const.mul (continuous_const.add
      (continuous_norm.rpow_const (fun _ => Or.inr hβ₀)))).measurable
  have hGTail : weightedTailNorm s g₀ < ⊤ := by
    apply weightedTailNorm_lt_top_of_ae_subcritical_growth hd s β (2 * G S) hs hβ₀ hβ₂
      (mul_nonneg (by norm_num) (hG S hS₁)) hGMeas.aemeasurable
    filter_upwards [] with x
    rw [abs_of_nonneg (hg₀ x)]
    have h₁ : 1 ≤ (1 + ‖x‖) ^ β :=
      Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hβ₀
    have h₂ : ‖x‖ ^ β ≤ (1 + ‖x‖) ^ β :=
      Real.rpow_le_rpow (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) hβ₀
    dsimp only [g₀]
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (hG S hS₁)).trans_eq (by ring)
  let T := (weightedTailNorm s g₀).toReal
  have hT : 0 ≤ T := ENNReal.toReal_nonneg
  let A := P * (M S + (S ^ d)⁻¹ * (1 + ‖(0 : Space d)‖ + S) ^ ((d : ℝ) + 2 * s) * T
    + S ^ (2 * s) * 1)
  have hA : 0 ≤ A := by
    have := hM S hS₁
    dsimp only [A]
    positivity
  let C := A + A / S ^ κ + A / (S ^ (2 * s)) ^ μ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hCharts S hS₁, hContinuous S hS₁, hCaps S hS₁, hSharp S hS₁, hFull S hS₁,
    heLim.eventually_lt_const one_pos] with n hChart hCont hn hBound hGrowth he
  obtain ⟨ν, g, hν, hg₀', hgLip, hGraph⟩ := hChart
  have hTail : ∀ᵐ t ∂(volume : Measure ℝ).restrict (I S),
      weightedTailNorm s (fun x => v n (t, x)) ≤ ENNReal.ofReal T := by
    filter_upwards [ae_slices_of_ae_spacetime_restrict hGrowth] with t ht
    rw [show ENNReal.ofReal T = weightedTailNorm s g₀ from ENNReal.ofReal_toReal hGTail.ne]
    unfold weightedTailNorm
    apply lintegral_mono_ae
    rw [Measure.restrict_univ] at ht
    filter_upwards [ht] with x hx
    rw [abs_of_nonneg (hg₀ x)]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx (by positivity))
  have hLocal := ae_restrict_of_ae_restrict_of_subset
    (prod_mono_right (ball_subset_ball (by linarith only [hS₀] : S * (3 / 4) ≤ S))) hBound
  obtain ⟨w, hw, hwEq, _, hHeight, hMod⟩ :=
    hHolder (K n) (hK n) (hTrans n) (Ωr n) (hROpen n) 0 (hRFront n) 0 S hS₀ ν hν g hg₀'
      hgLip hGraph (v n) (f n) (by simpa only [zero_sub] using hn.1)
      (by simpa only [zero_sub] using hn.2.1) (M S) T 1 (hM S hS₁) hT zero_le_one
      (by simpa only [zero_sub] using hLocal)
      (by simpa only [zero_sub] using hTail)
      (by simpa only [zero_sub] using hn.2.2.mono (fun _ hh => hh.trans he.le))
  have hV : V ⊆ Ioc (-(S ^ (2 * s))) 0 ×ˢ B S :=
    prod_mono (Ioc_subset_Ioc_left (by linarith only [hSPos]))
      (ball_subset_ball (by linarith only [hS₀]))
  have hEq : EqOn (v n) w V :=
    eqOn_closed_top_cap_of_ae_eq (by linarith only [hSPos]) isOpen_ball
      (hCont.mono hV) hw hwEq
  have hOriginOut : (0 : Space d) ∉ Ωr n := by
    have h := hRFront n
    rw [(hROpen n).frontier_eq] at h
    exact h.2
  have hCA : A ≤ C :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ A / S ^ κ)).trans
      (le_add_of_nonneg_right (by positivity : 0 ≤ A / (S ^ (2 * s)) ^ μ))
  have hCX : A / S ^ κ ≤ C := by
    dsimp only [C]
    have hP₁ : 0 ≤ A / (S ^ (2 * s)) ^ μ := by positivity
    linarith only [hA, hP₁]
  have hCT : A / (S ^ (2 * s)) ^ μ ≤ C := by
    dsimp only [C]
    have hP₁ : 0 ≤ A / S ^ κ := by positivity
    linarith only [hA, hP₁]
  constructor
  · intro z hz
    have h := hHeight z (hQ z hz)
    change |w z| ≤ A * (boundaryDistance (Ωr n) z.2 / S) ^ κ at h
    rw [hEq (hQ z hz)]
    have hDepth := boundaryDistance_le_add_dist (Ωr n) z.2 0
    rw [boundaryDistance_zero_of_compl hOriginOut, zero_add, dist_zero_right] at hDepth
    have hNorm : ‖z.2‖ ≤ R := mem_closedBall_zero_iff.mp hz.2
    have hRS : R ≤ S := by linarith only [hS, hR]
    exact h.trans ((mul_le_of_le_one_right hA
      (Real.rpow_le_one (div_nonneg (boundaryDistance_nonneg _ _) hS₀.le)
        ((div_le_one hS₀).mpr (hDepth.trans (hNorm.trans hRS))) hκ.le)).trans hCA)
  · intro z hz y hy
    have h := hMod z (hQ z hz) y (hQ y hy)
    change |w z - w y| ≤ A * ((‖z.2 - y.2‖ / S) ^ κ +
      (|z.1 - y.1| / S ^ (2 * s)) ^ μ) at h
    rw [hEq (hQ z hz), hEq (hQ y hy)]
    calc
      _ ≤ _ := h
      _ = (A / S ^ κ) * ‖z.2 - y.2‖ ^ κ + (A / (S ^ (2 * s)) ^ μ) * |z.1 - y.1| ^ μ := by
        rw [Real.div_rpow (norm_nonneg _) hS₀.le, Real.div_rpow (abs_nonneg _) hSPos.le]
        ring
      _ ≤ C * ‖z.2 - y.2‖ ^ κ + C * |z.1 - y.1| ^ μ :=
        add_le_add (mul_le_mul_of_nonneg_right hCX (Real.rpow_nonneg (norm_nonneg _) _))
          (mul_le_mul_of_nonneg_right hCT (Real.rpow_nonneg (abs_nonneg _) _))
      _ = _ := by ring

/-- On each fixed cap the actual normalized residual has a uniform
joint modulus of positive orders. The size and whole-space growth
are evaluated on the original weak solution's time strips. -/
theorem exists_parabolic_dilated_residual_holder
    {d : ℕ} {s lower upper α β : ℝ}
    (hd : 0 < d) (hs : 0 < s) (hs₁ : s < 1) (hds : 2 * s < (d : ℝ))
    (hlower : 0 < lower) (hupper : lower ≤ upper)
    (hα : 0 < α) (hβ₀ : 0 ≤ β) (hβ₂ : β < 2 * s) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ (Ω : Set (Space d)), IsC1AlphaDomain α Ω → (0 : Space d) ∈ frontier Ω →
      ∀ (r : ℕ → ℝ), (∀ n, 0 < r n) → Tendsto r atTop (𝓝 0) →
      ∀ (K : ℕ → Space d → Space d → ℝ≥0∞),
        (∀ n, IsEllipticKernel s lower upper (fun _ : ℝ => K n)) →
        (∀ n x y a, K n (x + a) (y + a) = K n x y) →
      ∀ (v f : ℕ → SpaceTime d → ℝ),
      ∀ (M G : ℝ → ℝ), (∀ R, 1 ≤ R → 0 ≤ M R) → (∀ R, 1 ≤ R → 0 ≤ G R) →
      ∀ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) →
      let Ωr (n : ℕ) := {x : Space d | r n • x ∈ Ω}
      let I (R : ℝ) := Ioo (-(R ^ (2 * s))) (0 : ℝ)
      let B (R : ℝ) := ball (0 : Space d) R
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        ContinuousOn (v n) (Ioc (-(R ^ (2 * s))) 0 ×ˢ B R)) →
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        IsWeakSolution s (fun _ => K n) (I R) (Ωr n ∩ B R) (v n) (f n) ∧
        v n =ᵐ[volume.restrict (I R ×ˢ (B R \ Ωr n))] 0 ∧
        (∀ᵐ z ∂(volume.restrict (I R ×ˢ (Ωr n ∩ B R))), |f n z| ≤ e n)) →
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        ∀ᵐ z ∂(volume.restrict (I R ×ˢ B R)), |v n z| ≤ M R) →
      (∀ R, 1 ≤ R → ∀ᶠ n in atTop,
        ∀ᵐ z ∂(volume.restrict (I R ×ˢ univ)), |v n z| ≤ G R * (1 + ‖z.2‖ ^ β)) →
      ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
        let Q := Icc (-(R ^ (2 * s))) 0 ×ˢ closedBall (0 : Space d) R
        ∀ᶠ n in atTop,
          (∀ z ∈ Q, |v n z| ≤ C) ∧
          ∀ z ∈ Q, ∀ w ∈ Q, |v n z - v n w| ≤
            C * (‖z.2 - w.2‖ ^ κ + |z.1 - w.1| ^ (κ / (2 * s))) := by
  obtain ⟨κ, hκ, hHolder⟩ := exists_parabolic_dilated_profile_holder_of_charts
    hd hs hs₁ hds hlower hupper hβ₀ hβ₂
  refine ⟨κ, hκ, ?_⟩
  intro Ω hΩ hOrigin r hr hrLim K hK hTrans v f M G hM hG e heLim
  let Ωr (n : ℕ) := {x : Space d | r n • x ∈ Ω}
  have hROpen (n : ℕ) : IsOpen (Ωr n) :=
    hΩ.1.preimage ((continuous_id : Continuous (fun x : Space d => x)).const_smul (r n))
  have hRFront (n : ℕ) : (0 : Space d) ∈ frontier (Ωr n) := by
    let F : Space d ≃ₜ Space d := Homeomorph.smulOfNeZero (r n) (hr n).ne'
    change (0 : Space d) ∈ frontier (F ⁻¹' Ω)
    rw [← F.preimage_frontier]
    simpa [F] using hOrigin
  obtain ⟨R₀, hR₀, _, hCharts⟩ :=
    DomainClosing.compact_patch_uniform_small_slope_dilation (K := {(0 : Space d)}) hΩ hα
      isCompact_singleton (singleton_subset_iff.mpr hOrigin)
  refine hHolder Ωr hROpen hRFront ?_ K hK hTrans v f M G hM hG e heLim
  intro S hS₁
  have hS : 0 < S := zero_lt_one.trans_le hS₁
  have hFit : ∀ᶠ n in atTop, r n * S ≤ R₀ :=
    (hrLim.eventually_lt_const (div_pos hR₀ hS)).mono fun n hn =>
      ((lt_div_iff₀ hS).mp hn).le
  filter_upwards [hFit] with n hn
  obtain ⟨_, _, ν, hν, g, hg₀, hgLip, hMem⟩ :=
    hCharts 0 (mem_singleton _) (r n * S) (mul_pos (hr n) hS) hn
  refine ⟨ν, g, hν, hg₀, hgLip, ?_⟩
  intro x hx
  change r n • ((0 : Space d) + S • x) ∈ Ω ↔ _
  simpa only [zero_add, smul_smul, mem_preimage] using hMem x hx

end MathLeanDirichletHeatKernelBounds.Internal.Elliptic
